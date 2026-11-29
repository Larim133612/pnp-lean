import Pnp.Karp.BalBipVer

/-!
# BALANCED COMPLETE BIPARTITE SUBGRAPH ∈ NP (official definition)

The checking relation is `bcv_vres w y = true` (`Pnp/Karp/BalBipVer.lean`): the certificate `y`
codes the column vector `V` of the right set `B` (`bcv_enc`, decoded by `bcv_dec`) followed by
the indicator list of the left set `A`.  For `K = |kr|` the verifier accepts iff `V` has at least
`K` set bits, at least `K` rows are selected, and every selected row has `pos` at every set
column of `V`.  Shrinking to `K`-element subsets gives `BCLang`; conversely the columns of `B` lie
below the total length `m` of the rows, so a certificate of length `2 m + 1 + n ≤ |w|²` exists.

* `bcv_chk_iff`, `bcv_go_iff`: the row check and the main loop;
* `bcv_lang_iff`: `BCLang w ↔ ∃ y, |y| ≤ |w|^2 ∧ bcv_vres w y`;
* `bc_in_np`: `BCLang ∈ NP`, via `bcv_exec_ver` and `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.BalBip

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique

/-! ## The certificate code -/

/-- Code of a column vector, inverse to `bcv_dec`. -/
def bcv_enc : Str → Str
  | [] => [false]
  | b :: L => true :: b :: bcv_enc L

theorem bcv_dec_enc (R : Str) : ∀ L : Str, bcv_dec (bcv_enc L ++ R) = (L, R)
  | [] => by simp [bcv_enc, bcv_dec]
  | b :: L => by simp [bcv_enc, bcv_dec, bcv_dec_enc R L]

theorem bcv_enc_length : ∀ L : Str, (bcv_enc L).length = 2 * L.length + 1
  | [] => rfl
  | b :: L => by simp [bcv_enc, bcv_enc_length L]; ring

/-! ## Counting -/

theorem bcv_count_map_range (p : ℕ → Bool) : ∀ n : ℕ,
    ((List.range n).map p).count true = ((Finset.range n).filter fun i => p i = true).card
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.count_append, bcv_count_map_range p n,
      Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]; simp [h]
    · rw [Bool.not_eq_true] at h; simp [h]

theorem bcv_getD_map_range (p : ℕ → Bool) (m j : ℕ) :
    ((List.range m).map p).getD j false = (decide (j < m) && p j) := by
  by_cases h : j < m
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

theorem bcv_map_getD (V : Str) : (List.range V.length).map (V.getD · false) = V := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, h2]

theorem bcv_cnt_succ (R : Str) (n : ℕ) :
    ((List.range (n + 1)).map (R.getD · false)).count true =
      (if R.headD false then 1 else 0) + ((List.range n).map (R.tail.getD · false)).count true := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.count_cons]
  have e : ((fun i => R.getD i false) ∘ Nat.succ) = (R.tail.getD · false) := by
    funext i; cases R <;> simp
  rw [e]
  cases R with
  | nil => simp
  | cons b R => cases b <;> simp <;> omega

/-! ## The row check and the main loop -/

theorem bcv_chk_iff : ∀ (r : List SatSym) (V : Str),
    bcv_chk r V = true ↔ ∀ j, V.getD j false = true → r.getD j zero = pos
  | r, [] => by simp
  | [], v :: V => by
    rw [bcv_chk, Bool.and_eq_true, bcv_chk_iff [] V]
    constructor
    · rintro ⟨h0, h⟩ (_ | j) hj
      · simp_all
      · exact h j (by simpa using hj)
    · intro h
      refine ⟨?_, fun j hj => h (j + 1) (by simpa using hj)⟩
      cases v
      · rfl
      · exact absurd (h 0 rfl) (by simp)
  | s :: r, v :: V => by
    rw [bcv_chk, Bool.and_eq_true, bcv_chk_iff r V]
    constructor
    · rintro ⟨h0, h⟩ (_ | j) hj
      · simp only [List.getD_cons_zero] at hj ⊢
        subst hj; simpa using h0
      · exact h j (by simpa using hj)
    · intro h
      refine ⟨?_, fun j hj => by simpa using h (j + 1) (by simpa using hj)⟩
      cases v
      · rfl
      · simpa using h 0 rfl

theorem bcv_go_iff (V K2 : Str) : ∀ (rows : List (List SatSym)) (R : Str) (k : ℕ),
    bcv_go V K2 rows R (List.replicate k true) = true ↔
      (∀ i < rows.length, R.getD i false = true → bcv_chk (rows.getD i []) V = true) ∧
      k ≤ ((List.range rows.length).map (R.getD · false)).count true ∧ K2 = []
  | [], R, k => by
    simp only [bcv_go, Bool.and_eq_true, List.isEmpty_iff, List.replicate_eq_nil_iff,
      List.length_nil, List.range_zero, List.map_nil, List.count_nil, Nat.le_zero]
    simp
  | r :: rows, R, k => by
    have hsh : ∀ i, R.getD (i + 1) false = R.tail.getD i false := by
      intro i; cases R <;> simp
    have h0 : R.getD 0 false = R.headD false := by cases R <;> simp
    have hsplit : (∀ i < (r :: rows).length, R.getD i false = true →
        bcv_chk ((r :: rows).getD i []) V = true) ↔
        (R.headD false = true → bcv_chk r V = true) ∧
        (∀ i < rows.length, R.tail.getD i false = true → bcv_chk (rows.getD i []) V = true) := by
      constructor
      · intro h
        exact ⟨fun hb => by simpa using h 0 (by simp) (by rw [h0]; exact hb),
          fun i hi hb => by simpa using h (i + 1) (by simp; omega) (by rw [hsh]; exact hb)⟩
      · rintro ⟨ha, hb⟩ (_ | i) hi hR
        · simpa using ha (by rw [← h0]; exact hR)
        · simpa using hb i (by simp at hi; omega) (by rw [← hsh]; exact hR)
    rw [hsplit, List.length_cons, bcv_cnt_succ]
    rcases hh : R.headD false
    · simp only [bcv_go, hh, Bool.false_eq_true, if_false, bcv_go_iff V K2 rows R.tail k]
      simp
    · simp only [bcv_go, hh, if_true, Bool.and_eq_true, List.tail_replicate,
        bcv_go_iff V K2 rows R.tail (k - 1)]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨fun _ => h1, h2⟩, by omega, h4⟩
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h1 (by simp), h2, by omega, h4⟩

/-! ## Correctness -/

theorem bcv_lang_iff (w : List SatSym) :
    BCLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 2 ∧ bcv_vres w y = true := by
  classical
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have htw := length_trunc_le w
  unfold BCLang bcv_vres
  rcases hc : clauses w with _ | ⟨kr, rows⟩
  · simp
  rw [hc] at hsum
  simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
  simp only [bcv_go_iff]
  set n := rows.length
  set K := kr.length
  constructor
  · rintro ⟨A, B, hA, hB, hAn, hAB⟩
    set m := (rows.map List.length).sum
    have hBm : ∀ b ∈ B, b < m := by
      intro b hb
      obtain ⟨a, ha⟩ : A.Nonempty := by
        rw [← Finset.card_pos, hA, ← hB]; exact Finset.card_pos.2 ⟨b, hb⟩
      have he := hAB a ha b hb
      have han := hAn a ha
      have hlt : b < (rows.getD a []).length := by
        by_contra hge
        rw [List.getD_eq_default _ _ (by omega)] at he
        exact absurd he (by decide)
      have hmem : rows.getD a [] ∈ rows := by
        rw [List.getD_eq_getElem _ _ han]; exact List.getElem_mem _
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hmem)
      omega
    let L : Str := (List.range m).map fun b => decide (b ∈ B)
    let Ab : Str := (List.range n).map fun a => decide (a ∈ A)
    refine ⟨bcv_enc L.reverse ++ Ab, ?_, ?_⟩
    · simp only [List.length_append, bcv_enc_length, List.length_reverse, L, Ab,
        List.length_map, List.length_range]
      nlinarith
    rw [bcv_dec_enc]
    simp only [List.reverse_reverse, List.count_reverse]
    have hcL : L.count true = B.card := by
      rw [bcv_count_map_range]
      congr 1; ext b
      simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hBm b h, h⟩⟩
    have hAb : ∀ i, Ab.getD i false = decide (i < n ∧ i ∈ A) := by
      intro i; rw [bcv_getD_map_range]; simp
    refine ⟨fun i hi hR => ?_, ?_, by rw [hcL, hB]; simp⟩
    · rw [hAb] at hR
      simp only [decide_eq_true_eq] at hR
      rw [bcv_chk_iff]
      intro j hj
      rw [bcv_getD_map_range] at hj
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
      exact hAB i hR.2 j hj.2
    · have e : (List.range n).map (Ab.getD · false) = (List.range n).map fun a => decide (a ∈ A) := by
        apply List.map_congr_left
        intro i hi
        rw [hAb]; simp only [List.mem_range] at hi; simp [hi]
      rw [e, bcv_count_map_range]
      apply le_of_eq
      rw [← hA]; congr 1; ext a
      simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
      exact ⟨fun h => ⟨hAn a h, h⟩, fun h => h.2⟩
  · rintro ⟨y, -, hrow, hk, hK2⟩
    set V := (bcv_dec y).1.reverse
    set R := (bcv_dec y).2
    have hKB : K ≤ V.count true := by
      rw [List.replicate_eq_nil_iff] at hK2
      simp only [V, List.count_reverse]; omega
    let Af := (Finset.range n).filter fun i => R.getD i false = true
    let Bf := (Finset.range V.length).filter fun j => V.getD j false = true
    have hAf : K ≤ Af.card := by rw [← bcv_count_map_range]; exact hk
    have hBf : K ≤ Bf.card := by
      rw [← bcv_count_map_range, bcv_map_getD]; exact hKB
    obtain ⟨A, hAs, hAc⟩ := Finset.exists_subset_card_eq hAf
    obtain ⟨B, hBs, hBc⟩ := Finset.exists_subset_card_eq hBf
    refine ⟨A, B, hAc, hBc, fun a ha => ?_, fun a ha b hb => ?_⟩
    · have := hAs ha; simp only [Af, Finset.mem_filter, Finset.mem_range] at this; exact this.1
    · have h1 := hAs ha
      have h2 := hBs hb
      simp only [Af, Bf, Finset.mem_filter, Finset.mem_range] at h1 h2
      exact (bcv_chk_iff _ _).1 (hrow a h1.1 h1.2) b h2.2

/-! ## Transfer to the official class -/

/-- **BALANCED COMPLETE BIPARTITE SUBGRAPH ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem bc_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      BCLang := by
  classical
  have hrun := fun z => ((bcv_exec_ver z).mono (bcv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg bcv_ver) (tb 6 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg bcv_ver, 6, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => bcv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => bcv_vres w y = true, 2, hR, fun w => ?_⟩
  rw [bcv_lang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.BalBip
