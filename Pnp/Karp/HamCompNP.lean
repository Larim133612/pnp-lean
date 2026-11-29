import Pnp.Karp.HamCompVerB
import Pnp.Karp.HamNP

/-!
# HAMILTONIAN COMPLETION ∈ NP (official definition)

The checking relation is `hcx_vres w y = true` (`Pnp/Karp/HamCompVerB.lean`): with
`clauses w = kr :: M` and `n = |M|`, the certificate `y` is read as the blocks `B_i = hv_B n y i`
of `n` bits, as for HAMILTONIAN CYCLE (`Pnp/Karp/HamNP.lean`); the verifier checks `n ≥ 3`, that
the blocks form a permutation (`hv_permOk`), and that at most `|kr|` cyclically consecutive
pairs of blocks are not joined by an edge (`hv_edgeB`).

* `hcx_res_iff`: this characterization of the verifier's answer;
* `hcLang_iff`: `HCLang w ↔ ∃ y, |y| ≤ |w|^2 ∧ hcx_vres w y`;
* `hc_in_np`: `HCLang ∈ NP`, via `hcx_exec_ver` and `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.HamComp

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-! ## The main loop with budget -/

/-- The number of `t ≤ k` with `g (j + t) = false`. -/
def hcx_cnt (g : ℕ → Bool) (j k : ℕ) : ℕ :=
  ((List.range (k + 1)).filter fun t => !g (j + t)).length

theorem hcx_cnt_zero (g : ℕ → Bool) (j : ℕ) : hcx_cnt g j 0 = if g j then 0 else 1 := by
  unfold hcx_cnt; cases h : g j <;> simp [h]

theorem hcx_cnt_succ (g : ℕ → Bool) (j k : ℕ) :
    hcx_cnt g j (k + 1) = (if g j then 0 else 1) + hcx_cnt g (j + 1) k := by
  unfold hcx_cnt
  rw [List.range_succ_eq_map, List.filter_cons, List.filter_map]
  have e : ((List.range (k + 1)).filter ((fun t => !g (j + t)) ∘ Nat.succ)) =
      (List.range (k + 1)).filter (fun t => !g (j + 1 + t)) := by
    apply List.filter_congr; intro t _; simp [Nat.add_assoc, Nat.add_comm 1 t]
  rw [e]
  cases h : g j <;> simp [h] <;> omega

theorem hcx_mainF_iff (rows : List (List SatSym)) (n : ℕ) (y Z : Str) (E : ℕ) : ∀ (k j b : ℕ),
    j + k = E →
    (hcx_mainF rows n Z k (y.drop ((j + 1) * n)) (hv_B n y j) (hv_Sacc n y j) b = true ↔
      (∀ i, j ≤ i → i ≤ E → hv_permOk (hv_B n y i) (hv_Sacc n y i) = true) ∧
      hcx_cnt (fun i => hv_edgeB rows (hv_B n y i)
        (if i = E then hv_tk n Z else hv_B n y (i + 1))) j k ≤ b)
  | 0, j, b, hE => by
    subst hE
    rw [hcx_mainF, hcx_cnt_zero, Bool.and_eq_true]
    simp only [Nat.add_zero, if_true]
    unfold hcx_ok
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun i hi1 hi2 => by obtain rfl : i = j := by omega
                                  exact h1, ?_⟩
      cases he : hv_edgeB rows (hv_B n y j) (hv_tk n Z) <;> simp_all <;> omega
    · rintro ⟨h1, h2⟩
      refine ⟨h1 j le_rfl le_rfl, ?_⟩
      cases he : hv_edgeB rows (hv_B n y j) (hv_tk n Z) <;> simp_all <;> omega
  | k + 1, j, b, hE => by
    have ih := hcx_mainF_iff rows n y Z E k (j + 1)
      (hcx_nb rows (hv_B n y j) (hv_B n y (j + 1)) b) (by omega)
    have e1 : (y.drop ((j + 1) * n)).drop n = y.drop ((j + 1 + 1) * n) := by
      rw [List.drop_drop]; congr 1; ring
    have e2 : hv_tk n (y.drop ((j + 1) * n)) = hv_B n y (j + 1) := rfl
    have e3 : hv_orV (hv_B n y j) (hv_Sacc n y j) = hv_Sacc n y (j + 1) := rfl
    rw [hcx_mainF, e1, e2, e3, Bool.and_eq_true, Bool.and_eq_true, ih, hcx_cnt_succ]
    rw [if_neg (show j ≠ E by omega)]
    unfold hcx_ok hcx_nb
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨fun i hi1 hi2 => ?_, ?_⟩
      · rcases Nat.eq_or_lt_of_le hi1 with rfl | hi1
        · exact h1
        · exact h3 i (by omega) hi2
      · cases he : hv_edgeB rows (hv_B n y j) (hv_B n y (j + 1)) <;> simp_all <;> omega
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1 j le_rfl (by omega), ?_⟩, fun i hi1 hi2 => h1 i (by omega) hi2, ?_⟩
      · cases he : hv_edgeB rows (hv_B n y j) (hv_B n y (j + 1)) <;> simp_all <;> omega
      · cases he : hv_edgeB rows (hv_B n y j) (hv_B n y (j + 1)) <;> simp_all <;> omega

theorem hcx_res_iff (M : List (List SatSym)) (B : ℕ) (y : Str) :
    hcx_res M B y = true ↔ 3 ≤ M.length ∧
      (∀ i < M.length, hv_permOk (hv_B M.length y i) (hv_Sacc M.length y i) = true) ∧
      ((List.range M.length).filter fun i => !hv_edgeB M (hv_B M.length y i)
        (hv_B M.length y ((i + 1) % M.length))).length ≤ B := by
  set n := M.length
  unfold hcx_res
  rw [Bool.and_eq_true, decide_eq_true_iff]
  refine and_congr_right fun hn => ?_
  have h := hcx_mainF_iff M n y (hv_tk n y) (n - 1) (n - 1) 0 B (by omega)
  have e0 : hv_B n y 0 = hv_tk n y := by simp [hv_B]
  have eS : hv_Sacc n y 0 = List.replicate n false := rfl
  rw [e0, eS, show (0 + 1) * n = n by ring, hv_tk_tk] at h
  rw [h]
  have hc : hcx_cnt (fun i => hv_edgeB M (hv_B n y i)
      (if i = n - 1 then hv_tk n y else hv_B n y (i + 1))) 0 (n - 1) =
      ((List.range n).filter fun i => !hv_edgeB M (hv_B n y i)
        (hv_B n y ((i + 1) % n))).length := by
    unfold hcx_cnt
    rw [show n - 1 + 1 = n by omega]
    congr 1
    apply List.filter_congr
    intro i hi
    rw [List.mem_range] at hi
    simp only [Nat.zero_add]
    by_cases hl : i = n - 1
    · rw [if_pos hl, show (i + 1) % n = 0 by rw [show i + 1 = n by omega, Nat.mod_self], e0]
    · rw [if_neg hl, Nat.mod_eq_of_lt (by omega)]
  rw [hc]
  constructor
  · rintro ⟨H, hb⟩
    refine ⟨fun i hi => ?_, hb⟩
    have := H i (by omega) (by omega)
    rcases i with _ | i
    · simpa [e0] using this
    · exact this
  · rintro ⟨H, hb⟩
    refine ⟨fun i _ hi => ?_, hb⟩
    have := H i (by omega)
    rcases i with _ | i
    · simpa [e0] using this
    · exact this

/-! ## Blocks and edges -/

theorem hcx_edge_iff (M : List (List SatSym)) (X Y : Str) (a b : ℕ)
    (hX : ∀ v, X.getD v false = true ↔ v = a) (hY : ∀ v, Y.getD v false = true ↔ v = b) :
    hv_edgeB M X Y = true ↔ adjM M a b := by
  rw [hv_edgeB_iff]
  unfold adjM
  constructor
  · rintro ⟨u, v, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · rw [hX] at h1; rw [hY] at h2; subst h1 h2; exact Or.inl he
    · rw [hY] at h1; rw [hX] at h2; subst h1 h2; exact Or.inr he
  · rintro (he | he)
    · exact ⟨a, b, he, Or.inl ⟨(hX a).2 rfl, (hY b).2 rfl⟩⟩
    · exact ⟨b, a, he, Or.inr ⟨(hY b).2 rfl, (hX a).2 rfl⟩⟩

theorem hcx_gaps_eq (M : List (List SatSym)) (n : ℕ) (σ : List ℕ) (hl : σ.length = n)
    (Bk : ℕ → Str) (hB : ∀ i < n, ∀ v, (Bk i).getD v false = true ↔ v = σ.getD i 0) :
    gaps M σ = ((List.range n).filter fun i =>
      !hv_edgeB M (Bk i) (Bk ((i + 1) % n))).length := by
  unfold gaps
  rw [hl]
  congr 1
  apply List.filter_congr
  intro i hi
  rw [List.mem_range] at hi
  have hj : (i + 1) % n < n := Nat.mod_lt _ (by omega)
  have := hcx_edge_iff M (Bk i) (Bk ((i + 1) % n)) _ _ (hB i hi) (hB _ hj)
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Bool.not_eq_true', ← Bool.not_eq_true, this]

/-! ## Short certificates -/

theorem hcx_core (M : List (List SatSym)) (B L : ℕ) (hML : M.length ≤ L) :
    (3 ≤ M.length ∧ ∃ σ : List ℕ, σ.Perm (List.range M.length) ∧ gaps M σ ≤ B) ↔
      ∃ y : Str, y.length ≤ L ^ 2 ∧ hcx_res M B y = true := by
  simp only [hcx_res_iff]
  set n := M.length
  constructor
  · rintro ⟨hn, σ, hp, hg⟩
    have hlen : σ.length = n := by simpa using hp.length_eq
    have hnd : σ.Nodup := hp.nodup_iff.mpr List.nodup_range
    set sg : ℕ → ℕ := fun i => σ.getD i 0 with hsgdef
    have hsg : ∀ i < n, sg i < n := fun i hi => by
      have hm : σ.getD i 0 ∈ σ := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      exact List.mem_range.1 (hp.subset hm)
    have hinj : ∀ i < n, ∀ j < n, sg i = sg j → i = j := by
      intro i hi j hj h
      simp only [sg, List.getD_eq_getElem _ _ (show i < σ.length by omega),
        List.getD_eq_getElem _ _ (show j < σ.length by omega)] at h
      exact (hnd.getElem_inj_iff).1 h
    set y : Str := (List.range (n * n)).map fun p => decide (sg (p / n) = p % n) with hy
    have hB : ∀ i < n, ∀ v, (hv_B n y i).getD v false = decide (v = sg i) := by
      intro i hi v
      rw [hv_B_bit]
      by_cases hv : v < n
      · have hp' : i * n + v < n * n := by nlinarith
        simp only [y, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp',
          Option.map_some, Option.getD_some]
        have hn0 : 0 < n := by omega
        rw [show (i * n + v) / n = i by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt hv]; simp,
            show (i * n + v) % n = v by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]]
        simp [hv, eq_comm]
      · have := hsg i hi
        simp only [hv, decide_false, Bool.false_and]
        symm; simp only [decide_eq_false_iff_not]; omega
    refine ⟨y, ?_, hn, fun i hi => ?_, ?_⟩
    · simp only [y, List.length_map, List.length_range]
      have : n * n ≤ L * L := Nat.mul_le_mul hML hML
      nlinarith
    · rw [hv_permOk_iff]
      refine ⟨sg i, hB i hi, ?_⟩
      rcases h : (hv_Sacc n y i).getD (sg i) false
      · rfl
      · obtain ⟨i', hi', h'⟩ := (hv_Sacc_bit n y i (sg i)).1 h
        rw [hB i' (by omega), decide_eq_true_iff] at h'
        have := hinj i hi i' (by omega) h'
        omega
    · rw [← hcx_gaps_eq M n σ hlen (hv_B n y) (fun i hi v => by rw [hB i hi]; simp [sg])]
      exact hg
  · rintro ⟨y, -, hn, H, hb⟩
    have hex : ∀ i, i < n → ∃ u, (∀ v, (hv_B n y i).getD v false = decide (v = u)) ∧
        (hv_Sacc n y i).getD u false = false := fun i hi => (hv_permOk_iff _ _).1 (H i hi)
    choose! sg hsg1 hsg2 using hex
    have hlt : ∀ i < n, sg i < n := by
      intro i hi
      have := hsg1 i hi (sg i)
      rw [hv_B_bit] at this
      simp only [decide_true, Bool.and_eq_true, decide_eq_true_iff] at this
      exact this.1
    have hinj : ∀ i < n, ∀ j < n, sg i = sg j → i = j := by
      intro i hi j hj h
      by_contra hne
      wlog hij : j < i generalizing i j
      · exact this j hj i hi h.symm (Ne.symm hne) (by omega)
      have hb : (hv_B n y j).getD (sg i) false = true := by rw [hsg1 j hj, h]; simp
      have := (hv_Sacc_bit n y i (sg i)).2 ⟨j, hij, hb⟩
      rw [hsg2 i hi] at this
      exact absurd this (by simp)
    set σ := (List.range n).map sg
    have hlen : σ.length = n := by simp [σ]
    have hσ : ∀ i < n, σ.getD i 0 = sg i := by
      intro i hi
      rw [List.getD_eq_getElem _ _ (by simpa [σ] using hi)]
      simp [σ]
    refine ⟨hn, σ, ?_, ?_⟩
    · have hnd : σ.Nodup :=
        List.Nodup.map_on (fun a ha b hb h => hinj a (List.mem_range.1 ha) b
          (List.mem_range.1 hb) h) List.nodup_range
      have hsub : σ ⊆ List.range n := by
        intro x hx
        simp only [σ, List.mem_map, List.mem_range] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        simpa using hlt a ha
      exact (List.subperm_of_subset hnd hsub).perm_of_length_le (by simp [σ])
    · rw [hcx_gaps_eq M n σ hlen (hv_B n y)
        (fun i hi v => by rw [hσ i hi, hsg1 i hi]; simp)]
      exact hb

theorem hcLang_iff (w : List SatSym) :
    HCLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 2 ∧ hcx_vres w y = true := by
  have hcl := length_clauses_le w
  unfold HCLang hcx_vres
  rcases hc : clauses w with _ | ⟨kr, M⟩
  · simp only [List.tail_nil, false_iff, not_exists, not_and]
    intro y _
    simp [hcx_res]
  · rw [hc] at hcl
    simp only [List.tail_cons, List.headD_cons]
    exact hcx_core M kr.length w.length (by simp at hcl; omega)

/-! ## Transfer to the official class -/

/-- **HAMILTONIAN COMPLETION ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem hc_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      HCLang := by
  classical
  have hrun := fun z => ((hcx_exec_ver z).mono (hcx_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg hcx_ver) (tb 11 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg hcx_ver, 11, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => hcx_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => hcx_vres w y = true, 2, hR, fun w => ?_⟩
  rw [hcLang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.HamComp
