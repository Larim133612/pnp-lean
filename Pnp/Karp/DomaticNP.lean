import Pnp.Karp.DomaticVer

/-!
# DOMATIC NUMBER ∈ NP (official definition)

The checking relation is `dmv_vres w y = true` (`Pnp/Karp/DomaticVer.lean`): with
`clauses w = kr :: rows`, `K = |kr|` and `n = |rows|`, the certificate is read as `K` blocks of
`n` bits, block `i` the indicator vector of the class `i` (missing bits `false`).  For `K = 0`
the verifier accepts iff `n = 0`; otherwise every block must be a dominating set (checked as in
DOMINATING SET, `Pnp/Karp/DomSetNP.lean`) and no vertex may lie in two blocks.

* `dmv_meet_iff`, `dmv_un_getD`: the disjointness test and the union;
* `dmv_go_iff`: the class loop accepts iff every block dominates and is disjoint from the
  union `U` and from the earlier blocks;
* `dmv_lang_iff`: `DomLang w ↔ ∃ y, |y| ≤ |w|^2 ∧ dmv_vres w y`.  For `→`, the certificate
  is `y_{i n + p} = (d p = i)`; for `←`, the class of `u` is the first block containing `u`
  (`0` if none);
* `dm_in_np`: `DomLang ∈ NP`, via `dmv_exec_ver` and `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.Domatic

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.HittingSet Pnp.Karp.DomSet

/-! ## Disjointness and union -/

theorem dmv_headD (R : Str) : R.headD false = R.getD 0 false := by cases R <;> rfl

theorem dmv_getD_tail (R : Str) (p : ℕ) : R.tail.getD p false = R.getD (p + 1) false := by
  cases R <;> simp

theorem dmv_getD_drop (y : Str) (n p : ℕ) : (y.drop n).getD p false = y.getD (n + p) false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem dmv_meet_iff : ∀ (V U : Str),
    dmv_meet V U = true ↔ ∃ p, V.getD p false = true ∧ U.getD p false = true
  | [], U => by simp [dmv_meet]
  | b :: V, U => by
    rw [dmv_meet, Bool.or_eq_true, Bool.and_eq_true, dmv_meet_iff V U.tail, dmv_headD]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨p, h1, h2⟩)
      · exact ⟨0, by simpa using h1, h2⟩
      · exact ⟨p + 1, by simpa using h1, by rwa [dmv_getD_tail] at h2⟩
    · rintro ⟨_ | p, h1, h2⟩
      · exact Or.inl ⟨by simpa using h1, h2⟩
      · exact Or.inr ⟨p, by simpa using h1, by rwa [dmv_getD_tail]⟩

theorem dmv_un_getD : ∀ (V U : Str) (p : ℕ),
    (dmv_un V U).getD p false = (V.getD p false || U.getD p false)
  | [], U, p => by simp [dmv_un, dmv_unP]
  | b :: V, U, p => by
    have e : dmv_un (b :: V) U = (b || U.headD false) :: dmv_un V U.tail := by
      simp [dmv_un, dmv_unP, List.drop_tail]
    rw [e]
    rcases p with _ | p
    · cases U <;> simp
    · rw [List.getD_cons_succ, dmv_un_getD V U.tail p, dmv_getD_tail]; simp

/-! ## The class loop -/

/-- The block `R'` (its first `n` bits) dominates the graph. -/
def dmv_dom (rows : List (List SatSym)) (R : Str) : Prop :=
  dsv_go (hsv_pad R rows.length) rows (dsv_dm rows R []) (hsv_pad R rows.length) = true

/-- Bit `p` of the block `R`. -/
def dmv_bit (rows : List (List SatSym)) (R : Str) (p : ℕ) : Bool :=
  (hsv_pad R rows.length).getD p false

theorem dmv_go_iff (rows : List (List SatSym)) : ∀ (k : ℕ) (R U : Str),
    dmv_go rows k R U = true ↔ ∀ i < k, dmv_dom rows (R.drop (i * rows.length)) ∧
      ∀ p, dmv_bit rows (R.drop (i * rows.length)) p = true → U.getD p false = false ∧
        ∀ j < i, dmv_bit rows (R.drop (j * rows.length)) p = false
  | 0, R, U => by simp [dmv_go]
  | k + 1, R, U => by
    have hsh : ∀ i, (R.drop rows.length).drop (i * rows.length) =
        R.drop ((i + 1) * rows.length) := by
      intro i; rw [List.drop_drop]; congr 1; ring
    rw [dmv_go, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', dmv_go_iff rows k]
    simp only [hsh, dmv_un_getD, Bool.or_eq_false_iff]
    have hm := dmv_meet_iff (hsv_pad R rows.length) U
    rw [← Bool.not_eq_true, hm]
    constructor
    · rintro ⟨⟨hd, hmt⟩, h⟩ i hi
      rcases i with _ | i
      · refine ⟨by simpa [dmv_dom] using hd,
          fun p hp => ⟨?_, fun j hj => absurd hj (by omega)⟩⟩
        simp only [Nat.zero_mul, List.drop_zero] at hp
        exact Bool.eq_false_iff.2 fun hu => hmt ⟨p, hp, hu⟩
      · obtain ⟨hd', hb⟩ := h i (by omega)
        refine ⟨hd', fun p hp => ⟨(hb p hp).1.2, fun j hj => ?_⟩⟩
        rcases j with _ | j
        · simpa [dmv_bit] using (hb p hp).1.1
        · exact (hb p hp).2 j (by omega)
    · intro h
      refine ⟨⟨by simpa [dmv_dom] using (h 0 (by omega)).1, fun ⟨p, hp, hu⟩ => ?_⟩,
        fun i hi => ?_⟩
      · have := ((h 0 (by omega)).2 p (by simpa [dmv_bit] using hp)).1
        rw [hu] at this; exact Bool.noConfusion this
      · obtain ⟨hd', hb⟩ := h (i + 1) (by omega)
        refine ⟨hd', fun p hp =>
          ⟨⟨?_, (hb p hp).1⟩, fun j hj => (hb p hp).2 (j + 1) (by omega)⟩⟩
        simpa [dmv_bit] using (hb p hp).2 0 (by omega)

/-! ## Short certificates -/

theorem dmv_lang_iff (w : List SatSym) :
    DomLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 2 ∧ dmv_vres w y = true := by
  unfold DomLang dmv_vres
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  rcases hcw : clauses w with _ | ⟨kr, rows⟩
  · simp
  · rw [hcw] at hsum
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    by_cases hK : kr.length = 0
    · dsimp only
      simp only [if_pos hK]
      constructor
      · rintro ⟨d, hd, -⟩
        refine ⟨[], by simp, ?_⟩
        rcases rows with _ | ⟨r, rows⟩
        · rfl
        · have := hd 0 (by simp); omega
      · rintro ⟨-, -, h⟩
        have : rows = [] := by simpa using h
        subst this
        exact ⟨fun _ => 0, fun v hv => by simp at hv, fun v hv => by simp at hv⟩
    · have hK0 : 0 < kr.length := Nat.pos_of_ne_zero hK
      simp only [hK, if_false, dmv_go_iff]
      constructor
      · rintro ⟨d, hdK, hdom⟩
        let y : Str := (List.range (kr.length * rows.length)).map
          fun q => decide (d (q % rows.length) = q / rows.length)
        have hy : ∀ i < kr.length, ∀ p,
            dmv_bit rows (y.drop (i * rows.length)) p = decide (p < rows.length ∧ d p = i) := by
          intro i hi p
          unfold dmv_bit
          rw [hsv_pad_getD, dmv_getD_drop]
          by_cases hp : p < rows.length
          · have hn0 : 0 < rows.length := by omega
            have e1 : (i * rows.length + p) / rows.length = i := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt hp, Nat.zero_add]
            have e2 : (i * rows.length + p) % rows.length = p := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]
            have hq : i * rows.length + p < kr.length * rows.length := by
              have : (i + 1) * rows.length ≤ kr.length * rows.length :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul] at this; omega
            simp only [y, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hq,
              Option.map_some, Option.getD_some, e1, e2]
            simp [hp]
          · simp [hp]
        refine ⟨y, ?_, fun i hi => ⟨?_, fun p hp => ⟨by simp, fun j hj => ?_⟩⟩⟩
        · simp only [y, List.length_map, List.length_range]
          rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
        · unfold dmv_dom
          rw [dsv_go_iff]
          intro v hv
          obtain ⟨u, hu, hdu, h⟩ := hdom v hv i hi
          have hbu : dmv_bit rows (y.drop (i * rows.length)) u = true := by
            rw [hy i hi]; simp [hu, hdu]
          rcases h with rfl | h | h
          · exact Or.inr (Or.inl hbu)
          · refine Or.inl ((dsv_dm_getD _ _ _ _).2 (Or.inr ⟨u, hu, ?_, h⟩))
            have := hbu; unfold dmv_bit at this
            rw [hsv_pad_getD, Bool.and_eq_true] at this; exact this.2
          · exact Or.inr (Or.inr ((hsv_hit_iff _ _).2 ⟨u, hbu, h⟩))
        · rw [hy i hi] at hp
          rw [hy j (by omega)]
          simp only [decide_eq_true_eq] at hp
          simp only [decide_eq_false_iff_not, not_and]
          intro _ e; omega
      · rintro ⟨y, -, h⟩
        classical
        let d : ℕ → ℕ := fun u =>
          if hx : ∃ i, i < kr.length ∧ dmv_bit rows (y.drop (i * rows.length)) u = true then
            Nat.find hx else 0
        have hd : ∀ i < kr.length, ∀ u,
            dmv_bit rows (y.drop (i * rows.length)) u = true → d u = i := by
          intro i hi u hu
          have hx : ∃ i, i < kr.length ∧ dmv_bit rows (y.drop (i * rows.length)) u = true :=
            ⟨i, hi, hu⟩
          simp only [d, dif_pos hx]
          have hle : Nat.find hx ≤ i := Nat.find_min' hx ⟨hi, hu⟩
          rcases Nat.lt_or_eq_of_le hle with hlt | heq
          · have := ((h i hi).2 u hu).2 _ hlt
            rw [(Nat.find_spec hx).2] at this; exact absurd this (by simp)
          · exact heq
        refine ⟨d, fun v _ => ?_, fun v hv i hi => ?_⟩
        · by_cases hx : ∃ i, i < kr.length ∧ dmv_bit rows (y.drop (i * rows.length)) v = true
          · simp only [d, dif_pos hx]; exact (Nat.find_spec hx).1
          · simp only [d, dif_neg hx]; exact hK0
        · have hdo := (h i hi).1
          unfold dmv_dom at hdo
          rw [dsv_go_iff] at hdo
          rcases hdo v hv with h1 | h1 | h1
          · rcases (dsv_dm_getD _ _ _ _).1 h1 with h2 | ⟨u, hu, h2, h3⟩
            · simp at h2
            · have hb : dmv_bit rows (y.drop (i * rows.length)) u = true := by
                unfold dmv_bit; rw [hsv_pad_getD, Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨hu, h2⟩
              exact ⟨u, hu, hd i hi u hb, Or.inr (Or.inl h3)⟩
          · exact ⟨v, hv, hd i hi v h1, Or.inl rfl⟩
          · obtain ⟨p, h2, h3⟩ := (hsv_hit_iff _ _).1 h1
            have hp : p < rows.length := by
              have := h2
              rw [hsv_pad_getD, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
            exact ⟨p, hp, hd i hi p h2, Or.inr (Or.inr h3)⟩

/-! ## Transfer to the official class -/

/-- **DOMATIC NUMBER ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem dm_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      DomLang := by
  classical
  have hrun := fun z => ((dmv_exec_ver z).mono (dmv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg dmv_ver) (tb 9 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg dmv_ver, 9, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => dmv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => dmv_vres w y = true, 2, hR, fun w => ?_⟩
  rw [dmv_lang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.Domatic
