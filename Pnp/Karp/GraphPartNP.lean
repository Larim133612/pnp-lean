import Pnp.Karp.GraphPartVer

/-!
# GRAPH PARTITIONING ∈ NP (official definition)

The checking relation is `gpv_vres w y = true` (`Pnp/Karp/GraphPartVer.lean`): for
`clauses w = kr :: jr :: nr :: rest` and `n = |nr|`, the certificate `y` is read as `n` blocks
of `n` bits, `gpv_bit y n c v = y_{c n + v}` saying "vertex `v` is in class `c`".

* `gpv_vdis_iff`, `gpv_vsum_eq`, `gpv_vor_getD`, `gpv_cnt_pad`, `gpv_ecost_eq`: the loops of
  the verifier as index statements;
* `gpv_pgo_iff`: the class loop accepts iff every vertex lies in exactly one block, every block
  has weight `≤ K`, and the cut edges summed over the blocks have length `≤ 2 J`;
* `gpv_lang_iff`: `GPLang w ↔ ∃ y, |y| ≤ |w|^2 ∧ gpv_vres w y`.  For `→`, the classes are
  renumbered by their least vertex (`gpv_lab`), so that all labels are `< n`; summed over the
  blocks every cut edge is counted exactly twice (`gpv_two`);
* `gp_in_np`: `GPLang ∈ NP`, via `gpv_exec_ver` and `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.GraphPart

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique

/-! ## The loops as index statements -/

theorem gpv_headD (R : Str) : R.headD false = R.getD 0 false := by cases R <;> rfl

theorem gpv_getD_tail (R : Str) (p : ℕ) : R.tail.getD p false = R.getD (p + 1) false := by
  cases R <;> simp

theorem gpv_getD_tailL (W : List (List SatSym)) (p : ℕ) :
    W.tail.getD p [] = W.getD (p + 1) [] := by
  cases W <;> simp

theorem gpv_headDL (W : List (List SatSym)) : W.headD [] = W.getD 0 [] := by cases W <;> rfl

theorem gpv_getD_drop (y : Str) (a p : ℕ) : (y.drop a).getD p false = y.getD (a + p) false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem gpv_vdis_iff : ∀ (m : ℕ) (R U : Str),
    gpv_vdis m R U = true ↔ ∀ v < m, ¬ (R.getD v false = true ∧ U.getD v false = true)
  | 0, _, _ => by simp [gpv_vdis]
  | m + 1, R, U => by
    rw [gpv_vdis, Bool.and_eq_true, gpv_vdis_iff m, gpv_headD, gpv_headD]
    simp only [gpv_getD_tail, Bool.not_eq_true', Bool.and_eq_false_iff]
    constructor
    · rintro ⟨h0, h⟩ v hv
      rcases v with _ | v
      · rcases h0 with h0 | h0 <;> simp only [List.getD_eq_getElem?_getD] at h0 <;> simp [h0]
      · exact h v (by omega)
    · intro h
      refine ⟨?_, fun v hv => h (v + 1) (by omega)⟩
      have := h 0 (by omega)
      cases h1 : R.getD 0 false <;> cases h2 : U.getD 0 false <;> simp_all

theorem gpv_vsum_eq : ∀ (m : ℕ) (R : Str) (Ws : List (List SatSym)),
    gpv_vsum m R Ws = ∑ v ∈ Finset.range m,
      (if R.getD v false = true then (Ws.getD v []).length else 0)
  | 0, _, _ => by simp [gpv_vsum]
  | m + 1, R, Ws => by
    rw [gpv_vsum, gpv_vsum_eq m, Finset.sum_range_succ', gpv_headD, gpv_headDL]
    simp only [gpv_getD_tail, gpv_getD_tailL]
    ring

theorem gpv_vor_getD : ∀ (m : ℕ) (R U : Str) (v : ℕ), v < m →
    (gpv_vor m R U).getD v false = (R.getD v false || U.getD v false)
  | 0, _, _, v, hv => absurd hv (by omega)
  | m + 1, R, U, v, hv => by
    rcases v with _ | v
    · cases R <;> cases U <;> simp [gpv_vor]
    · simp only [gpv_vor, List.getD_cons_succ]
      rw [gpv_vor_getD m _ _ v (by omega), gpv_getD_tail, gpv_getD_tail]

theorem gpv_pad_head : ∀ (m : ℕ) (R : Str) (u : ℕ),
    ((gpv_pad m R).drop u).head? = if u < m then some (R.getD u false) else none
  | 0, _, u => by simp [gpv_pad]
  | m + 1, R, u => by
    rcases u with _ | u
    · cases R <;> simp [gpv_pad]
    · simp only [gpv_pad, List.drop_succ_cons]
      rw [gpv_pad_head m _ u, gpv_getD_tail]
      by_cases hu : u < m
      · rw [if_pos hu, if_pos (by omega)]
      · rw [if_neg hu, if_neg (by omega)]

theorem gpv_cnt_pad (m : ℕ) (R : Str) (u v : ℕ) :
    gpv_cnt (gpv_pad m R) u v = true ↔
      u < m ∧ v < m ∧ R.getD u false ≠ R.getD v false := by
  unfold gpv_cnt
  rw [gpv_pad_head, gpv_pad_head]
  by_cases hu : u < m <;> by_cases hv : v < m <;> simp [hu, hv, gpv_cntO]

/-- A filtered list sum as a `Finset` sum. -/
theorem gpv_lsum (m : ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) :
    (((List.range m).filter p).map f).sum = ∑ i ∈ Finset.range m, if p i then f i else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    by_cases h : p m <;> simp [h]

theorem gpv_eF_cons3 (a b c : List SatSym) (t : List (List SatSym)) (e j : ℕ) (_hj : j < 3) :
    eF (a :: b :: c :: t) (e + 1) j = eF t e j := by
  unfold eF
  rw [show 3 * (e + 1) + j = (3 * e + j) + 1 + 1 + 1 by ring]
  simp

theorem gpv_ecost_eq (P : Str) : ∀ (Er : List (List SatSym)),
    gpv_ecost P Er = ∑ e ∈ Finset.range (Er.length / 3),
      (if gpv_cnt P (eF Er e 0) (eF Er e 1) = true then eF Er e 2 else 0)
  | [] => by simp [gpv_ecost]
  | [a] => by rw [gpv_ecost_cons]; simp [gpv_ec, gpv_ecost]
  | [a, b] => by rw [gpv_ecost_cons]; simp [gpv_ec, gpv_ecost]
  | a :: b :: c :: t => by
    rw [gpv_ecost_cons]
    simp only [List.tail_cons]
    rw [gpv_ecost_eq P t, show (a :: b :: c :: t).length / 3 = t.length / 3 + 1 by
      simp; omega, Finset.sum_range_succ']
    simp only [gpv_eF_cons3 a b c t _ 0 (by omega), gpv_eF_cons3 a b c t _ 1 (by omega),
      gpv_eF_cons3 a b c t _ 2 (by omega)]
    rw [Nat.add_comm]
    rfl

/-! ## The class loop as a statement about blocks -/

/-- Bit `v` of block `c`: "vertex `v` is in class `c`". -/
def gpv_bit (y : Str) (n c v : ℕ) : Bool := y.getD (c * n + v) false

/-- The weight of block `c`. -/
def gpv_wsum (y : Str) (n : ℕ) (Wr : List (List SatSym)) (c : ℕ) : ℕ :=
  ∑ v ∈ Finset.range n, if gpv_bit y n c v = true then (Wr.getD v []).length else 0

/-- The length of the edges cut by block `c`. -/
def gpv_esum (y : Str) (n : ℕ) (Er : List (List SatSym)) (c : ℕ) : ℕ :=
  ∑ e ∈ Finset.range (Er.length / 3),
    if eF Er e 0 < n ∧ eF Er e 1 < n ∧ gpv_bit y n c (eF Er e 0) ≠ gpv_bit y n c (eF Er e 1)
    then eF Er e 2 else 0

theorem gpv_vsum_bit (y : Str) (n c : ℕ) (Wr : List (List SatSym)) :
    gpv_vsum n (y.drop (c * n)) Wr = gpv_wsum y n Wr c := by
  rw [gpv_vsum_eq]; unfold gpv_wsum gpv_bit
  simp only [gpv_getD_drop]

theorem gpv_ecost_bit (y : Str) (n c : ℕ) (Er : List (List SatSym)) :
    gpv_ecost (gpv_pad n (y.drop (c * n))) Er = gpv_esum y n Er c := by
  rw [gpv_ecost_eq]; unfold gpv_esum gpv_bit
  simp only [gpv_cnt_pad, gpv_getD_drop]

theorem gpv_all_iff : ∀ U : Str, U.all id = true ↔ ∀ v < U.length, U.getD v false = true
  | [] => by simp
  | b :: U => by
    rw [List.all_cons, Bool.and_eq_true, gpv_all_iff U]
    constructor
    · rintro ⟨h0, h⟩ v hv
      rcases v with _ | v
      · simpa using h0
      · simpa using h v (by simpa using hv)
    · intro h
      exact ⟨by simpa using h 0 (by simp), fun v hv => by simpa using h (v + 1) (by simpa using hv)⟩

theorem gpv_pgo_iff (n K : ℕ) (Wr Er : List (List SatSym)) (y : Str) :
    ∀ (k c₀ : ℕ) (U : Str) (b : ℕ), (U.length = n ∨ (U = [] ∧ n ≤ k)) →
    (∀ v < n, U.getD v false = true ↔ ∃ c < c₀, gpv_bit y n c v = true) →
    (gpv_pgo n K Wr Er k (y.drop (c₀ * n)) U b = true ↔
      (∀ c, c₀ ≤ c → c < c₀ + k → ∀ v < n, gpv_bit y n c v = true →
        ∀ c' < c, gpv_bit y n c' v = false) ∧
      (∀ c, c₀ ≤ c → c < c₀ + k → gpv_wsum y n Wr c ≤ K) ∧
      (∑ c ∈ Finset.Ico c₀ (c₀ + k), gpv_esum y n Er c) ≤ b ∧
      (∀ v < n, ∃ c < c₀ + k, gpv_bit y n c v = true))
  | 0, c₀, U, b, hU, hUc => by
    simp only [gpv_pgo, Nat.add_zero, Finset.Ico_self, Finset.sum_empty, Nat.zero_le, true_and]
    rcases hU with hU | ⟨rfl, hn⟩
    · rw [gpv_all_iff, hU]
      constructor
      · intro h; refine ⟨fun c h1 h2 => by omega, fun c h1 h2 => by omega, fun v hv => ?_⟩
        exact (hUc v hv).1 (h v hv)
      · rintro ⟨-, -, h⟩ v hv
        exact (hUc v hv).2 (h v hv)
    · obtain rfl : n = 0 := by omega
      simp only [List.all_nil, true_iff]
      exact ⟨fun c h1 h2 => by omega, fun c h1 h2 => by omega, fun v hv => by omega⟩
  | k + 1, c₀, U, b, hU, hUc => by
    have eR : (y.drop (c₀ * n)).drop n = y.drop ((c₀ + 1) * n) := by
      rw [List.drop_drop]; congr 1; ring
    have hbit : ∀ v, (y.drop (c₀ * n)).getD v false = gpv_bit y n c₀ v := fun v => by
      rw [gpv_getD_drop]; rfl
    have ih := gpv_pgo_iff n K Wr Er y k (c₀ + 1) (gpv_vor n (y.drop (c₀ * n)) U)
      (b - gpv_esum y n Er c₀) (Or.inl (gpv_vor_length n _ _)) (fun v hv => by
        rw [gpv_vor_getD n _ _ v hv, Bool.or_eq_true, hUc v hv, hbit]
        constructor
        · rintro (h | ⟨c, hc, h⟩)
          · exact ⟨c₀, by omega, h⟩
          · exact ⟨c, by omega, h⟩
        · rintro ⟨c, hc, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | rfl
          · exact Or.inr ⟨c, hc, h⟩
          · exact Or.inl h)
    rw [gpv_pgo, eR, gpv_ecost_bit, gpv_vsum_bit]
    simp only [Bool.and_eq_true, decide_eq_true_eq, gpv_vdis_iff, hbit]
    rw [ih]
    have hsum : ∑ c ∈ Finset.Ico c₀ (c₀ + (k + 1)), gpv_esum y n Er c =
        gpv_esum y n Er c₀ + ∑ c ∈ Finset.Ico (c₀ + 1) (c₀ + 1 + k), gpv_esum y n Er c := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), show c₀ + 1 + k = c₀ + (k + 1) by ring]
    rw [hsum]
    constructor
    · rintro ⟨⟨⟨hd, hw⟩, he⟩, h1, h2, h3, h4⟩
      refine ⟨fun c hc1 hc2 v hv hb c' hc' => ?_, fun c hc1 hc2 => ?_, by omega,
        fun v hv => by obtain ⟨c, hc, h⟩ := h4 v hv; exact ⟨c, by omega, h⟩⟩
      · rcases Nat.eq_or_lt_of_le hc1 with rfl | hc1
        · cases hb' : gpv_bit y n c' v
          · rfl
          · exact absurd ⟨hb, (hUc v hv).2 ⟨c', hc', hb'⟩⟩ (hd v hv)
        · exact h1 c hc1 (by omega) v hv hb c' hc'
      · rcases Nat.eq_or_lt_of_le hc1 with rfl | hc1
        · exact hw
        · exact h2 c hc1 (by omega)
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨⟨fun v hv ⟨hb, hu⟩ => ?_, h2 c₀ le_rfl (by omega)⟩, by omega⟩,
        fun c hc1 hc2 => h1 c (by omega) (by omega), fun c hc1 hc2 => h2 c (by omega) (by omega),
        by omega, fun v hv => by obtain ⟨c, hc, h⟩ := h4 v hv; exact ⟨c, by omega, h⟩⟩
      obtain ⟨c', hc', hb'⟩ := (hUc v hv).1 hu
      have := h1 c₀ le_rfl (by omega) v hv hb c' hc'
      rw [hb'] at this; exact absurd this (by decide)

/-! ## Every cut edge is counted twice -/

/-- The length of the edges cut by the class map `g`. -/
def gpv_cut (Er : List (List SatSym)) (n : ℕ) (g : ℕ → ℕ) : ℕ :=
  ∑ e ∈ Finset.range (Er.length / 3),
    if eF Er e 0 < n ∧ eF Er e 1 < n ∧ g (eF Er e 0) ≠ g (eF Er e 1) then eF Er e 2 else 0

theorem gpv_two (n a b L : ℕ) (ha : a < n) (hb : b < n) :
    ∑ x ∈ Finset.range n, (if decide (a = x) ≠ decide (b = x) then L else 0) =
      if a ≠ b then 2 * L else 0 := by
  by_cases hab : a = b
  · subst hab; simp
  · rw [if_pos hab]
    have e : ∀ x ∈ Finset.range n, (if decide (a = x) ≠ decide (b = x) then L else 0) =
        (if a = x then L else 0) + (if b = x then L else 0) := by
      intro x _
      by_cases h1 : a = x <;> by_cases h2 : b = x
      · exact absurd (h1.trans h2.symm) hab
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp [ha, hb]; ring

theorem gpv_esum_tot (y : Str) (n : ℕ) (Er : List (List SatSym)) (f : ℕ → ℕ)
    (hf : ∀ v < n, f v < n) (hb : ∀ c < n, ∀ v < n, gpv_bit y n c v = decide (f v = c)) :
    ∑ c ∈ Finset.range n, gpv_esum y n Er c = 2 * gpv_cut Er n f := by
  unfold gpv_esum gpv_cut
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hu : eF Er e 0 < n
  · by_cases hv : eF Er e 1 < n
    · have e1 : ∀ c ∈ Finset.range n, (if eF Er e 0 < n ∧ eF Er e 1 < n ∧
          gpv_bit y n c (eF Er e 0) ≠ gpv_bit y n c (eF Er e 1) then eF Er e 2 else 0) =
          (if decide (f (eF Er e 0) = c) ≠ decide (f (eF Er e 1) = c) then eF Er e 2 else 0) := by
        intro c hc
        rw [hb c (Finset.mem_range.1 hc) _ hu, hb c (Finset.mem_range.1 hc) _ hv]
        simp only [hu, hv, true_and]
      rw [Finset.sum_congr rfl e1, gpv_two n _ _ _ (hf _ hu) (hf _ hv)]
      simp only [hu, hv, true_and]
      split_ifs <;> ring
    · simp [hv]
  · simp [hu]

/-! ## Certificates -/

/-- The least vertex in the class of `v`. -/
noncomputable def gpv_lab (c : ℕ → ℕ) (v : ℕ) : ℕ := by
  classical exact Nat.find (⟨v, rfl⟩ : ∃ u, c u = c v)

theorem gpv_lab_spec (c : ℕ → ℕ) (v : ℕ) : c (gpv_lab c v) = c v := by
  classical
  unfold gpv_lab; convert Nat.find_spec (⟨v, rfl⟩ : ∃ u, c u = c v)

theorem gpv_lab_le (c : ℕ → ℕ) (v : ℕ) : gpv_lab c v ≤ v := by
  classical
  unfold gpv_lab; convert Nat.find_min' (⟨v, rfl⟩ : ∃ u, c u = c v) rfl

theorem gpv_lab_min (c : ℕ → ℕ) (u v : ℕ) (h : c u = c v) : gpv_lab c v ≤ u := by
  classical
  unfold gpv_lab; convert Nat.find_min' (⟨v, rfl⟩ : ∃ u, c u = c v) h

theorem gpv_lab_eq (c : ℕ → ℕ) (u v : ℕ) : gpv_lab c u = gpv_lab c v ↔ c u = c v := by
  constructor
  · intro h; rw [← gpv_lab_spec c u, h, gpv_lab_spec c v]
  · intro h
    exact le_antisymm (gpv_lab_min c _ u (by rw [gpv_lab_spec c v, h]))
      (gpv_lab_min c _ v (by rw [gpv_lab_spec c u, h]))

/-- The certificate of the class map `f` (labels `< n`). -/
def gpv_cert (n : ℕ) (f : ℕ → ℕ) : Str :=
  (List.range (n * n)).map fun i => decide (f (i % n) = i / n)

theorem gpv_cert_bit (n : ℕ) (f : ℕ → ℕ) (c v : ℕ) (hc : c < n) (hv : v < n) :
    gpv_bit (gpv_cert n f) n c v = decide (f v = c) := by
  have hi : c * n + v < n * n := by nlinarith
  unfold gpv_bit gpv_cert
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
  have e1 : (c * n + v) % n = v := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
  have e2 : (c * n + v) / n = c := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hv, Nat.zero_add]
  rw [e1, e2]

/-! ## Short certificates -/

theorem gpv_lang_iff (w : List SatSym) :
    GPLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 2 ∧ gpv_vres w y = true := by
  have h3 := sum_length_le (clauses w)
  have h4 := length_trunc_le w
  unfold trunc at h4
  unfold GPLang gpv_vres
  rcases hcw : clauses w with _ | ⟨kr, _ | ⟨jr, _ | ⟨nr, rest⟩⟩⟩
  · simp [gpv_vc]
  · simp [gpv_vc]
  · simp [gpv_vc]
  rw [hcw] at h3 h4
  simp only [gpv_vc]
  have hlen : nr.length ≤ w.length := by
    simp only [List.map_cons, List.sum_cons, List.length_cons] at h3
    omega
  set n := nr.length with hn
  set K := kr.length
  set J := jr.length
  set Wr := rest.take n
  set Er := rest.drop n
  have hv : ∀ y, gpv_pgo n K Wr Er n y [] (2 * J) = true ↔
      (∀ c, c < n → ∀ v < n, gpv_bit y n c v = true → ∀ c' < c, gpv_bit y n c' v = false) ∧
      (∀ c, c < n → gpv_wsum y n Wr c ≤ K) ∧
      (∑ c ∈ Finset.range n, gpv_esum y n Er c) ≤ 2 * J ∧
      (∀ v < n, ∃ c < n, gpv_bit y n c v = true) := by
    intro y
    have := gpv_pgo_iff n K Wr Er y n 0 [] (2 * J) (Or.inr ⟨rfl, le_rfl⟩) (by intro v _; simp)
    simp only [Nat.zero_mul, List.drop_zero, Nat.zero_add, zero_le, true_implies,
      ← Finset.range_eq_Ico] at this
    exact this
  have hwt : ∀ v < n, wt rest v = (Wr.getD v []).length := by
    intro v hv; unfold wt; simp [Wr, List.getD_eq_getElem?_getD, hv]
  constructor
  · rintro ⟨c, hw, hc⟩
    have hf : ∀ v < n, gpv_lab c v < n := fun v hv => lt_of_le_of_lt (gpv_lab_le c v) hv
    have hb : ∀ c' < n, ∀ v < n, gpv_bit (gpv_cert n (gpv_lab c)) n c' v =
        decide (gpv_lab c v = c') := fun c' hc' v hv => gpv_cert_bit n _ c' v hc' hv
    refine ⟨gpv_cert n (gpv_lab c), ?_, (hv _).2 ⟨?_, ?_, ?_, ?_⟩⟩
    · simp only [gpv_cert, List.length_map, List.length_range]
      rw [pow_two]; exact Nat.mul_le_mul hlen hlen
    · intro c1 hc1 v hv hb1 c' hc'
      rw [hb c1 hc1 v hv] at hb1
      rw [hb c' (by omega) v hv]
      simp only [decide_eq_true_eq] at hb1
      simp only [decide_eq_false_iff_not]
      omega
    · intro c1 hc1
      unfold gpv_wsum
      by_cases hex : ∃ v0 < n, gpv_lab c v0 = c1
      · obtain ⟨v0, hv0, hfv⟩ := hex
        have := hw v0 hv0
        rw [gpv_lsum] at this
        refine le_of_eq_of_le (Finset.sum_congr rfl fun u hu => ?_) this
        have hu' := Finset.mem_range.1 hu
        rw [hb c1 hc1 u hu', hwt u hu', ← hfv]
        simp only [decide_eq_true_eq, gpv_lab_eq]
      · refine le_of_eq_of_le (Finset.sum_eq_zero fun u hu => ?_) (Nat.zero_le _)
        have hu' := Finset.mem_range.1 hu
        rw [hb c1 hc1 u hu']
        simp only [decide_eq_true_eq, ite_eq_right_iff]
        intro h; exact absurd ⟨u, hu', h⟩ hex
    · rw [gpv_esum_tot _ n Er _ hf hb]
      have e : gpv_cut Er n (gpv_lab c) = gpv_cut Er n c := by
        unfold gpv_cut; simp only [ne_eq, gpv_lab_eq]
      rw [e]
      have hc' : gpv_cut Er n c ≤ J := by
        rw [gpv_lsum] at hc; unfold gpv_cut; simpa using hc
      omega
    · intro v hv
      exact ⟨gpv_lab c v, hf v hv, by rw [hb _ (hf v hv) v hv]; simp⟩
  · rintro ⟨y, -, hy⟩
    obtain ⟨hA, hB, hC, hD⟩ := (hv y).1 hy
    classical
    let cls : ℕ → ℕ := fun v => if h : v < n then Nat.find (hD v h) else 0
    have hcls : ∀ v < n, cls v < n ∧ gpv_bit y n (cls v) v = true := fun v hv => by
      simp only [cls, dif_pos hv]; exact Nat.find_spec (hD v hv)
    have huniq : ∀ v < n, ∀ c' < n, gpv_bit y n c' v = true → cls v = c' := by
      intro v hv c' hc' hb'
      obtain ⟨h1, h2⟩ := hcls v hv
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have := hA c' hc' v hv hb' (cls v) hlt; rw [h2] at this; exact absurd this (by decide)
      · have := hA (cls v) h1 v hv h2 c' hlt; rw [hb'] at this; exact absurd this (by decide)
    have hb : ∀ c' < n, ∀ v < n, gpv_bit y n c' v = decide (cls v = c') := by
      intro c' hc' v hv
      by_cases h : cls v = c'
      · subst h; rw [(hcls v hv).2]; simp
      · cases hb' : gpv_bit y n c' v
        · simp [h]
        · exact absurd (huniq v hv c' hc' hb') h
    refine ⟨cls, fun v hv => ?_, ?_⟩
    · rw [gpv_lsum]
      refine le_of_eq_of_le (Finset.sum_congr rfl fun u hu => ?_) (hB (cls v) (hcls v hv).1)
      have hu' := Finset.mem_range.1 hu
      rw [hb (cls v) (hcls v hv).1 u hu', hwt u hu']
    · rw [gpv_lsum]
      have h2 := gpv_esum_tot y n Er cls (fun v hv => (hcls v hv).1) hb
      have : gpv_cut Er n cls ≤ J := by omega
      unfold gpv_cut at this; simpa using this

/-! ## Transfer to the official class -/

/-- **GRAPH PARTITIONING ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem gp_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      GPLang := by
  classical
  have hrun := fun z => ((gpv_exec_ver z).mono (gpv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg gpv_ver) (tb 12 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg gpv_ver, 12, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => gpv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => gpv_vres w y = true, 2, hR, fun w => ?_⟩
  rw [gpv_lang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.GraphPart
