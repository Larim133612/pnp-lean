import Pnp.Karp.DegConnVerC

/-!
# DEGREE-BOUNDED CONNECTED SUBGRAPH ∈ NP: what the check of one entry means

Slot `x d + c` (`c < d`) of the slot seen vector `S` belongs to the vertex `x`; `dcv_sl d x S` is
the number of used slots of `x`.

* `dcv_eF_sound`: an accepted check of the entry `(u, v)` has `u, v < n`, no `pos` entry
  `(v, u)` in `B`, and uses one new slot of `u` and one new slot of `v`;
* `dcv_eF_comp`: conversely, if `u ≠ v`, `(v, u)` is not chosen and both vertices have a free
  slot, the one-hot blocks of the next free slots pass the check (`dcv_rep`: the slot seen
  vector of the counts `cnt`).
-/

namespace Pnp.Karp.DegConn

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest Pnp.Karp.SubIso Pnp.Karp.MinEqDi Pnp.Karp.DegTree

/-- The number of used slots of the vertex `x` in `S`. -/
def dcv_sl (d x : ℕ) (S : Str) : ℕ :=
  ((Finset.range d).filter fun c => S.getD (x * d + c) false = true).card

theorem dcv_sl_le (d x : ℕ) (S : Str) : dcv_sl d x S ≤ d := by
  unfold dcv_sl
  exact le_trans (Finset.card_filter_le _ _) (by simp)

theorem dcv_sl_nil (d x : ℕ) : dcv_sl d x [] = 0 := by
  simp [dcv_sl]

theorem dcv_chunk (d x q c : ℕ) (hc : c < d) (h : x * d + c = q) : x = q / d ∧ c = q % d := by
  subst h; exact ⟨(dcv_divmod x c d hc).1.symm, (dcv_divmod x c d hc).2.symm⟩

/-- Adding a new one-hot slot `q` (of the vertex `q / d`) to `S`. -/
theorem dcv_sl_add (d q : ℕ) (S S' : Str) (hd : 0 < d) (hq : S.getD q false = false)
    (h : ∀ p, S'.getD p false = (decide (p = q) || S.getD p false)) (x : ℕ) :
    dcv_sl d x S' = dcv_sl d x S + if x = q / d then 1 else 0 := by
  unfold dcv_sl
  have e : ((Finset.range d).filter fun c => S'.getD (x * d + c) false = true) =
      ((Finset.range d).filter fun c => S.getD (x * d + c) false = true) ∪
      ((Finset.range d).filter fun c => x * d + c = q) := by
    ext c; simp only [Finset.mem_filter, Finset.mem_union, h, Bool.or_eq_true,
      decide_eq_true_eq]; tauto
  rw [e, Finset.card_union_of_disjoint]
  · congr 1
    split_ifs with hx
    · rw [Finset.card_eq_one]
      refine ⟨q % d, ?_⟩
      ext c
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hc, h'⟩; exact (dcv_chunk d x q c hc h').2
      · rintro rfl; exact ⟨Nat.mod_lt _ hd, by rw [hx]; exact Nat.div_add_mod' q d⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c hc h'
      exact hx (dcv_chunk d x q c (Finset.mem_range.1 hc) h').1
  · rw [Finset.disjoint_filter]
    intro c _ h1 h2
    rw [h2, hq] at h1
    exact absurd h1 (by simp)

/-- One accepted slot block. -/
theorem dcv_blk_sound (n d u : ℕ) (R SS : Str) (hSS : SS.length ≤ n * d)
    (hp : hv_permOk (hv_tk (n * d) R) SS = true) (hb : (dcv_comp n d R).getD u false = true) :
    (∀ w, (dcv_comp n d R).getD w false = decide (w = u)) ∧ u < n ∧
      (∀ x, dcv_sl d x (hv_orV (hv_tk (n * d) R) SS) = dcv_sl d x SS + if x = u then 1 else 0) := by
  obtain ⟨q, hA, hq⟩ := (hv_permOk_iff _ _).1 hp
  have hqN : q < n * d := by
    have := hA q; rw [hv_getD_tk] at this; simp only [decide_true] at this
    by_contra hc; simp [hc] at this
  have hR : ∀ c < n * d, R.getD c false = decide (c = q) := by
    intro c hc; have := hA c; rw [hv_getD_tk] at this; simpa [hc] using this
  have hcomp := dcv_comp_onehot n d q R hqN hR
  have hu : u = q / d := by rw [hcomp] at hb; simpa using hb
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · simp [h] at hqN
    · exact h
  refine ⟨fun w => by rw [hcomp, hu], ?_, fun x => ?_⟩
  · rw [hu]; exact (Nat.div_lt_iff_lt_mul hd).2 hqN
  · rw [hu]
    refine dcv_sl_add d q SS _ hd hq (fun p => ?_) x
    rw [hv_getD_orV, hv_length_tk, hA]
    by_cases hp : p < n * d
    · simp [hp]
    · have h1 : SS.getD p false = false := by
        rw [List.getD_eq_default _ _ (by omega)]
      have h2 : p ≠ q := by omega
      rw [h1]; simp [hp, h2]

theorem dcv_eF_sound (B : List (List SatSym)) (n d u v : ℕ) (R SS R' SS' : Str)
    (hSS : SS.length ≤ n * d) (h : dcv_eF B n d u v R SS = some (R', SS')) :
    u < n ∧ v < n ∧ ¬ (B.getD v []).getD u zero = pos ∧
      (∀ x, dcv_sl d x SS' = dcv_sl d x SS + (if x = u then 1 else 0) +
        (if x = v then 1 else 0)) ∧ R' = (R.drop (n * d)).drop (n * d) := by
  unfold dcv_eF at h
  split_ifs at h with hc
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨hp1, hb1⟩, hp2⟩, hb2⟩, hg⟩ := hc
  obtain ⟨hA, hu, hs1⟩ := dcv_blk_sound n d u R SS hSS hp1 hb1
  obtain ⟨hD, hv, hs2⟩ := dcv_blk_sound n d v (R.drop (n * d)) _
    (by rw [hv_length_orV, hv_length_tk]) hp2 hb2
  refine ⟨hu, hv, fun he => ?_, fun x => by rw [hs2, hs1], rfl⟩
  have : hv_goS (dcv_comp n d R) B (dcv_comp n d (R.drop (n * d))) = true :=
    (hv_goS_iff _ _ _).2 ⟨v, u, by rw [hD]; simp, by rw [hA]; simp, he⟩
  rw [this] at hg; exact absurd hg (by simp)

/-! ## Completeness of one entry -/

/-- The one-hot block of `N` bits at `q`. -/
def dcv_oh (N q : ℕ) : Str := (List.range N).map fun p => decide (p = q)

theorem dcv_length_oh (N q : ℕ) : (dcv_oh N q).length = N := by simp [dcv_oh]

/-- `S` is the slot seen vector of the counts `cnt` (`cnt x` used slots of `x`). -/
def dcv_rep (n d : ℕ) (cnt : ℕ → ℕ) (S : Str) : Prop :=
  S.length ≤ n * d ∧ ∀ p, S.getD p false = decide (p < n * d ∧ p % d < cnt (p / d))

theorem dcv_rep_nil (n d : ℕ) : dcv_rep n d (fun _ => 0) [] := ⟨by simp, fun p => by simp⟩

theorem dcv_blk_comp (n d u : ℕ) (cnt : ℕ → ℕ) (SS Rr : Str) (hu : u < n) (hc : cnt u < d)
    (hS : dcv_rep n d cnt SS) :
    hv_permOk (hv_tk (n * d) (dcv_oh (n * d) (u * d + cnt u) ++ Rr)) SS = true ∧
      (∀ w, (dcv_comp n d (dcv_oh (n * d) (u * d + cnt u) ++ Rr)).getD w false =
        decide (w = u)) ∧
      dcv_rep n d (fun x => cnt x + if x = u then 1 else 0)
        (hv_orV (hv_tk (n * d) (dcv_oh (n * d) (u * d + cnt u) ++ Rr)) SS) ∧
      (dcv_oh (n * d) (u * d + cnt u) ++ Rr).drop (n * d) = Rr := by
  set q := u * d + cnt u
  have hqN : q < n * d := by
    have := Nat.mul_le_mul_right d (show u + 1 ≤ n by omega)
    simp only [q]; nlinarith
  have hdm : q / d = u ∧ q % d = cnt u := dcv_divmod u (cnt u) d hc
  have hX : ∀ p, (hv_tk (n * d) (dcv_oh (n * d) q ++ Rr)).getD p false = decide (p = q) := by
    intro p
    rw [hv_getD_tk]
    by_cases hp : p < n * d
    · rw [List.getD_append _ _ _ _ (by rw [dcv_length_oh]; exact hp), dcv_oh,
        dcv_getD_mapRange]
      simp [hp]
    · have : p ≠ q := by omega
      simp [hp, this]
  have hR : ∀ c < n * d, (dcv_oh (n * d) q ++ Rr).getD c false = decide (c = q) := by
    intro c hc'
    have := hX c; rwa [hv_getD_tk, decide_eq_true hc', Bool.true_and] at this
  refine ⟨(hv_permOk_iff _ _).2 ⟨q, hX, ?_⟩, fun w => ?_, ⟨?_, fun p => ?_⟩, ?_⟩
  · rw [hS.2]; simp [hdm.1, hdm.2]
  · rw [dcv_comp_onehot n d q _ hqN hR, hdm.1]
  · rw [hv_length_orV, hv_length_tk]
  · rw [hv_getD_orV, hv_length_tk, hX, hS.2]
    by_cases hp : p < n * d
    · simp only [hp, true_and, decide_true, Bool.true_and]
      by_cases hpq : p = q
      · subst hpq; simp [hdm.1, hdm.2]
      · have hne : ¬ (p / d = u ∧ p % d = cnt u) := by
          rintro ⟨h1, h2⟩; apply hpq; rw [← Nat.div_add_mod' p d, h1, h2]
        simp only [hpq, decide_false, Bool.false_or, decide_eq_decide]
        split_ifs with h3
        · constructor
          · intro h; omega
          · intro h; rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | h'
            · exact h'
            · exact absurd ⟨h3, by rw [← h3]; exact h'⟩ hne
        · simp
    · simp [hp]
  · exact List.drop_left' (dcv_length_oh _ _)

theorem dcv_eF_comp (B : List (List SatSym)) (n d u v : ℕ) (cnt : ℕ → ℕ) (SS Rr : Str)
    (hu : u < n) (hv : v < n) (huv : u ≠ v) (hcu : cnt u < d) (hcv : cnt v < d)
    (hB : ¬ (B.getD v []).getD u zero = pos) (hS : dcv_rep n d cnt SS) :
    ∃ SS', dcv_eF B n d u v (dcv_oh (n * d) (u * d + cnt u) ++
        (dcv_oh (n * d) (v * d + cnt v) ++ Rr)) SS = some (Rr, SS') ∧
      dcv_rep n d (fun x => cnt x + (if x = u then 1 else 0) + (if x = v then 1 else 0)) SS' := by
  obtain ⟨hp1, hA, hS1, hd1⟩ := dcv_blk_comp n d u cnt SS
    (dcv_oh (n * d) (v * d + cnt v) ++ Rr) hu hcu hS
  have hcv' : (cnt v + if v = u then 1 else 0) = cnt v := by
    simp [Ne.symm huv]
  obtain ⟨hp2, hD, hS2, hd2⟩ := dcv_blk_comp n d v _ _ Rr hv (by rw [hcv']; exact hcv) hS1
  rw [hcv'] at hp2 hD hS2 hd2
  refine ⟨_, ?_, hS2⟩
  unfold dcv_eF
  rw [hd1, hd2, if_pos]
  have hg : hv_goS (dcv_comp n d (dcv_oh (n * d) (u * d + cnt u) ++
      (dcv_oh (n * d) (v * d + cnt v) ++ Rr))) B
      (dcv_comp n d (dcv_oh (n * d) (v * d + cnt v) ++ Rr)) = false := by
    rw [Bool.eq_false_iff]
    intro h
    obtain ⟨a, b, h1, h2, h3⟩ := (hv_goS_iff _ _ _).1 h
    rw [hD] at h1; rw [hA] at h2
    simp only [decide_eq_true_eq] at h1 h2
    subst h1 h2; exact hB h3
  rw [hp1, hp2, hg, hA, hD]
  simp

end Pnp.Karp.DegConn
