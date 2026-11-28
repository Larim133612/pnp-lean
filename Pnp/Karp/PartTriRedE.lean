import Pnp.Karp.PartTriRedC

/-! Helpers for `PartTriRed`: the forward direction (an exact cover gives a partition). -/

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace Pnp.Karp.PartTri

open Pnp.CookLevin SatSym Pnp.Karp.ThreeDM

open Classical in
/-- The class map of an exact cover `y`: classes are named by vertices. -/
noncomputable def ptr_cl (N : ℕ) (rs : List (List SatSym)) (y : List Bool) (v : ℕ) : ℕ :=
  if h : v < N ∧ ∃ i, i < rs.length ∧ y.getD i false = true ∧ (rs.getD i []).getD v zero = pos then
    N + 9 * Nat.find h.2 + 3 * ((rs.getD (Nat.find h.2) []).take v).count pos
  else if y.getD ((v - N) / 9) false = true ∧ (v - N) % 9 % 3 = 2 then N + 9 * ((v - N) / 9) + 2
  else N + 9 * ((v - N) / 9) + 3 * ((v - N) % 9 / 3)

section
variable (N : ℕ) (rs : List (List SatSym)) (hrs : ∀ r ∈ rs, r.length = N ∧ r.count pos = 3)
  (y : List Bool) (hy : ∀ p < N, covC rs y p = 1)
include hrs hy

omit hrs in
theorem ptr_cl_el (e i : ℕ) (he : e < N) (hi : i < rs.length) (hyi : y.getD i false = true)
    (hpi : (rs.getD i []).getD e zero = pos) :
    ptr_cl N rs y e = N + 9 * i + 3 * ((rs.getD i []).take e).count pos := by
  classical
  have h : e < N ∧ ∃ i, i < rs.length ∧ y.getD i false = true ∧ (rs.getD i []).getD e zero = pos :=
    ⟨he, i, hi, hyi, hpi⟩
  have hs := Nat.find_spec h.2
  have hfi : Nat.find h.2 = i :=
    Steiner.str_covC_uniq rs y e (hy e he) _ _ hs.1 hi ⟨hs.2.1, hs.2.2⟩ ⟨hyi, hpi⟩
  rw [ptr_cl, dif_pos h]
  simp only [hfi]

theorem ptr_cl_el' (e : ℕ) (he : e < N) :
    ∃ i < rs.length, ∃ cc < 3, y.getD i false = true ∧ ptr_S (rs.getD i []) cc e ∧
      ptr_cl N rs y e = N + 9 * i + 3 * cc := by
  obtain ⟨i, hi, hyi, hpi⟩ := (SetCover.sr_covC_pos rs y e).1 (by rw [hy e he])
  have hcc : ((rs.getD i []).take e).count pos < 3 := by
    have := ptr_count_lt _ _ hpi
    rwa [(hrs _ (Steiner.str_mem rs i hi)).2] at this
  exact ⟨i, hi, _, hcc, hyi, ⟨hpi, rfl⟩, ptr_cl_el N rs y hy e i he hi hyi hpi⟩

end

theorem ptr_cl_gad (N : ℕ) (rs : List (List SatSym)) (y : List Bool) (i k : ℕ) (hk : k < 9) :
    ptr_cl N rs y (N + 9 * i + k) =
      if y.getD i false = true ∧ k % 3 = 2 then N + 9 * i + 2 else N + 9 * i + 3 * (k / 3) := by
  have e1 : (N + 9 * i + k - N) / 9 = i := by omega
  have e2 : (N + 9 * i + k - N) % 9 = k := by omega
  rw [ptr_cl, dif_neg (by omega), e1, e2]

theorem ptr_dec (N m j : ℕ) (hj : j < N + 9 * m) (hjN : ¬ j < N) :
    ∃ i < m, ∃ k < 9, j = N + 9 * i + k :=
  ⟨(j - N) / 9, by omega, (j - N) % 9, by omega, by omega⟩

theorem ptr_adj_symm (G : List (List SatSym)) {a b : ℕ} (h : Adj G a b) : Adj G b a := Or.symm h

section
variable (N : ℕ) (rs : List (List SatSym)) (hrs : ∀ r ∈ rs, r.length = N ∧ r.count pos = 3)
  (y : List Bool) (hy : ∀ p < N, covC rs y p = 1)
include hrs hy

theorem ptr_TA (i cc e : ℕ) (hi : i < rs.length) (hc : cc < 3) (hyi : y.getD i false = true)
    (he : e < N) (hS : ptr_S (rs.getD i []) cc e) :
    ∀ j < N + 9 * rs.length, ptr_cl N rs y j = N + 9 * i + 3 * cc ↔
      j = e ∨ j = N + 9 * i + 3 * cc ∨ j = N + 9 * i + 3 * cc + 1 := by
  intro j hj
  by_cases hjN : j < N
  · obtain ⟨i', hi', cc', hcc', hyi', hS', hcl⟩ := ptr_cl_el' N rs hrs y hy j hjN
    rw [hcl]; constructor
    · intro h
      obtain ⟨rfl, rfl⟩ : i' = i ∧ cc' = cc := by omega
      exact Or.inl (ptr_S_uniq _ _ _ _ hS' hS)
    · rintro (rfl | h | h)
      · have : i' = i := Steiner.str_covC_uniq rs y j (hy j he) i' i hi' hi ⟨hyi', hS'.1⟩ ⟨hyi, hS.1⟩
        subst this
        have : cc' = cc := hS'.2.symm.trans hS.2
        subst this; rfl
      · omega
      · omega
  · obtain ⟨i', hi', k', hk', rfl⟩ := ptr_dec N rs.length j hj hjN
    rw [ptr_cl_gad N rs y i' k' hk']
    split_ifs with hcd
    · obtain ⟨-, hc2⟩ := hcd
      omega
    · by_cases hii : i' = i
      · subst hii
        have : k' % 3 ≠ 2 := fun h => hcd ⟨hyi, h⟩
        omega
      · omega

theorem ptr_TB (i : ℕ) (hi : i < rs.length) (hyi : y.getD i false = true) :
    ∀ j < N + 9 * rs.length, ptr_cl N rs y j = N + 9 * i + 2 ↔
      j = N + 9 * i + 2 ∨ j = N + 9 * i + 5 ∨ j = N + 9 * i + 8 := by
  intro j hj
  by_cases hjN : j < N
  · obtain ⟨i', hi', cc', hcc', hyi', hS', hcl⟩ := ptr_cl_el' N rs hrs y hy j hjN
    rw [hcl]; omega
  · obtain ⟨i', hi', k', hk', rfl⟩ := ptr_dec N rs.length j hj hjN
    rw [ptr_cl_gad N rs y i' k' hk']
    split_ifs with hcd
    · obtain ⟨-, hc2⟩ := hcd
      omega
    · by_cases hii : i' = i
      · subst hii
        have : k' % 3 ≠ 2 := fun h => hcd ⟨hyi, h⟩
        omega
      · omega

theorem ptr_TD (i cc : ℕ) (hi : i < rs.length) (hc : cc < 3) (hyi : ¬ y.getD i false = true) :
    ∀ j < N + 9 * rs.length, ptr_cl N rs y j = N + 9 * i + 3 * cc ↔
      j = N + 9 * i + 3 * cc ∨ j = N + 9 * i + 3 * cc + 1 ∨ j = N + 9 * i + 3 * cc + 2 := by
  intro j hj
  by_cases hjN : j < N
  · obtain ⟨i', hi', cc', hcc', hyi', hS', hcl⟩ := ptr_cl_el' N rs hrs y hy j hjN
    rw [hcl]; constructor
    · intro h
      obtain rfl : i' = i := by omega
      exact absurd hyi' hyi
    · intro h; omega
  · obtain ⟨i', hi', k', hk', rfl⟩ := ptr_dec N rs.length j hj hjN
    rw [ptr_cl_gad N rs y i' k' hk']
    split_ifs with hcd
    · by_cases hii : i' = i
      · subst hii; exact absurd hcd.1 hyi
      · omega
    · omega

theorem ptr_tri (v : ℕ) (hv : v < N + 9 * rs.length) :
    ∃ a b d, a < N + 9 * rs.length ∧ b < N + 9 * rs.length ∧ d < N + 9 * rs.length ∧
      a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ Adj (ptRows N rs) a b ∧ Adj (ptRows N rs) a d ∧
      Adj (ptRows N rs) b d ∧
      ∀ j < N + 9 * rs.length, ptr_cl N rs y j = ptr_cl N rs y v ↔ j = a ∨ j = b ∨ j = d := by
  have hl : ∀ r ∈ rs, r.length = N := fun r hr => (hrs r hr).1
  by_cases hvN : v < N
  · obtain ⟨i, hi, cc, hc, hyi, hS, hcl⟩ := ptr_cl_el' N rs hrs y hy v hvN
    obtain ⟨p1, p2⟩ := ptr_pe_el N rs hl i cc v hi hc hvN hS
    refine ⟨v, N + 9 * i + 3 * cc, N + 9 * i + 3 * cc + 1, by omega, by omega, by omega,
      by omega, by omega, by omega, p1, p2, (ptr_pe_cor N rs hl i cc hi hc).1, ?_⟩
    rw [hcl]; exact ptr_TA N rs hrs y hy i cc v hi hc hyi hvN hS
  obtain ⟨i, hi, k, hk, rfl⟩ := ptr_dec N rs.length v hv hvN
  rw [ptr_cl_gad N rs y i k hk]
  by_cases hyi : y.getD i false = true
  · by_cases hk3 : k % 3 = 2
    · rw [if_pos ⟨hyi, hk3⟩]
      obtain ⟨p1, p2, p3⟩ := ptr_pe_cen N rs hl i hi
      exact ⟨_, _, _, by omega, by omega, by omega, by omega, by omega, by omega, p1, p2, p3,
        ptr_TB N rs hrs y hy i hi hyi⟩
    · rw [if_neg (fun h => hk3 h.2)]
      have hc : k / 3 < 3 := by omega
      have hr := hrs _ (Steiner.str_mem rs i hi)
      obtain ⟨e, hS⟩ := ptr_S_exists (rs.getD i []) (k / 3) (by rw [hr.2]; exact hc)
      have he : e < N := hr.1 ▸ ptr_S_lt hS
      obtain ⟨p1, p2⟩ := ptr_pe_el N rs hl i _ e hi hc he hS
      exact ⟨e, _, _, by omega, by omega, by omega, by omega, by omega, by omega, p1, p2,
        (ptr_pe_cor N rs hl i _ hi hc).1, ptr_TA N rs hrs y hy i _ e hi hc hyi he hS⟩
  · rw [if_neg (fun h => hyi h.1)]
    have hc : k / 3 < 3 := by omega
    obtain ⟨p1, p2, p3⟩ := ptr_pe_cor N rs hl i _ hi hc
    exact ⟨_, _, _, by omega, by omega, by omega, by omega, by omega, by omega, p1, p2, p3,
      ptr_TD N rs hrs y hy i _ hi hc hyi⟩

theorem ptr_fwd : PTLang (PTW N rs) := by
  unfold PTLang
  rw [ptr_clauses, ptr_len]
  refine ⟨ptr_cl N rs y, fun v hv => ?_, fun u hu v hv huv hcl => ?_⟩
  · obtain ⟨a, b, d, ha, hb, hd, hab, had, hbd, -, -, -, hs⟩ := ptr_tri N rs hrs y hy v hv
    exact ptr_card3 _ (fun j => ptr_cl N rs y j = ptr_cl N rs y v) a b d ha hb hd hab had hbd hs
  · obtain ⟨a, b, d, -, -, -, hab, had, hbd, pab, pad, pbd, hs⟩ := ptr_tri N rs hrs y hy u hu
    have hu' := (hs u hu).1 rfl
    have hv' := (hs v hv).1 hcl.symm
    rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;>
      first | exact absurd rfl huv | assumption | exact ptr_adj_symm _ ‹_›

end

end Pnp.Karp.PartTri
