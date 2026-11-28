import Pnp.Karp.MinSumSq
import Pnp.Karp.BinPackURed

/-!
# Unary MINIMUM SUM OF SQUARES: correctness of the reduction from unary 3-PARTITION

* `msr_of_tpu`: a 3-partition of `u` gives `m` groups with `Σ s_g² = m B²`;
* `msr_tpu_gen`: when the item sizes total `m B`, groups with `Σ s_g² ≤ m B²` all total `B`
  (`Σ (s_g - B)² = Σ s_g² - m B² ≤ 0`);
* `sat_iff_mss`: `SATLang w ↔ MSSLang (MSSI w)`.
-/

namespace Pnp.Karp.MinSumSq

open Pnp.CookLevin SatSym Pnp.Karp.Clique Pnp.Karp.SubsetSum Pnp.Karp.BinPacking
  Pnp.Karp.ThreeDM Pnp.Karp.ThreePart Pnp.Karp.ThreePartU

theorem msr_unSum_map : ∀ (I : List (List SatSym)) (f : ℕ → ℕ) (g : ℕ),
    unSum (I.map fun r => uRow r.length) f g = unSum I f g
  | [], _, _ => rfl
  | r :: rs, f, g => by
    simp only [List.map_cons, unSum, tpu_uRow_len, msr_unSum_map rs]

theorem msr_clauses (u : List SatSym) :
    clauses (mssT u) = (clauses u).dropLast.map (fun r => uRow r.length) ++
      [uRow ((clauses u).dropLast.length / 3),
        uRow ((clauses u).dropLast.length / 3 * ((clauses u).getLastD []).length ^ 2)] := by
  unfold mssT
  apply Pnp.Karp.Clique.clauses_flatMap
  intro r hr
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨x, -, rfl⟩ | rfl | rfl <;> exact tpu_sep_nmem _

theorem msr_range_finset (g : ℕ → ℕ) : ∀ m : ℕ,
    ((List.range m).map g).sum = ∑ i ∈ Finset.range m, g i
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, msr_range_finset g m,
      Finset.sum_range_succ]
    simp

/-- `m` values summing to `m B` with squares summing to at most `m B²` all equal `B`. -/
theorem msr_all_eq (g : ℕ → ℕ) (B m : ℕ) (hs : ∑ i ∈ Finset.range m, g i = m * B)
    (hq : ∑ i ∈ Finset.range m, g i ^ 2 ≤ m * B ^ 2) : ∀ b < m, g b = B := by
  have hs' : ∑ i ∈ Finset.range m, (g i : ℤ) = m * B := by exact_mod_cast hs
  have hq' : ∑ i ∈ Finset.range m, (g i : ℤ) ^ 2 ≤ m * B ^ 2 := by exact_mod_cast hq
  have hE : ∑ i ∈ Finset.range m, ((g i : ℤ) - B) ^ 2 =
      ∑ i ∈ Finset.range m, (g i : ℤ) ^ 2 - 2 * B * ∑ i ∈ Finset.range m, (g i : ℤ) +
        m * B ^ 2 := by
    have : ∀ i, ((g i : ℤ) - B) ^ 2 = (g i : ℤ) ^ 2 - 2 * B * g i + B ^ 2 := fun i => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hle : ∑ i ∈ Finset.range m, ((g i : ℤ) - B) ^ 2 ≤ 0 := by
    rw [hE, hs']; nlinarith
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ((g i : ℤ) - B))).1
    (le_antisymm hle (Finset.sum_nonneg fun i _ => sq_nonneg _))
  intro b hb
  have := hz b (Finset.mem_range.2 hb)
  have : (g b : ℤ) = B := by nlinarith [sq_nonneg ((g b : ℤ) - B)]
  exact_mod_cast this

/-- A unary 3-PARTITION solution gives `m` groups with `Σ s_g² = m B²`. -/
theorem msr_of_tpu (u : List SatSym) (h : TPULang u) : MSSLang (mssT u) := by
  obtain ⟨I, Bv, hc, -, -, f, hf, hg⟩ := h
  have hd : (clauses u).dropLast = I := by rw [hc]; simp
  have hl : (clauses u).getLastD [] = Bv := by rw [hc]; simp
  refine ⟨I.map fun r => uRow r.length, uRow (I.length / 3),
    uRow (I.length / 3 * Bv.length ^ 2), ?_, f, ?_, ?_⟩
  · rw [msr_clauses, hd, hl]
  · intro i hi
    rw [List.length_map] at hi
    rw [tpu_uRow_len]; exact hf i hi
  · rw [tpu_uRow_len, tpu_uRow_len]
    unfold sqSum
    rw [msr_range_finset]
    simp only [msr_unSum_map]
    rw [Finset.sum_congr rfl fun b hb => by rw [hg b (Finset.mem_range.1 hb)]]
    simp

/-- When the item sizes total `m B`, groups with `Σ s_g² ≤ m B²` form a 3-partition. -/
theorem msr_tpu_gen (u : List SatSym) (I : List (List SatSym)) (Bv : List SatSym)
    (hcl : clauses u = I ++ [Bv]) (hmod : I.length % 3 = 0)
    (hbd : ∀ r ∈ I, Bv.length < 4 * r.length ∧ 2 * r.length < Bv.length)
    (htot : (I.map List.length).sum = I.length / 3 * Bv.length) (h : MSSLang (mssT u)) :
    TPULang u := by
  obtain ⟨items, Kv, Jv, hc, f, hf, hq⟩ := h
  have hd : (clauses u).dropLast = I := by rw [hcl]; simp
  have hl : (clauses u).getLastD [] = Bv := by rw [hcl]; simp
  rw [msr_clauses, hd, hl] at hc
  obtain ⟨hi, hc2⟩ := List.append_inj' hc (by simp)
  simp only [List.cons.injEq, and_true] at hc2
  obtain ⟨hK, hJ⟩ := hc2
  subst hi hK hJ
  rw [List.length_map, tpu_uRow_len] at hf
  rw [tpu_uRow_len, tpu_uRow_len] at hq
  refine ⟨I, Bv, hcl, hmod, hbd, f, hf, ?_⟩
  have hsum := Pnp.Karp.BinPackU.bpr_sum_bins _ I f hf
  rw [htot, msr_range_finset] at hsum
  unfold sqSum at hq
  simp only [msr_unSum_map] at hq
  rw [msr_range_finset] at hq
  exact msr_all_eq _ _ _ hsum hq

/-- For the instances `TPUI w`, a solution of `MSSI w` is a 3-partition. -/
theorem msr_tpu_of (w : List SatSym) (h : MSSLang (MSSI w)) : TPULang (TPUI w) := by
  obtain ⟨hcl, hmod, hbd⟩ := tpui_wf w
  have htot := tpu_total (qB w) (tris w) (dr_tris_lt w)
  have hE := tpf_len_els (qB w) (tris w)
  refine msr_tpu_gen _ _ _ hcl (by simpa using hmod) ?_ ?_ h
  · intro r hr
    simp only [List.mem_map] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    rw [tpu_uRow_len, tpu_uRow_len]
    exact hbd x hx
  · simp only [List.map_map, Function.comp_def, List.length_map, tpu_uRow_len]
    rw [show (els (qB w) (tris w)).length / 3 = 4 * (tris w).length + 3 * qB w by omega, ← htot]

/-- **Unary MINIMUM SUM OF SQUARES**: the reduction is correct. -/
theorem sat_iff_mss (w : List SatSym) : SATLang w ↔ MSSLang (MSSI w) := by
  rw [sat_iff_tpu]
  exact ⟨msr_of_tpu _, msr_tpu_of w⟩

end Pnp.Karp.MinSumSq
