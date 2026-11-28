import Pnp.Karp.WCT
import Pnp.Karp.WCTLB
import Pnp.Karp.MinSumSqRed

/-!
# Unary WEIGHTED COMPLETION TIME: correctness of the reduction from unary 3-PARTITION

* `wcr_of_tpu`: a 3-partition gives a schedule (back to back on each processor) of cost
  exactly `K = (m B² + Σ a²) / 2`;
* `wcr_tpu_gen`: when the item sizes total `m B`, a schedule of cost `≤ K` has all processor
  loads `S_k` with `Σ S_k² ≤ m B²` (by `wcl_lb`), so all loads equal `B` (`msr_all_eq`);
* `sat_iff_wct`: `SATLang w ↔ WCTLang (WCTI w)`.
-/

namespace Pnp.Karp.WCT

open Finset Pnp.CookLevin SatSym Pnp.Karp.Clique Pnp.Karp.SubsetSum Pnp.Karp.BinPacking
  Pnp.Karp.ThreeDM Pnp.Karp.ThreePart Pnp.Karp.ThreePartU

/-- The task rows of the transformed instance. -/
def wcr_J (I : List (List SatSym)) : List (List SatSym) :=
  I.flatMap (fun r => [uRow r.length, uRow r.length])

theorem wcr_clauses (u : List SatSym) :
    clauses (wctT u) = wcr_J (clauses u).dropLast ++
      [uRow ((clauses u).dropLast.length / 3),
        uRow (((clauses u).dropLast.length / 3 * ((clauses u).getLastD []).length ^ 2 +
          ((clauses u).dropLast.map fun r => r.length ^ 2).sum) / 2)] := by
  unfold wctT wcr_J
  apply Pnp.Karp.Clique.clauses_flatMap
  intro r hr
  simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with ⟨x, -, rfl | rfl⟩ | rfl | rfl <;> exact tpu_sep_nmem _

theorem wcr_len : ∀ I : List (List SatSym), (wcr_J I).length = 2 * I.length
  | [] => rfl
  | r :: rs => by
    simp only [wcr_J, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at *
    have := wcr_len rs
    simp only [wcr_J] at this
    omega

theorem wcr_getD0 : ∀ (I : List (List SatSym)) (i : ℕ),
    ((wcr_J I).getD (2 * i) []).length = (I.getD i []).length
  | [], i => by simp [wcr_J]
  | r :: rs, 0 => by simp [wcr_J, tpu_uRow_len]
  | r :: rs, i + 1 => by
    have := wcr_getD0 rs i
    simp only [wcr_J] at this
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring]
    simpa [wcr_J] using this

theorem wcr_getD1 : ∀ (I : List (List SatSym)) (i : ℕ),
    ((wcr_J I).getD (2 * i + 1) []).length = (I.getD i []).length
  | [], i => by simp [wcr_J]
  | r :: rs, 0 => by simp [wcr_J, tpu_uRow_len]
  | r :: rs, i + 1 => by
    have := wcr_getD1 rs i
    simp only [wcr_J] at this
    rw [show 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 by ring]
    simpa [wcr_J] using this

theorem wcr_wLen (I : List (List SatSym)) (i : ℕ) :
    wLen (wcr_J I) i = (I.getD i []).length := wcr_getD0 I i

theorem wcr_wWt (I : List (List SatSym)) (i : ℕ) :
    wWt (wcr_J I) i = (I.getD i []).length := wcr_getD1 I i

theorem wcr_unSum : ∀ (I : List (List SatSym)) (f : ℕ → ℕ) (g : ℕ),
    unSum I f g = ∑ i ∈ (range I.length).filter (fun i => f i = g), (I.getD i []).length
  | [], _, _ => by simp [unSum]
  | r :: rs, f, g => by
    rw [unSum, wcr_unSum rs, Finset.sum_filter, Finset.sum_filter, List.length_cons,
      Finset.sum_range_succ']
    simp [add_comm]

theorem wcr_lsum : ∀ (I : List (List SatSym)) (h : List SatSym → ℕ),
    (I.map h).sum = ∑ i ∈ range I.length, h (I.getD i [])
  | [], _ => by simp
  | r :: rs, h => by
    rw [List.map_cons, List.sum_cons, wcr_lsum rs, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

theorem wcr_cost (I : List (List SatSym)) (s : ℕ → ℕ) (n : ℕ) :
    wCost (wcr_J I) s n =
      ∑ i ∈ range n, (I.getD i []).length * (s i + (I.getD i []).length) := by
  unfold wCost
  rw [Pnp.Karp.MinSumSq.msr_range_finset]
  simp only [wcr_wLen, wcr_wWt]

theorem wcr_fiber (n m : ℕ) (p : ℕ → ℕ) (hp : ∀ i < n, p i < m) (h : ℕ → ℕ) :
    ∑ i ∈ range n, h i = ∑ k ∈ range m, ∑ i ∈ (range n).filter (fun i => p i = k), h i :=
  (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_range.2
    (hp i (Finset.mem_range.1 hi))) h).symm

/-- A 3-partition gives a schedule of cost exactly `K`. -/
theorem wcr_of_tpu (u : List SatSym) (h : TPULang u) : WCTLang (wctT u) := by
  obtain ⟨I, Bv, hc, -, -, f, hf, hg⟩ := h
  have hd : (clauses u).dropLast = I := by rw [hc]; simp
  have hl : (clauses u).getLastD [] = Bv := by rw [hc]; simp
  set a : ℕ → ℕ := fun i => (I.getD i []).length with ha
  have hn : (wcr_J I).length / 2 = I.length := by rw [wcr_len]; omega
  refine ⟨wcr_J I, _, _, by rw [wcr_clauses, hd, hl], by rw [wcr_len]; omega, f,
    wcl_s a f, ?_, ?_, ?_⟩
  · intro i hi
    rw [hn] at hi
    rw [tpu_uRow_len]; exact hf i hi
  · intro i _ j _ hij hpij
    rw [wcr_wLen, wcr_wLen]
    exact wcl_dis a f i j hij hpij
  · rw [hn, wcr_cost, tpu_uRow_len, wcr_lsum I (fun r => r.length ^ 2)]
    change ∑ i ∈ range I.length, a i * (wcl_s a f i + a i) ≤
      (I.length / 3 * Bv.length ^ 2 + ∑ i ∈ range I.length, a i ^ 2) / 2
    rw [wcr_fiber I.length (I.length / 3) f hf, wcr_fiber I.length (I.length / 3) f hf
      (fun i => a i ^ 2)]
    have hk : ∀ k ∈ range (I.length / 3),
        2 * ∑ i ∈ (range I.length).filter (fun i => f i = k), a i * (wcl_s a f i + a i) =
          Bv.length ^ 2 + ∑ i ∈ (range I.length).filter (fun i => f i = k), a i ^ 2 := by
      intro k hk
      rw [← wcl_eq]
      have := hg k (Finset.mem_range.1 hk)
      rw [wcr_unSum] at this
      rw [this]
    have h2 := Finset.sum_congr rfl hk
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      smul_eq_mul] at h2
    omega

/-- When the item sizes total `m B`, a schedule of cost `≤ K` is a 3-partition. -/
theorem wcr_tpu_gen (u : List SatSym) (I : List (List SatSym)) (Bv : List SatSym)
    (hcl : clauses u = I ++ [Bv]) (hmod : I.length % 3 = 0)
    (hbd : ∀ r ∈ I, Bv.length < 4 * r.length ∧ 2 * r.length < Bv.length)
    (htot : (I.map List.length).sum = I.length / 3 * Bv.length) (h : WCTLang (wctT u)) :
    TPULang u := by
  obtain ⟨items, mv, Kv, hc, -, p, s, hp, hdis, hcost⟩ := h
  have hd : (clauses u).dropLast = I := by rw [hcl]; simp
  have hl : (clauses u).getLastD [] = Bv := by rw [hcl]; simp
  rw [wcr_clauses, hd, hl] at hc
  obtain ⟨hi, hc2⟩ := List.append_inj' hc (by simp)
  simp only [List.cons.injEq, and_true] at hc2
  obtain ⟨hK, hJ⟩ := hc2
  subst hi hK hJ
  have hn : (wcr_J I).length / 2 = I.length := by rw [wcr_len]; omega
  rw [hn, tpu_uRow_len] at hp
  rw [hn] at hdis
  simp only [wcr_wLen] at hdis
  rw [hn, tpu_uRow_len, wcr_cost, wcr_lsum I (fun r => r.length ^ 2)] at hcost
  set a : ℕ → ℕ := fun i => (I.getD i []).length with ha
  set m := I.length / 3 with hm
  refine ⟨I, Bv, hcl, hmod, hbd, p, hp, ?_⟩
  set S : ℕ → ℕ := fun k => ∑ i ∈ (range I.length).filter (fun i => p i = k), a i with hS
  have hlb : ∀ k ∈ range m, S k ^ 2 +
      ∑ i ∈ (range I.length).filter (fun i => p i = k), a i ^ 2 ≤
      2 * ∑ i ∈ (range I.length).filter (fun i => p i = k), a i * (s i + a i) := by
    intro k _
    exact wcl_lb I.length k a s p fun i hi j hj hij hpi hpj =>
      hdis i hi j hj hij (hpi.trans hpj.symm)
  have hsum := Finset.sum_le_sum hlb
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    ← wcr_fiber I.length m p hp (fun i => a i ^ 2),
    ← wcr_fiber I.length m p hp (fun i => a i * (s i + a i))] at hsum
  have hsS : ∑ k ∈ range m, S k = m * Bv.length := by
    rw [← wcr_fiber I.length m p hp a, ← htot, wcr_lsum I List.length]
  have hsq : ∑ k ∈ range m, S k ^ 2 ≤ m * Bv.length ^ 2 := by
    change ∑ i ∈ range I.length, a i * (s i + a i) ≤
      (m * Bv.length ^ 2 + ∑ i ∈ range I.length, a i ^ 2) / 2 at hcost
    omega
  intro g hg
  rw [wcr_unSum]
  exact Pnp.Karp.MinSumSq.msr_all_eq S Bv.length m hsS hsq g hg

/-- For the instances `TPUI w`, a schedule for `WCTI w` is a 3-partition. -/
theorem wcr_tpu_of (w : List SatSym) (h : WCTLang (WCTI w)) : TPULang (TPUI w) := by
  obtain ⟨hcl, hmod, hbd⟩ := tpui_wf w
  have htot := tpu_total (qB w) (tris w) (dr_tris_lt w)
  have hE := tpf_len_els (qB w) (tris w)
  refine wcr_tpu_gen _ _ _ hcl (by simpa using hmod) ?_ ?_ h
  · intro r hr
    simp only [List.mem_map] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    rw [tpu_uRow_len, tpu_uRow_len]
    exact hbd x hx
  · simp only [List.map_map, Function.comp_def, List.length_map, tpu_uRow_len]
    rw [show (els (qB w) (tris w)).length / 3 = 4 * (tris w).length + 3 * qB w by omega,
      ← htot]

/-- **Unary SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME**: the reduction is correct. -/
theorem sat_iff_wct (w : List SatSym) : SATLang w ↔ WCTLang (WCTI w) := by
  rw [sat_iff_tpu]
  exact ⟨wcr_of_tpu _, wcr_tpu_of w⟩

end Pnp.Karp.WCT
