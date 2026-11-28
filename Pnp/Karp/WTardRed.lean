import Pnp.Karp.WTard
import Pnp.Karp.WTardRedA
import Pnp.Karp.WCTRed

/-!
# Unary WEIGHTED TARDINESS: correctness of the reduction

* `wtr_gen`: `UBPLang (bpuT u) ↔ WTLang (wtT u)` for `clauses u = items ++ [Bv]`,
  `3 ∣ |items|` and items totalling `m B` (via `wtr_core`);
* `sat_iff_wt`: `SATLang w ↔ WTLang (WTI w)`.
-/

namespace Pnp.Karp.WTard

open Finset Pnp.CookLevin SatSym Pnp.Karp.Clique Pnp.Karp.ThreePartU Pnp.Karp.BinPackU
  Pnp.Karp.SeqRD Pnp.Karp.ThreeDM Pnp.Karp.ThreePart

theorem wtr_gen (u : List SatSym) (items : List (List SatSym)) (Bv : List SatSym)
    (hcl : clauses u = items ++ [Bv]) (hmod : items.length % 3 = 0)
    (htot : (items.map List.length).sum = items.length / 3 * Bv.length) :
    UBPLang (bpuT u) ↔ WTLang (wtT u) := by
  rw [srr_ubp_iff u items Bv hcl hmod]
  set n := items.length with hn
  set B := Bv.length with hB
  set m := n / 3 with hm
  set K := wtK items B with hK
  set ts : List (ℕ × ℕ × ℕ) := items.map (fun r => (r.length, 2 * r.length, 0)) ++
    (List.range (m - 1)).map (fun j => (1, K + 1, (j + 1) * (B + 1))) with hts
  have hwt : clauses (wtT u) = ts.flatMap srr_tr ++ [uRow K] := by
    have : wtT u = (ts.flatMap srr_tr ++ [uRow K]).flatMap (· ++ [sep]) := by
      unfold wtT
      rw [hcl, List.dropLast_concat, List.getLastD_concat]
      simp [hts, List.flatMap_append, List.flatMap_map, srr_tr, task, wtask, hn, hB, hm, hK]
    rw [this]
    apply clauses_flatMap
    intro c hc
    simp only [List.mem_append, List.mem_flatMap, srr_tr, task, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with ⟨_, _, hc | hc | hc⟩ | hc <;> rw [hc] <;> exact tpu_sep_nmem _
  set rs := ts.flatMap srr_tr with hrs
  have hlen : rs.length = 3 * (n + (m - 1)) := by
    rw [hrs, (srr_rows ts 0).1, hts]; simp [hn]
  have hI : ∀ i < n, wtLen rs i = (items.getD i []).length ∧
      wtWt rs i = 2 * (items.getD i []).length ∧ wtDl rs i = 0 := by
    intro i hi
    obtain ⟨-, h1, h2, h3⟩ := srr_rows ts i
    change tLen rs i = _ ∧ tRel rs i = _ ∧ tDl rs i = _
    rw [hrs, h1, h2, h3]
    simp [hts, List.getD_eq_getElem?_getD, List.getElem?_append_left, hi, ← hn]
  have hS : ∀ j < m - 1, wtLen rs (n + j) = 1 ∧ wtWt rs (n + j) = K + 1 ∧
      wtDl rs (n + j) = (j + 1) * (B + 1) := by
    intro j hj
    obtain ⟨-, h1, h2, h3⟩ := srr_rows ts (n + j)
    change tLen rs _ = _ ∧ tRel rs _ = _ ∧ tDl rs _ = _
    rw [hrs, h1, h2, h3]
    simp [hts, List.getD_eq_getElem?_getD, hj, ← hn]
  have hm1 : n = 0 ∨ 1 ≤ m := by omega
  have htot' : ∑ i ∈ range n, (items.getD i []).length = m * B := by
    rw [← Pnp.Karp.WCT.wcr_lsum items List.length]; exact htot
  have hK' : K = (m * B) ^ 2 + m * (m - 1) * B +
      ∑ i ∈ range n, (items.getD i []).length ^ 2 := by
    rw [hK, wtK, Pnp.Karp.WCT.wcr_lsum items (fun r => r.length ^ 2)]
  rw [wtr_core n m B K _ hm1 htot' hK' _ _ _ hI hS]
  have hN : rs.length / 3 = n + (m - 1) := by omega
  constructor
  · rintro ⟨s, hd, hc⟩
    refine ⟨rs, uRow K, hwt, by omega, s, by rw [hN]; exact hd, ?_⟩
    rw [hN, wtCost, Pnp.Karp.MinSumSq.msr_range_finset, tpu_uRow_len]
    exact hc
  · rintro ⟨items', Kv, hc, -, s, hd, hc'⟩
    rw [hwt] at hc
    obtain ⟨hi, hc2⟩ := List.append_inj' hc (by simp)
    simp only [List.cons.injEq, and_true] at hc2
    subst hi hc2
    rw [hN] at hd hc'
    rw [wtCost, Pnp.Karp.MinSumSq.msr_range_finset, tpu_uRow_len] at hc'
    exact ⟨s, hd, hc'⟩

/-- **Unary SEQUENCING TO MINIMIZE WEIGHTED TARDINESS**: the reduction is correct. -/
theorem sat_iff_wt (w : List SatSym) : SATLang w ↔ WTLang (WTI w) := by
  rw [sat_iff_bpu]
  obtain ⟨hcl, hmod, -⟩ := tpui_wf w
  have htot := tpu_total (qB w) (tris w) (dr_tris_lt w)
  have hE := tpf_len_els (qB w) (tris w)
  refine wtr_gen _ _ _ hcl (by simpa using hmod) ?_
  simp only [List.map_map, Function.comp_def, List.length_map, tpu_uRow_len]
  rw [show (els (qB w) (tris w)).length / 3 = 4 * (tris w).length + 3 * qB w by omega,
    ← htot]

end Pnp.Karp.WTard
