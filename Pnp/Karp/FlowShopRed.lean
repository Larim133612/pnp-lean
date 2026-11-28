import Pnp.Karp.FlowShopRedB

/-!
# Unary three-machine FLOW-SHOP SCHEDULING: correctness of the reduction

* `fsr_gen`: `UBPLang (bpuT u) ↔ FSLang (fsT u)` for `clauses u = items ++ [Bv]`, `3 ∣ |items|`
  (via `fsr_fwd`, `fsr_bwd`);
* `sat_iff_fs`: `SATLang w ↔ FSLang (FSI w)`.
-/

namespace Pnp.Karp.FlowShop

open Pnp.CookLevin SatSym Pnp.Karp.Clique Pnp.Karp.ThreePartU Pnp.Karp.BinPackU Pnp.Karp.SeqRD

/-- The rows of a job triple. -/
def fsr_tr (t : ℕ × ℕ × ℕ) : List (List SatSym) := job t.1 t.2.1 t.2.2

theorem fsr_rows : ∀ (ts : List (ℕ × ℕ × ℕ)) (i : ℕ),
    (ts.flatMap fsr_tr).length = 3 * ts.length ∧
    fT1 (ts.flatMap fsr_tr) i = (ts.getD i (0, 0, 0)).1 ∧
    fT2 (ts.flatMap fsr_tr) i = (ts.getD i (0, 0, 0)).2.1 ∧
    fT3 (ts.flatMap fsr_tr) i = (ts.getD i (0, 0, 0)).2.2
  | [], i => by simp [fT1, fT2, fT3]
  | t :: ts, 0 => by
    simp [fsr_tr, job, fT1, fT2, fT3, tpu_uRow_len, (fsr_rows ts 0).1]; ring
  | t :: ts, i + 1 => by
    obtain ⟨h0, h1, h2, h3⟩ := fsr_rows ts i
    simp only [fT1, fT2, fT3] at h1 h2 h3
    simp only [List.flatMap_cons, fsr_tr, job, fT1, fT2, fT3, List.length_append, h0,
      List.length_cons, List.length_nil, List.getD_cons_succ]
    refine ⟨by ring, ?_, ?_, ?_⟩
    · rw [show 3 * (i + 1) = 3 * i + 2 + 1 by ring]; simpa using h1
    · rw [show 3 * (i + 1) + 1 = 3 * i + 1 + 2 + 1 by ring]; simpa using h2
    · rw [show 3 * (i + 1) + 2 = 3 * i + 2 + 2 + 1 by ring]; simpa using h3

theorem fsr_gen (u : List SatSym) (items : List (List SatSym)) (Bv : List SatSym)
    (hcl : clauses u = items ++ [Bv]) (hmod : items.length % 3 = 0) :
    UBPLang (bpuT u) ↔ FSLang (fsT u) := by
  rw [srr_ubp_iff u items Bv hcl hmod]
  set n := items.length with hn
  set B := Bv.length with hB
  set m := n / 3 with hm
  set ts : List (ℕ × ℕ × ℕ) := items.map (fun r => (0, r.length, 0)) ++
    (List.range (m + 1)).map
      (fun k => (if k = 0 then 0 else 2 * B, B, if k = m then 0 else 2 * B)) with hts
  have hfs : clauses (fsT u) = ts.flatMap fsr_tr ++ [uRow ((2 * m + 1) * B)] := by
    have : fsT u = (ts.flatMap fsr_tr ++ [uRow ((2 * m + 1) * B)]).flatMap (· ++ [sep]) := by
      unfold fsT
      rw [hcl, List.dropLast_concat, List.getLastD_concat]
      simp [hts, List.flatMap_append, List.flatMap_map, fsr_tr, hn, hB, hm]
    rw [this]
    apply clauses_flatMap
    intro c hc
    simp only [List.mem_append, List.mem_flatMap, fsr_tr, job, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with ⟨_, _, hc | hc | hc⟩ | hc <;> rw [hc] <;> exact tpu_sep_nmem _
  have hlen : (ts.flatMap fsr_tr).length = 3 * (n + (m + 1)) := by
    rw [(fsr_rows ts 0).1, hts]; simp [hn]
  have hI : ∀ i < n, fT1 (ts.flatMap fsr_tr) i = 0 ∧
      fT2 (ts.flatMap fsr_tr) i = (items.getD i []).length ∧ fT3 (ts.flatMap fsr_tr) i = 0 := by
    intro i hi
    obtain ⟨-, h1, h2, h3⟩ := fsr_rows ts i
    rw [h1, h2, h3]
    simp [hts, List.getD_eq_getElem?_getD, List.getElem?_append_left, hi, ← hn]
  have hS : ∀ k ≤ m, fT1 (ts.flatMap fsr_tr) (n + k) = (if k = 0 then 0 else 2 * B) ∧
      fT2 (ts.flatMap fsr_tr) (n + k) = B ∧
      fT3 (ts.flatMap fsr_tr) (n + k) = (if k = m then 0 else 2 * B) := by
    intro k hk
    obtain ⟨-, h1, h2, h3⟩ := fsr_rows ts (n + k)
    rw [h1, h2, h3]
    simp [hts, List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hk, ← hn]
  have hm1 : n = 0 ∨ 1 ≤ m := by omega
  unfold FSLang
  rw [hfs]
  constructor
  · rintro ⟨f, hf, hb⟩
    refine ⟨_, _, rfl, by rw [hlen]; omega, ?_⟩
    rw [hlen, show 3 * (n + (m + 1)) / 3 = n + (m + 1) by omega, tpu_uRow_len]
    exact fsr_fwd n m B _ f hf hb _ _ _ hI hS
  · rintro ⟨items', Dv, hc, -, s₁, s₂, s₃, hP, h1, h2, h3⟩
    obtain ⟨rfl, hD⟩ := List.append_inj' hc rfl
    simp only [List.cons.injEq, and_true] at hD
    rw [← hD, tpu_uRow_len, hlen, show 3 * (n + (m + 1)) / 3 = n + (m + 1) by omega] at hP
    rw [hlen, show 3 * (n + (m + 1)) / 3 = n + (m + 1) by omega] at h1 h2 h3
    exact fsr_bwd n m B _ hm1 _ _ _ hI hS s₁ s₂ s₃ hP h1 h2 h3

/-- **Unary three-machine FLOW-SHOP SCHEDULING**: the reduction is correct. -/
theorem sat_iff_fs (w : List SatSym) : SATLang w ↔ FSLang (FSI w) := by
  rw [sat_iff_bpu]
  obtain ⟨hcl, hmod, -⟩ := tpui_wf w
  exact fsr_gen _ _ _ hcl (by simpa using hmod)

end Pnp.Karp.FlowShop
