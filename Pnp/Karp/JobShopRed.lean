import Pnp.Karp.JobShopRedA

/-!
# Unary two-processor JOB-SHOP SCHEDULING: correctness of the reduction

* `jsr_gen`: `UBPLang (bpuT u) ↔ JSLang (jsT u)` for `clauses u = items ++ [Bv]`, `3 ∣ |items|`
  (via `jsr_fwd`, `jsr_bwd`);
* `sat_iff_js`: `SATLang w ↔ JSLang (JSI w)`.
-/

namespace Pnp.Karp.JobShop

open Pnp.CookLevin SatSym Pnp.Karp.Clique Pnp.Karp.ThreePartU Pnp.Karp.BinPackU Pnp.Karp.SeqRD
  Pnp.Karp.FlowShop

theorem jsr_gen (u : List SatSym) (items : List (List SatSym)) (Bv : List SatSym)
    (hcl : clauses u = items ++ [Bv]) (hmod : items.length % 3 = 0) :
    UBPLang (bpuT u) ↔ JSLang (jsT u) := by
  rw [srr_ubp_iff u items Bv hcl hmod]
  set n := items.length with hn
  set B := Bv.length with hB
  set m := n / 3 with hm
  set ts : List (ℕ × ℕ × ℕ) := items.map (fun r => (r.length, 0, 0)) ++
    (List.range (2 * m - 1)).map (j0Task B) with hts
  have hjs : clauses (jsT u) = ts.flatMap fsr_tr ++ [uRow (m * (B + 1) - 1)] := by
    have : jsT u = (ts.flatMap fsr_tr ++ [uRow (m * (B + 1) - 1)]).flatMap (· ++ [sep]) := by
      unfold jsT
      rw [hcl, List.dropLast_concat, List.getLastD_concat]
      simp [hts, List.flatMap_append, List.flatMap_map, fsr_tr, hn, hB, hm]
    rw [this]
    apply clauses_flatMap
    intro c hc
    simp only [List.mem_append, List.mem_flatMap, fsr_tr, job, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with ⟨_, _, hc | hc | hc⟩ | hc <;> rw [hc] <;> exact tpu_sep_nmem _
  set X := ts.flatMap fsr_tr with hX
  have hlen : X.length = 3 * (n + (2 * m - 1)) := by
    rw [hX, (fsr_rows ts 0).1, hts]; simp [hn]
  have hI : ∀ i < n, fT1 X i = (items.getD i []).length ∧ fT2 X i = 0 ∧ fT3 X i = 0 := by
    intro i hi
    obtain ⟨-, h1, h2, h3⟩ := fsr_rows ts i
    rw [hX, h1, h2, h3]
    simp [hts, List.getD_eq_getElem?_getD, List.getElem?_append_left, hi, ← hn]
  have hJ : ∀ t < 2 * m - 1, fT1 X (n + t) = (j0Task B t).1 ∧
      fT2 X (n + t) = (j0Task B t).2.1 ∧ fT3 X (n + t) = (j0Task B t).2.2 := by
    intro t ht
    obtain ⟨-, h1, h2, h3⟩ := fsr_rows ts (n + t)
    rw [hX, h1, h2, h3]
    simp [hts, List.getD_eq_getElem?_getD, ht, ← hn]
  have hE' : ∀ j < m, fT1 X (n + 2 * j) = B ∧ fT2 X (n + 2 * j) = 1 ∧
      fT3 X (n + 2 * j) = (if j = 0 then 0 else 1) := by
    intro j hj
    have := hJ (2 * j) (by omega)
    have hp : 2 * j % 2 = 0 := by omega
    simpa [j0Task, hp] using this
  have hO' : ∀ j, j + 1 < m → fT1 X (n + 2 * j + 1) = 1 ∧ fT2 X (n + 2 * j + 1) = 0 ∧
      fT3 X (n + 2 * j + 1) = 1 := by
    intro j hj
    have := hJ (2 * j + 1) (by omega)
    have hp : (2 * j + 1) % 2 = 1 := by omega
    simpa [j0Task, hp, Nat.add_assoc] using this
  have hE : ∀ j < m, fT1 X (n + 2 * j) = B ∧ 0 < fT2 X (n + 2 * j) := fun j hj =>
    ⟨(hE' j hj).1, by rw [(hE' j hj).2.1]; omega⟩
  have hO : ∀ j, j + 1 < m → fT1 X (n + 2 * j + 1) = 1 ∧ fT2 X (n + 2 * j + 1) = 0 :=
    fun j hj => ⟨(hO' j hj).1, (hO' j hj).2.1⟩
  have hm1 : n = 0 ∨ 1 ≤ m := by omega
  have hN : 3 * (n + (2 * m - 1)) / 3 = n + (2 * m - 1) := by omega
  unfold JSLang
  rw [hjs]
  constructor
  · rintro ⟨f, hf, hb⟩
    refine ⟨_, _, rfl, by rw [hlen]; omega, ?_⟩
    rw [hlen, hN, tpu_uRow_len]
    obtain ⟨s, hs⟩ := jsr_fwd n m B _ f hf hb (fT1 X) (fT2 X) (fT3 X) hI hE hO
      (fun h0 => by have := (hE' 0 h0).2.2; simpa using this)
    exact ⟨s, hs⟩
  · rintro ⟨items', Dv, hc, -, s, hD, hch, hov⟩
    obtain ⟨rfl, hDv⟩ := List.append_inj' hc rfl
    simp only [List.cons.injEq, and_true] at hDv
    rw [← hDv, tpu_uRow_len, hlen, hN] at hD
    rw [hlen, hN] at hch hov
    exact jsr_bwd n m B _ hm1 (fT1 X) (fT2 X) (fT3 X) hI hE hO
      (fun j hj hj0 => by rw [(hE' j hj).2.2, if_neg (by omega)]; omega)
      (fun j hj => by rw [(hO' j hj).2.2]; omega) s ⟨hD, hch, hov⟩

/-- **Unary two-processor JOB-SHOP SCHEDULING**: the reduction is correct. -/
theorem sat_iff_js (w : List SatSym) : SATLang w ↔ JSLang (JSI w) := by
  rw [sat_iff_bpu]
  obtain ⟨hcl, hmod, -⟩ := tpui_wf w
  exact jsr_gen _ _ _ hcl (by simpa using hmod)

end Pnp.Karp.JobShop
