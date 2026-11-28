import Pnp.Karp.RCS
import Pnp.Karp.BinPackURed
import Pnp.Karp.FourPartURed

/-!
# Unary RESOURCE CONSTRAINED SCHEDULING: correctness of the reduction from unary 3-PARTITION

* `rcr_of_tpu`: a 3-partition of `u` is a schedule of `rcsT u` (each slot has three items,
  `fpr_cnt_three`, and requirement `B`);
* `rcr_tpu_gen`: when the item sizes total `m B`, the `m` slots of a schedule each have
  requirement exactly `B` (`bpr_sum_bins`, `bpr_full`);
* `sat_iff_rcs`: `SATLang w ↔ RCSLang (RCSI w)`.
-/

namespace Pnp.Karp.RCS

open Pnp.CookLevin SatSym Pnp.Karp.Clique Pnp.Karp.SubsetSum Pnp.Karp.BinPacking
  Pnp.Karp.ThreeDM Pnp.Karp.ThreePart Pnp.Karp.ThreePartU

theorem rcr_unSum_map : ∀ (I : List (List SatSym)) (f : ℕ → ℕ) (g : ℕ),
    unSum (I.map fun r => uRow r.length) f g = unSum I f g
  | [], _, _ => rfl
  | r :: rs, f, g => by
    simp only [List.map_cons, unSum, tpu_uRow_len, rcr_unSum_map rs]

theorem rcr_cnt_map : ∀ (I : List (List SatSym)) (f : ℕ → ℕ) (g : ℕ),
    slotCnt (I.map fun r => uRow r.length) f g = Pnp.Karp.FourPartU.fpr_cnt I f g
  | [], _, _ => rfl
  | r :: rs, f, g => by
    simp only [List.map_cons, slotCnt, Pnp.Karp.FourPartU.fpr_cnt, rcr_cnt_map rs]

theorem rcr_clauses (u : List SatSym) :
    clauses (rcsT u) = (clauses u).dropLast.map (fun r => uRow r.length) ++
      [uRow 3, uRow ((clauses u).getLastD []).length,
        uRow ((clauses u).dropLast.length / 3)] := by
  unfold rcsT
  apply Pnp.Karp.Clique.clauses_flatMap
  intro r hr
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨x, -, rfl⟩ | rfl | rfl | rfl <;> exact tpu_sep_nmem _

/-- A unary 3-PARTITION solution is a schedule with `3` processors, bound `B`, deadline `m`. -/
theorem rcr_of_tpu (u : List SatSym) (h : TPULang u) : RCSLang (rcsT u) := by
  obtain ⟨I, Bv, hc, -, hbd, f, hf, hg⟩ := h
  have hd : (clauses u).dropLast = I := by rw [hc]; simp
  have hl : (clauses u).getLastD [] = Bv := by rw [hc]; simp
  refine ⟨I.map fun r => uRow r.length, uRow 3, uRow Bv.length,
    uRow (I.length / 3), ?_, f, ?_, ?_⟩
  · rw [rcr_clauses, hd, hl]
  · intro i hi
    rw [List.length_map] at hi
    rw [tpu_uRow_len]; exact hf i hi
  · intro b hb
    rw [tpu_uRow_len] at hb
    rw [rcr_unSum_map, rcr_cnt_map, hg b hb]
    refine ⟨?_, (tpu_uRow_len _).ge⟩
    have hne : I ≠ [] := by
      rintro rfl; simp at hb
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil I hne
    have hB : 0 < Bv.length := by have := hbd r hr; omega
    rw [Pnp.Karp.FourPartU.fpr_cnt_three Bv.length I hbd hB f b (hg b hb)]
    exact (tpu_uRow_len _).ge

/-- A schedule of `rcsT u` for an instance of total size `m B` is a 3-partition. -/
theorem rcr_tpu_gen (u : List SatSym) (I : List (List SatSym)) (Bv : List SatSym)
    (hcl : clauses u = I ++ [Bv]) (hmod : I.length % 3 = 0)
    (hbd : ∀ r ∈ I, Bv.length < 4 * r.length ∧ 2 * r.length < Bv.length)
    (htot : (I.map List.length).sum = I.length / 3 * Bv.length) (h : RCSLang (rcsT u)) :
    TPULang u := by
  obtain ⟨items, Pv, Kv, Dv, hc, f, hf, hs⟩ := h
  have hd : (clauses u).dropLast = I := by rw [hcl]; simp
  have hl : (clauses u).getLastD [] = Bv := by rw [hcl]; simp
  rw [rcr_clauses, hd, hl] at hc
  obtain ⟨hi, hc2⟩ := List.append_inj' hc (by simp)
  simp only [List.cons.injEq, and_true] at hc2
  obtain ⟨hP, hK, hD⟩ := hc2
  subst hi hP hK hD
  rw [List.length_map, tpu_uRow_len] at hf
  simp only [tpu_uRow_len, rcr_unSum_map] at hs
  refine ⟨I, Bv, hcl, hmod, hbd, f, hf, ?_⟩
  have hsum := Pnp.Karp.BinPackU.bpr_sum_bins _ I f hf
  rw [htot] at hsum
  exact (Pnp.Karp.BinPackU.bpr_full _ _ _ fun b hb => (hs b hb).2).2 hsum

/-- For the instances `TPUI w`, a schedule of `RCSI w` is a 3-partition. -/
theorem rcr_tpu_of (w : List SatSym) (h : RCSLang (RCSI w)) : TPULang (TPUI w) := by
  obtain ⟨hcl, hmod, hbd⟩ := tpui_wf w
  have htot := tpu_total (qB w) (tris w) (dr_tris_lt w)
  have hE := tpf_len_els (qB w) (tris w)
  refine rcr_tpu_gen _ _ _ hcl (by simpa using hmod) ?_ ?_ h
  · intro r hr
    simp only [List.mem_map] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    rw [tpu_uRow_len, tpu_uRow_len]
    exact hbd x hx
  · simp only [List.map_map, Function.comp_def, List.length_map, tpu_uRow_len]
    rw [show (els (qB w) (tris w)).length / 3 = 4 * (tris w).length + 3 * qB w by omega, ← htot]

/-- **Unary RESOURCE CONSTRAINED SCHEDULING**: the reduction is correct. -/
theorem sat_iff_rcs (w : List SatSym) : SATLang w ↔ RCSLang (RCSI w) := by
  rw [sat_iff_tpu]
  exact ⟨rcr_of_tpu _, rcr_tpu_of w⟩

end Pnp.Karp.RCS
