import Pnp.Karp.TFVC
import Pnp.Karp.CliqueRed

/-!
# triangle-free INDEPENDENT SET ↔ triangle-free VERTEX COVER on `TFVI x`

`tfis_iff_tfvc`: the rows of `TFVI x` are `zero^(n-k) :: rows` (`tvr_clauses`), so the graph
(and its triangle-freeness) is unchanged, and `VertexCover.isBody_iff_vcBody` complements the
independent set; for `k > n` there is no independent set of size `k`, and a word without rows
maps to `[]`, which is in neither language.
-/

namespace Pnp.Karp.TFVC

open Pnp.CookLevin SatSym Pnp.Karp.TFIS Pnp.Karp.Clique

theorem tvr_clauses {x : List SatSym} {kr : List SatSym} {rows : List (List SatSym)}
    (h : clauses x = kr :: rows) (hk : ¬ rows.length < kr.length) :
    clauses (TFVI x) = List.replicate (rows.length - kr.length) zero :: rows := by
  have : TFVI x =
      (List.replicate (rows.length - kr.length) zero :: rows).flatMap (· ++ [sep]) := by
    simp only [TFVI, h, hk, if_false]
  rw [this]
  refine clauses_flatMap _ fun c hc => ?_
  rcases List.mem_cons.1 hc with rfl | hc
  · simp [List.mem_replicate]
  · exact sep_not_mem_clauses x c (by rw [h]; exact List.mem_cons_of_mem _ hc)

theorem tvr_nil : clauses ([] : List SatSym) = [] := by decide

/-- **triangle-free INDEPENDENT SET ≤ triangle-free VERTEX COVER**: correctness of `TFVI x`. -/
theorem tfis_iff_tfvc (x : List SatSym) : TFISLang x ↔ TFVCLang (TFVI x) := by
  unfold TFISLang TFVCLang
  rcases hx : clauses x with _ | ⟨kr, rows⟩
  · have hB : TFVI x = [] := by simp only [TFVI, hx]
    rw [hB]
    simp only [IndSet.ISLang, VertexCover.VCLang, hx, tvr_nil, and_false]
  by_cases hk : rows.length < kr.length
  · have hB : TFVI x = [] := by simp only [TFVI, hx, hk, if_true]
    rw [hB]
    simp only [IndSet.ISLang, VertexCover.VCLang, hx, tvr_nil, and_false, iff_false]
    rintro ⟨-, S, hS, hlt, -⟩
    have : S ⊆ Finset.range rows.length := fun i hi => Finset.mem_range.2 (hlt i hi)
    have := Finset.card_le_card this
    rw [Finset.card_range] at this
    omega
  · have hc := tvr_clauses hx hk
    simp only [IndSet.ISLang, VertexCover.VCLang, hx, hc]
    refine and_congr Iff.rfl ?_
    rw [List.length_replicate]
    exact VertexCover.isBody_iff_vcBody _ _ rows (by omega) rfl

end Pnp.Karp.TFVC
