import Pnp.Karp.SchedID
import Pnp.Karp.CliqueRed

/-!
# SCHEDULING WITH INDIVIDUAL DEADLINES: correctness of the reduction from PCS

`pcs_iff_sid`: a common deadline `dv` interleaved after every task row.
-/

namespace Pnp.Karp.SchedID

open Pnp.CookLevin SatSym Pnp.Karp.POKnap Pnp.Karp.PCS

/-- The interleaved rows. -/
def sdr_I (dv : List SatSym) (tasks : List (List SatSym)) : List (List SatSym) :=
  tasks.flatMap fun r => [r, dv]

theorem sdr_len (dv : List SatSym) : ∀ tasks : List (List SatSym),
    (sdr_I dv tasks).length = 2 * tasks.length
  | [] => rfl
  | r :: t => by
    simp only [sdr_I, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at *
    have := sdr_len dv t
    simp only [sdr_I] at this
    omega

theorem sdr_even (dv : List SatSym) : ∀ (tasks : List (List SatSym)) (j : ℕ),
    (sdr_I dv tasks).getD (2 * j) [] = tasks.getD j []
  | [], j => by simp [sdr_I]
  | r :: t, 0 => by simp [sdr_I]
  | r :: t, j + 1 => by
    have := sdr_even dv t j
    simp only [sdr_I] at this
    simp only [sdr_I, List.flatMap_cons, List.getD_cons_succ]
    rw [show 2 * (j + 1) = 2 * j + 2 by ring]
    simpa [List.getD_eq_getElem?_getD] using this

theorem sdr_odd (dv : List SatSym) : ∀ (tasks : List (List SatSym)) (j : ℕ),
    j < tasks.length → (sdr_I dv tasks).getD (2 * j + 1) [] = dv
  | [], j, h => by simp at h
  | r :: t, 0, _ => by simp [sdr_I]
  | r :: t, j + 1, h => by
    have := sdr_odd dv t j (by simp at h; omega)
    simp only [sdr_I] at this
    simp only [sdr_I, List.flatMap_cons]
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring]
    simpa [List.getD_eq_getElem?_getD] using this

theorem sdr_sepfree (w : List SatSym) (mv dv : List SatSym) (tasks : List (List SatSym))
    (h : clauses w = mv :: dv :: tasks) : ∀ c ∈ mv :: sdr_I dv tasks, sep ∉ c := by
  have hs := Pnp.Karp.Clique.sep_not_mem_clauses w
  rw [h] at hs
  intro c hc
  simp only [List.mem_cons, sdr_I, List.mem_flatMap] at hc
  rcases hc with rfl | ⟨r, hr, hc⟩
  · exact hs _ (by simp)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hs _ (by simp [hr])
    · exact hs _ (by simp)

theorem pcs_iff_sid (x : List SatSym) : PCSLang x ↔ SIDLang (SIDI x) := by
  unfold PCSLang SIDI
  rcases hx : clauses x with _ | ⟨mv, _ | ⟨dv, tasks⟩⟩
  · simp only [false_iff]; unfold SIDLang; simp [sidNo, clauses, clausesAux]
  · simp only [false_iff]; unfold SIDLang; simp [sidNo, clauses, clausesAux]
  · simp only
    have hc : clauses ((mv :: tasks.flatMap fun r => [r, dv]).flatMap (· ++ [sep])) =
        mv :: sdr_I dv tasks :=
      Pnp.Karp.Clique.clauses_flatMap _ (sdr_sepfree x mv dv tasks hx)
    unfold SIDLang
    rw [hc]
    simp only
    have hl : (sdr_I dv tasks).length / 2 = tasks.length := by rw [sdr_len]; omega
    rw [hl]
    have he : ∀ j i, ent (sdr_I dv tasks) (2 * j) i = ent tasks j i := by
      intro j i; simp only [ent, sdr_even]
    simp only [he]
    constructor
    · rintro ⟨σ, h1, h2, h3⟩
      exact ⟨σ, fun j hj => by rw [sdr_odd dv tasks j hj]; exact h1 j hj, h2, h3⟩
    · rintro ⟨σ, h1, h2, h3⟩
      exact ⟨σ, fun j hj => by have := h1 j hj; rwa [sdr_odd dv tasks j hj] at this, h2, h3⟩

end Pnp.Karp.SchedID
