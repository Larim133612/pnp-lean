import Pnp.Karp.PreSched
import Pnp.Karp.CliqueRed

/-!
# PREEMPTIVE SCHEDULING: correctness of the unit-length reduction

`pcs_iff_ps`: a PRECEDENCE CONSTRAINED SCHEDULING word is a yes-instance iff its preemptive
unit-length instance `PSI x` is.
-/

namespace Pnp.Karp.PreSched

open Pnp.CookLevin SatSym Pnp.Karp.POKnap Pnp.Karp.PCS

/-- The interleaved task rows. -/
def psrRest (tasks : List (List SatSym)) : List (List SatSym) :=
  tasks.flatMap fun r => [r, [zero]]

theorem psr_length (tasks : List (List SatSym)) : (psrRest tasks).length = 2 * tasks.length := by
  induction tasks with
  | nil => rfl
  | cons r t ih =>
    simp only [psrRest, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

theorem psr_getD_even (tasks : List (List SatSym)) (j : ℕ) :
    (psrRest tasks).getD (2 * j) [] = tasks.getD j [] := by
  induction tasks generalizing j with
  | nil => simp [psrRest]
  | cons r t ih =>
    cases j with
    | zero => simp [psrRest]
    | succ j =>
      have e : 2 * (j + 1) = 2 * j + 2 := by ring
      simp only [psrRest, List.flatMap_cons] at ih ⊢
      rw [e]
      simpa using ih j

theorem psr_getD_odd (tasks : List (List SatSym)) (j : ℕ) (hj : j < tasks.length) :
    (psrRest tasks).getD (2 * j + 1) [] = [zero] := by
  induction tasks generalizing j with
  | nil => simp at hj
  | cons r t ih =>
    cases j with
    | zero => simp [psrRest]
    | succ j =>
      have e : 2 * (j + 1) + 1 = 2 * j + 1 + 2 := by ring
      simp only [psrRest, List.flatMap_cons] at ih ⊢
      rw [e]
      simpa using ih j (by simpa using hj)

theorem psr_ent (tasks : List (List SatSym)) (j i : ℕ) :
    ent (psrRest tasks) (2 * j) i = ent tasks j i := by
  simp only [ent, psr_getD_even]

theorem psr_clauses (x mv dv : List SatSym) (tasks : List (List SatSym))
    (hx : clauses x = mv :: dv :: tasks) :
    clauses (PSI x) = mv :: dv :: psrRest tasks := by
  unfold PSI; rw [hx]; dsimp only
  have hs := Pnp.Karp.Clique.sep_not_mem_clauses x
  rw [hx] at hs
  refine Pnp.Karp.Clique.clauses_flatMap _ fun c hc => ?_
  simp only [List.mem_cons] at hc
  rcases hc with rfl | rfl | hc
  · exact hs c (by simp)
  · exact hs c (by simp)
  · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hc
    obtain ⟨r, hr, rfl | rfl⟩ := hc
    · exact hs c (by simp [hr])
    · simp

theorem psr_no : ¬ PSLang psNo := by
  have e : clauses psNo = [[], [], [], [zero]] := by decide
  unfold PSLang; rw [e]; dsimp only
  rintro ⟨S, h1, -, -⟩
  obtain ⟨hlt, hc⟩ := h1 0 (by simp)
  have : (S 0).card = 1 := by simpa using hc
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 this
  have := hlt a (by simp [ha])
  simp at this

theorem pcs_iff_ps (x : List SatSym) : PCSLang x ↔ PSLang (PSI x) := by
  rcases hx : clauses x with _ | ⟨mv, _ | ⟨dv, tasks⟩⟩
  · have h : PSI x = psNo := by unfold PSI; rw [hx]
    rw [h]; unfold PCSLang; rw [hx]; simpa using psr_no
  · have h : PSI x = psNo := by unfold PSI; rw [hx]
    rw [h]; unfold PCSLang; rw [hx]; simpa using psr_no
  · unfold PCSLang PSLang
    rw [hx, psr_clauses x mv dv tasks hx]
    dsimp only
    have hN : (psrRest tasks).length / 2 = tasks.length := by rw [psr_length]; omega
    simp only [hN, psr_ent]
    constructor
    · rintro ⟨σ, h1, h2, h3⟩
      refine ⟨fun j => {σ j}, fun j hj => ⟨?_, ?_⟩, fun s => ?_, ?_⟩
      · intro s hs; rw [Finset.mem_singleton] at hs; subst hs; exact h1 j hj
      · rw [psr_getD_odd tasks j hj]; simp
      · refine le_trans (le_of_eq ?_) (h2 s)
        congr 1
        refine List.filter_congr fun j _ => ?_
        simp [eq_comm]
      · intro j hj i hi hp a ha b hb
        rw [Finset.mem_singleton] at ha hb; subst ha hb
        exact h3 j hj i hi hp
    · rintro ⟨S, h1, h2, h3⟩
      have hone : ∀ j < tasks.length, ∃ t, S j = {t} := fun j hj => by
        have := (h1 j hj).2
        rw [psr_getD_odd tasks j hj] at this
        exact Finset.card_eq_one.1 (by simpa using this)
      classical
      let σ : ℕ → ℕ := fun j => if h : j < tasks.length then (hone j h).choose else 0
      have hσ : ∀ j < tasks.length, S j = {σ j} := fun j hj => by
        simp only [σ, dif_pos hj]; exact (hone j hj).choose_spec
      refine ⟨σ, fun j hj => ?_, fun s => ?_, ?_⟩
      · exact (h1 j hj).1 _ (by rw [hσ j hj]; simp)
      · refine le_trans (le_of_eq ?_) (h2 s)
        congr 1
        refine List.filter_congr fun j hj => ?_
        rw [List.mem_range] at hj
        rw [hσ j hj]; simp [eq_comm]
      · intro j hj i hi hp
        exact h3 j hj i hi hp _ (by rw [hσ i hi]; simp) _ (by rw [hσ j hj]; simp)

end Pnp.Karp.PreSched
