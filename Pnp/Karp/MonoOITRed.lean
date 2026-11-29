import Pnp.Karp.MonoOITRedA
import Pnp.Karp.CliqueRed

/-!
# MONOTONE ONE-IN-THREE 3SAT reduction: correctness

`oi_iff_moi`: `OILang x ↔ MOILang (MOI x)` (`Pnp/Karp/MonoOIT.lean`).  The clauses of `MOI x`
are `moRows x`; every clause `c` of `x` has length `≤ LV x`.
(⇒) `b j = a j`, `b (L + j) = !a j`, `b (2L + 1)` true, the other gadget variables false.
(⇐) the gadget rows force `b (2L)` false, then the rows `R(xⱼ, yⱼ, f)` force `b (L + j) = !b j`,
and `b` itself works for the clauses of `x`.
-/

namespace Pnp.Karp.MonoOIT

open Pnp.CookLevin SatSym Pnp.Karp.OneInThree

theorem mor_clauses_MOI (x : List SatSym) : clauses (MOI x) = moRows x := by
  refine Pnp.Karp.Clique.clauses_flatMap _ fun c hc => ?_
  simp only [moRows, List.mem_append, List.mem_map, List.mem_cons, List.mem_nil_iff,
    or_false] at hc
  rcases hc with (⟨d, -, rfl⟩ | ⟨j, -, rfl⟩) | rfl | rfl | rfl
  · exact mor_sep_not_mem_R _ d
  all_goals exact fun h => by have := mor_onesRow_mem _ _ h; simp at this

theorem mor_neg_not_mem (x : List SatSym) : ∀ c ∈ moRows x, neg ∉ c := by
  intro c hc
  simp only [moRows, List.mem_append, List.mem_map, List.mem_cons, List.mem_nil_iff,
    or_false] at hc
  rcases hc with (⟨d, -, rfl⟩ | ⟨j, -, rfl⟩) | rfl | rfl | rfl
  · exact mor_neg_not_mem_R _ d
  all_goals exact fun h => by have := mor_onesRow_mem _ _ h; simp at this

theorem mor_len_le : ∀ (C : List (List SatSym)) (c : List SatSym), c ∈ C →
    c.length ≤ (C.flatMap (· ++ [sep])).length
  | [], _, h => by simp at h
  | d :: C, c, h => by
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.1 h with rfl | h
    · simp; omega
    · have := mor_len_le C c h; omega

theorem mor_len_LV {x : List SatSym} {c : List SatSym} (hc : c ∈ clauses x) :
    c.length ≤ LV x := mor_len_le _ _ hc

theorem mor_fwd (x : List SatSym) (h : OILang x) : MOILang (MOI x) := by
  obtain ⟨h3, a, ha⟩ := h
  set L := LV x with hLdef
  let b : ℕ → Bool := fun k =>
    if k < L then a k else if k < 2 * L then !a (k - L) else decide (k = 2 * L + 1)
  have hb : ∀ j < L, b j = a j ∧ b (L + j) = !a j := by
    intro j hj
    refine ⟨by simp [b, hj], ?_⟩
    simp only [b, if_neg (show ¬ L + j < L by omega), if_pos (show L + j < 2 * L by omega)]
    congr 2; omega
  have hg : ∀ i, b (2 * L + i) = decide (i = 1) := fun i => by
    simp only [b, if_neg (show ¬ 2 * L + i < L by omega), if_neg (show ¬ 2 * L + i < 2 * L by omega)]
    simp
  have hf : b (2 * L) = false := hg 0
  have h1 : b (2 * L + 1) = true := hg 1
  have h2 : b (2 * L + 2) = false := hg 2
  have h3' : b (2 * L + 3) = false := hg 3
  refine ⟨⟨fun c hc => ?_, b, fun c hc => ?_⟩, fun c hc => ?_⟩
  all_goals rw [mor_clauses_MOI] at hc
  rotate_right
  · exact mor_neg_not_mem x c hc
  all_goals
    simp only [moRows, List.mem_append, List.mem_map, List.mem_cons, List.mem_nil_iff,
      or_false, List.mem_range] at hc
    rcases hc with (⟨d, hd, rfl⟩ | ⟨j, hj, rfl⟩) | rfl | rfl | rfl
  · exact (mor_R_lits L d (Pnp.Karp.Clique.sep_not_mem_clauses x d hd) (mor_len_LV hd)).trans
      (h3 d hd)
  · exact (mor_ones3 b _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)).1
  · exact (mor_ones3 b _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)).1
  · exact (mor_ones3 b _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)).1
  · exact (mor_ones3 b _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)).1
  · exact (mor_R_nTrue a b L d (mor_len_LV hd) hb).trans (ha d hd)
  · rw [(mor_ones3 b _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)).2, (hb j hj).1, (hb j hj).2, hf]
    cases a j <;> rfl
  · rw [(mor_ones3 b _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)).2, hf, h1, h2]; rfl
  · rw [(mor_ones3 b _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)).2, hf, h1, h3']; rfl
  · rw [(mor_ones3 b _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)).2, h1, h2, h3']; rfl

theorem mor_bwd (x : List SatSym) (h : MOILang (MOI x)) : OILang x := by
  obtain ⟨⟨h3, b, hb⟩, -⟩ := h
  rw [mor_clauses_MOI] at h3 hb
  set L := LV x with hLdef
  have row : ∀ p q r : ℕ, p ≠ q → p ≠ r → q ≠ r → p < 2 * L + 4 → q < 2 * L + 4 →
      r < 2 * L + 4 → (onesRow (2 * L + 4) fun k => k = p ∨ k = q ∨ k = r) ∈ moRows x →
      (b p).toNat + (b q).toNat + (b r).toNat = 1 := fun p q r e1 e2 e3 hp hq hr hm =>
    (mor_ones3 b _ p q r e1 e2 e3 hp hq hr).2.symm.trans (hb _ hm)
  have g1 := row (2 * L) (2 * L + 1) (2 * L + 2) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by simp [moRows, L])
  have g2 := row (2 * L) (2 * L + 1) (2 * L + 3) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by simp [moRows, L])
  have g3 := row (2 * L + 1) (2 * L + 2) (2 * L + 3) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by simp [moRows, L])
  have hf : b (2 * L) = false := by
    revert g1 g2 g3
    cases b (2 * L) <;> cases b (2 * L + 1) <;> cases b (2 * L + 2) <;> cases b (2 * L + 3) <;>
      simp
  have hneg : ∀ j < L, b j = b j ∧ b (L + j) = !b j := by
    intro j hj
    have g := row j (L + j) (2 * L) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by simp only [moRows, List.mem_append, List.mem_map, List.mem_range]
                     exact Or.inl (Or.inr ⟨j, hj, rfl⟩))
    rw [hf] at g
    refine ⟨rfl, ?_⟩
    revert g
    cases b j <;> cases b (L + j) <;> simp
  have hR : ∀ c ∈ clauses x, mor_R L c ∈ moRows x := fun c hc => by
    simp only [moRows, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl ⟨c, hc, rfl⟩)
  refine ⟨fun c hc => ?_, b, fun c hc => ?_⟩
  · rw [← mor_R_lits L c (Pnp.Karp.Clique.sep_not_mem_clauses x c hc) (mor_len_LV hc)]
    exact h3 _ (hR c hc)
  · rw [← mor_R_nTrue b b L c (mor_len_LV hc) hneg]
    exact hb _ (hR c hc)

/-- **ONE-IN-THREE 3SAT ≤ MONOTONE ONE-IN-THREE 3SAT**: correctness of the instance map. -/
theorem oi_iff_moi (x : List SatSym) : OILang x ↔ MOILang (MOI x) :=
  ⟨mor_fwd x, mor_bwd x⟩

end Pnp.Karp.MonoOIT
