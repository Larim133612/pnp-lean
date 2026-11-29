import Pnp.Karp.GraphHom

/-!
# GRAPH HOMOMORPHISM: correctness of the reduction from 3-COLORING

`clauses (HomI w) = [zero, zero, zero] :: k3Rows ++ clauses w`, so `H = K₃` and `G` is the graph
of `w`; a homomorphism into `K₃` is a proper 3-coloring (`col_iff_hom`).
-/

namespace Pnp.Karp.GraphHom

open Pnp.CookLevin SatSym Pnp.Karp.Color

theorem ghx_clauses (w : List SatSym) :
    clauses (HomI w) = [zero, zero, zero] :: (k3Rows ++ clauses w) := by
  have e : HomI w = [zero, zero, zero] ++ sep :: ([zero, pos, pos] ++ sep ::
      ([pos, zero, pos] ++ sep :: ([pos, pos, zero] ++ sep :: w))) := by
    simp [HomI, k3W, k3Rows]
  rw [e, clauses, Pnp.Karp.Clique.clausesAux_app _ _ _ (by simp),
    Pnp.Karp.Clique.clausesAux_app _ _ _ (by simp),
    Pnp.Karp.Clique.clausesAux_app _ _ _ (by simp),
    Pnp.Karp.Clique.clausesAux_app _ _ _ (by simp)]
  rfl

theorem ghx_ent_k3 (a b : ℕ) : ent k3Rows a b = pos ↔ a < 3 ∧ b < 3 ∧ a ≠ b := by
  unfold ent k3Rows
  rcases a with _ | _ | _ | a <;> rcases b with _ | _ | _ | b <;> simp

theorem col_iff_hom (w : List SatSym) : ColLang w ↔ HomLang (HomI w) := by
  unfold HomLang
  rw [ghx_clauses]
  simp only [List.length_cons, List.length_nil]
  have ht : (k3Rows ++ clauses w).take 3 = k3Rows := by simp [k3Rows]
  have hd : (k3Rows ++ clauses w).drop 3 = clauses w := by simp [k3Rows]
  rw [ht, hd]
  simp only [ghx_ent_k3]
  unfold ColLang
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun i => (c i).val, fun i j hij => Or.inl ⟨(c i).isLt, (c j).isLt, ?_⟩⟩
    intro e
    exact hc i j hij (Fin.ext e)
  · rintro ⟨f, hf⟩
    refine ⟨fun i => if h : f i < 3 then ⟨f i, h⟩ else 0, fun i j hij => ?_⟩
    rcases hf i j hij with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · simp only [h1, h2, dite_true, ne_eq, Fin.mk.injEq]; exact h3
    · simp only [h1, h2, dite_true, ne_eq, Fin.mk.injEq]; exact fun e => h3 e.symm

end Pnp.Karp.GraphHom
