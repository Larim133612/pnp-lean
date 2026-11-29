import Pnp.Karp.PartIso

/-!
# PARTITION INTO ISOMORPHIC SUBGRAPHS: correctness of the reduction from PARTITION INTO TRIANGLES

`pt_iff_pi`: `PTLang w ↔ PILang (PII w)`.  The rows of `PII w` are `[zero, zero, zero]`, the
three rows of `K₃` and the rows of `w` (`pix_clauses`), so `h = 3`, `H = K₃` and `G` is the
graph of `w`.

* `→`: the position of a vertex `i` in its class is its rank
  `((List.range i).filter (c · = c i)).length`, which is `< 3` and injective on classes;
* `←`: two distinct vertices of a class have distinct positions `< 3`, adjacent in `K₃`.
-/

namespace Pnp.Karp.PartIso

open Pnp.CookLevin SatSym Pnp.Karp.PartTri

theorem pix_clauses (w : List SatSym) :
    clauses (PII w) = [zero, zero, zero] :: k3Rows ++ clauses w := by
  have e : PII w = [zero, zero, zero] ++ sep :: ([zero, pos, pos] ++ sep ::
      ([pos, zero, pos] ++ sep :: ([pos, pos, zero] ++ sep :: w))) := by
    simp [PII, k3W, k3Rows]
  rw [e, clauses, Pnp.Karp.Clique.clausesAux_app _ _ _ (by simp),
    Pnp.Karp.Clique.clausesAux_app _ _ _ (by simp),
    Pnp.Karp.Clique.clausesAux_app _ _ _ (by simp),
    Pnp.Karp.Clique.clausesAux_app _ _ _ (by simp)]
  rfl

theorem pix_ent_k3 (a b : ℕ) : ent k3Rows a b = pos ↔ a < 3 ∧ b < 3 ∧ a ≠ b := by
  unfold ent
  rcases Nat.lt_or_ge a 3 with ha | ha
  · rcases Nat.lt_or_ge b 3 with hb | hb
    · interval_cases a <;> interval_cases b <;> simp [k3Rows]
    · have hb' : ∀ r : List SatSym, r.length = 3 → r.getD b zero = zero := fun r hr => by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show r.length ≤ b by omega)]
      have : (k3Rows.getD a []).length = 3 := by interval_cases a <;> rfl
      rw [hb' _ this]; simp; omega
  · simp [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (show k3Rows.length ≤ a by simp [k3Rows]; omega)]
    omega

theorem pix_adj_k3 (a b : ℕ) : Adj k3Rows a b ↔ a < 3 ∧ b < 3 ∧ a ≠ b := by
  unfold Adj
  rw [pix_ent_k3, pix_ent_k3]
  constructor
  · rintro (h | h)
    · exact h
    · exact ⟨h.2.1, h.1, Ne.symm h.2.2⟩
  · exact Or.inl

theorem pix_rank_succ (c : ℕ → ℕ) (i : ℕ) :
    ((List.range (i + 1)).filter (fun j => c j = c i)).length =
      ((List.range i).filter (fun j => c j = c i)).length + 1 := by
  rw [List.range_succ, List.filter_append]
  simp

theorem pix_rank_mono (c : ℕ → ℕ) (t : ℕ) {m k : ℕ} (h : m ≤ k) :
    ((List.range m).filter (fun j => c j = t)).length ≤
      ((List.range k).filter (fun j => c j = t)).length :=
  ((List.range_sublist.2 h).filter _).length_le

theorem pt_iff_pi (w : List SatSym) : PTLang w ↔ PILang (PII w) := by
  classical
  unfold PTLang PILang
  rw [pix_clauses]
  have hl : k3Rows.length = 3 := rfl
  have hd : (k3Rows ++ clauses w).drop 3 = clauses w := List.drop_left' hl
  have ht : (k3Rows ++ clauses w).take 3 = k3Rows := List.take_left' hl
  have e3 : [zero, zero, zero].length = 3 := rfl
  show _ ↔ ∃ c g : ℕ → ℕ, _
  simp only [List.append_eq, e3, hd, ht]
  set n := (clauses w).length
  constructor
  · rintro ⟨c, hcnt, hadj⟩
    refine ⟨c, fun i => ((List.range i).filter (fun j => c j = c i)).length, hcnt, ?_, ?_, ?_⟩
    · intro i hi
      have h1 := pix_rank_succ c i
      have h2 := pix_rank_mono c (c i) (show i + 1 ≤ n by omega)
      have h3 := hcnt i hi
      beta_reduce; omega
    · intro i hi j hj hne hc
      have key : ∀ a b, a < b → c a = c b →
          ((List.range a).filter (fun j => c j = c a)).length <
            ((List.range b).filter (fun j => c j = c b)).length := by
        intro a b hab hcab
        have h1 := pix_rank_succ c a
        have h2 := pix_rank_mono c (c a) (show a + 1 ≤ b by omega)
        rw [hcab] at h1 h2 ⊢

        omega
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact (key i j h hc).ne
      · exact (key j i h hc.symm).ne'
    · intro i hi j hj hne hc _
      exact hadj i hi j hj hne hc
  · rintro ⟨c, g, hcnt, hg, hinj, hadj⟩
    refine ⟨c, hcnt, fun i hi j hj hne hc => hadj i hi j hj hne hc ?_⟩
    exact (pix_adj_k3 _ _).2 ⟨hg i hi, hg j hj, hinj i hi j hj hne hc⟩

end Pnp.Karp.PartIso
