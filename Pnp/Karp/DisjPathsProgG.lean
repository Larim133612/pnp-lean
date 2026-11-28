import Pnp.Karp.DisjPathsProgF

/-!
# The DISJOINT CONNECTING PATHS reduction program, part 7: list lemmas for the rows
-/

namespace Pnp.Karp.DisjPaths

open Pnp.CookLevin SatSym Pnp.Karp.Longest Pnp.Karp.Ham

theorem dpp_map_range2 {β : Type} (f : ℕ → β) : ∀ n : ℕ,
    (List.range (2 * n)).map f = (List.range n).flatMap fun j => [f (2 * j), f (2 * j + 1)]
  | 0 => rfl
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, List.range_succ, List.range_succ,
      List.range_succ, List.map_append, List.map_append, dpp_map_range2 f n, List.flatMap_append]
    simp

theorem dpp_map_range3 {β : Type} (f : ℕ → β) : ∀ n : ℕ,
    (List.range (3 * n)).map f =
      (List.range n).flatMap fun j => [f (3 * j), f (3 * j + 1), f (3 * j + 2)]
  | 0 => rfl
  | n + 1 => by
    rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring, List.range_succ, List.range_succ,
      List.range_succ, List.range_succ, List.map_append, List.map_append, List.map_append,
      dpp_map_range3 f n, List.flatMap_append]
    simp

theorem dpp_flatMap_range_mul {β : Type} (g : ℕ → List β) (n : ℕ) : ∀ m : ℕ,
    (List.range (m * n)).flatMap g =
      (List.range m).flatMap fun k => (List.range n).flatMap fun j => g (k * n + j)
  | 0 => by simp
  | m + 1 => by
    rw [show (m + 1) * n = m * n + n by ring, List.range_add, List.flatMap_append,
      dpp_flatMap_range_mul g n m, List.range_succ, List.flatMap_append, List.flatMap_map]
    simp

/-- The split of a row into the variable terminals, the clause terminals and the occurrence
vertices. -/
theorem dpp_split {β : Type} (f : ℕ → β) (L M : ℕ) :
    (List.range (2 * L + 2 * M + 3 * (M * L))).map f =
      (List.range L).flatMap (fun j => [f (2 * j), f (2 * j + 1)]) ++
      (List.range M).flatMap (fun k => [f (2 * L + 2 * k), f (2 * L + 2 * k + 1)]) ++
      (List.range M).flatMap (fun k => (List.range L).flatMap fun j =>
        [f (ob L M k j), f (ob L M k j + 1), f (ob L M k j + 2)]) := by
  rw [show 2 * L + 2 * M + 3 * (M * L) = 2 * L + (2 * M + 3 * (M * L)) by ring, List.range_add,
    List.map_append, dpp_map_range2, List.range_add, List.map_map, List.map_append, List.map_map,
    dpp_map_range2, dpp_map_range3, dpp_flatMap_range_mul, List.append_assoc]
  congr 2
  refine List.flatMap_congr fun k _ => List.flatMap_congr fun j _ => ?_
  simp only [Function.comp_apply, ob]
  congr 1 <;> [skip; congr 1 <;> [skip; congr 1]] <;> congr 1 <;> ring

theorem dpp_const_rep (l : List SatSym) (a : SatSym) (hl : l = List.replicate l.length a) :
    ∀ n (g : ℕ → List SatSym), (∀ j < n, g j = l) →
      (List.range n).flatMap g = List.replicate (n * l.length) a
  | 0, _, _ => by simp
  | n + 1, g, hg => by
    rw [List.range_succ, List.flatMap_append, dpp_const_rep l a hl n g (fun j hj => hg j (by omega)),
      List.flatMap_singleton, hg n (by omega), Nat.add_one_mul, List.replicate_add, ← hl]

theorem dpp_zz (n : ℕ) (g : ℕ → List SatSym) (hg : ∀ j < n, g j = [zero, zero]) :
    (List.range n).flatMap g = List.replicate (2 * n) zero := by
  rw [dpp_const_rep [zero, zero] zero rfl n g hg, Nat.mul_comm]; rfl

theorem dpp_onehot (n J : ℕ) (hJ : J < n) (X : List SatSym) (g : ℕ → List SatSym)
    (hg : ∀ j < n, g j = if j = J then X else [zero, zero]) :
    (List.range n).flatMap g =
      List.replicate (2 * J) zero ++ X ++ List.replicate (2 * (n - 1 - J)) zero := by
  rw [show n = J + (1 + (n - 1 - J)) by omega, List.range_add, List.range_add, List.flatMap_append,
    List.map_append, List.flatMap_append, dpp_zz J g (fun j hj => by rw [hg j (by omega), if_neg (by omega)])]
  simp only [List.range_one, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.map_map, List.flatMap_map, Nat.add_zero]
  rw [hg J (by omega), if_pos rfl, List.append_assoc]
  congr 2
  rw [dpp_zz _ _ (fun j hj => by
    simp only [Function.comp_apply]; rw [hg _ (by omega), if_neg (by omega)])]
  congr 2; omega

theorem dpp_zzz (M L : ℕ) (g : ℕ → ℕ → List SatSym)
    (hg : ∀ k < M, ∀ j < L, g k j = [zero, zero, zero]) :
    (List.range M).flatMap (fun k => (List.range L).flatMap (g k)) =
      List.replicate (M * (3 * L)) zero := by
  have := dpp_const_rep (List.replicate (3 * L) zero) zero (by simp) M
    (fun k => (List.range L).flatMap (g k))
    (fun k hk => by
      rw [dpp_const_rep [zero, zero, zero] zero rfl L (g k) (hg k hk)]
      simp [Nat.mul_comm])
  rw [this]; simp

/-! ## The printed occurrence parts in range form -/

theorem dpp_obP_eq (P : ℕ → Bool → SatSym → List SatSym) (L J : ℕ) :
    ∀ (cs : List (List SatSym)) (κ : ℕ), dpp_obP P L J κ cs =
      (List.range cs.length).flatMap fun k' => (List.range L).flatMap fun j' =>
        P (dpp_cl (κ - k')) (decide (j' = J)) ((cs.getD k' []).getD j' zero)
  | [], _ => rfl
  | c :: cs, κ => by
    rw [dpp_obP, dpp_obP_eq P L J cs (κ - 1), List.length_cons, List.range_succ_eq_map,
      List.flatMap_cons, List.flatMap_map]
    simp only [Nat.sub_zero, List.getD_cons_zero, dpp_blk, Nat.succ_eq_add_one,
      List.getD_cons_succ, Nat.sub_sub, Nat.add_comm 1]

theorem dpp_itO_aux (L : ℕ) (cs : List (List SatSym)) : ∀ (r : List (List SatSym)) (m : ℕ),
    cs.drop m = r →
    dpp_itO L cs m r = (List.range' m r.length).flatMap fun k =>
      dpp_oCl L k (cs.length - 1 - k) (cs.getD k []) cs
  | [], m, _ => rfl
  | c :: r, m, h => by
    have hm : cs[m]? = some c := by
      have := congrArg (fun l : List (List SatSym) => l[0]?) h
      simpa using this
    have hd : cs.drop (m + 1) = r := by rw [← List.drop_drop, h]; rfl
    have hl : r.length = cs.length - 1 - m := by
      have := congrArg List.length hd; simp at this; omega
    rw [dpp_itO, List.length_cons, List.range'_succ, List.flatMap_cons, dpp_itO_aux L cs r (m + 1) hd]
    simp only [List.getD_eq_getElem?_getD, hm, Option.getD_some, hl]

theorem dpp_itO_eq (L : ℕ) (cs : List (List SatSym)) :
    dpp_itO L cs 0 cs = (List.range cs.length).flatMap fun k =>
      dpp_oCl L k (cs.length - 1 - k) (cs.getD k []) cs := by
  rw [List.range_eq_range']; exact dpp_itO_aux L cs cs 0 rfl

end Pnp.Karp.DisjPaths
