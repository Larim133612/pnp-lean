import Pnp.Karp.BalBip
import Pnp.Karp.CliqueProg

/-!
# BALANCED COMPLETE BIPARTITE SUBGRAPH program, part 1: the printed word

The program of `Pnp/Karp/BalBipProg.lean` reads the matrix rows as a stream: it never looks at
the transposed entry `(j, i)`.  Its output `bcp_T x` (defined for every word) is therefore
`bcT x` only when the matrix is symmetric with rows of full length and `k ≤ n`; this holds for
the CLIQUE graphs `G w` (`bcp_T_G : bcp_T (G w) = bcT (G w)`).

* `bcp_scan a b f r`: the printed entries of one input row `r` (column `j` is masked when
  `j < a`, when the row flag `f` is set, or when `b = j + 1`);
* `bcp_out u i rs`: the printed entries of the rows `rs`, the first one with index `i`, for the
  left vertex `u` (`a = i + 1`, `b = u + 1`, `f = (i = u)`);
* `bcp_T`: header `zero^K sep`, then the `K + k` left rows `bcp_out u 0 rows ++ pos^Q ++ [sep]`,
  with `c = k (k - 1) / 2`, `Q = n - k - c`, `K = c + Q`.
-/

namespace Pnp.Karp.BalBip

open Pnp.CookLevin SatSym Pnp.Karp.Clique

/-- The printed symbol of an unmasked entry. -/
def bcp_sv (s : SatSym) : SatSym := if s = pos then pos else zero

/-- The printed entries of one input row (see the module docstring). -/
def bcp_scan : ℕ → ℕ → Bool → List SatSym → List SatSym
  | _, _, _, [] => []
  | a, b, f, s :: r =>
      (if 0 < a ∨ f = true ∨ b = 1 then zero else bcp_sv s) :: bcp_scan (a - 1) (b - 1) f r

/-- The printed entries of the rows `rs` (first index `i`) for the left vertex `u`. -/
def bcp_out (u : ℕ) : ℕ → List (List SatSym) → List SatSym
  | _, [] => []
  | i, r :: rs => bcp_scan (i + 1) (u + 1) (decide (i = u)) r ++ bcp_out u (i + 1) rs

/-- `k (k - 1) / 2`. -/
def bcp_c (k : ℕ) : ℕ := k * (k - 1) / 2

/-- The word printed by the program. -/
def bcp_T (x : List SatSym) : List SatSym :=
  match clauses x with
  | [] => []
  | kr :: rows =>
      List.replicate (bcp_c kr.length + (rows.length - kr.length - bcp_c kr.length)) zero ++
        [sep] ++ (List.range (bcp_c kr.length + (rows.length - kr.length - bcp_c kr.length) +
          kr.length)).flatMap (fun u => bcp_out u 0 rows ++
            List.replicate (rows.length - kr.length - bcp_c kr.length) pos ++ [sep])

/-! ## Closed forms -/

theorem bcp_scan_eq (f : Bool) : ∀ (r : List SatSym) (a b : ℕ),
    bcp_scan a b f r = (List.range r.length).map
      (fun j => if j < a ∨ f = true ∨ b = j + 1 then zero else bcp_sv (r.getD j zero))
  | [], _, _ => rfl
  | s :: r, a, b => by
    rw [bcp_scan, bcp_scan_eq f r, List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.map_map]
    congr 1
    refine List.map_congr_left (fun j _ => ?_)
    simp only [Function.comp_apply, List.getD_cons_succ]
    refine if_congr ?_ rfl rfl
    rcases f with _ | _
    · simp only [Bool.false_eq_true, false_or]; omega
    · simp

theorem bcp_out_eq (u : ℕ) : ∀ (rs : List (List SatSym)) (i : ℕ),
    bcp_out u i rs = (List.range rs.length).flatMap
      (fun t => bcp_scan (i + t + 1) (u + 1) (decide (i + t = u)) (rs.getD t []))
  | [], _ => rfl
  | r :: rs, i => by
    rw [bcp_out, bcp_out_eq u rs (i + 1), List.length_cons, List.range_succ_eq_map,
      List.flatMap_cons, List.flatMap_map]
    simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ]
    congr 1
    refine List.flatMap_congr (fun t _ => ?_)
    rw [show i + 1 + t = i + (t + 1) by omega]

/-! ## Agreement with `bcT` -/

theorem bcp_flatMap_len : ∀ L : List (List SatSym), L.length ≤ (L.flatMap (· ++ [sep])).length
  | [] => le_rfl
  | c :: L => by
    have := bcp_flatMap_len L
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem bcp_row_eq (rows : List (List SatSym)) (hlen : ∀ r ∈ rows, r.length = rows.length)
    (hsym : ∀ i j, (rows.getD i []).getD j zero = pos → (rows.getD j []).getD i zero = pos)
    (u t : ℕ) (ht : t < rows.length) :
    bcp_scan (0 + t + 1) (u + 1) (decide (0 + t = u)) (rows.getD t []) =
      (List.range rows.length).map (fun j =>
        if t < j ∧ edge rows t j ∧ u ≠ t ∧ u ≠ j then pos else zero) := by
  have hl : (rows.getD t []).length = rows.length := by
    apply hlen
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
    exact List.getElem_mem ht
  rw [bcp_scan_eq, hl]
  refine List.map_congr_left (fun j _ => ?_)
  have he : edge rows t j ↔ (rows.getD t []).getD j zero = pos :=
    ⟨fun h => h.1, fun h => ⟨h, hsym _ _ h⟩⟩
  by_cases h1 : j < 0 + t + 1 ∨ decide (0 + t = u) = true ∨ u + 1 = j + 1
  · rw [if_pos h1, if_neg]
    simp only [decide_eq_true_eq] at h1
    omega
  · rw [if_neg h1]
    simp only [decide_eq_true_eq, not_or] at h1
    unfold bcp_sv
    by_cases hp : (rows.getD t []).getD j zero = pos
    · rw [if_pos hp, if_pos ⟨by omega, he.2 hp, by omega, by omega⟩]
    · rw [if_neg hp, if_neg (fun h => hp (he.1 h.2.1))]

theorem bcp_T_eq (x : List SatSym) (kr : List SatSym) (rows : List (List SatSym))
    (h : clauses x = kr :: rows) (hlen : ∀ r ∈ rows, r.length = rows.length)
    (hsym : ∀ i j, (rows.getD i []).getD j zero = pos → (rows.getD j []).getD i zero = pos)
    (hk : kr.length ≤ rows.length) : bcp_T x = bcT x := by
  have hK : bcK rows.length kr.length =
      bcp_c kr.length + (rows.length - kr.length - bcp_c kr.length) := by
    unfold bcK bcp_c; rw [max_def]; split_ifs <;> omega
  rw [bcp_T, bcT, h]
  dsimp only
  rw [if_neg (by omega), BCW, List.flatMap_cons, List.flatMap_map, hK]
  rw [show rows.length + (bcp_c kr.length + (rows.length - kr.length - bcp_c kr.length) -
      (rows.length - kr.length)) = bcp_c kr.length +
      (rows.length - kr.length - bcp_c kr.length) + kr.length by unfold bcp_c; omega,
    show bcp_c kr.length + (rows.length - kr.length - bcp_c kr.length) -
      kr.length * (kr.length - 1) / 2 = rows.length - kr.length - bcp_c kr.length by
      unfold bcp_c; omega]
  congr 1
  refine List.flatMap_congr (fun u _ => ?_)
  rw [bcp_out_eq, bcRow]
  congr 2
  refine List.flatMap_congr (fun t ht => ?_)
  exact bcp_row_eq rows hlen hsym u t (List.mem_range.1 ht)

/-! ## The CLIQUE graphs -/

theorem bcp_adjB_comm (a b : SatSym × ℕ × ℕ) : adjB a b = adjB b a := by
  unfold adjB
  have e1 : (a.2.2 == b.2.2) = (b.2.2 == a.2.2) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact eq_comm
  rw [Bool.and_comm (isLit a.1), bne_comm (a := a.2.1), e1, bne_comm (a := a.1)]

theorem bcp_E_symm (A : List (SatSym × ℕ × ℕ)) (i j : ℕ) : E A i j → E A j i := by
  rcases i with _ | p <;> rcases j with _ | q <;> simp only [E] <;> intro h
  · exact h
  · exact h
  · exact h
  · obtain ⟨a, b, ha, hb, hab⟩ := h
    exact ⟨b, a, hb, ha, by rw [bcp_adjB_comm]; exact hab⟩

theorem bcp_T_G (w : List SatSym) : bcp_T (G w) = bcT (G w) := by
  refine bcp_T_eq (G w) (kRow w) (gRows w) (clauses_G w) ?_ ?_ ?_
  · intro r hr
    simp only [gRows, List.mem_cons, List.mem_map] at hr
    rcases hr with rfl | ⟨a, _, rfl⟩
    · simp [gRows, litRow]
    · simp [gRows, vRow]
  · intro i j hij
    rw [gRows, entry_iff] at hij ⊢
    exact bcp_E_symm _ _ _ hij
  · have h1 := bcp_flatMap_len (clauses w)
    simp only [kRow, gRows, List.length_replicate, List.length_cons, List.length_map, annW,
      length_ann]
    unfold trunc; omega

end Pnp.Karp.BalBip
