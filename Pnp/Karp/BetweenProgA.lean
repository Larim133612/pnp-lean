import Pnp.Karp.Between
import Pnp.Karp.NAEProg
import Pnp.Karp.SubIsoProg

/-!
# BETWEENNESS program, part 1: the printed word

The program of `Pnp/Karp/BetweenProg.lean` prints `btT x` as a stream:

* the header `zero^(nB x) sep`;
* for each `j < NV x` the triple `(1 + 2j, 0, 2 + 2j)` (`btp_rowW`);
* for each clause `c` (clause element `d`) the triples of `clT c d`, printed while scanning `c`
  once: a literal at position `j` prints its element `zero^(1 + 2j)` (`pos`) or `zero^(2 + 2j)`
  (`neg`) followed by the tail `btp_tl κ d t` (`κ` the number of literals, `t` the index of the
  literal), or the constant word `btp_oth d` when `κ ∉ {2, 3}`.

This file: these words and `btp_btT : btT x = Z (nB x) ++ sep :: rows ++ clauses`.
-/

namespace Pnp.Karp.Between

open Pnp.CookLevin SatSym Pnp.Karp.Ham Pnp.Karp.Clique

/-- `n` zeros. -/
abbrev btp_Z (n : ℕ) : List SatSym := List.replicate n zero

/-- The printed word of a triple. -/
def btp_tW (t : ℕ × ℕ × ℕ) : List SatSym :=
  btp_Z t.1 ++ sep :: btp_Z t.2.1 ++ sep :: btp_Z t.2.2 ++ [sep]

theorem btp_tRows (t : ℕ × ℕ × ℕ) : (tRows t).flatMap (· ++ [sep]) = btp_tW t := by
  simp [tRows, btp_tW]

/-- The literal elements of a clause read from position `j` on. -/
def btp_lits : ℕ → List SatSym → List ℕ
  | _, [] => []
  | j, zero :: r => btp_lits (j + 1) r
  | j, s :: r => (if s = pos then 1 + 2 * j else 2 + 2 * j) :: btp_lits (j + 1) r

/-- The number of non-`zero` symbols. -/
def btp_cnt : List SatSym → ℕ
  | [] => 0
  | zero :: r => btp_cnt r
  | _ :: r => btp_cnt r + 1

theorem btp_len_lits : ∀ (c : List SatSym) (j : ℕ), (btp_lits j c).length = btp_cnt c
  | [], _ => rfl
  | zero :: r, j => by simp [btp_lits, btp_cnt, btp_len_lits r]
  | pos :: r, j => by simp [btp_lits, btp_cnt, btp_len_lits r]
  | neg :: r, j => by simp [btp_lits, btp_cnt, btp_len_lits r]
  | sep :: r, j => by simp [btp_lits, btp_cnt, btp_len_lits r]

theorem btp_lits_eq_aux : ∀ (c : List SatSym) (j : ℕ),
    ((List.range c.length).filter fun i => c.getD i zero ≠ zero).map
      (fun i => if c.getD i zero = pos then 1 + 2 * (i + j) else 2 + 2 * (i + j)) = btp_lits j c
  | [], _ => rfl
  | s :: r, j => by
    have ih := btp_lits_eq_aux r (j + 1)
    have e1 : ((List.range r.length).filter ((fun i => (s :: r).getD i zero ≠ zero) ∘ Nat.succ))
        = (List.range r.length).filter fun i => r.getD i zero ≠ zero := by
      congr 1
    have e2 : ∀ l : List ℕ, ((l.map Nat.succ).map
        (fun i => if (s :: r).getD i zero = pos then 1 + 2 * (i + j) else 2 + 2 * (i + j))) =
        l.map (fun i => if r.getD i zero = pos then 1 + 2 * (i + (j + 1))
          else 2 + 2 * (i + (j + 1))) := by
      intro l; rw [List.map_map]; congr 1; funext i
      simp only [Function.comp, List.getD_cons_succ]
      congr 1 <;> omega
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map, e1]
    cases s <;> simp only [List.getD_cons_zero] <;>
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, decide_true, decide_false,
        not_true_eq_false, if_true, if_false, Bool.false_eq_true, List.map_cons, e2, ih, btp_lits] <;> simp

theorem btp_lits_eq (c : List SatSym) : lits c = btp_lits 0 c := by
  rw [← btp_lits_eq_aux c 0]; rfl

/-! ## Clause words -/

/-- The tail printed after literal `t` of a clause with `κ` literals and clause element `d`. -/
def btp_tl (κ d t : ℕ) : List SatSym :=
  if κ = 3 then (if t = 0 then sep :: btp_Z d ++ [sep] else if t = 1 then
    sep :: btp_Z d ++ [sep, sep] else if t = 2 then [sep] else [])
  else if κ = 2 then (if t = 0 then [sep, sep] else if t = 1 then [sep] else []) else []

/-- The word printed for the literals `ls` (from literal index `t` on). -/
def btp_tF (κ d : ℕ) : ℕ → List ℕ → List SatSym
  | _, [] => []
  | t, l :: ls => btp_Z l ++ btp_tl κ d t ++ btp_tF κ d (t + 1) ls

/-- The word of a clause without two or three literals. -/
def btp_oth (d : ℕ) : List SatSym :=
  sep :: btp_Z d ++ sep :: zero :: sep :: btp_Z d ++ [sep, sep, zero, sep]

/-- The word printed for clause `c` with clause element `d`. -/
def btp_clO (c : List SatSym) (d : ℕ) : List SatSym :=
  if btp_cnt c = 2 then btp_tF 2 d 0 (btp_lits 0 c)
  else if btp_cnt c = 3 then btp_tF 3 d 0 (btp_lits 0 c) else btp_oth d

theorem btp_clO_eq (c : List SatSym) (d : ℕ) : btp_clO c d = (clT c d).flatMap btp_tW := by
  unfold btp_clO clT
  rw [btp_lits_eq, ← btp_len_lits c 0]
  rcases btp_lits 0 c with _ | ⟨a, _ | ⟨b, _ | ⟨e, _ | ⟨f, r⟩⟩⟩⟩ <;>
    simp [btp_tF, btp_tl, btp_tW, btp_oth]

/-- The words of the clauses `cs`, the first one with clause element `d`. -/
def btp_cls : ℕ → List (List SatSym) → List SatSym
  | _, [] => []
  | d, c :: cs => btp_clO c d ++ btp_cls (d + 1) cs

theorem btp_cls_eq : ∀ (cs : List (List SatSym)) (d : ℕ), btp_cls d cs =
    (List.range cs.length).flatMap fun k => (clT (cs.getD k []) (d + k)).flatMap btp_tW
  | [], _ => rfl
  | c :: cs, d => by
    rw [btp_cls, btp_cls_eq cs (d + 1), List.length_cons, List.range_succ_eq_map,
      List.flatMap_cons, List.flatMap_map, btp_clO_eq]
    simp only [List.getD_cons_zero, Nat.add_zero, Nat.succ_eq_add_one, List.getD_cons_succ]
    congr 2; funext k; congr 2; omega

/-- The word of the variable triple `(x_j, p, ¬x_j)`. -/
def btp_rowW (j : ℕ) : List SatSym := btp_Z (1 + 2 * j) ++ [sep, sep] ++ btp_Z (2 + 2 * j) ++ [sep]

theorem btp_btT (x : List SatSym) : btT x = btp_Z (3 + 2 * (trunc x).length + mC x) ++ sep ::
    ((List.range' 0 ((trunc x).length + 1)).flatMap btp_rowW ++
      btp_cls (3 + 2 * (trunc x).length) (clauses x)) := by
  unfold btT
  have e1 : ((trips x).flatMap tRows).flatMap (· ++ [sep]) = (trips x).flatMap btp_tW := by
    rw [List.flatMap_assoc]; simp only [btp_tRows]
  rw [List.flatMap_cons, e1, trips, List.flatMap_append, List.flatMap_map, List.flatMap_assoc,
    btp_cls_eq, ← List.range_eq_range']
  have e2 : ∀ j, btp_tW (1 + 2 * j, 0, 2 + 2 * j) = btp_rowW j := fun j => by
    simp [btp_tW, btp_rowW]
  simp only [e2, nB, NV, mC, List.cons_append, List.append_assoc]
  have e3 : 1 + 2 * ((trunc x).length + 1) + (clauses x).length =
      3 + 2 * (trunc x).length + (clauses x).length := by omega
  have e4 : ∀ k, 1 + 2 * ((trunc x).length + 1) + k = 3 + 2 * (trunc x).length + k := by omega
  simp only [e3, e4, List.nil_append]

end Pnp.Karp.Between
