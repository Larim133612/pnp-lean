import Pnp.Karp.RPP
import Pnp.Karp.DHamProg

/-!
# The printed RURAL POSTMAN instance `rp_T w`

The reduction program prints `rp_T w` rather than `RPPI w`: the same budget row and the same
`2N × 2N` matrix except on the diagonal of the gadget blocks, where the entries `(2u, 2u)` and
`(2u+1, 2u+1)` are `pos` instead of `zero` (so every entry `(a, b)` only depends on
`(a / 2, b / 2)`, and every row and column is printed twice).  Diagonal entries are irrelevant
for `isEdge` and `isReq`, so `RPPLang (rp_T w) ↔ RPPLang (RPPI w)` (`rp_T_iff`).
-/

namespace Pnp.Karp.RPP

open Pnp.CookLevin SatSym Pnp.Karp.Ham

/-- The entry `(u, v)` (`u`, `v` vertices of `w`) of a gadget block. -/
def rp_s (rows : List (List SatSym)) (u v : ℕ) : SatSym :=
  if v = u then pos else if dp_e rows u v then neg else zero

/-- One printed row of gadget `u`: every entry twice. -/
def rp_rowL (rows : List (List SatSym)) (n u : ℕ) : List SatSym :=
  (List.range n).flatMap fun v => [rp_s rows u v, rp_s rows u v]

/-- The budget row. -/
def rp_bud (n : ℕ) : List SatSym := if 3 ≤ n then List.replicate (2 * n) zero else []

/-- The printed instance. -/
def rp_T (w : List SatSym) : List SatSym :=
  (rp_bud (clauses w).length :: (List.range (clauses w).length).flatMap
    (fun u => [rp_rowL (clauses w) (clauses w).length u,
      rp_rowL (clauses w) (clauses w).length u])).flatMap (· ++ [sep])

theorem rp_dbl {α : Type} (f : ℕ → α) : ∀ n : ℕ,
    (List.range n).flatMap (fun u => [f u, f u]) = (List.range (2 * n)).map (fun a => f (a / 2))
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, rp_dbl f n, show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
      List.range_succ, List.range_succ, List.map_append, List.map_append, List.append_assoc]
    simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
      List.append_nil, List.cons_append, List.nil_append]
    rw [show 2 * n / 2 = n by omega, show (2 * n + 1) / 2 = n by omega]

theorem rp_getD_map {α : Type} (g : ℕ → α) (n b : ℕ) (d : α) :
    ((List.range n).map g).getD b d = if b < n then g b else d := by
  by_cases h : b < n
  · simp [List.getD_eq_getElem?_getD, h]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; simp [h]

theorem rp_ent_map (f : ℕ → List SatSym) (n a b : ℕ) :
    ent ((List.range n).map f) a b = if a < n then (f a).getD b zero else zero := by
  unfold ent; rw [rp_getD_map]; split_ifs <;> simp

theorem rp_e_iff (w : List SatSym) (u v : ℕ) :
    dp_e (clauses w) u v = true ↔ (Ham.ent w u v = pos ∨ Ham.ent w v u = pos) := by
  have h := dp_sym_e w u v
  cases hb : dp_e (clauses w) u v <;> simp only [dp_sym, hb] at h <;> split_ifs at h with h' <;>
    simp_all

theorem rp_s_ne (rows : List (List SatSym)) (u v : ℕ) : rp_s rows u v ≠ sep := by
  unfold rp_s; split_ifs <;> decide

theorem rp_bud_ne (n : ℕ) : sep ∉ rp_bud n := by
  unfold rp_bud; split_ifs <;> simp [List.mem_replicate]

theorem rp_rowL_ne (rows : List (List SatSym)) (n u : ℕ) : sep ∉ rp_rowL rows n u := by
  simp only [rp_rowL, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false, not_exists,
    not_and]
  intro v _ h; rcases h with h | h <;> exact rp_s_ne rows u v h.symm

/-- The matrix of `rp_T w`. -/
theorem rp_clauses_T (w : List SatSym) :
    clauses (rp_T w) = rp_bud (clauses w).length :: (List.range (2 * (clauses w).length)).map
      (fun a => (List.range (2 * (clauses w).length)).map
        (fun b => rp_s (clauses w) (a / 2) (b / 2))) := by
  rw [rp_T, Pnp.Karp.Clique.clauses_flatMap]
  · rw [rp_dbl]; congr 1; congr 1; funext a; unfold rp_rowL; rw [rp_dbl]
  · intro c hc
    simp only [List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_nil_iff,
      or_false] at hc
    rcases hc with rfl | ⟨u, _, rfl | rfl⟩
    · exact rp_bud_ne _
    · exact rp_rowL_ne _ _ _
    · exact rp_rowL_ne _ _ _

theorem rp_clauses_I (w : List SatSym) :
    clauses (RPPI w) = rp_bud (clauses w).length ::
      (List.range (2 * (clauses w).length)).map (rRow w) := by
  rw [RPPI, Pnp.Karp.Clique.clauses_flatMap]
  · rfl
  · intro c hc
    simp only [List.mem_cons, List.mem_map, List.mem_range] at hc
    rcases hc with rfl | ⟨a, _, rfl⟩
    · split_ifs <;> simp [List.mem_replicate]
    · simp only [rRow, List.mem_map, List.mem_range, not_exists, not_and]
      intro b _ h; split_ifs at h

theorem rp_ent_eq (w : List SatSym) (a b : ℕ) (hab : a ≠ b) :
    (ent ((List.range (2 * (clauses w).length)).map
      (fun a => (List.range (2 * (clauses w).length)).map
        (fun b => rp_s (clauses w) (a / 2) (b / 2)))) a b = pos ↔
      ent ((List.range (2 * (clauses w).length)).map (rRow w)) a b = pos) ∧
    (ent ((List.range (2 * (clauses w).length)).map
      (fun a => (List.range (2 * (clauses w).length)).map
        (fun b => rp_s (clauses w) (a / 2) (b / 2)))) a b = neg ↔
      ent ((List.range (2 * (clauses w).length)).map (rRow w)) a b = neg) := by
  rw [rp_ent_map, rp_ent_map]
  simp only [rRow, rp_getD_map]
  by_cases ha : a < 2 * (clauses w).length
  · by_cases hb : b < 2 * (clauses w).length
    · simp only [ha, hb, if_true, rp_s]
      by_cases hq : a / 2 = b / 2
      · simp [hq, hab]
      · have hq' : ¬ b / 2 = a / 2 := fun e => hq e.symm
        simp only [hq, hq', if_false, ← rp_e_iff]
        cases dp_e (clauses w) (a / 2) (b / 2) <;> simp
    · simp [ha, hb]
  · simp [ha]

theorem rp_isEdge_eq (w : List SatSym) :
    isEdge ((List.range (2 * (clauses w).length)).map
      (fun a => (List.range (2 * (clauses w).length)).map
        (fun b => rp_s (clauses w) (a / 2) (b / 2)))) =
      isEdge ((List.range (2 * (clauses w).length)).map (rRow w)) := by
  funext a b; apply propext; unfold isEdge
  by_cases hab : a = b
  · simp [hab]
  · have h1 := rp_ent_eq w a b hab
    have h2 := rp_ent_eq w b a (Ne.symm hab)
    rw [h1.1, h1.2, h2.1, h2.2]

theorem rp_isReq_eq (w : List SatSym) :
    isReq ((List.range (2 * (clauses w).length)).map
      (fun a => (List.range (2 * (clauses w).length)).map
        (fun b => rp_s (clauses w) (a / 2) (b / 2)))) =
      isReq ((List.range (2 * (clauses w).length)).map (rRow w)) := by
  funext a b; apply propext; unfold isReq
  by_cases hab : a = b
  · simp [hab]
  · rw [(rp_ent_eq w a b hab).1, (rp_ent_eq w b a (Ne.symm hab)).1]

theorem rp_T_iff (w : List SatSym) : RPPLang (rp_T w) ↔ RPPLang (RPPI w) := by
  unfold RPPLang
  rw [rp_clauses_T, rp_clauses_I]
  simp only [List.length_map, List.length_range]
  rw [rp_isEdge_eq, rp_isReq_eq]

end Pnp.Karp.RPP
