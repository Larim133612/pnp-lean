import Pnp.Karp.ConnVC
import Pnp.Karp.SteinerVer
import Pnp.Karp.IndDomVer

/-!
# CONNECTED VERTEX COVER ∈ NP: the loops of the verifier

The verifier (`Pnp/Karp/ConnVCVerB.lean`) reads the input `z = code w ++ [false, false] ++ y`,
splits the certificate `y` into its even bits `Q = cvv_ev y` (the complement of the cover, for
the VERTEX COVER verifier `verCmdI true`) and its odd bits `L = cvv_od y` (a vertex list for the
STEINER TREE verifier `stv_ver`), and builds the two inputs of the subroutine calls.

* `cvv_ex_pL`: the parse loop (stack `0` → stack `1`, the reversed code of `(dec z).1`);
* `cvv_ex_sL`: even / odd bits (stack `0` → stacks `2`, `3`);
* `cvv_ex_dB`: drop the first symbol code of stack `5` unless it is `sep`;
* `cvv_ex_hL`: copy the symbol codes of stack `5` through the first `sep` onto stack `9`;
* `cvv_ex_tL`: the terminal row (`true ↦ zero`, `false ↦ pos`) of stack `4` onto stack `9`;
* `cvv_ex_aL`: one `pos` code onto stack `9` per bit of stack `6`.
-/

namespace Pnp.Karp.ConnVC

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique

/-! ## Pure functions -/

/-- The bits at even positions. -/
def cvv_ev : Str → Str
  | [] => []
  | [a] => [a]
  | a :: _ :: r => a :: cvv_ev r

/-- The bits at odd positions. -/
def cvv_od : Str → Str
  | [] => []
  | [_] => []
  | _ :: b :: r => b :: cvv_od r

/-- The terminal symbol of a bit of `Q` (`true`: not in the cover). -/
def cvv_f (b : Bool) : SatSym := if b then zero else pos

/-- Drop the first symbol unless it is `sep`. -/
def cvv_d1 : List SatSym → List SatSym
  | [] => []
  | sep :: w => sep :: w
  | _ :: w => w

/-- The symbols through the first `sep`. -/
def cvv_hd : List SatSym → List SatSym
  | [] => []
  | sep :: _ => [sep]
  | s :: w => s :: cvv_hd w

/-- The symbols after the first `sep`. -/
def cvv_tl : List SatSym → List SatSym
  | [] => []
  | sep :: w => w
  | _ :: w => cvv_tl w

theorem cvv_ev_length : ∀ y : Str, (cvv_ev y).length ≤ y.length
  | [] => le_rfl
  | [_] => le_rfl
  | _ :: _ :: r => by have := cvv_ev_length r; simp [cvv_ev]; omega

theorem cvv_od_length : ∀ y : Str, (cvv_od y).length ≤ y.length
  | [] => le_rfl
  | [_] => by simp [cvv_od]
  | _ :: _ :: r => by have := cvv_od_length r; simp [cvv_od]; omega

/-! ## The parse loop -/

def cvv_pB : Cmd :=
  .pop 0 .brk
    (.pop 0 .brk .brk (pushList 1 [true, false]))
    (.pop 0 .brk (pushList 1 [false, true])
      (.pop 0 .brk (pushList 1 [false, true, true]) (pushList 1 [true, true, true])))

theorem cvv_ex_push (k : ℕ) (s : Str) (σ : ℕ → Str) :
    ExecLe (pushList k s) σ (.norm (update σ k (s ++ σ k))) (s.length + 1) :=
  ExecLe.of (exec_pushList k s σ)

theorem cvv_ex_pL : ∀ (z : Str) (σ : ℕ → Str), σ 0 = z →
    ExecLe (.loop cvv_pB) σ
      (.norm (update (update σ 0 (dec z).2) 1 (((dec z).1.flatMap ec).reverse ++ σ 1)))
      (3 * z.length + 4)
  | [], σ, h => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil h (ExecLe.brk σ))).cast ?_ (by simp)
    rw [show dec [] = ([], []) from rfl]; simp only [List.flatMap_nil, List.reverse_nil, List.nil_append]; rw [← h, update_eq_self, update_eq_self]
  | [b], σ, h => by
    have e : ExecLe cvv_pB σ (.brk (update σ 0 [])) 3 := by
      cases b
      · exact ExecLe.pop_cons h (ExecLe.pop_nil (by simp) (ExecLe.brk _))
      · exact ExecLe.pop_cons h (ExecLe.pop_nil (by simp) (ExecLe.brk _))
    refine (ExecLe.loop_brk e).cast ?_ (by simp)
    cases b <;> simp [dec]
  | false :: false :: r, σ, h => by
    have e : ExecLe cvv_pB σ (.brk (update (update σ 0 (false :: r)) 0 r)) 3 :=
      ExecLe.pop_cons (b := false) (s := false :: r) h
        (ExecLe.pop_cons (b := false) (s := r) (by simp) (ExecLe.brk _))
    refine (ExecLe.loop_brk e).cast ?_ (by simp)
    simp [dec]
  | [true, true], σ, h => by
    have e : ExecLe cvv_pB σ (.brk (update (update σ 0 [true]) 0 [])) 4 :=
      ExecLe.pop_cons (b := true) (s := [true]) h (ExecLe.pop_cons (b := true) (s := [])
        (by simp) (ExecLe.pop_nil (by simp) (ExecLe.brk _)))
    refine (ExecLe.loop_brk e).cast ?_ (by simp)
    simp [dec]
  | false :: true :: r, σ, h => by
    set σ' := update (update (update σ 0 (true :: r)) 0 r) 1
      ([true, false] ++ update (update σ 0 (true :: r)) 0 r 1)
    have e : ExecLe cvv_pB σ (.norm σ') 5 :=
      ExecLe.pop_cons (b := false) (s := true :: r) h
        (ExecLe.pop_cons (b := true) (s := r) (by simp) (cvv_ex_push 1 _ _))
    have ih := cvv_ex_pL r σ' (by simp [σ'])
    refine (ExecLe.loop_norm e ih).cast ?_ (by simp; omega)
    simp only [σ', dec, List.flatMap_cons, ec, List.reverse_append, List.append_assoc]
    congr 1; funext j
    simp only [update_apply]
    split_ifs <;> simp_all
  | true :: false :: r, σ, h => by
    set σ' := update (update (update σ 0 (false :: r)) 0 r) 1
      ([false, true] ++ update (update σ 0 (false :: r)) 0 r 1)
    have e : ExecLe cvv_pB σ (.norm σ') 5 :=
      ExecLe.pop_cons (b := true) (s := false :: r) h
        (ExecLe.pop_cons (b := false) (s := r) (by simp) (cvv_ex_push 1 _ _))
    have ih := cvv_ex_pL r σ' (by simp [σ'])
    refine (ExecLe.loop_norm e ih).cast ?_ (by simp; omega)
    simp only [σ', dec, List.flatMap_cons, ec, List.reverse_append, List.append_assoc]
    congr 1; funext j
    simp only [update_apply]
    split_ifs <;> simp_all
  | true :: true :: false :: r, σ, h => by
    set σ' := update (update (update (update σ 0 (true :: false :: r)) 0 (false :: r)) 0 r) 1
      ([false, true, true] ++
        update (update (update σ 0 (true :: false :: r)) 0 (false :: r)) 0 r 1)
    have e : ExecLe cvv_pB σ (.norm σ') 7 :=
      ExecLe.pop_cons (b := true) (s := true :: false :: r) h
        (ExecLe.pop_cons (b := true) (s := false :: r) (by simp)
          (ExecLe.pop_cons (b := false) (s := r) (by simp) (cvv_ex_push 1 _ _)))
    have ih := cvv_ex_pL r σ' (by simp [σ'])
    refine (ExecLe.loop_norm e ih).cast ?_ (by simp; omega)
    simp only [σ', dec, List.flatMap_cons, ec, List.reverse_append, List.append_assoc]
    congr 1; funext j
    simp only [update_apply]
    split_ifs <;> simp_all
  | true :: true :: true :: r, σ, h => by
    set σ' := update (update (update (update σ 0 (true :: true :: r)) 0 (true :: r)) 0 r) 1
      ([true, true, true] ++
        update (update (update σ 0 (true :: true :: r)) 0 (true :: r)) 0 r 1)
    have e : ExecLe cvv_pB σ (.norm σ') 7 :=
      ExecLe.pop_cons (b := true) (s := true :: true :: r) h
        (ExecLe.pop_cons (b := true) (s := true :: r) (by simp)
          (ExecLe.pop_cons (b := true) (s := r) (by simp) (cvv_ex_push 1 _ _)))
    have ih := cvv_ex_pL r σ' (by simp [σ'])
    refine (ExecLe.loop_norm e ih).cast ?_ (by simp; omega)
    simp only [σ', dec, List.flatMap_cons, ec, List.reverse_append, List.append_assoc]
    congr 1; funext j
    simp only [update_apply]
    split_ifs <;> simp_all

/-! ## Even and odd bits -/

def cvv_sB : Cmd :=
  .pop 0 .brk
    (.seq (.push 2 false) (.pop 0 .brk (.push 3 false) (.push 3 true)))
    (.seq (.push 2 true) (.pop 0 .brk (.push 3 false) (.push 3 true)))

theorem cvv_ex_cb {k j : ℕ} {cn : Cmd} {σ : ℕ → Str} {b : Bool} {s : Str} (h : σ k = b :: s) :
    ExecLe (.pop k cn (.push j false) (.push j true)) σ
      (.norm (update (update σ k s) j (b :: update σ k s j))) 2 := by
  cases b
  · exact ExecLe.pop_cons h (ExecLe.push _ _ _)
  · exact ExecLe.pop_cons h (ExecLe.push _ _ _)

theorem cvv_ex_sL : ∀ (y : Str) (σ : ℕ → Str), σ 0 = y →
    ExecLe (.loop cvv_sB) σ (.norm (update (update (update σ 0 []) 2
      ((cvv_ev y).reverse ++ σ 2)) 3 ((cvv_od y).reverse ++ σ 3))) (3 * y.length + 2)
  | [], σ, h => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil h (ExecLe.brk σ))).cast ?_ (by simp)
    simp only [cvv_ev, cvv_od, List.reverse_nil, List.nil_append]
    rw [← h, update_eq_self, update_eq_self, update_eq_self]
  | [a], σ, h => by
    have e : ExecLe cvv_sB σ (.brk (update (update σ 0 []) 2 (a :: update σ 0 [] 2))) 4 := by
      cases a
      · exact ExecLe.pop_cons h ((ExecLe.push _ _ _).seq_norm
          (ExecLe.pop_nil (by simp) (ExecLe.brk _)))
      · exact ExecLe.pop_cons h ((ExecLe.push _ _ _).seq_norm
          (ExecLe.pop_nil (by simp) (ExecLe.brk _)))
    refine (ExecLe.loop_brk e).cast ?_ (by simp)
    simp only [cvv_ev, cvv_od, List.reverse_nil, List.nil_append, List.reverse_singleton,
      List.singleton_append]
    congr 1; funext j
    simp only [update_apply]
    split_ifs <;> simp_all
  | a :: b :: r, σ, h => by
    set σ1 := update (update σ 0 (b :: r)) 2 (a :: update σ 0 (b :: r) 2)
    set σ2 := update (update σ1 0 r) 3 (b :: update σ1 0 r 3)
    have e : ExecLe cvv_sB σ (.norm σ2) 4 := by
      have h2 : ExecLe (.pop 0 .brk (.push 3 false) (.push 3 true)) σ1 (.norm σ2) 2 :=
        cvv_ex_cb (by simp [σ1])
      cases a
      · exact ExecLe.pop_cons h ((ExecLe.push _ _ _).seq_norm h2)
      · exact ExecLe.pop_cons h ((ExecLe.push _ _ _).seq_norm h2)
    have ih := cvv_ex_sL r σ2 (by
      simp only [σ2]; rw [update_of_ne (by decide), update_self])
    refine (ExecLe.loop_norm e ih).cast ?_ (by simp; omega)
    simp only [σ2, σ1, cvv_ev, cvv_od, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    clear e ih σ2 σ1
    congr 1; funext j
    rcases (show j = 0 ∨ j = 2 ∨ j = 3 ∨ (j ≠ 0 ∧ j ≠ 2 ∧ j ≠ 3) by omega) with rfl | rfl | rfl | ⟨h0, h2, h3⟩
    all_goals simp [update_apply, *]

/-! ## Dropping the first symbol -/

def cvv_dB : Cmd :=
  .pop 5 .skip (.pop 5 .skip .skip (pushList 5 [false, true]))
    (.pop 5 .skip .skip (.pop 5 .skip .skip .skip))

theorem cvv_ex_dB (w : List SatSym) (σ : ℕ → Str) (h : σ 5 = w.flatMap ec) :
    ExecLe cvv_dB σ (.norm (update σ 5 ((cvv_d1 w).flatMap ec))) 6 := by
  rcases w with _ | ⟨s, w⟩
  · simp only [List.flatMap_nil] at h
    refine (ExecLe.pop_nil h (ExecLe.skip σ)).cast ?_ (by simp)
    simp only [cvv_d1, List.flatMap_nil]; rw [← h, update_eq_self]
  · cases s
    · refine (ExecLe.pop_cons (b := true) (s := true :: false :: w.flatMap ec)
        (by simpa [ec] using h) (ExecLe.pop_cons (b := true) (s := false :: w.flatMap ec)
          (by simp) (ExecLe.pop_cons (b := false) (s := w.flatMap ec) (by simp)
            (ExecLe.skip _)))).cast ?_ (by simp)
      simp [cvv_d1]
    · refine (ExecLe.pop_cons (b := true) (s := true :: true :: w.flatMap ec)
        (by simpa [ec] using h) (ExecLe.pop_cons (b := true) (s := true :: w.flatMap ec)
          (by simp) (ExecLe.pop_cons (b := true) (s := w.flatMap ec) (by simp)
            (ExecLe.skip _)))).cast ?_ (by simp)
      simp [cvv_d1]
    · refine (ExecLe.pop_cons (b := true) (s := false :: w.flatMap ec) (by simpa [ec] using h)
        (ExecLe.pop_cons (b := false) (s := w.flatMap ec) (by simp)
          (ExecLe.skip _))).cast ?_ (by simp)
      simp [cvv_d1]
    · refine (ExecLe.pop_cons (b := false) (s := true :: w.flatMap ec) (by simpa [ec] using h)
        (ExecLe.pop_cons (b := true) (s := w.flatMap ec) (by simp)
          (cvv_ex_push 5 _ _))).cast ?_ (by simp)
      simp [cvv_d1, ec]

/-! ## Copying through the first `sep` -/

def cvv_hB : Cmd :=
  .pop 5 .brk (.pop 5 .brk .brk (.seq (pushList 9 [true, false]) .brk))
    (.pop 5 .brk (pushList 9 [false, true])
      (.pop 5 .brk (pushList 9 [false, true, true]) (pushList 9 [true, true, true])))

theorem cvv_ex_hL : ∀ (w : List SatSym) (σ : ℕ → Str), σ 5 = w.flatMap ec →
    ExecLe (.loop cvv_hB) σ (.norm (update (update σ 5 ((cvv_tl w).flatMap ec)) 9
      (((cvv_hd w).flatMap ec).reverse ++ σ 9))) (4 * (w.flatMap ec).length + 6)
  | [], σ, h => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil h (ExecLe.brk σ))).cast ?_ (by simp)
    simp only [List.flatMap_nil] at h
    simp only [cvv_tl, cvv_hd, List.flatMap_nil, List.reverse_nil, List.nil_append]
    rw [← h, update_eq_self, update_eq_self]
  | sep :: w, σ, h => by
    have e : ExecLe cvv_hB σ (.brk (update (update (update σ 5 (true :: w.flatMap ec)) 5
        (w.flatMap ec)) 9 ([true, false] ++ update (update σ 5 (true :: w.flatMap ec)) 5
        (w.flatMap ec) 9))) 6 :=
      ExecLe.pop_cons (b := false) (s := true :: w.flatMap ec) (by simpa [ec] using h)
        (ExecLe.pop_cons (b := true) (s := w.flatMap ec) (by simp)
          ((cvv_ex_push 9 _ _).seq_norm (ExecLe.brk _)))
    refine (ExecLe.loop_brk e).cast ?_ (by simp)
    simp only [cvv_tl, cvv_hd, List.flatMap_cons, List.flatMap_nil, ec, List.append_nil]
    congr 1; funext j
    simp only [update_apply]
    split_ifs <;> simp_all
  | zero :: w, σ, h => by
    set σ' := update (update (update σ 5 (false :: w.flatMap ec)) 5 (w.flatMap ec)) 9
      ([false, true] ++ update (update σ 5 (false :: w.flatMap ec)) 5 (w.flatMap ec) 9)
    have e : ExecLe cvv_hB σ (.norm σ') 5 :=
      ExecLe.pop_cons (b := true) (s := false :: w.flatMap ec) (by simpa [ec] using h)
        (ExecLe.pop_cons (b := false) (s := w.flatMap ec) (by simp) (cvv_ex_push 9 _ _))
    have ih := cvv_ex_hL w σ' (by simp [σ'])
    refine (ExecLe.loop_norm e ih).cast ?_ (by simp [ec]; omega)
    simp only [σ', cvv_tl, cvv_hd, List.flatMap_cons, ec, List.reverse_append,
      List.append_assoc]
    congr 1; funext j
    simp only [update_apply]
    split_ifs <;> simp_all
  | pos :: w, σ, h => by
    set σ' := update (update (update (update σ 5 (true :: false :: w.flatMap ec)) 5
      (false :: w.flatMap ec)) 5 (w.flatMap ec)) 9 ([false, true, true] ++
      update (update (update σ 5 (true :: false :: w.flatMap ec)) 5
      (false :: w.flatMap ec)) 5 (w.flatMap ec) 9)
    have e : ExecLe cvv_hB σ (.norm σ') 7 :=
      ExecLe.pop_cons (b := true) (s := true :: false :: w.flatMap ec) (by simpa [ec] using h)
        (ExecLe.pop_cons (b := true) (s := false :: w.flatMap ec) (by simp)
          (ExecLe.pop_cons (b := false) (s := w.flatMap ec) (by simp) (cvv_ex_push 9 _ _)))
    have ih := cvv_ex_hL w σ' (by simp [σ'])
    refine (ExecLe.loop_norm e ih).cast ?_ (by simp [ec]; omega)
    simp only [σ', cvv_tl, cvv_hd, List.flatMap_cons, ec, List.reverse_append,
      List.append_assoc]
    congr 1; funext j
    simp only [update_apply]
    split_ifs <;> simp_all
  | neg :: w, σ, h => by
    set σ' := update (update (update (update σ 5 (true :: true :: w.flatMap ec)) 5
      (true :: w.flatMap ec)) 5 (w.flatMap ec)) 9 ([true, true, true] ++
      update (update (update σ 5 (true :: true :: w.flatMap ec)) 5
      (true :: w.flatMap ec)) 5 (w.flatMap ec) 9)
    have e : ExecLe cvv_hB σ (.norm σ') 7 :=
      ExecLe.pop_cons (b := true) (s := true :: true :: w.flatMap ec) (by simpa [ec] using h)
        (ExecLe.pop_cons (b := true) (s := true :: w.flatMap ec) (by simp)
          (ExecLe.pop_cons (b := true) (s := w.flatMap ec) (by simp) (cvv_ex_push 9 _ _)))
    have ih := cvv_ex_hL w σ' (by simp [σ'])
    refine (ExecLe.loop_norm e ih).cast ?_ (by simp [ec]; omega)
    simp only [σ', cvv_tl, cvv_hd, List.flatMap_cons, ec, List.reverse_append,
      List.append_assoc]
    congr 1; funext j
    simp only [update_apply]
    split_ifs <;> simp_all

/-! ## The terminal row and the padding -/

def cvv_tB : Cmd := .pop 4 .brk (pushList 9 [false, true, true]) (pushList 9 [false, true])

theorem cvv_ex_tL : ∀ (Q : Str) (σ : ℕ → Str), σ 4 = Q →
    ExecLe (.loop cvv_tB) σ (.norm (update (update σ 4 []) 9
      (((Q.map cvv_f).flatMap ec).reverse ++ σ 9))) (5 * Q.length + 2)
  | [], σ, h => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil h (ExecLe.brk σ))).cast ?_ (by simp)
    simp only [List.map_nil, List.flatMap_nil, List.reverse_nil, List.nil_append]
    rw [← h, update_eq_self, update_eq_self]
  | b :: Q, σ, h => by
    set σ' := update (update σ 4 Q) 9 ((ec (cvv_f b)).reverse ++ update σ 4 Q 9)
    have e : ExecLe cvv_tB σ (.norm σ') 5 := by
      cases b
      · exact (ExecLe.pop_cons h (cvv_ex_push 9 _ _)).cast (by simp [σ', cvv_f, ec]) (by simp)
      · exact (ExecLe.pop_cons h (cvv_ex_push 9 _ _)).cast (by simp [σ', cvv_f, ec]) (by simp)
    have ih := cvv_ex_tL Q σ' (by simp [σ'])
    refine (ExecLe.loop_norm e ih).cast ?_ (by simp; omega)
    simp only [σ', List.map_cons, List.flatMap_cons, List.reverse_append, List.append_assoc]
    congr 1; funext j
    simp only [update_apply]
    split_ifs <;> simp_all

def cvv_aB : Cmd := .pop 6 .brk (pushList 9 [false, true, true]) (pushList 9 [false, true, true])

theorem cvv_ex_aL : ∀ (X : Str) (σ : ℕ → Str), σ 6 = X →
    ExecLe (.loop cvv_aB) σ (.norm (update (update σ 6 []) 9
      (((List.replicate X.length pos).flatMap ec).reverse ++ σ 9))) (5 * X.length + 2)
  | [], σ, h => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil h (ExecLe.brk σ))).cast ?_ (by simp)
    simp only [List.length_nil, List.replicate_zero, List.flatMap_nil, List.reverse_nil,
      List.nil_append]
    rw [← h, update_eq_self, update_eq_self]
  | b :: X, σ, h => by
    set σ' := update (update σ 6 X) 9 ([false, true, true] ++ update σ 6 X 9)
    have e : ExecLe cvv_aB σ (.norm σ') 5 :=
      ExecLe.pop_same h (cvv_ex_push 9 _ _)
    have ih := cvv_ex_aL X σ' (by simp [σ'])
    refine (ExecLe.loop_norm e ih).cast ?_ (by simp; omega)
    simp only [σ', List.length_cons, List.replicate_succ, List.flatMap_cons, ec,
      List.reverse_append, List.append_assoc]
    congr 1; funext j
    simp only [update_apply]
    split_ifs <;> simp_all

end Pnp.Karp.ConnVC
