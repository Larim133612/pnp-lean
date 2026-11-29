import Pnp.Karp.BalBip
import Pnp.Karp.CliqueVer

/-!
# BALANCED COMPLETE BIPARTITE SUBGRAPH ∈ NP: the verifier program

The verifier decides the bit code `w.flatMap ec ++ false :: false :: y` of an instance `w`
(`Pnp/Karp/BalBip.lean`, rows `kr :: rows`, `K = |kr|`) and a certificate `y : List Bool`.
The certificate is read as the right set `B`, coded `true :: b₀ :: true :: b₁ :: … :: false`
(`bcv_dec`; the bits are pushed onto a stack, so the column vector is `V = (bcv_dec y).1.reverse`),
followed by the left set `A`: bit `i` of the rest says whether row `i` is selected.
Stack layout (`bcv_st`):

* `0`: the unread certificate bits `R`;  `3`: the internal code of the remaining rows `Q`;
* `4`: the column vector `V`;  `5`: the scanned part of `V` (reversed);
* `6`: the unary budget `K₁` of the left set;  `7`: the unary budget `K₂` of the right set;
* `8`: the flag "the current row is selected".

Program (`bcv_ver`):
1. `phaseA`, `trimC 2`, `move 2 3`: parse the code of `w`, drop the unfinished tail;
2. `bcv_hL`: read the first row `kr`, pushing a `true` onto stacks `6` and `7` per symbol
   (halt `false` if there is no row);
3. `bcv_bL`: decode `V` from the certificate; every set bit pops the budget `K₂`;
4. `bcv_mL`: per row, pop a certificate bit into the flag (`bcv_sr`) and scan the row together
   with `V` (`bcv_rL`): every symbol pops a bit `v` of `V` (if any) onto stack `5`; in a selected
   row, `v` requires the symbol `pos` (halt `false` otherwise); at the `sep` of a selected row
   the budget `K₁` is popped and the rest of `V` must be clear (`bcv_rest`); `move 5 4` restores
   `V`.  At the end of the input accept iff both budgets are exhausted (`bcv_fin`).

`bcv_exec_ver`: the program halts with `bcv_vres (dec z).1 (dec z).2` on every input `z`, within
`bcv_Tver |z|` steps.
-/

namespace Pnp.Karp.BalBip

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique

/-! ## Semantics -/

/-- Decode the right set: `true :: b :: …` gives a bit `b`, `false` (or the end) stops. -/
def bcv_dec : Str → Str × Str
  | [] => ([], [])
  | false :: R => ([], R)
  | [true] => ([false], [])
  | true :: b :: R => (b :: (bcv_dec R).1, (bcv_dec R).2)

/-- Check a selected row against the column vector: every set column holds `pos`. -/
def bcv_chk : List SatSym → Str → Bool
  | _, [] => true
  | [], v :: V => !v && bcv_chk [] V
  | s :: r, v :: V => (!v || decide (s = pos)) && bcv_chk r V

/-- What the main loop computes (`R`: unread bits, `K1`, `K2`: the budgets). -/
def bcv_go (V K2 : Str) : List (List SatSym) → Str → Str → Bool
  | [], _, K1 => K1.isEmpty && K2.isEmpty
  | r :: rows, R, K1 =>
    if R.headD false then bcv_chk r V && bcv_go V K2 rows R.tail K1.tail
    else bcv_go V K2 rows R.tail K1

/-- The answer of the verifier on `(w, y)`. -/
def bcv_vres (w : List SatSym) (y : Str) : Bool :=
  match clauses w with
  | [] => false
  | kr :: rows => bcv_go (bcv_dec y).1.reverse
      (List.replicate (kr.length - (bcv_dec y).1.count true) true) rows (bcv_dec y).2
      (List.replicate kr.length true)

theorem bcv_dec_length : ∀ y : Str, (bcv_dec y).1.length ≤ y.length
  | [] => by simp [bcv_dec]
  | false :: R => by simp [bcv_dec]
  | [true] => by simp [bcv_dec]
  | true :: b :: R => by have := bcv_dec_length R; simp [bcv_dec]; omega

@[simp] theorem bcv_chk_nil (r : List SatSym) : bcv_chk r [] = true := by
  cases r <;> rfl

/-! ## Stack layout -/

/-- The stacks of the verifier. -/
def bcv_st (R Q V W K1 K2 F : Str) : ℕ → Str := fun j =>
  if j = 0 then R else if j = 3 then Q else if j = 4 then V else if j = 5 then W else
  if j = 6 then K1 else if j = 7 then K2 else if j = 8 then F else []

local macro "bcv_stx" : tactic =>
  `(tactic| (funext j; simp only [bcv_st, update_apply]; split_ifs <;> simp_all))

section St
variable {R Q V W K1 K2 F : Str}
@[simp] theorem bcv_st_0 : bcv_st R Q V W K1 K2 F 0 = R := rfl
@[simp] theorem bcv_st_3 : bcv_st R Q V W K1 K2 F 3 = Q := rfl
@[simp] theorem bcv_st_4 : bcv_st R Q V W K1 K2 F 4 = V := rfl
@[simp] theorem bcv_st_5 : bcv_st R Q V W K1 K2 F 5 = W := rfl
@[simp] theorem bcv_st_6 : bcv_st R Q V W K1 K2 F 6 = K1 := rfl
@[simp] theorem bcv_st_7 : bcv_st R Q V W K1 K2 F 7 = K2 := rfl
@[simp] theorem bcv_st_8 : bcv_st R Q V W K1 K2 F 8 = F := rfl
@[simp] theorem bcv_u0 (x : Str) : update (bcv_st R Q V W K1 K2 F) 0 x = bcv_st x Q V W K1 K2 F := by
  bcv_stx
@[simp] theorem bcv_u3 (x : Str) : update (bcv_st R Q V W K1 K2 F) 3 x = bcv_st R x V W K1 K2 F := by
  bcv_stx
@[simp] theorem bcv_u4 (x : Str) : update (bcv_st R Q V W K1 K2 F) 4 x = bcv_st R Q x W K1 K2 F := by
  bcv_stx
@[simp] theorem bcv_u5 (x : Str) : update (bcv_st R Q V W K1 K2 F) 5 x = bcv_st R Q V x K1 K2 F := by
  bcv_stx
@[simp] theorem bcv_u6 (x : Str) : update (bcv_st R Q V W K1 K2 F) 6 x = bcv_st R Q V W x K2 F := by
  bcv_stx
@[simp] theorem bcv_u7 (x : Str) : update (bcv_st R Q V W K1 K2 F) 7 x = bcv_st R Q V W K1 x F := by
  bcv_stx
@[simp] theorem bcv_u8 (x : Str) : update (bcv_st R Q V W K1 K2 F) 8 x = bcv_st R Q V W K1 K2 x := by
  bcv_stx
end St

/-- The selection flag. -/
def bcv_F : Bool → Str
  | false => []
  | true => [true]

/-- Select a branch by a symbol. -/
def bcv_sel (s : SatSym) (cS cZ cP cN : Cmd) : Cmd :=
  match s with
  | sep => cS
  | zero => cZ
  | pos => cP
  | neg => cN

theorem bcv_pop2 {R Q V W K1 K2 F : Str} {cE cX cS cZ cP cN : Cmd} (s : SatSym) {r : Res}
    {T' : ℕ} (h : ExecLe (bcv_sel s cS cZ cP cN) (bcv_st R Q V W K1 K2 F) r T') :
    ExecLe (.pop 3 cE (.pop 3 cX cS cZ) (.pop 3 cX cP cN)) (bcv_st R (ic s ++ Q) V W K1 K2 F) r
      (T' + 2) := by
  cases s with
  | sep => exact ExecLe.pop_cons (b := false) rfl (ExecLe.pop_cons (b := false) (s := Q)
      (by simp) (by simpa [bcv_sel] using h))
  | zero => exact ExecLe.pop_cons (b := false) rfl (ExecLe.pop_cons (b := true) (s := Q)
      (by simp) (by simpa [bcv_sel] using h))
  | pos => exact ExecLe.pop_cons (b := true) rfl (ExecLe.pop_cons (b := false) (s := Q)
      (by simp) (by simpa [bcv_sel] using h))
  | neg => exact ExecLe.pop_cons (b := true) rfl (ExecLe.pop_cons (b := true) (s := Q)
      (by simp) (by simpa [bcv_sel] using h))

theorem bcv_pop2_nil {R V W K1 K2 F : Str} {cE cX cS cZ cP cN : Cmd} {r : Res} {T' : ℕ}
    (h : ExecLe cE (bcv_st R [] V W K1 K2 F) r T') :
    ExecLe (.pop 3 cE (.pop 3 cX cS cZ) (.pop 3 cX cP cN)) (bcv_st R [] V W K1 K2 F) r (T' + 1) :=
  ExecLe.pop_nil rfl h

/-! ## The first row -/

def bcv_hZ : Cmd := .seq (.push 6 true) (.push 7 true)

def bcv_hB : Cmd :=
  .pop 3 (.halt false) (.pop 3 (.halt false) .brk bcv_hZ) (.pop 3 (.halt false) bcv_hZ bcv_hZ)

def bcv_hL : Cmd := .loop bcv_hB

theorem bcv_ex_hZ (R Q V W K1 K2 F : Str) :
    ExecLe bcv_hZ (bcv_st R Q V W K1 K2 F)
      (.norm (bcv_st R Q V W (true :: K1) (true :: K2) F)) 2 :=
  ((ExecLe.push 6 true _).seq_norm (ExecLe.push 7 true _)).cast (by simp) le_rfl

theorem bcv_ex_hd (R V W F Q' : Str) : ∀ (t : List SatSym) (K1 K2 : Str), sep ∉ t →
    ExecLe bcv_hL (bcv_st R (t.flatMap ic ++ false :: false :: Q') V W K1 K2 F)
      (.norm (bcv_st R Q' V W (List.replicate t.length true ++ K1)
        (List.replicate t.length true ++ K2) F)) (4 * t.length + 3)
  | [], K1, K2, _ => by
    have hb := bcv_pop2 (cE := .halt false) (cX := .halt false) (cZ := bcv_hZ) (cP := bcv_hZ)
      (cN := bcv_hZ) (R := R) (Q := Q') (V := V) (W := W) (K1 := K1) (K2 := K2) (F := F) sep
      (ExecLe.brk _)
    exact (ExecLe.loop_brk hb).cast (by simp) (by simp)
  | s :: t, K1, K2, hr => by
    have hs : s ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    have ih := bcv_ex_hd R V W F Q' t (true :: K1) (true :: K2)
      (fun e => hr (List.mem_cons_of_mem _ e))
    have hp : ExecLe (bcv_sel s .brk bcv_hZ bcv_hZ bcv_hZ)
        (bcv_st R (t.flatMap ic ++ false :: false :: Q') V W K1 K2 F)
        (.norm (bcv_st R (t.flatMap ic ++ false :: false :: Q') V W (true :: K1)
          (true :: K2) F)) 2 := by
      cases s with
      | sep => exact absurd rfl hs
      | _ => exact bcv_ex_hZ _ _ _ _ _ _ _
    have hb := bcv_pop2 (cE := .halt false) (cX := .halt false) s hp
    simp only [List.flatMap_cons, List.append_assoc]
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    simp [List.replicate_succ']

theorem bcv_ex_hdEnd (R V W K1 K2 F : Str) :
    ExecLe bcv_hL (bcv_st R [] V W K1 K2 F) (.halt false) 2 :=
  ExecLe.loop_halt (bcv_pop2_nil (ExecLe.halt false _))

/-! ## Decoding the right set -/

def bcv_p6 : Cmd := .pop 6 .skip .skip .skip

def bcv_p7 : Cmd := .pop 7 .skip .skip .skip

def bcv_bT : Cmd := .seq (.push 4 true) bcv_p7

def bcv_bB : Cmd := .pop 0 .brk .brk (.pop 0 (.push 4 false) (.push 4 false) bcv_bT)

def bcv_bL : Cmd := .loop bcv_bB

theorem bcv_ex_p6 (R Q V W K1 K2 F : Str) :
    ExecLe bcv_p6 (bcv_st R Q V W K1 K2 F) (.norm (bcv_st R Q V W K1.tail K2 F)) 2 := by
  rcases K1 with _ | ⟨b, s⟩
  · exact ExecLe.pop_nil rfl (ExecLe.skip _)
  · exact ExecLe.pop_same (s := s) rfl (by rw [bcv_u6]; exact ExecLe.skip _)

theorem bcv_ex_p7 (R Q V W K1 K2 F : Str) :
    ExecLe bcv_p7 (bcv_st R Q V W K1 K2 F) (.norm (bcv_st R Q V W K1 K2.tail F)) 2 := by
  rcases K2 with _ | ⟨b, s⟩
  · exact ExecLe.pop_nil rfl (ExecLe.skip _)
  · exact ExecLe.pop_same (s := s) rfl (by rw [bcv_u7]; exact ExecLe.skip _)

theorem bcv_ex_bL (Q W K1 F : Str) : ∀ (y V K2 : Str),
    ExecLe bcv_bL (bcv_st y Q V W K1 K2 F)
      (.norm (bcv_st (bcv_dec y).2 Q ((bcv_dec y).1.reverse ++ V) W K1
        (K2.drop ((bcv_dec y).1.count true)) F)) (3 * y.length + 2)
  | [], V, K2 => (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast
      (by simp [bcv_dec]) (by simp)
  | false :: R, V, K2 => (ExecLe.loop_brk (ExecLe.pop_cons (b := false) (s := R) rfl
      (by rw [bcv_u0]; exact ExecLe.brk _))).cast (by simp [bcv_dec]) (by simp)
  | [true], V, K2 => by
    have hb : ExecLe bcv_bB (bcv_st [true] Q V W K1 K2 F)
        (.norm (bcv_st [] Q (false :: V) W K1 K2 F)) 3 :=
      (ExecLe.pop_cons (b := true) (s := []) rfl (by
        rw [bcv_u0]; exact ExecLe.pop_nil rfl (ExecLe.push 4 false _))).cast (by simp) le_rfl
    have ih := bcv_ex_bL Q W K1 F [] (false :: V) K2
    exact (ExecLe.loop_norm hb ih).cast (by simp [bcv_dec]) (by simp)
  | true :: false :: R, V, K2 => by
    have hb : ExecLe bcv_bB (bcv_st (true :: false :: R) Q V W K1 K2 F)
        (.norm (bcv_st R Q (false :: V) W K1 K2 F)) 3 :=
      (ExecLe.pop_cons (b := true) (s := false :: R) rfl (by
        rw [bcv_u0]; exact ExecLe.pop_cons (b := false) (s := R) rfl
          (by rw [bcv_u0]; exact ExecLe.push 4 false _))).cast (by simp) le_rfl
    have ih := bcv_ex_bL Q W K1 F R (false :: V) K2
    exact (ExecLe.loop_norm hb ih).cast (by simp [bcv_dec]) (by simp; omega)
  | true :: true :: R, V, K2 => by
    have hb : ExecLe bcv_bB (bcv_st (true :: true :: R) Q V W K1 K2 F)
        (.norm (bcv_st R Q (true :: V) W K1 K2.tail F)) 5 := by
      have h1 : ExecLe (.push 4 true) (bcv_st R Q V W K1 K2 F)
          (.norm (bcv_st R Q (true :: V) W K1 K2 F)) 1 :=
        (ExecLe.push 4 true _).cast (by simp) le_rfl
      have hT : ExecLe bcv_bT (bcv_st R Q V W K1 K2 F)
          (.norm (bcv_st R Q (true :: V) W K1 K2.tail F)) 3 :=
        (h1.seq_norm (bcv_ex_p7 _ _ _ _ _ _ _)).cast rfl le_rfl
      exact (ExecLe.pop_cons (b := true) (s := true :: R) rfl (by
        rw [bcv_u0, if_pos rfl]; exact ExecLe.pop_cons (b := true) (s := R) rfl
          (by rw [bcv_u0, if_pos rfl]; exact hT))).cast rfl le_rfl
    have ih := bcv_ex_bL Q W K1 F R (true :: V) K2.tail
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    simp [bcv_dec, List.drop_drop, List.count_cons, Nat.add_comm]

/-! ## Scanning a row -/

/-- Plain step: move one bit of `V` to stack `5`. -/
def bcv_pl : Cmd := .pop 4 .skip (.push 5 false) (.push 5 true)

/-- Strict step: as `bcv_pl`, but a set bit rejects. -/
def bcv_sx : Cmd := .pop 4 .skip (.push 5 false) (.halt false)

/-- A symbol `zero`/`neg`: strict iff the row is selected. -/
def bcv_cZ : Cmd := .pop 8 bcv_pl bcv_pl (.seq (.push 8 true) bcv_sx)

/-- The rest of `V` must be clear (moved to stack `5`). -/
def bcv_rest : Cmd := .loop (.pop 4 .brk (.push 5 false) (.halt false))

/-- The `sep`: a selected row pops the budget `K₁` and checks the rest of `V`. -/
def bcv_cS : Cmd := .pop 8 .brk .brk (.seq bcv_p6 (.seq bcv_rest .brk))

/-- End of the input: both budgets must be exhausted. -/
def bcv_fin : Cmd :=
  .pop 6 (.pop 7 (.halt true) (.halt false) (.halt false)) (.halt false) (.halt false)

def bcv_rB : Cmd :=
  .pop 3 bcv_fin (.pop 3 (.halt false) bcv_cS bcv_cZ) (.pop 3 (.halt false) bcv_pl bcv_cZ)

def bcv_rL : Cmd := .loop bcv_rB

section Row
variable (R Q W K1 K2 F : Str)

theorem bcv_ex_pl_nil : ExecLe bcv_pl (bcv_st R Q [] W K1 K2 F)
    (.norm (bcv_st R Q [] W K1 K2 F)) 2 :=
  ExecLe.pop_nil rfl (ExecLe.skip _)

theorem bcv_ex_pl (v : Bool) (V : Str) : ExecLe bcv_pl (bcv_st R Q (v :: V) W K1 K2 F)
    (.norm (bcv_st R Q V (v :: W) K1 K2 F)) 2 := by
  refine ExecLe.pop_cons (b := v) (s := V) rfl ?_
  cases v
  · exact (ExecLe.push 5 false _).cast (by simp) le_rfl
  · exact (ExecLe.push 5 true _).cast (by simp) le_rfl

theorem bcv_ex_cZ_nil (f : Bool) : ExecLe bcv_cZ (bcv_st R Q [] W K1 K2 (bcv_F f))
    (.norm (bcv_st R Q [] W K1 K2 (bcv_F f))) 4 := by
  cases f
  · exact (ExecLe.pop_nil rfl (bcv_ex_pl_nil _ _ _ _ _ _)).cast rfl (by omega)
  · have h1 : ExecLe (.push 8 true) (bcv_st R Q [] W K1 K2 [])
        (.norm (bcv_st R Q [] W K1 K2 [true])) 1 := (ExecLe.push 8 true _).cast (by simp) le_rfl
    have hX := h1.seq_norm (c := .push 8 true) (d := bcv_sx) (ExecLe.pop_nil rfl (ExecLe.skip _))
    exact (ExecLe.pop_cons (b := true) (s := []) rfl (by
      rw [bcv_u8, if_pos rfl]; exact hX)).cast rfl le_rfl

theorem bcv_ex_cZ (f v : Bool) (V : Str) : ExecLe bcv_cZ (bcv_st R Q (v :: V) W K1 K2 (bcv_F f))
    (if f && v then .halt false else .norm (bcv_st R Q V (v :: W) K1 K2 (bcv_F f))) 4 := by
  cases f
  · exact (ExecLe.pop_nil rfl (bcv_ex_pl _ _ _ _ _ _ v V)).cast (by simp) (by omega)
  · have h1 : ExecLe (.push 8 true) (bcv_st R Q (v :: V) W K1 K2 [])
        (.norm (bcv_st R Q (v :: V) W K1 K2 [true])) 1 :=
      (ExecLe.push 8 true _).cast (by simp) le_rfl
    have hsx : ExecLe bcv_sx (bcv_st R Q (v :: V) W K1 K2 [true])
        (if (true && v) = true then .halt false else .norm (bcv_st R Q V (v :: W) K1 K2 (bcv_F true)))
        2 := by
      refine ExecLe.pop_cons (b := v) (s := V) rfl ?_
      cases v
      · exact (ExecLe.push 5 false _).cast (by simp [bcv_F]) le_rfl
      · exact (ExecLe.halt false _).cast (by simp) le_rfl
    exact (ExecLe.pop_cons (b := true) (s := []) rfl (by
      rw [bcv_u8, if_pos rfl]; exact h1.seq_norm hsx)).cast rfl le_rfl

theorem bcv_ex_sym_nil {s : SatSym} (hs : s ≠ sep) (f : Bool) :
    ExecLe (bcv_sel s bcv_cS bcv_cZ bcv_pl bcv_cZ) (bcv_st R Q [] W K1 K2 (bcv_F f))
      (.norm (bcv_st R Q [] W K1 K2 (bcv_F f))) 4 := by
  cases s with
  | sep => exact absurd rfl hs
  | pos => exact (bcv_ex_pl_nil _ _ _ _ _ _).cast rfl (by omega)
  | _ => exact bcv_ex_cZ_nil _ _ _ _ _ _

theorem bcv_ex_sym {s : SatSym} (hs : s ≠ sep) (f v : Bool) (V : Str) :
    ExecLe (bcv_sel s bcv_cS bcv_cZ bcv_pl bcv_cZ) (bcv_st R Q (v :: V) W K1 K2 (bcv_F f))
      (if f && v && !decide (s = pos) then .halt false
        else .norm (bcv_st R Q V (v :: W) K1 K2 (bcv_F f))) 4 := by
  cases s with
  | sep => exact absurd rfl hs
  | pos => exact (bcv_ex_pl _ _ _ _ _ _ v V).cast (by simp) (by omega)
  | _ => exact (bcv_ex_cZ _ _ _ _ _ f v V).cast (by simp) le_rfl

theorem bcv_ex_rest : ∀ V W : Str, ExecLe bcv_rest (bcv_st R Q V W K1 K2 F)
    (if bcv_chk [] V then .norm (bcv_st R Q [] (V.reverse ++ W) K1 K2 F) else .halt false)
    (2 * V.length + 2)
  | [], W => (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast (by simp) (by simp)
  | false :: V, W => by
    have hb : ExecLe (.pop 4 .brk (.push 5 false) (.halt false)) (bcv_st R Q (false :: V) W K1 K2 F)
        (.norm (bcv_st R Q V (false :: W) K1 K2 F)) 2 :=
      ExecLe.pop_cons (b := false) (s := V) rfl ((ExecLe.push 5 false _).cast (by simp) le_rfl)
    refine (ExecLe.loop_norm hb (bcv_ex_rest V (false :: W))).cast ?_ (by simp; omega)
    simp [bcv_chk]
  | true :: V, W => (ExecLe.loop_halt (ExecLe.pop_cons (b := true) (s := V) rfl
      (ExecLe.halt false _))).cast (by simp [bcv_chk]) (by omega)

end Row

/-- The result of scanning the row `r` (selected iff `f`) against `V` (`W`: stack `5`). -/
def bcv_rowRes (R Q' K1 K2 : Str) (r : List SatSym) (V W : Str) : Bool → Res
  | true => if bcv_chk r V then .norm (bcv_st R Q' [] (V.reverse ++ W) K1.tail K2 [])
      else .halt false
  | false => .norm (bcv_st R Q' (V.drop r.length) ((V.take r.length).reverse ++ W) K1 K2 [])

theorem bcv_ex_row (R Q' K1 K2 : Str) : ∀ (r : List SatSym) (V W : Str) (f : Bool), sep ∉ r →
    ExecLe bcv_rL (bcv_st R (r.flatMap ic ++ false :: false :: Q') V W K1 K2 (bcv_F f))
      (bcv_rowRes R Q' K1 K2 r V W f) (6 * r.length + 2 * V.length + 8)
  | [], V, W, false, _ => by
    have hb := bcv_pop2 (cE := bcv_fin) (cX := .halt false) (cZ := bcv_cZ) (cP := bcv_pl)
      (cN := bcv_cZ) (cS := bcv_cS) (R := R) (Q := Q') (V := V) (W := W) (K1 := K1) (K2 := K2)
      (F := []) sep (ExecLe.pop_nil rfl (ExecLe.brk _))
    exact (ExecLe.loop_brk hb).cast (by simp [bcv_rowRes]) (by omega)
  | [], V, W, true, _ => by
    have hR := bcv_ex_rest R Q' K1.tail K2 [] V W
    by_cases hc : bcv_chk [] V = true
    · rw [if_pos hc] at hR
      have hS : ExecLe bcv_cS (bcv_st R Q' V W K1 K2 [true])
          (.brk (bcv_st R Q' [] (V.reverse ++ W) K1.tail K2 [])) (2 * V.length + 6) :=
        (ExecLe.pop_cons (b := true) (s := []) rfl (by
          rw [bcv_u8]; exact (bcv_ex_p6 _ _ _ _ _ _ _).seq_norm
            (hR.seq_norm (ExecLe.brk _)))).cast rfl (by omega)
      have hb := bcv_pop2 (cE := bcv_fin) (cX := .halt false) (cZ := bcv_cZ) (cP := bcv_pl)
        (cN := bcv_cZ) sep (Q := Q') hS
      exact (ExecLe.loop_brk hb).cast (by simp [bcv_rowRes, hc]) (by simp <;> omega)
    · rw [if_neg hc] at hR
      have hS : ExecLe bcv_cS (bcv_st R Q' V W K1 K2 [true]) (.halt false) (2 * V.length + 6) :=
        (ExecLe.pop_cons (b := true) (s := []) rfl (by
          rw [bcv_u8]; exact (bcv_ex_p6 _ _ _ _ _ _ _).seq_norm
            (ExecLe.seq_halt hR))).cast rfl (by omega)
      have hb := bcv_pop2 (cE := bcv_fin) (cX := .halt false) (cZ := bcv_cZ) (cP := bcv_pl)
        (cN := bcv_cZ) sep (Q := Q') hS
      exact (ExecLe.loop_halt hb).cast (by simp [bcv_rowRes, hc]) (by simp <;> omega)
  | s :: r, [], W, f, hr => by
    have hs : s ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    have ih := bcv_ex_row R Q' K1 K2 r [] W f (fun e => hr (List.mem_cons_of_mem _ e))
    have hb := bcv_pop2 (cE := bcv_fin) (cX := .halt false) s
      (bcv_ex_sym_nil R (r.flatMap ic ++ false :: false :: Q') W K1 K2 hs f)
    simp only [List.flatMap_cons, List.append_assoc]
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    cases f <;> simp [bcv_rowRes]
  | s :: r, v :: V, W, f, hr => by
    have hs : s ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    have hsym := bcv_ex_sym R (r.flatMap ic ++ false :: false :: Q') W K1 K2 hs f v V
    simp only [List.flatMap_cons, List.append_assoc]
    by_cases hc : (f && v && !decide (s = pos)) = true
    · rw [if_pos hc] at hsym
      have hb := bcv_pop2 (cE := bcv_fin) (cX := .halt false) s hsym
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
      obtain ⟨⟨rfl, rfl⟩, hp⟩ := hc
      refine (ExecLe.loop_halt hb).cast ?_ (by simp only [List.length_cons]; omega)
      simp [bcv_rowRes, bcv_chk, hp]
    · rw [if_neg hc] at hsym
      have ih := bcv_ex_row R Q' K1 K2 r V (v :: W) f (fun e => hr (List.mem_cons_of_mem _ e))
      have hb := bcv_pop2 (cE := bcv_fin) (cX := .halt false) s hsym
      refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
      cases f
      · simp [bcv_rowRes]
      · have : (!v || decide (s = pos)) = true := by
          cases v <;> simp_all
        simp [bcv_rowRes, bcv_chk, this]

theorem bcv_ex_fin (R Q V W F : Str) : ∀ K1 K2 : Str,
    ExecLe bcv_fin (bcv_st R Q V W K1 K2 F) (.halt (K1.isEmpty && K2.isEmpty)) 3
  | [], [] => ExecLe.pop_nil rfl (ExecLe.pop_nil rfl (ExecLe.halt true _))
  | [], b :: s => ExecLe.pop_nil rfl (ExecLe.pop_same (s := s) rfl (ExecLe.halt false _))
  | b :: s, K2 => (ExecLe.pop_same (s := s) rfl (ExecLe.halt false _)).cast (by simp) (by omega)

theorem bcv_ex_rowEnd (R V W K1 K2 F : Str) :
    ExecLe bcv_rL (bcv_st R [] V W K1 K2 F) (.halt (K1.isEmpty && K2.isEmpty)) 5 :=
  ExecLe.loop_halt ((bcv_pop2_nil (bcv_ex_fin _ _ _ _ _ _ _)).cast rfl (by omega))

/-! ## The main loop -/

def bcv_sr : Cmd := .pop 0 .skip .skip (.push 8 true)

def bcv_mB : Cmd := .seq bcv_sr (.seq bcv_rL (move 5 4))

def bcv_mL : Cmd := .loop bcv_mB

theorem bcv_ex_sr (R Q V W K1 K2 : Str) : ExecLe bcv_sr (bcv_st R Q V W K1 K2 [])
    (.norm (bcv_st R.tail Q V W K1 K2 (bcv_F (R.headD false)))) 2 := by
  rcases R with _ | ⟨_ | _, R⟩
  · exact (ExecLe.pop_nil rfl (ExecLe.skip _)).cast (by simp [bcv_F]) le_rfl
  · exact (ExecLe.pop_cons (b := false) (s := R) rfl (by rw [bcv_u0]; exact ExecLe.skip _)).cast
      (by simp [bcv_F]) le_rfl
  · exact (ExecLe.pop_cons (b := true) (s := R) rfl (by
      rw [bcv_u0]; exact ExecLe.push 8 true _)).cast (by simp [bcv_F]) le_rfl

/-- Cost of the main loop (`N`: a bound on `|V|`). -/
def bcv_Tm (N : ℕ) : List (List SatSym) → ℕ
  | [] => 8
  | r :: rows => 6 * r.length + 4 * N + 12 + bcv_Tm N rows

theorem bcv_Tm_eq (N : ℕ) : ∀ rows : List (List SatSym),
    bcv_Tm N rows = 6 * (rows.map List.length).sum + (4 * N + 12) * rows.length + 8
  | [] => by simp [bcv_Tm]
  | r :: rows => by
    simp only [bcv_Tm, bcv_Tm_eq N rows, List.map_cons, List.sum_cons, List.length_cons]; ring

theorem bcv_ex_main (V K2 : Str) (N : ℕ) (hN : V.length ≤ N) :
    ∀ (rows : List (List SatSym)) (R K1 : Str), (∀ r ∈ rows, sep ∉ r) →
    ExecLe bcv_mL (bcv_st R (enc rows) V [] K1 K2 []) (.halt (bcv_go V K2 rows R K1))
      (bcv_Tm N rows)
  | [], R, K1, _ => by
    have h := (bcv_ex_sr R [] V [] K1 K2).seq_norm
      (ExecLe.seq_halt (d := move 5 4) (bcv_ex_rowEnd R.tail V [] K1 K2 (bcv_F (R.headD false))))
    exact (ExecLe.loop_halt h).cast (by simp [bcv_go]) (by simp [bcv_Tm])
  | r :: rows, R, K1, hrows => by
    have hr : sep ∉ r := hrows r (by simp)
    have ih := bcv_ex_main V K2 N hN rows
    rw [enc_cons]
    have hS := bcv_ex_sr R (r.flatMap ic ++ false :: false :: enc rows) V [] K1 K2
    have h1 := bcv_ex_row R.tail (enc rows) K1 K2 r V [] (R.headD false) hr
    rcases hh : R.headD false
    · rw [hh] at hS h1
      simp only [bcv_rowRes] at h1
      have hM := exec_move (a := 5) (b := 4) (by decide) ((V.take r.length).reverse ++ [])
        (bcv_st R.tail (enc rows) (V.drop r.length) ((V.take r.length).reverse ++ []) K1 K2 [])
        rfl
      have e : update (update (bcv_st R.tail (enc rows) (V.drop r.length)
          ((V.take r.length).reverse ++ []) K1 K2 []) 5 []) 4
          (((V.take r.length).reverse ++ []).reverse ++ (bcv_st R.tail (enc rows)
            (V.drop r.length) ((V.take r.length).reverse ++ []) K1 K2 []) 4) =
          bcv_st R.tail (enc rows) V [] K1 K2 [] := by simp
      rw [e] at hM
      have hb := hS.seq_norm (h1.seq_norm (ExecLe.of hM))
      have ih' := ih R.tail K1 fun r' h => hrows r' (by simp [h])
      refine (ExecLe.loop_norm hb ih').cast (by rw [bcv_go, hh]; simp) ?_
      simp [bcv_Tm]; omega
    · rw [hh] at hS h1
      by_cases hc : bcv_chk r V = true
      · simp only [bcv_rowRes, if_pos hc] at h1
        have hM := exec_move (a := 5) (b := 4) (by decide) (V.reverse ++ [])
          (bcv_st R.tail (enc rows) [] (V.reverse ++ []) K1.tail K2 []) rfl
        have e : update (update (bcv_st R.tail (enc rows) [] (V.reverse ++ []) K1.tail K2 [])
            5 []) 4 ((V.reverse ++ []).reverse ++ (bcv_st R.tail (enc rows) []
              (V.reverse ++ []) K1.tail K2 []) 4) =
            bcv_st R.tail (enc rows) V [] K1.tail K2 [] := by simp
        rw [e] at hM
        have hb := hS.seq_norm (h1.seq_norm (ExecLe.of hM))
        have ih' := ih R.tail K1.tail fun r' h => hrows r' (by simp [h])
        refine (ExecLe.loop_norm hb ih').cast (by rw [bcv_go, hh]; simp [hc]) ?_
        simp [bcv_Tm]; omega
      · simp only [bcv_rowRes, if_neg hc] at h1
        have hb := hS.seq_norm (ExecLe.seq_halt (d := move 5 4) h1)
        refine (ExecLe.loop_halt hb).cast (by rw [bcv_go, hh]; simp [hc]) ?_
        simp [bcv_Tm]; omega

/-! ## The whole verifier -/

def bcv_ver : Cmd :=
  .seq phaseA (.seq (trimC 2) (.seq (move 2 3) (.seq bcv_hL (.seq bcv_bL bcv_mL))))

/-- Time bound of the verifier. -/
def bcv_Tver (n : ℕ) : ℕ := 4 * (n * n) + 60 * n + 60

theorem bcv_exec_ver (z : Str) :
    ExecLe bcv_ver (init [z]).stk (.halt (bcv_vres (dec z).1 (dec z).2))
      (bcv_Tver z.length) := by
  have hl := dec_length z
  set w := (dec z).1
  set y := (dec z).2
  have h0 : (init [z]).stk 0 = z := rfl
  have he : ∀ j, j ≠ 0 → (init [z]).stk j = [] := by
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [init]
  have hA := exec_phaseA z (init [z]).stk h0
  set σ₁ := update (update (init [z]).stk 0 y) 2 ((w.flatMap ic).reverse ++ (init [z]).stk 2)
  have hT := exec_trimC_word 2 w σ₁ (by simp [σ₁, he 2 (by decide)])
  set σ₂ := update σ₁ 2 (((trunc w).flatMap ic).reverse)
  have hM := exec_move (a := 2) (b := 3) (by decide) _ σ₂ rfl
  have hσ : update (update σ₂ 2 []) 3 ((σ₂ 2).reverse ++ σ₂ 3) =
      bcv_st y (enc (clauses w)) [] [] [] [] [] := by
    funext j
    simp only [σ₂, σ₁, bcv_st, update_apply, enc, trunc]
    split_ifs <;> simp_all
  rw [hσ] at hM
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have hpre : ∀ (c : Cmd) (r : Res) (T : ℕ),
      ExecLe c (bcv_st y (enc (clauses w)) [] [] [] [] []) r T →
      ExecLe (.seq phaseA (.seq (trimC 2) (.seq (move 2 3) c))) (init [z]).stk r
        (3 * z.length + 4 + (4 * w.length + 6 + (2 * (σ₂ 2).length + 2 + T))) :=
    fun c r T h => hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm h))
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  unfold bcv_vres bcv_ver
  have hsep := sep_not_mem_clauses w
  rcases hcw : clauses w with _ | ⟨kr, rows⟩
  · rw [hcw] at hpre
    refine (hpre _ _ _ (ExecLe.seq_halt (bcv_ex_hdEnd y [] [] [] [] []))).cast rfl ?_
    simp only [htl, bcv_Tver]; nlinarith
  · rw [hcw] at hsum hsep hpre
    rw [enc_cons] at hpre
    have hH := bcv_ex_hd y [] [] [] (enc rows) kr [] [] (hsep kr (by simp))
    simp only [List.append_nil] at hH
    have hB := bcv_ex_bL (enc rows) [] (List.replicate kr.length true) [] y []
      (List.replicate kr.length true)
    simp only [List.append_nil, List.drop_replicate] at hB
    have hVl : (bcv_dec y).1.reverse.length ≤ y.length := by
      simpa using bcv_dec_length y
    have hR := bcv_ex_main (bcv_dec y).1.reverse
      (List.replicate (kr.length - (bcv_dec y).1.count true) true) y.length hVl rows
      (bcv_dec y).2 (List.replicate kr.length true) (fun r hr => hsep r (by simp [hr]))
    refine (hpre _ _ _ (hH.seq_norm (hB.seq_norm hR))).cast rfl ?_
    rw [bcv_Tm_eq]
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    have h1 : y.length * rows.length ≤ z.length * z.length :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3 : rows.length ≤ z.length := by omega
    have h2 : (4 * y.length + 12) * rows.length ≤ 4 * (z.length * z.length) + 12 * z.length := by
      rw [Nat.add_mul, Nat.mul_assoc]
      have := Nat.mul_le_mul_left 12 h3
      omega
    simp only [htl, bcv_Tver]
    generalize (4 * y.length + 12) * rows.length = P at h2 ⊢
    generalize z.length * z.length = Z at h2 ⊢
    omega

theorem bcv_Tver_le (n : ℕ) : bcv_Tver n ≤ tb 6 n := by
  unfold bcv_Tver tb
  have hm : 2 ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  norm_num at hm
  have e : (n + 2) ^ 6 = (n + 2) ^ 2 * (n + 2) ^ 2 * (n + 2) ^ 2 := by ring
  have : 16 * (n + 2) ^ 2 ≤ (n + 2) ^ 2 * (n + 2) ^ 2 * (n + 2) ^ 2 := by nlinarith
  nlinarith

end Pnp.Karp.BalBip
