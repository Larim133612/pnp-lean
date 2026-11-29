import Pnp.Karp.Domatic
import Pnp.Karp.DomSetNP
import Pnp.Karp.SubIsoVer

/-!
# DOMATIC NUMBER ∈ NP: stack layout and the building blocks of the verifier

The verifier (`Pnp/Karp/DomaticVer.lean`) runs the two passes of the DOMINATING SET verifier
(`Pnp/Karp/DomSetVer.lean`, stacks `0 … 10`) once per class `i < K`, on the `i`-th block of `n`
certificate bits.  The DOMINATING SET commands use only stacks `< 11`, so they run unchanged
next to the extra stacks (`Pnp.Karp.SubIso.siv_frameLe`):

* `11`: the class counter (unary);  `12`: the code of the rows (kept);
* `13`: the union `U` of the classes seen so far;  `14`: a temporary;
* `16`: the budget source `true^L` (`L` = the length of the code of the rows, `≥ n`).

This file provides the extended record `dmv_st`, the lifting lemma `dmv_lift`, the second pass
as a loop that ends normally (`dmv_ex_main`, instead of halting at the end of the rows), the
disjointness / union loop `dmv_uL` (`dmv_ex_uL`) and the loop `dmv_tL` that writes the budget
source (`dmv_ex_tL`).
-/

namespace Pnp.Karp.Domatic

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.HittingSet Pnp.Karp.DomSet

/-! ## The extended record -/

/-- The extra stacks `11 … 16`. -/
def dmv_e (X Y U T B : Str) : ℕ → Str := fun j =>
  if j = 11 then X else if j = 12 then Y else if j = 13 then U else if j = 14 then T else
  if j = 16 then B else []

/-- The stacks of the verifier: those of `dsv_st` below `11`, `dmv_e` from `11` on. -/
def dmv_st (R Q V W K C D E F X Y U T B : Str) : ℕ → Str :=
  SubIso.siv_gl 11 (dsv_st R Q V W K C D E F) (dmv_e X Y U T B)

theorem dmv_gl_update_hi {k : ℕ} (hk : ¬ k < 11) (σ e : ℕ → Str) (v : Str) :
    update (SubIso.siv_gl 11 σ e) k v = SubIso.siv_gl 11 σ (update e k v) := by
  funext j; unfold SubIso.siv_gl
  by_cases hj : j = k
  · subst hj; simp [hk]
  · rw [update_of_ne hj, update_of_ne hj]

local macro "dmv_ext" : tactic =>
  `(tactic| (funext j; simp only [dmv_e, update_apply]; split_ifs <;> simp_all))

local macro "dmv_lo" : tactic =>
  `(tactic| (unfold dmv_st; rw [SubIso.siv_gl_update (by decide)]; simp))

local macro "dmv_hi" : tactic =>
  `(tactic| (unfold dmv_st; rw [dmv_gl_update_hi (by decide)]; congr 1; dmv_ext))

section St
variable {R Q V W K C D E F X Y U T B : Str}
@[simp] theorem dmv_st_0 : dmv_st R Q V W K C D E F X Y U T B 0 = R := rfl
@[simp] theorem dmv_st_3 : dmv_st R Q V W K C D E F X Y U T B 3 = Q := rfl
@[simp] theorem dmv_st_4 : dmv_st R Q V W K C D E F X Y U T B 4 = V := rfl
@[simp] theorem dmv_st_5 : dmv_st R Q V W K C D E F X Y U T B 5 = W := rfl
@[simp] theorem dmv_st_6 : dmv_st R Q V W K C D E F X Y U T B 6 = K := rfl
@[simp] theorem dmv_st_7 : dmv_st R Q V W K C D E F X Y U T B 7 = C := rfl
@[simp] theorem dmv_st_8 : dmv_st R Q V W K C D E F X Y U T B 8 = D := rfl
@[simp] theorem dmv_st_9 : dmv_st R Q V W K C D E F X Y U T B 9 = E := rfl
@[simp] theorem dmv_st_10 : dmv_st R Q V W K C D E F X Y U T B 10 = F := rfl
@[simp] theorem dmv_st_11 : dmv_st R Q V W K C D E F X Y U T B 11 = X := rfl
@[simp] theorem dmv_st_12 : dmv_st R Q V W K C D E F X Y U T B 12 = Y := rfl
@[simp] theorem dmv_st_13 : dmv_st R Q V W K C D E F X Y U T B 13 = U := rfl
@[simp] theorem dmv_st_14 : dmv_st R Q V W K C D E F X Y U T B 14 = T := rfl
@[simp] theorem dmv_st_16 : dmv_st R Q V W K C D E F X Y U T B 16 = B := rfl
@[simp] theorem dmv_u0 (Z : Str) : update (dmv_st R Q V W K C D E F X Y U T B) 0 Z =
    dmv_st Z Q V W K C D E F X Y U T B := by dmv_lo
@[simp] theorem dmv_u3 (Z : Str) : update (dmv_st R Q V W K C D E F X Y U T B) 3 Z =
    dmv_st R Z V W K C D E F X Y U T B := by dmv_lo
@[simp] theorem dmv_u4 (Z : Str) : update (dmv_st R Q V W K C D E F X Y U T B) 4 Z =
    dmv_st R Q Z W K C D E F X Y U T B := by dmv_lo
@[simp] theorem dmv_u5 (Z : Str) : update (dmv_st R Q V W K C D E F X Y U T B) 5 Z =
    dmv_st R Q V Z K C D E F X Y U T B := by dmv_lo
@[simp] theorem dmv_u6 (Z : Str) : update (dmv_st R Q V W K C D E F X Y U T B) 6 Z =
    dmv_st R Q V W Z C D E F X Y U T B := by dmv_lo
@[simp] theorem dmv_u7 (Z : Str) : update (dmv_st R Q V W K C D E F X Y U T B) 7 Z =
    dmv_st R Q V W K Z D E F X Y U T B := by dmv_lo
@[simp] theorem dmv_u8 (Z : Str) : update (dmv_st R Q V W K C D E F X Y U T B) 8 Z =
    dmv_st R Q V W K C Z E F X Y U T B := by dmv_lo
@[simp] theorem dmv_u9 (Z : Str) : update (dmv_st R Q V W K C D E F X Y U T B) 9 Z =
    dmv_st R Q V W K C D Z F X Y U T B := by dmv_lo
@[simp] theorem dmv_u10 (Z : Str) : update (dmv_st R Q V W K C D E F X Y U T B) 10 Z =
    dmv_st R Q V W K C D E Z X Y U T B := by dmv_lo
@[simp] theorem dmv_u11 (Z : Str) : update (dmv_st R Q V W K C D E F X Y U T B) 11 Z =
    dmv_st R Q V W K C D E F Z Y U T B := by dmv_hi
@[simp] theorem dmv_u12 (Z : Str) : update (dmv_st R Q V W K C D E F X Y U T B) 12 Z =
    dmv_st R Q V W K C D E F X Z U T B := by dmv_hi
@[simp] theorem dmv_u13 (Z : Str) : update (dmv_st R Q V W K C D E F X Y U T B) 13 Z =
    dmv_st R Q V W K C D E F X Y Z T B := by dmv_hi
@[simp] theorem dmv_u14 (Z : Str) : update (dmv_st R Q V W K C D E F X Y U T B) 14 Z =
    dmv_st R Q V W K C D E F X Y U Z B := by dmv_hi
@[simp] theorem dmv_u16 (Z : Str) : update (dmv_st R Q V W K C D E F X Y U T B) 16 Z =
    dmv_st R Q V W K C D E F X Y U T Z := by dmv_hi

@[simp] theorem dmv_glR_norm :
    SubIso.siv_glR 11 (dmv_e X Y U T B) (.norm (dsv_st R Q V W K C D E F)) =
      .norm (dmv_st R Q V W K C D E F X Y U T B) := rfl

@[simp] theorem dmv_glR_halt (b : Bool) :
    SubIso.siv_glR 11 (dmv_e X Y U T B) (.halt b) = .halt b := rfl

theorem dmv_glR_ite (p : Prop) [Decidable p] (a b : Res) :
    SubIso.siv_glR 11 (dmv_e X Y U T B) (if p then a else b) =
      if p then SubIso.siv_glR 11 (dmv_e X Y U T B) a
      else SubIso.siv_glR 11 (dmv_e X Y U T B) b := by
  split_ifs <;> rfl

/-- Run a command on stacks `< 11` next to the extra stacks. -/
theorem dmv_lift {c : Cmd} (hc : SubIso.siv_ok 11 c = true) {r : Res} {t : ℕ}
    (h : ExecLe c (dsv_st R Q V W K C D E F) r t) :
    ExecLe c (dmv_st R Q V W K C D E F X Y U T B) (SubIso.siv_glR 11 (dmv_e X Y U T B) r) t :=
  SubIso.siv_frameLe _ hc h
end St

/-! ## The second pass, ending normally -/

def dmv_mB : Cmd := .pop 3 .brk (.seq (.push 3 false) dsv_mB) (.seq (.push 3 true) dsv_mB)

def dmv_mL : Cmd := .loop dmv_mB

theorem dmv_ex_main (R V K : Str) : ∀ (rows : List (List SatSym)) (D E : Str),
    (∀ r ∈ rows, sep ∉ r) →
    ExecLe dmv_mL (dsv_st R (enc rows) V [] K [] D E [])
      (if dsv_go V rows D E = true then
        .norm (dsv_st R [] V [] K [] (D.drop rows.length) (E.drop rows.length) [])
      else .halt false)
      (8 * (rows.map List.length).sum + 14 * rows.length + 2)
  | [], D, E, _ => (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast
      (by simp [dsv_go, enc]) (by simp)
  | r :: rows, D, E, hrows => by
    have hr : sep ∉ r := hrows r (by simp)
    have ih := dmv_ex_main R V K rows D.tail E.tail fun r' h => hrows r' (by simp [h])
    obtain ⟨b0, s0, hbs⟩ : ∃ b s, r.flatMap ic ++ false :: false :: enc rows = b :: s :=
      List.exists_cons_of_ne_nil (by simp)
    have h1 := dsv_ex_fD R (enc (r :: rows)) V [] K [] D E false
    have h2 := dsv_ex_fE R (enc (r :: rows)) V [] K [] D.tail E (false || D.headD false)
    rw [enc_cons] at h1 h2
    have h3 := dsv_ex_row R (enc rows) K [] D.tail E.tail r V []
      ((false || D.headD false) || E.headD false) hr
    simp only [Bool.false_or, Bool.or_assoc, List.append_nil] at h1 h2 h3
    have hk : dsv_st R (enc (r :: rows)) V [] K [] D E [] 3 = b0 :: s0 := by
      rw [dsv_st_3, enc_cons]; exact hbs
    by_cases hh : (D.headD false || (E.headD false || hsv_hit r V)) = true
    · rw [if_pos hh] at h3
      have hM := exec_move (a := 5) (b := 4) (by decide) ((V.take r.length).reverse)
        (dsv_st R (enc rows) (V.drop r.length) ((V.take r.length).reverse) K [] D.tail
          E.tail []) rfl
      simp only [dsv_u5, dsv_u4, dsv_st_4, List.reverse_reverse,
        List.take_append_drop] at hM
      have hb := h1.seq_norm (h2.seq_norm (h3.seq_norm (ExecLe.of hM)))
      rw [← enc_cons] at hb
      refine (ExecLe.loop_norm (dsv_peek hk hb) ih).cast ?_ ?_
      · rw [dsv_go, Bool.or_assoc, hh, Bool.true_and]
        simp [List.drop_tail]
      · have : (V.take r.length).length ≤ r.length := by simp
        simp only [List.length_reverse, List.map_cons, List.sum_cons, List.length_cons]
        omega
    · rw [if_neg hh] at h3
      have hb := h1.seq_norm (h2.seq_norm (ExecLe.seq_halt (d := move 5 4) h3))
      rw [← enc_cons] at hb
      refine (ExecLe.loop_halt (dsv_peek hk hb)).cast
        (by rw [dsv_go, Bool.or_assoc, Bool.eq_false_iff.mpr hh, Bool.false_and]; rfl)
        (by simp; omega)

/-! ## Disjointness and union -/

/-- Do `V` and `U` share a set bit (positions `< |V|`)? -/
def dmv_meet : Str → Str → Bool
  | [], _ => false
  | b :: V, U => (b && U.headD false) || dmv_meet V U.tail

/-- The bitwise or of `V` and `U` on the positions `< |V|`. -/
def dmv_unP : Str → Str → Str
  | [], _ => []
  | b :: V, U => (b || U.headD false) :: dmv_unP V U.tail

/-- The union `V ∪ U`. -/
def dmv_un (V U : Str) : Str := dmv_unP V U ++ U.drop V.length

def dmv_uS : Bool → Cmd
  | false => .pop 13 (.push 14 false) (.push 14 false) (.push 14 true)
  | true => .pop 13 (.push 14 true) (.push 14 true) (.halt false)

def dmv_uB : Cmd := .pop 4 .brk (dmv_uS false) (dmv_uS true)

def dmv_uL : Cmd := .loop dmv_uB

section Un
variable {R Q W K C D E F X Y B : Str}

theorem dmv_ex_uS (b : Bool) (V U T : Str) :
    ExecLe (dmv_uS b) (dmv_st R Q V W K C D E F X Y U T B)
      (if (b && U.headD false) = true then .halt false
        else .norm (dmv_st R Q V W K C D E F X Y U.tail ((b || U.headD false) :: T) B)) 2 := by
  rcases U with _ | ⟨_ | _, U⟩ <;> cases b
  · exact (ExecLe.pop_nil rfl (ExecLe.push 14 false _)).cast (by simp) (by omega)
  · exact (ExecLe.pop_nil rfl (ExecLe.push 14 true _)).cast (by simp) (by omega)
  · exact (ExecLe.pop_cons (b := false) (s := U) rfl
      (by rw [dmv_u13]; exact ExecLe.push 14 false _)).cast (by simp) (by omega)
  · exact (ExecLe.pop_cons (b := false) (s := U) rfl
      (by rw [dmv_u13]; exact ExecLe.push 14 true _)).cast (by simp) (by omega)
  · exact (ExecLe.pop_cons (b := true) (s := U) rfl
      (by rw [dmv_u13]; exact ExecLe.push 14 true _)).cast (by simp) (by omega)
  · exact (ExecLe.pop_cons (b := true) (s := U) rfl (ExecLe.halt false _)).cast
      (by simp) (by omega)

theorem dmv_ex_uL : ∀ (V U T : Str),
    ExecLe dmv_uL (dmv_st R Q V W K C D E F X Y U T B)
      (if dmv_meet V U = true then .halt false
        else .norm (dmv_st R Q [] W K C D E F X Y (U.drop V.length)
          ((dmv_unP V U).reverse ++ T) B)) (3 * V.length + 2)
  | [], U, T => (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast
      (by simp [dmv_meet, dmv_unP]) (by simp)
  | b :: V, U, T => by
    have hs := dmv_ex_uS (R := R) (Q := Q) (W := W) (K := K) (C := C) (D := D) (E := E)
      (F := F) (X := X) (Y := Y) (B := B) b V U T
    have hb : ExecLe dmv_uB (dmv_st R Q (b :: V) W K C D E F X Y U T B)
        (if (b && U.headD false) = true then .halt false
          else .norm (dmv_st R Q V W K C D E F X Y U.tail ((b || U.headD false) :: T) B)) 3 := by
      cases b
      · exact (ExecLe.pop_cons (b := false) (s := V) rfl (by rw [dmv_u4]; exact hs)).cast rfl
          (by omega)
      · exact (ExecLe.pop_cons (b := true) (s := V) rfl (by rw [dmv_u4]; exact hs)).cast rfl
          (by omega)
    by_cases hm : (b && U.headD false) = true
    · rw [if_pos hm] at hb
      exact (ExecLe.loop_halt hb).cast (by rw [dmv_meet, hm, Bool.true_or, if_pos rfl])
        (by simp; omega)
    · rw [if_neg hm] at hb
      have ih := dmv_ex_uL V U.tail ((b || U.headD false) :: T)
      refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
      simp only [dmv_meet, Bool.eq_false_iff.mpr hm, Bool.false_or, dmv_unP, List.reverse_cons,
        List.append_assoc, List.singleton_append, List.length_cons, List.drop_tail]

end Un

/-! ## The budget source -/

def dmv_tB : Cmd := .pop 3 .brk (.push 16 true) (.push 16 true)

def dmv_tL : Cmd := .loop dmv_tB

theorem dmv_ex_tL {R V W K C D E F X Y U T : Str} : ∀ (Q B : Str),
    ExecLe dmv_tL (dmv_st R Q V W K C D E F X Y U T B)
      (.norm (dmv_st R [] V W K C D E F X Y U T (List.replicate Q.length true ++ B)))
      (2 * Q.length + 2)
  | [], B => (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast (by simp) (by simp)
  | b :: Q, B => by
    have hb : ExecLe dmv_tB (dmv_st R (b :: Q) V W K C D E F X Y U T B)
        (.norm (dmv_st R Q V W K C D E F X Y U T (true :: B))) 2 := by
      cases b
      · exact (ExecLe.pop_cons (b := false) (s := Q) rfl
          (by rw [dmv_u3]; exact ExecLe.push 16 true _)).cast (by simp) (by omega)
      · exact (ExecLe.pop_cons (b := true) (s := Q) rfl
          (by rw [dmv_u3]; exact ExecLe.push 16 true _)).cast (by simp) (by omega)
    refine (ExecLe.loop_norm hb (dmv_ex_tL Q (true :: B))).cast ?_ (by simp; omega)
    simp [List.replicate_succ']

end Pnp.Karp.Domatic
