import Pnp.Karp.PartIsoVerA

/-!
# PARTITION INTO ISOMORPHIC SUBGRAPHS ∈ NP: the class loop

The verifier state is the record `siv_S` of the SUBGRAPH ISOMORPHISM verifier (stacks `0 … 23`)
and three more stacks (`pix_X`): the class counter `W` (`24`, unary), the code `PH` of the rows
after the header (`25`, the pattern rows come first) and a scratch counter `K3` (`26`).

One class (`pix_gb`): pop `h` marks of `W` (reject if there are fewer, `pix_K3L`), set
`I := 1^h`, `Z := [true]`, `C0 := R`, `P := PH` and run the embedding check `pix_outL` of
`Pnp/Karp/PartIsoVerA.lean` on the next `h` blocks of `R`; clean up.  The class loop
`pix_grpL` runs `pix_gb` while `W ≠ []` and accepts when `W = []`.
-/

set_option linter.unusedSimpArgs false

namespace Pnp.Karp.PartIso

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubIso

/-! ## The extended record -/

structure pix_X where
  a : siv_S
  W : Str
  PH : Str
  K3 : Str

def pix_X.ex (x : pix_X) : ℕ → Str := fun j =>
  if j = 24 then x.W else if j = 25 then x.PH else if j = 26 then x.K3 else []

def pix_X.st (x : pix_X) : ℕ → Str := siv_gl 24 x.a.st x.ex

theorem pix_lift {c : Cmd} (hc : siv_ok 24 c = true) {x : pix_X} {r : Res} {T : ℕ}
    (h : ExecLe c x.a.st r T) : ExecLe c x.st (siv_glR 24 x.ex r) T :=
  siv_frameLe x.ex hc h

@[simp] theorem pix_glR_norm (x : pix_X) (t : siv_S) :
    siv_glR 24 x.ex (.norm t.st) = .norm {x with a := t}.st := rfl

theorem pix_glR_ite (e : ℕ → Str) (p : Prop) [Decidable p] (a b : Res) :
    siv_glR 24 e (if p then a else b) = if p then siv_glR 24 e a else siv_glR 24 e b := by
  split_ifs <;> rfl

@[simp] theorem pix_glR_halt (e : ℕ → Str) (b : Bool) : siv_glR 24 e (.halt b) = .halt b := rfl

theorem pix_st_big (x : pix_X) (j : ℕ) (h : 27 ≤ j) : x.st j = [] := by
  simp only [pix_X.st, siv_gl, pix_X.ex]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

section St
variable (x : pix_X) (v : Str)
@[simp] theorem pix_st0 : x.st 0 = x.a.b.R := rfl
@[simp] theorem pix_st1 : x.st 1 = x.a.b.M := rfl
@[simp] theorem pix_st2 : x.st 2 = x.a.b.P := rfl
@[simp] theorem pix_st4 : x.st 4 = x.a.b.N := rfl
@[simp] theorem pix_st5 : x.st 5 = x.a.b.I := rfl
@[simp] theorem pix_st8 : x.st 8 = x.a.b.Z := rfl
@[simp] theorem pix_st10 : x.st 10 = x.a.b.T := rfl
@[simp] theorem pix_st19 : x.st 19 = x.a.NH := rfl
@[simp] theorem pix_st20 : x.st 20 = x.a.C0 := rfl
@[simp] theorem pix_st24 : x.st 24 = x.W := rfl
@[simp] theorem pix_st25 : x.st 25 = x.PH := rfl
@[simp] theorem pix_st26 : x.st 26 = x.K3 := rfl

theorem pix_u_lo {j : ℕ} (hj : j < 24) : update x.st j v = siv_gl 24 (update x.a.st j v) x.ex :=
  siv_gl_update hj _ _ _

local macro "pxx" : tactic =>
  `(tactic| (funext j; simp only [pix_X.st, siv_gl, pix_X.ex, update_apply]; split_ifs <;> first | rfl | omega))

@[simp] theorem pix_u2 : update x.st 2 v = {x with a := {x.a with b := {x.a.b with P := v}}}.st := by
  rw [pix_u_lo x v (by decide), siv_u2]; rfl
@[simp] theorem pix_u5 : update x.st 5 v = {x with a := {x.a with b := {x.a.b with I := v}}}.st := by
  rw [pix_u_lo x v (by decide), siv_u5]; rfl
@[simp] theorem pix_u8 : update x.st 8 v = {x with a := {x.a with b := {x.a.b with Z := v}}}.st := by
  rw [pix_u_lo x v (by decide), siv_u8]; rfl
@[simp] theorem pix_u19 : update x.st 19 v = {x with a := {x.a with NH := v}}.st := by
  rw [pix_u_lo x v (by decide), siv_u19]; rfl
@[simp] theorem pix_u20 : update x.st 20 v = {x with a := {x.a with C0 := v}}.st := by
  rw [pix_u_lo x v (by decide), siv_u20]; rfl
@[simp] theorem pix_u24 : update x.st 24 v = {x with W := v}.st := by pxx
@[simp] theorem pix_u25 : update x.st 25 v = {x with PH := v}.st := by pxx
@[simp] theorem pix_u26 : update x.st 26 v = {x with K3 := v}.st := by pxx
end St

/-! ## Popping `h` marks of the class counter -/

def pix_K3B : Cmd :=
  .pop 26 .brk (.pop 24 (.halt false) .skip .skip) (.pop 24 (.halt false) .skip .skip)

def pix_K3L : Cmd := .loop pix_K3B

theorem pix_ex_K3L : ∀ (k m : ℕ) (x : pix_X), x.K3 = List.replicate k true →
    x.W = List.replicate m true →
    ExecLe pix_K3L x.st
      (if k ≤ m then .norm {x with K3 := [], W := List.replicate (m - k) true}.st
        else .halt false) (3 * k + 3)
  | 0, m, x, hK, hW => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hK]) (ExecLe.brk _))).cast ?_ (by omega)
    rw [if_pos (Nat.zero_le _)]
    congr 1; rcases x with ⟨a, W, PH, K3⟩; simp_all
  | k + 1, 0, x, hK, hW => by
    rw [if_neg (by omega)]
    refine (ExecLe.loop_halt (ExecLe.pop_cons (b := true) (s := List.replicate k true)
      (by simp [hK, List.replicate_succ]) ?_)).cast rfl (show 1 + 1 + 1 ≤ _ by omega)
    simp only [if_true, pix_u26]
    exact ExecLe.pop_nil (by simp [hW]) (ExecLe.halt false _)
  | k + 1, m + 1, x, hK, hW => by
    have ih := pix_ex_K3L k m {x with K3 := List.replicate k true, W := List.replicate m true}
      rfl rfl
    have h1 : ExecLe pix_K3B x.st
        (.norm {x with K3 := List.replicate k true, W := List.replicate m true}.st) 3 := by
      refine ExecLe.pop_cons (b := true) (s := List.replicate k true)
        (by simp [hK, List.replicate_succ]) ?_
      simp only [if_true, pix_u26]
      refine ExecLe.pop_cons (b := true) (s := List.replicate m true)
        (by simp [hW, List.replicate_succ]) ?_
      simp only [if_true, pix_u24]
      exact (ExecLe.skip _).cast rfl (by omega)
    refine (ExecLe.loop_norm h1 ih).cast ?_ (by omega)
    simp only [Nat.add_le_add_iff_right, Nat.add_sub_add_right]

/-! ## One class -/

def pix_gb : Cmd :=
  .seq (copyVia 19 26 10) (.seq pix_K3L (.seq (copyVia 19 5 10) (.seq (.push 8 true)
    (.seq (copyVia 0 20 10) (.seq (copyVia 25 2 10) (.seq pix_outL (.seq (drain 8)
      (.seq (drain 20) (drain 2)))))))))

/-- The state between two classes. -/
def pix_g (G rest : List (List SatSym)) (n h : ℕ) (R S W : Str) : pix_X :=
  ⟨⟨⟨R, enc G, [], [], List.replicate n true, [], [], [], [], S, [], [], [], [], [], [], [], [], []⟩,
    List.replicate h true, [], [], [], []⟩, W, enc rest, []⟩

/-- Cost of one class. -/
def pix_Tg (n h Lr LP Lm Ts : ℕ) : ℕ :=
  20 * h + 20 * Lr + 20 * LP + 60 + (h + 1) * (siv_Tob n h Lr LP (pix_Tib n Lm Ts) + 2)

theorem pix_ex_gb (G rest : List (List SatSym)) (n h : ℕ) (hsep : ∀ r ∈ G, sep ∉ r)
    (hrest : ∀ r ∈ rest, sep ∉ r) (Lr LP : ℕ) (R S : Str) (m : ℕ) (hS : S.length = n)
    (hR : R.length ≤ Lr) (hLP : (enc rest).length ≤ LP) :
    ExecLe pix_gb (pix_g G rest n h R S (List.replicate m true)).st
      (if h ≤ m ∧ pix_outF G n h R h R S [true] rest = true then
        .norm (pix_g G rest n h (R.drop (h * n)) (pix_Sf n h R S)
          (List.replicate (m - h) true)).st
        else .halt false)
      (pix_Tg n h Lr LP (enc G).length (hv_Tsc n G)) := by
  let mk : Str → Str → Str → Str → Str → Str → Str → Str → pix_X :=
    fun R S W I Z C0 P K3 =>
    ⟨⟨⟨R, enc G, P, [], List.replicate n true, I, [], [], Z, S, [], [], [], [], [], [], [], [], []⟩,
      List.replicate h true, C0, [], [], []⟩, W, enc rest, K3⟩
  have h1 : ExecLe (copyVia 19 26 10) (mk R S (List.replicate m true) [] [] [] [] []).st
      (.norm (mk R S (List.replicate m true) [] [] [] [] (List.replicate h true)).st)
      (5 * h + 4) :=
    (hv_ex_copy (a := 19) (b := 26) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [mk]) (by simp [mk])
  have h2 := pix_ex_K3L h m (mk R S (List.replicate m true) [] [] [] [] (List.replicate h true))
    rfl rfl
  unfold pix_gb
  by_cases hm : h ≤ m
  swap
  · rw [if_neg hm] at h2
    rw [if_neg (by tauto)]
    exact (h1.seq_norm (ExecLe.seq_halt h2)).cast rfl (by unfold pix_Tg; omega)
  rw [if_pos hm] at h2
  set W1 := List.replicate (m - h) true
  have h2' : ExecLe pix_K3L (mk R S (List.replicate m true) [] [] [] [] (List.replicate h true)).st
      (.norm (mk R S W1 [] [] [] [] []).st) (3 * h + 3) := h2.cast (by simp [mk, W1]) le_rfl
  have h3 : ExecLe (copyVia 19 5 10) (mk R S W1 [] [] [] [] []).st
      (.norm (mk R S W1 (List.replicate h true) [] [] [] []).st) (5 * h + 4) :=
    (hv_ex_copy (a := 19) (b := 5) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [mk]) (by simp [mk])
  have h4 : ExecLe (.push 8 true) (mk R S W1 (List.replicate h true) [] [] [] []).st
      (.norm (mk R S W1 (List.replicate h true) [true] [] [] []).st) 1 :=
    (ExecLe.push 8 true _).cast (by simp [mk]) le_rfl
  have h5 : ExecLe (copyVia 0 20 10) (mk R S W1 (List.replicate h true) [true] [] [] []).st
      (.norm (mk R S W1 (List.replicate h true) [true] R [] []).st) (5 * R.length + 4) :=
    (hv_ex_copy (a := 0) (b := 20) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [mk]) (by simp [mk])
  have h6 : ExecLe (copyVia 25 2 10) (mk R S W1 (List.replicate h true) [true] R [] []).st
      (.norm (mk R S W1 (List.replicate h true) [true] R (enc rest) []).st)
      (5 * (enc rest).length + 4) :=
    (hv_ex_copy (a := 25) (b := 2) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [mk]) (by simp [mk])
  set x6 := mk R S W1 (List.replicate h true) [true] R (enc rest) []
  have hi : siv_OI G n h R x6.a := by
    constructor <;> (try constructor) <;> simp [x6, mk, hS]
  have h7 := pix_lift (c := pix_outL) (by decide) (x := x6)
    (pix_ex_outL G n h R hsep Lr LP hR h rest x6.a hrest hi rfl rfl (by simp [x6, mk]; omega) hR hLP)
  have hT7 : ∀ r, ExecLe pix_outL x6.st r
      ((h + 1) * (siv_Tob n h Lr LP (pix_Tib n x6.a.b.M.length (hv_Tsc n G)) + 2)) →
      ExecLe pix_outL x6.st r
      ((h + 1) * (siv_Tob n h Lr LP (pix_Tib n (enc G).length (hv_Tsc n G)) + 2)) :=
    fun r e => e.cast rfl le_rfl
  by_cases hok : pix_outF G n h R h R S [true] rest = true
  swap
  · have h7' := hT7 _ h7
    rw [pix_glR_ite] at h7'
    simp only [x6, mk] at h7'
    rw [if_neg (by simpa using hok)] at h7'
    rw [if_neg (by tauto)]
    refine (h1.seq_norm (h2'.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm (h6.seq_norm
      (ExecLe.seq_halt h7'))))))).cast rfl ?_
    unfold pix_Tg
    generalize (h + 1) * (siv_Tob n h Lr LP (pix_Tib n (enc G).length (hv_Tsc n G)) + 2) = V
    omega
  rw [if_pos ⟨hm, hok⟩]
  have h7' := hT7 _ h7
  rw [pix_glR_ite] at h7'
  rw [if_pos (by simpa [x6, mk] using hok)] at h7'
  simp only [pix_glR_norm] at h7'
  set R1 := R.drop (h * n)
  set S1 := pix_Sf n h R S
  set Z1 := List.replicate h false ++ [true]
  set P1 := enc (rest.drop h)
  have h7'' : ExecLe pix_outL x6.st
      (.norm (mk R1 S1 W1 [] Z1 R P1 []).st)
      ((h + 1) * (siv_Tob n h Lr LP (pix_Tib n (enc G).length (hv_Tsc n G)) + 2)) :=
    h7'.cast (by simp [x6, mk, pix_fin, R1, S1, Z1, P1]) le_rfl
  have h8 : ExecLe (drain 8) (mk R1 S1 W1 [] Z1 R P1 []).st
      (.norm (mk R1 S1 W1 [] [] R P1 []).st) (2 * Z1.length + 2) :=
    (hv_ex_drain 8 _).cast (by simp [mk]) (by simp [mk])
  have h9 : ExecLe (drain 20) (mk R1 S1 W1 [] [] R P1 []).st
      (.norm (mk R1 S1 W1 [] [] [] P1 []).st) (2 * R.length + 2) :=
    (hv_ex_drain 20 _).cast (by simp [mk]) (by simp [mk])
  have h10 : ExecLe (drain 2) (mk R1 S1 W1 [] [] [] P1 []).st
      (.norm (mk R1 S1 W1 [] [] [] [] []).st) (2 * P1.length + 2) :=
    (hv_ex_drain 2 _).cast (by simp [mk]) (by simp [mk])
  have hP1 : P1.length ≤ LP := le_trans (siv_length_enc_drop rest h) hLP
  have hZ1 : Z1.length = h + 1 := by simp [Z1]
  refine (h1.seq_norm (h2'.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm (h6.seq_norm
    (h7''.seq_norm (h8.seq_norm (h9.seq_norm h10))))))))).cast rfl ?_
  rw [hZ1]
  unfold pix_Tg
  generalize (h + 1) * (siv_Tob n h Lr LP (pix_Tib n (enc G).length (hv_Tsc n G)) + 2) = V
  omega

end Pnp.Karp.PartIso
