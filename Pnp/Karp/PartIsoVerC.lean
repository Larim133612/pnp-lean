import Pnp.Karp.PartIsoVerB

/-!
# PARTITION INTO ISOMORPHIC SUBGRAPHS ∈ NP: the verifier program

`pix_ver`: parse (`phaseA`, `trimC 2`, `move 2 1`); read the header row (`h` marks on `NH`),
skip the `h` pattern rows to get the host graph `G` (`n` rows), `S := false^n`, `W := 1^n`,
`PH :=` the code of the rows after the header (`pix_preA`, as the SUBGRAPH ISOMORPHISM
verifier); if `h = 0`, accept iff `n = 0` (`pix_h0`); otherwise run the class loop `pix_grpL`.

`pix_exec_ver`: the program halts with `pix_res (dec z).1 (dec z).2` within `pix_Tver |z|` steps.
-/

set_option linter.unusedSimpArgs false

namespace Pnp.Karp.PartIso

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubIso

/-! ## The class loop -/

def pix_gx : Cmd := .seq (.push 24 true) pix_gb

def pix_grpL : Cmd := .loop (.pop 24 (.halt true) pix_gx pix_gx)

/-- What the class loop computes (`f`: fuel, `m`: the counter `W`). -/
def pix_grpF (G rest : List (List SatSym)) (n h : ℕ) : ℕ → ℕ → Str → Str → Bool
  | 0, _, _, _ => true
  | f + 1, m, R, S => if m = 0 then true else
      (decide (h ≤ m) && pix_outF G n h R h R S [true] rest) &&
        pix_grpF G rest n h f (m - h) (R.drop (h * n)) (pix_Sf n h R S)

theorem pix_ex_grpL (G rest : List (List SatSym)) (n h : ℕ) (hsep : ∀ r ∈ G, sep ∉ r)
    (hrest : ∀ r ∈ rest, sep ∉ r) (Lr LP : ℕ) (hLP : (enc rest).length ≤ LP) (hh : 1 ≤ h) :
    ∀ (f m : ℕ) (R S : Str), m ≤ f → S.length = n → R.length ≤ Lr →
    ExecLe pix_grpL (pix_g G rest n h R S (List.replicate m true)).st
      (.halt (pix_grpF G rest n h f m R S))
      ((m + 1) * (pix_Tg n h Lr LP (enc G).length (hv_Tsc n G) + 4))
  | 0, m, R, S, hm, _, _ => by
    have hm0 : m = 0 := by omega
    subst hm0
    exact (ExecLe.loop_halt (ExecLe.pop_nil (by simp [pix_g]) (ExecLe.halt true _))).cast
      (by simp [pix_grpF]) (by nlinarith)
  | f + 1, 0, R, S, _, _, _ =>
    (ExecLe.loop_halt (ExecLe.pop_nil (by simp [pix_g]) (ExecLe.halt true _))).cast
      (by simp [pix_grpF]) (by nlinarith)
  | f + 1, m + 1, R, S, hm, hS, hR => by
    have hb := pix_ex_gb G rest n h hsep hrest Lr LP R S (m + 1) hS hR hLP
    have hpre : ∀ (r : Res) (T : ℕ),
        ExecLe pix_gb (pix_g G rest n h R S (List.replicate (m + 1) true)).st r T →
        ExecLe (.pop 24 (.halt true) pix_gx pix_gx)
          (pix_g G rest n h R S (List.replicate (m + 1) true)).st r (T + 2) := by
      intro r T e
      refine (ExecLe.pop_cons (b := true) (s := List.replicate m true)
        (by simp [pix_g, List.replicate_succ]) ?_).cast rfl (show T + 1 + 1 ≤ T + 2 by omega)
      simp only [if_true, pix_gx, pix_u24]
      have hp : ExecLe (.push 24 true)
          {pix_g G rest n h R S (List.replicate (m + 1) true) with W := List.replicate m true}.st
          (.norm (pix_g G rest n h R S (List.replicate (m + 1) true)).st) 1 :=
        (ExecLe.push 24 true _).cast (by simp [pix_g, List.replicate_succ]) le_rfl
      exact (hp.seq_norm e).cast rfl (by omega)
    simp only [pix_grpF, Nat.add_one_ne_zero, if_false]
    generalize hV : pix_Tg n h Lr LP (enc G).length (hv_Tsc n G) = V at hb ⊢
    by_cases hok : h ≤ m + 1 ∧ pix_outF G n h R h R S [true] rest = true
    · rw [if_pos hok] at hb
      have ih := pix_ex_grpL G rest n h hsep hrest Lr LP hLP hh f (m + 1 - h) (R.drop (h * n))
        (pix_Sf n h R S) (by omega) (pix_length_Sf n h R S hS) (by simp; omega)
      rw [hV] at ih
      refine (ExecLe.loop_norm (hpre _ _ hb) ih).cast ?_ ?_
      · simp [hok.1, hok.2]
      · have : m + 1 - h + 1 ≤ m + 1 := by omega
        have := Nat.mul_le_mul_right (V + 4) this
        nlinarith
    · rw [if_neg hok] at hb
      refine (ExecLe.loop_halt (hpre _ _ hb)).cast ?_ (by nlinarith)
      congr 1
      by_cases h1 : h ≤ m + 1
      · have h2 : pix_outF G n h R h R S [true] rest = false := by
          simpa [h1] using hok
        simp [h1, h2]
      · simp [h1]

/-! ## Parsing -/

def pix_preA : Cmd :=
  .seq siv_hdL (.seq (copyVia 1 2 10) (.seq (copyVia 19 22 10) (.seq siv_skM (.seq (copyVia 1 3 10)
    (.seq hv_cntL hv_initS)))))

/-- The state after parsing (`siv_S` part). -/
abbrev pix_s7 (y : Str) (G rest : List (List SatSym)) (h : ℕ) : siv_S :=
  ⟨⟨y, enc G, enc rest, [], List.replicate G.length true, [], [], [], [],
    List.replicate G.length false, [], [], [], [], [], [], [], [], []⟩,
    List.replicate h true, [], [], [], []⟩

/-- Cost of parsing. -/
def pix_Tpre (Lm : ℕ) : ℕ := 40 * Lm + 40 + (Lm + 1) * (3 * Lm + 5)

theorem pix_ex_preA (hr : List SatSym) (rest : List (List SatSym)) (y : Str)
    (hsep : ∀ r ∈ hr :: rest, sep ∉ r) :
    ExecLe pix_preA (siv_s0 y (enc (hr :: rest))).st
      (.norm (pix_s7 y (rest.drop hr.length) rest hr.length).st)
      (pix_Tpre (enc (hr :: rest)).length) := by
  have hhr : sep ∉ hr := hsep hr (by simp)
  have hrest : ∀ r ∈ rest, sep ∉ r := fun r h => hsep r (by simp [h])
  set h := hr.length
  set G := rest.drop h
  set n := G.length
  have hG : ∀ r ∈ G, sep ∉ r := siv_enc_sep rest hrest h
  have e0 := enc_cons hr rest
  have h1 := siv_ex_hdL (enc rest) hr (siv_s0 y (enc (hr :: rest))) hhr e0
  simp only at h1
  set s1 : siv_S := ⟨⟨y, enc rest, [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩,
    List.replicate h true, [], [], [], []⟩
  have h1' : ExecLe siv_hdL (siv_s0 y (enc (hr :: rest))).st (.norm s1.st) (3 * h + 3) :=
    h1.cast (by simp only [List.append_nil]; rfl) le_rfl
  have h2 : ExecLe (copyVia 1 2 10) s1.st (.norm {s1 with b := {s1.b with P := enc rest}}.st)
      (5 * (enc rest).length + 4) :=
    (hv_ex_copy (a := 1) (b := 2) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [s1]) (by simp [s1])
  have h3 : ExecLe (copyVia 19 22 10) {s1 with b := {s1.b with P := enc rest}}.st
      (.norm {s1 with b := {s1.b with P := enc rest}, K2 := List.replicate h true}.st) (5 * h + 4) :=
    (hv_ex_copy (a := 19) (b := 22) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [s1]) (by simp [s1])
  have hLr : (enc rest).length ≤ (enc (hr :: rest)).length := by
    rw [siv_length_enc_cons]; omega
  have hh : 2 * h ≤ (enc (hr :: rest)).length := by rw [siv_length_enc_cons]; omega
  have h4 := siv_ex_skM (enc rest).length h rest
    {s1 with b := {s1.b with P := enc rest}, K2 := List.replicate h true} hrest le_rfl rfl rfl
  simp only at h4
  set s4 : siv_S := ⟨⟨y, enc G, enc rest, [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩,
    List.replicate h true, [], [], [], []⟩
  have h4' : ExecLe siv_skM {s1 with b := {s1.b with P := enc rest}, K2 := List.replicate h true}.st
      (.norm s4.st) ((h + 1) * (3 * (enc rest).length + 5)) := h4.cast (by simp [s1, s4, G]) le_rfl
  have h5 : ExecLe (copyVia 1 3 10) s4.st (.norm {s4 with b := {s4.b with Q := enc G}}.st)
      (5 * (enc G).length + 4) :=
    (hv_ex_copy (a := 1) (b := 3) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [s4]) (by simp [s4])
  have h6 := siv_lift (c := hv_cntL) (by decide) (s := {s4 with b := {s4.b with Q := enc G}})
    (hv_ex_cntL (G.flatMap (· ++ [sep])) {s4.b with Q := enc G} (by simp [enc]))
  rw [hv_count_sep G hG] at h6
  simp only [siv_glR_norm, List.append_nil] at h6
  set s6 : siv_S := ⟨⟨y, enc G, enc rest, [], List.replicate n true, [], [], [], [], [], [], [], [], [],
    [], [], [], [], []⟩, List.replicate h true, [], [], [], []⟩
  have h6' : ExecLe hv_cntL {s4 with b := {s4.b with Q := enc G}}.st (.norm s6.st)
      (3 * (G.flatMap (· ++ [sep])).length + 2) := h6.cast (by simp only [s4, List.append_nil]; rfl) le_rfl
  have h7 := siv_lift (c := hv_initS) (by decide) (s := s6) (hv_ex_initS n s6.b rfl rfl rfl)
  simp only [siv_glR_norm, List.append_nil] at h7
  have h7' : ExecLe hv_initS s6.st (.norm (pix_s7 y G rest h).st) (7 * n + 6) :=
    h7.cast (by simp [s6, n]) le_rfl
  refine (h1'.seq_norm (h2.seq_norm (h3.seq_norm (h4'.seq_norm (h5.seq_norm
    (h6'.seq_norm h7')))))).cast rfl ?_
  have hGr : (enc G).length ≤ (enc rest).length := siv_length_enc_drop rest h
  have hsum : (G.map List.length).sum + G.length ≤ (enc G).length := by
    simp only [enc, length_flatMap_ic]; rw [← sum_length_le]; omega
  have htr : (G.flatMap (· ++ [sep])).length = (G.map List.length).sum + G.length := by
    rw [← sum_length_le]
  set Lm := (enc (hr :: rest)).length
  have hm3 := Nat.mul_le_mul (show h + 1 ≤ Lm + 1 by omega)
    (show 3 * (enc rest).length + 5 ≤ 3 * Lm + 5 by omega)
  unfold pix_Tpre
  rw [htr]
  omega

theorem pix_ex_preA_nil (y : Str) : ExecLe pix_preA (siv_s0 y (enc [])).st (.halt false) 2 :=
  ExecLe.seq_halt (siv_ex_hdL_nil _ rfl)

/-! ## The whole verifier -/

def pix_h0 : Cmd := .pop 19 (.pop 24 (.halt true) (.halt false) (.halt false)) (.push 19 true)
  (.push 19 true)

def pix_run : Cmd :=
  .seq pix_preA (.seq (copyVia 4 24 10) (.seq (hv_mvo 2 25) (.seq pix_h0 pix_grpL)))

def pix_ver : Cmd := .seq phaseA (.seq (trimC 2) (.seq (move 2 1) pix_run))

/-- The answer of the verifier on the rows `rows` and the certificate `y`. -/
def pix_resR (rows : List (List SatSym)) (y : Str) : Bool :=
  match rows with
  | [] => false
  | hr :: rest =>
    if hr.length = 0 then decide ((rest.drop hr.length).length = 0) else
      pix_grpF (rest.drop hr.length) rest (rest.drop hr.length).length hr.length
        (rest.drop hr.length).length (rest.drop hr.length).length y
        (List.replicate (rest.drop hr.length).length false)

/-- The answer of the verifier on `(w, y)`. -/
def pix_res (w : List SatSym) (y : Str) : Bool := pix_resR (clauses w) y

/-- Cost of the run. -/
def pix_Trun (Lm Ly : ℕ) (rows : List (List SatSym)) : ℕ :=
  pix_Tpre Lm + 20 * Lm + 20 +
    (((rows.drop 1).drop (rows.headD []).length).length + 1) *
      (pix_Tg ((rows.drop 1).drop (rows.headD []).length).length (rows.headD []).length Ly Lm Lm
        (hv_Tsc ((rows.drop 1).drop (rows.headD []).length).length
          ((rows.drop 1).drop (rows.headD []).length)) + 4)

theorem pix_ex_run (rows : List (List SatSym)) (y : Str) (hsep : ∀ r ∈ rows, sep ∉ r) :
    ExecLe pix_run (⟨siv_s0 y (enc rows), [], [], []⟩ : pix_X).st (.halt (pix_resR rows y))
      (pix_Trun (enc rows).length y.length rows) := by
  rcases rows with _ | ⟨hr, rest⟩
  · exact (ExecLe.seq_halt (pix_lift (c := pix_preA) (x := ⟨siv_s0 y (enc []), [], [], []⟩)
      (by decide) (pix_ex_preA_nil y))).cast rfl (by unfold pix_Trun pix_Tpre; omega)
  have hrest : ∀ r ∈ rest, sep ∉ r := fun r h => hsep r (by simp [h])
  set h := hr.length
  set G := rest.drop h
  set n := G.length
  have hG : ∀ r ∈ G, sep ∉ r := siv_enc_sep rest hrest h
  set Lm := (enc (hr :: rest)).length
  have hLr : (enc rest).length ≤ Lm := by simp only [Lm]; rw [siv_length_enc_cons]; omega
  have hGr : (enc G).length ≤ (enc rest).length := siv_length_enc_drop rest h
  have hsum : (G.map List.length).sum + G.length ≤ (enc G).length := by
    simp only [enc, length_flatMap_ic]; rw [← sum_length_le]; omega
  have h1 := pix_lift (c := pix_preA) (by decide) (x := ⟨siv_s0 y (enc (hr :: rest)), [], [], []⟩)
    (pix_ex_preA hr rest y hsep)
  simp only [pix_glR_norm] at h1
  set x1 : pix_X := ⟨pix_s7 y G rest h, [], [], []⟩
  have h2 : ExecLe (copyVia 4 24 10) x1.st (.norm {x1 with W := List.replicate n true}.st)
      (5 * n + 4) :=
    (hv_ex_copy (a := 4) (b := 24) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [x1, n]) (by simp [x1, n])
  have h3 : ExecLe (hv_mvo 2 25) {x1 with W := List.replicate n true}.st
      (.norm (pix_g G rest n h y (List.replicate n false) (List.replicate n true)).st)
      (4 * (enc rest).length + 4) := by
    refine (hv_ex_mvo (a := 2) (b := 25) (by decide) (by decide) (by decide) _ rfl).cast ?_
      (by simp [x1])
    congr 1
    simp [x1, pix_g, n]
  have hn : n ≤ (enc G).length := by omega
  unfold pix_run pix_Trun
  simp only [List.headD_cons, List.drop_one, List.tail_cons]
  generalize hV : pix_Tg n h y.length Lm Lm (hv_Tsc n G) = V
  by_cases hh : h = 0
  · have h4 : ExecLe pix_h0 (pix_g G rest n h y (List.replicate n false) (List.replicate n true)).st
        (.halt (decide (n = 0))) 3 := by
      refine ExecLe.pop_nil (by simp [pix_g, hh]) ?_
      rcases hn0 : n with _ | n'
      · exact (ExecLe.pop_nil (by simp [pix_g, hn0]) (ExecLe.halt true _)).cast rfl le_rfl
      · exact (ExecLe.pop_cons (b := true) (s := List.replicate n' true)
          (by simp [pix_g, hn0, List.replicate_succ]) (ExecLe.halt false _)).cast (by simp) le_rfl
    refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (ExecLe.seq_halt h4)))).cast ?_ ?_
    · simp [pix_resR, hh, h, G, n]
    · nlinarith
  · obtain ⟨h', hh'⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
    have h4 : ExecLe pix_h0 (pix_g G rest n h y (List.replicate n false) (List.replicate n true)).st
        (.norm (pix_g G rest n h y (List.replicate n false) (List.replicate n true)).st) 2 := by
      refine ExecLe.pop_cons (b := true) (s := List.replicate h' true)
        (by simp [pix_g, hh', List.replicate_succ]) ?_
      refine (ExecLe.push 19 true _).cast ?_ le_rfl
      simp [pix_g, hh', List.replicate_succ]
    have h5 := pix_ex_grpL G rest n h hG hrest y.length Lm hLr (by omega) n n y
      (List.replicate n false) le_rfl (by simp) le_rfl
    have hmono : pix_Tg n h y.length Lm (enc G).length (hv_Tsc n G) ≤ V := by
      rw [← hV]; unfold pix_Tg siv_Tob pix_Tib pix_Tc; gcongr; all_goals omega
    have hm2 := Nat.mul_le_mul_left (n + 1) (Nat.add_le_add_right hmono 4)
    refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm h5)))).cast ?_ ?_
    · simp [pix_resR, hh, h, G, n]
    · have e1 : ((List.drop hr.length rest).length + 1) * (V + 4) = (n + 1) * (V + 4) := rfl
      have e2 : pix_Tpre (enc (hr :: rest)).length = pix_Tpre Lm := rfl
      generalize (n + 1) * (pix_Tg n h y.length Lm (enc G).length (hv_Tsc n G) + 4) = A at *
      omega

/-! ## Time bound -/

/-- Time bound of the verifier. -/
def pix_Tver (L : ℕ) : ℕ := 1000 * (L + 2) ^ 5

theorem pix_poly (L : ℕ) :
    (L + 1) * (80 * L + 64 + (L + 1) * (76 * L + 62 + (L + 1) * (14 * (L * L) + 150 * L + 91))) +
      80 * L + 40 + (2 * L + 1) * (6 * L + 5) + 80 * L + 40 ≤ 1000 * (L + 2) ^ 5 := by
  ring_nf
  nlinarith [Nat.zero_le (L ^ 2), Nat.zero_le (L ^ 3), Nat.zero_le (L ^ 4), Nat.zero_le (L ^ 5)]

theorem pix_bound (L Lm Ly h n Ts : ℕ) (hm : Lm ≤ 2 * L) (hy : Ly ≤ L) (hh : h ≤ L) (hn : n ≤ L)
    (hT : Ts ≤ 7 * (L * L) + 32 * L + 8) :
    pix_Tpre Lm + 20 * Lm + 20 + (n + 1) * (pix_Tg n h Ly Lm Lm Ts + 4) + 20 * L + 20 ≤
      pix_Tver L := by
  have hib : pix_Tib n Lm Ts ≤ 14 * (L * L) + 150 * L + 90 := by
    unfold pix_Tib pix_Tc; omega
  have hob : siv_Tob n h Ly Lm (pix_Tib n Lm Ts) ≤
      76 * L + 60 + (L + 1) * (14 * (L * L) + 150 * L + 91) := by
    unfold siv_Tob
    have := Nat.mul_le_mul (show h + 1 ≤ L + 1 by omega)
      (show pix_Tib n Lm Ts + 1 ≤ 14 * (L * L) + 150 * L + 91 by omega)
    omega
  have hg : pix_Tg n h Ly Lm Lm Ts + 4 ≤
      80 * L + 64 + (L + 1) * (76 * L + 62 + (L + 1) * (14 * (L * L) + 150 * L + 91)) := by
    unfold pix_Tg
    have := Nat.mul_le_mul (show h + 1 ≤ L + 1 by omega)
      (show siv_Tob n h Ly Lm (pix_Tib n Lm Ts) + 2 ≤
        76 * L + 62 + (L + 1) * (14 * (L * L) + 150 * L + 91) by omega)
    omega
  have hp : pix_Tpre Lm ≤ 80 * L + 40 + (2 * L + 1) * (6 * L + 5) := by
    unfold pix_Tpre
    have := Nat.mul_le_mul (show Lm + 1 ≤ 2 * L + 1 by omega) (show 3 * Lm + 5 ≤ 6 * L + 5 by omega)
    omega
  have hf := Nat.mul_le_mul (show n + 1 ≤ L + 1 by omega) hg
  have := pix_poly L
  unfold pix_Tver
  omega

theorem pix_run_bound (rows : List (List SatSym)) (L Ly : ℕ) (hL : (enc rows).length ≤ 2 * L)
    (hy : Ly ≤ L) : pix_Trun (enc rows).length Ly rows + 20 * L + 20 ≤ pix_Tver L := by
  unfold pix_Trun
  set G := (rows.drop 1).drop (rows.headD []).length
  have hh : 2 * (rows.headD []).length ≤ (enc rows).length := by
    rcases rows with _ | ⟨r, rs⟩
    · simp
    · rw [siv_length_enc_cons]; simp; omega
  have hG : (enc G).length ≤ (enc rows).length :=
    le_trans (siv_length_enc_drop _ _) (siv_length_enc_drop _ _)
  have hGs := siv_length_enc G
  refine pix_bound L _ Ly _ _ _ hL hy (by omega) (by omega) ?_
  rw [hv_Tsc_eq]
  have := Nat.mul_le_mul (show G.length ≤ L by omega) (show 7 * G.length + 20 ≤ 7 * L + 20 by omega)
  nlinarith

theorem pix_exec_ver (z : Str) :
    ExecLe pix_ver (init [z]).stk (.halt (pix_res (dec z).1 (dec z).2)) (pix_Tver z.length) := by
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
  have hM := exec_move (a := 2) (b := 1) (by decide) _ σ₂ rfl
  have hσ : update (update σ₂ 2 []) 1 ((σ₂ 2).reverse ++ σ₂ 1) =
      (⟨siv_s0 y (enc (clauses w)), [], [], []⟩ : pix_X).st := by
    funext j
    by_cases hj : j < 27
    · interval_cases j <;> simp [σ₂, σ₁, he, enc, trunc, pix_X.st, pix_X.ex, siv_S.st, siv_gl,
        siv_S.ex, hv_HS.st]
    · rw [pix_st_big _ _ (by omega)]
      simp [σ₂, σ₁, he j (by omega), show j ≠ 0 by omega, show j ≠ 1 by omega,
        show j ≠ 2 by omega]
  rw [hσ] at hM
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hR := pix_ex_run (clauses w) y (sep_not_mem_clauses w)
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  have hen : (enc (clauses w)).length = 2 * (trunc w).length := by
    simp only [enc, trunc, length_flatMap_ic]
  have hb := pix_run_bound (clauses w) z.length y.length (by omega) (by omega)
  refine (hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm hR))).cast rfl ?_
  rw [htl]
  have := length_clauses_le w
  omega

theorem pix_Tver_le (n : ℕ) : pix_Tver n ≤ tb 15 n := by
  unfold pix_Tver tb
  have h10 : 2 ^ 10 ≤ (n + 2) ^ 10 := Nat.pow_le_pow_left (by omega) 10
  have e : (n + 2) ^ 15 = (n + 2) ^ 10 * (n + 2) ^ 5 := by ring
  rw [e]
  have : 1000 ≤ (n + 2) ^ 10 := le_trans (by norm_num) h10
  exact Nat.mul_le_mul_right _ this

end Pnp.Karp.PartIso
