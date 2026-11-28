import Pnp.Karp.TestCollVer

/-!
# MINIMUM TEST COLLECTION ∈ NP: the verifier program

The verifier decides the bit code `w.flatMap ec ++ false :: false :: y` of an instance `w`
(`Pnp/Karp/TestColl.lean`) and a certificate `y : List Bool` (bit `i` says whether test row `i`
is selected; missing bits are `false`).  Stack layout `tcv_st` (`Pnp/Karp/TestCollVer.lean`).

Program (`tcv_ver`):
1. `phaseA`, `trimC 2`, `move 2 3`: parse the code of `w`, drop the unfinished tail;
2. `xv_hL`: read the header row (`V = false ^ N`, `N = |u|`); `scv_bL`: the budget row (`K`);
3. `tcv_U` on `V = false ^ N`: initialise the pair vector `P = false ^ (N (N-1) / 2)`;
4. `tcv_mL`: per row, peek whether there is a row left (else accept iff all bits of `P` are
   set, `tcv_fC`); pop a certificate bit `sel`; scan the row with the SET COVER row scan
   `scv_rC sel` (for a selected row: `V` becomes the indicator vector of the row restricted to
   `[0, N)`, and one budget bit is popped, halting `false` if there is none); for a selected row,
   run the pair update `tcv_U`.

`tcv_exec_ver`: the program halts with `tcv_vres (dec z).1 (dec z).2` on every input `z`,
within `tcv_Tver |z|` steps.
-/

namespace Pnp.Karp.TestColl

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.ThreeDM Pnp.Karp.SetCover

/-! ## Semantics -/

/-- What the main loop computes (`V`: row vector, `P`: pair vector, `K`: budget, `y`: unread
bits). -/
def tcv_go : Str → Str → Str → List (List SatSym) → Str → Bool
  | _, P, _, [], _ => P.all id
  | V, P, K, r :: rows, y =>
    if y.headD false && K.isEmpty then false
    else if y.headD false then
      tcv_go (List.replicate V.length false) (tcv_tri (scv_or true r V) P) K.tail rows y.tail
    else tcv_go (scv_or false r V) P K rows y.tail

/-- The answer of the verifier on `(w, y)`. -/
def tcv_vres (w : List SatSym) (y : Str) : Bool :=
  match clauses w with
  | u :: kr :: rows => tcv_go (List.replicate u.length false)
      (tcv_tri (List.replicate u.length false) []) (List.replicate kr.length true) rows y
  | _ => false

/-! ## The final check -/

def tcv_fB : Cmd := .pop 7 (.halt true) (.halt false) .skip

def tcv_fC : Cmd := .loop tcv_fB

theorem tcv_ex_fC (R Q V W K A B Z : Str) : ∀ P : Str,
    ExecLe tcv_fC (tcv_st R Q V W K P A B Z) (.halt (P.all id)) (2 * P.length + 2)
  | [] => (ExecLe.loop_halt (ExecLe.pop_nil rfl (ExecLe.halt true _))).cast (by simp) (by simp)
  | false :: P => (ExecLe.loop_halt (ExecLe.pop_cons (b := false) (s := P) rfl
      (ExecLe.halt false _))).cast (by simp) (by simp)
  | true :: P => by
    have ih := tcv_ex_fC R Q V W K A B Z P
    have hb : ExecLe tcv_fB (tcv_st R Q V W K (true :: P) A B Z)
        (.norm (tcv_st R Q V W K P A B Z)) 2 :=
      ExecLe.pop_cons (b := true) (s := P) rfl (by rw [tcv_u7]; exact ExecLe.skip _)
    exact (ExecLe.loop_norm hb ih).cast (by simp) (by simp; omega)

/-! ## The main loop -/

def tcv_rowS : Cmd := .pop 0 (scv_rC false) (scv_rC false) (.seq (scv_rC true) tcv_U)

def tcv_mB : Cmd := .pop 3 tcv_fC (.seq (.push 3 false) tcv_rowS) (.seq (.push 3 true) tcv_rowS)

def tcv_mL : Cmd := .loop tcv_mB

theorem tcv_peek {R V W K P A B Z : Str} (Q : Str) (hQ : Q ≠ []) {r : Res} {T : ℕ}
    (h : ExecLe tcv_rowS (tcv_st R Q V W K P A B Z) r T) :
    ExecLe tcv_mB (tcv_st R Q V W K P A B Z) r (T + 2) := by
  obtain ⟨b, Q, rfl⟩ := List.exists_cons_of_ne_nil hQ
  refine ExecLe.pop_cons (b := b) (s := Q) rfl ?_
  rw [tcv_u3]
  have hp := ExecLe.push 3 b (tcv_st R Q V W K P A B Z)
  rw [tcv_st_3, tcv_u3] at hp
  cases b
  · exact (hp.seq_norm h).cast rfl (by omega)
  · exact (hp.seq_norm h).cast rfl (by omega)

theorem tcv_ex_rowS (R Q' : Str) (r : List SatSym) (V K P : Str) (hr : sep ∉ r)
    (hP : P.length ≤ tcv_tl V.length) :
    ExecLe tcv_rowS (tcv_st R (r.flatMap ic ++ false :: false :: Q') V [] K P [] [] [])
      (if R.headD false && K.isEmpty then .halt false
        else if R.headD false then
          .norm (tcv_st R.tail Q' (List.replicate V.length false) [] K.tail
            (tcv_tri (scv_or true r V) P) [] [] [])
        else .norm (tcv_st R.tail Q' (scv_or false r V) [] K P [] [] []))
      (4 * r.length + 4 * V.length + 9 + tcv_TU V.length) := by
  have hU := Nat.zero_le (tcv_TU V.length)
  rcases R with _ | ⟨_ | _, R'⟩
  · exact (ExecLe.pop_nil rfl ((tcv_ex_rC false _ Q' r V K P hr).cast
      (r' := .norm (tcv_st [] Q' (scv_or false r V) [] K P [] [] [])) (by simp) le_rfl)).cast
      (by simp) (by omega)
  · have hin := (tcv_ex_rC false R' Q' r V K P hr).cast
      (r' := .norm (tcv_st R' Q' (scv_or false r V) [] K P [] [] [])) (by simp) le_rfl
    exact (ExecLe.pop_cons (b := false) (s := R') rfl (by rw [tcv_u0]; exact hin)).cast
      (by simp) (by omega)
  · simp only [List.headD_cons, List.tail_cons, if_true, Bool.true_and]
    have h1 := tcv_ex_rC true R' Q' r V K P hr
    rcases K with _ | ⟨k, K⟩
    · have hin := ExecLe.seq_halt (d := tcv_U) (h1.cast (r' := .halt false) (by simp) le_rfl)
      exact (ExecLe.pop_cons (b := true) (s := R') rfl (by rw [tcv_u0]; exact hin)).cast
        (by simp) (by omega)
    · have hl := scv_or_length true r V
      have h2 := tcv_ex_U R' Q' [] K (scv_or true r V) P (by rw [hl]; exact hP)
      rw [hl] at h2
      have hin := (h1.cast (r' := .norm (tcv_st R' Q' (scv_or true r V) [] K P [] [] [])) (by simp)
        le_rfl).seq_norm h2
      exact (ExecLe.pop_cons (b := true) (s := R') rfl (by rw [tcv_u0]; exact hin)).cast
        (by simp) (by omega)

/-- Cost of the main loop. -/
def tcv_Tm (N : ℕ) : List (List SatSym) → ℕ
  | [] => 2 * (N * N) + 3
  | r :: rows => 4 * r.length + 4 * N + 11 + tcv_TU N + tcv_Tm N rows

theorem tcv_Tm_eq (N : ℕ) : ∀ rows : List (List SatSym),
    tcv_Tm N rows = 4 * (rows.map List.length).sum + rows.length * (4 * N + 11 + tcv_TU N) +
      2 * (N * N) + 3
  | [] => by simp [tcv_Tm]
  | r :: rows => by simp only [tcv_Tm, tcv_Tm_eq N rows, List.map_cons, List.sum_cons,
      List.length_cons]; ring

theorem tcv_ex_main (N : ℕ) : ∀ (rows : List (List SatSym)) (R V P K : Str),
    (∀ r ∈ rows, sep ∉ r) → V.length = N → P.length ≤ tcv_tl N →
    ExecLe tcv_mL (tcv_st R (enc rows) V [] K P [] [] []) (.halt (tcv_go V P K rows R))
      (tcv_Tm N rows)
  | [], R, V, P, K, _, _, hP => by
    have h : ExecLe tcv_mB (tcv_st R [] V [] K P [] [] []) (.halt (P.all id))
        (2 * P.length + 3) :=
      ExecLe.pop_nil rfl (tcv_ex_fC R [] V [] K [] [] [] P)
    have := tcv_tl_le N
    exact (ExecLe.loop_halt h).cast (by simp [tcv_go]) (by simp only [tcv_Tm]; omega)
  | r :: rows, R, V, P, K, hrows, hN, hP => by
    have hr : sep ∉ r := hrows r (by simp)
    have hrs : ∀ r ∈ rows, sep ∉ r := fun r' h => hrows r' (by simp [h])
    rw [enc_cons]
    have hb := tcv_peek _ (by simp) (tcv_ex_rowS R (enc rows) r V K P hr (by rw [hN]; exact hP))
    rw [hN] at hb
    by_cases hc : (R.headD false && K.isEmpty) = true
    · rw [if_pos hc] at hb
      exact (ExecLe.loop_halt hb).cast (by rw [tcv_go, if_pos hc]) (by simp only [tcv_Tm]; omega)
    · rw [if_neg hc] at hb
      by_cases hs : R.headD false = true
      · rw [if_pos hs] at hb
        have hl := scv_or_length true r V
        have ih := tcv_ex_main N rows R.tail (List.replicate N false) (tcv_tri (scv_or true r V) P)
          K.tail hrs (by simp) (by rw [tcv_tri_length, hl, hN])
        refine (ExecLe.loop_norm hb ih).cast ?_ (by simp only [tcv_Tm]; omega)
        rw [tcv_go, if_neg hc, if_pos hs, hN]
      · rw [if_neg hs] at hb
        have hl := scv_or_length false r V
        have ih := tcv_ex_main N rows R.tail (scv_or false r V) P K hrs (by rw [hl, hN]) hP
        refine (ExecLe.loop_norm hb ih).cast ?_ (by simp only [tcv_Tm]; omega)
        rw [tcv_go, if_neg hc, if_neg hs]

/-! ## The whole verifier -/

/-- The MINIMUM TEST COLLECTION verifier program. -/
def tcv_ver : Cmd :=
  .seq phaseA (.seq (trimC 2) (.seq (move 2 3) (.seq xv_hL (.seq scv_bL (.seq tcv_U tcv_mL)))))

/-- Time bound of the verifier. -/
def tcv_Tver (n : ℕ) : ℕ := (3 * n + 4) + (4 * n + 6) + (4 * n + 2) + (3 * n + 3) + (3 * n + 3) +
  tcv_TU n + (4 * n + n * (4 * n + 11 + tcv_TU n) + 2 * (n * n) + 3)

theorem tcv_TU_mono {a b : ℕ} (h : a ≤ b) : tcv_TU a ≤ tcv_TU b := by
  unfold tcv_TU
  have h1 : a * a ≤ b * b := Nat.mul_le_mul h h
  nlinarith

theorem tcv_exec_ver (z : Str) :
    ExecLe tcv_ver (init [z]).stk (.halt (tcv_vres (dec z).1 (dec z).2)) (tcv_Tver z.length) := by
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
      xv_st y (enc (clauses w)) [] [] [] := by
    funext j
    simp only [σ₂, σ₁, xv_st, update_apply, enc, trunc]
    split_ifs <;> simp_all
  rw [hσ] at hM
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have hpre : ∀ (c : Cmd) (r : Res) (T : ℕ), ExecLe c (xv_st y (enc (clauses w)) [] [] []) r T →
      ExecLe (.seq phaseA (.seq (trimC 2) (.seq (move 2 3) c))) (init [z]).stk r
        (3 * z.length + 4 + (4 * w.length + 6 + (2 * (σ₂ 2).length + 2 + T))) :=
    fun c r T h => hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm h))
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  have hTU := Nat.zero_le (tcv_TU z.length)
  unfold tcv_vres tcv_ver
  have hsep := sep_not_mem_clauses w
  rcases hcw : clauses w with _ | ⟨t, _ | ⟨kr, rows⟩⟩
  · rw [hcw] at hpre
    have hf : ExecLe (.seq xv_hL (.seq scv_bL (.seq tcv_U tcv_mL))) (xv_st y (enc []) [] [] [])
        (.halt false) 2 := ExecLe.seq_halt (xv_ex_hdEnd y)
    refine (hpre _ _ _ hf).cast rfl ?_
    simp only [htl, tcv_Tver]; nlinarith
  · rw [hcw] at hsum hsep hpre
    rw [enc_cons] at hpre
    have hH := xv_ex_hd y (enc []) t [] (hsep t (by simp))
    rw [List.append_nil] at hH
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.map_nil, List.sum_nil,
      List.length_nil] at hsum
    have hf := hH.seq_norm (ExecLe.seq_halt (d := .seq tcv_U tcv_mL) (scv_ex_bdEnd y _))
    refine (hpre _ _ _ hf).cast rfl ?_
    simp only [htl, tcv_Tver]; nlinarith
  · rw [hcw] at hsum hsep hpre
    rw [enc_cons, enc_cons] at hpre
    have hH := xv_ex_hd y (enc (kr :: rows)) t [] (hsep t (by simp))
    rw [List.append_nil, enc_cons] at hH
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    have hB := scv_ex_bd y (enc rows) (List.replicate t.length false) kr [] (hsep kr (by simp))
    rw [List.append_nil] at hB
    have hU := tcv_ex_U y (enc rows) [] (List.replicate kr.length true)
      (List.replicate t.length false) [] (by simp)
    rw [tcv_st_nil, List.length_replicate] at hU
    have hR := tcv_ex_main t.length rows y (List.replicate t.length false)
      (tcv_tri (List.replicate t.length false) []) (List.replicate kr.length true)
      (fun r hr => hsep r (by simp [hr])) (by simp) (by rw [tcv_tri_length, List.length_replicate])
    refine (hpre _ _ _ (hH.seq_norm (hB.seq_norm (hU.seq_norm hR)))).cast rfl ?_
    rw [tcv_Tm_eq]
    simp only [htl, tcv_Tver]
    have hN : t.length ≤ z.length := by omega
    have hrl : rows.length ≤ z.length := by omega
    have h1 := tcv_TU_mono hN
    have h2 : rows.length * (4 * t.length + 11 + tcv_TU t.length) ≤
        z.length * (4 * z.length + 11 + tcv_TU z.length) := Nat.mul_le_mul hrl (by omega)
    have h3 : t.length * t.length ≤ z.length * z.length := Nat.mul_le_mul hN hN
    omega

theorem tcv_Tver_le (n : ℕ) : tcv_Tver n ≤ tb 5 n := by
  unfold tcv_Tver tcv_TU tb
  ring_nf
  nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2), Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 4),
    Nat.zero_le (n ^ 5)]

end Pnp.Karp.TestColl
