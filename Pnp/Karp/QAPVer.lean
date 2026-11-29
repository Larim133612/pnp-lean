import Pnp.Karp.QAP
import Pnp.Karp.SubIsoVerA
import Pnp.Karp.TspVer

/-!
# QUADRATIC ASSIGNMENT ∈ NP: the column loop and the inner loop

The verifier follows the SUBGRAPH ISOMORPHISM verifier (`Pnp/Karp/SubIsoVer.lean`, record
`siv_S`): for `clauses w = br :: nr :: rest`, the facilities are `[0, h)`, `h = |nr|`, the cost
rows are `rest.take h` and the distance matrix is `D = rest.drop h` on `n = |D|` locations; the
certificate is `h` one-hot blocks of `n` bits.  The budget `B = |br|` is kept in unary on stack
`14` (`H`).

For the pair `(i, j)` (block `X` of `i`, block `Y` of `j`, diagonal flag) the column loop
`qv_colL` reads the `neg`-terminated chunk `j` of the cost row `i` (stack `2`) symbol by symbol;
for every symbol (unless `i = j`) it extracts the distance chunk at `(f i, f j)` with the TSP
scan `tv_scan` onto `XC` and decrements the budget once per extracted symbol (`qv_subL`),
halting `false` on underflow.
-/

namespace Pnp.Karp.QAP

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubIso Pnp.Karp.Tsp

/-! ## Semantics of a column -/

/-- Drop the first chunk (up to and including the first `neg`). -/
def qv_drop : List SatSym → List SatSym
  | [] => []
  | x :: r => if x = neg then r else qv_drop r

/-- The rest of the cost row after the current column. -/
def qv_nx (o : Option (List SatSym)) : Option (List SatSym) := o.map qv_drop

/-- The current cost entry (length of the first chunk). -/
def qv_hd : Option (List SatSym) → ℕ
  | none => 0
  | some r => (wchunk r 0).length

/-- The cost of one column: entry times extracted distance (if `chk`). -/
def qv_cc (chk : Bool) (D : List (List SatSym)) (X Y : Str) (o : Option (List SatSym)) : ℕ :=
  if chk then qv_hd o * (tv_goE Y D X).length else 0

theorem qv_mem_drop : ∀ (r : List SatSym) (x : SatSym), x ∈ qv_drop r → x ∈ r
  | [], _, h => h
  | y :: r, x, h => by
    unfold qv_drop at h
    split_ifs at h
    · exact List.mem_cons_of_mem _ h
    · exact List.mem_cons_of_mem _ (qv_mem_drop r x h)

theorem qv_length_drop : ∀ r : List SatSym, (qv_drop r).length ≤ r.length
  | [] => le_rfl
  | y :: r => by
    unfold qv_drop
    have := qv_length_drop r
    split_ifs <;> simp <;> omega

theorem qv_nx_sep {o : Option (List SatSym)} (ho : ∀ r, o = some r → sep ∉ r) :
    ∀ r, qv_nx o = some r → sep ∉ r := by
  intro r hr
  rcases o with _ | o
  · simp [qv_nx] at hr
  · simp only [qv_nx, Option.map_some, Option.some.injEq] at hr
    subst hr
    exact fun h => ho o rfl (qv_mem_drop o sep h)

theorem qv_length_pc_nx (o : Option (List SatSym)) (Q : Str) :
    (siv_pc (qv_nx o) Q).length ≤ (siv_pc o Q).length := by
  rcases o with _ | r
  · simp [siv_pc, qv_nx]
  · simp only [siv_pc, qv_nx, Option.map_some, List.length_append, length_flatMap_ic,
      List.length_cons]
    have := qv_length_drop r; omega

theorem qv_nx_iter_sep {o : Option (List SatSym)} (ho : ∀ r, o = some r → sep ∉ r) :
    ∀ k, ∀ r, qv_nx^[k] o = some r → sep ∉ r
  | 0 => ho
  | k + 1 => by
    rw [iterate_succ_apply']
    exact qv_nx_sep (qv_nx_iter_sep ho k)

theorem qv_length_pc_iter (o : Option (List SatSym)) (Q : Str) :
    ∀ k, (siv_pc (qv_nx^[k] o) Q).length ≤ (siv_pc o Q).length
  | 0 => le_rfl
  | k + 1 => by
    rw [iterate_succ_apply']
    exact le_trans (qv_length_pc_nx _ Q) (qv_length_pc_iter o Q k)

/-! ## Decrementing the budget -/

def qv_dec : Cmd := .pop 14 (.halt false) .skip .skip

def qv_subB : Cmd := .pop 12 .brk (.pop 12 .brk qv_dec qv_dec) (.pop 12 .brk qv_dec qv_dec)

/-- Pop the code on `XC` two bits at a time, decrementing the budget `H` each time. -/
def qv_subL : Cmd := .loop qv_subB

theorem qv_ex_subL : ∀ (d b : ℕ) (s : hv_HS), s.XC.length = 2 * d →
    s.H = List.replicate b true →
    ExecLe qv_subL s.st (if d ≤ b then
      .norm {s with XC := [], H := List.replicate (b - d) true}.st else .halt false) (4 * d + 2)
  | 0, b, s, hX, hH => by
    have hX' : s.XC = [] := List.length_eq_zero_iff.1 (by omega)
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hX']) (ExecLe.brk _))).cast ?_ (by omega)
    rw [if_pos (Nat.zero_le _)]; congr 1; cases s; simp_all
  | d + 1, b, s, hX, hH => by
    obtain ⟨x1, x2, X', hXe⟩ : ∃ x1 x2 X', s.XC = x1 :: x2 :: X' := by
      rcases h : s.XC with _ | ⟨x1, _ | ⟨x2, X'⟩⟩
      · rw [h] at hX; simp at hX
      · rw [h] at hX; simp at hX; omega
      · exact ⟨x1, x2, X', rfl⟩
    have hl : X'.length = 2 * d := by rw [hXe] at hX; simp at hX; omega
    have pre : ∀ (r : Res) (T : ℕ), ExecLe qv_dec {s with XC := X'}.st r T →
        ExecLe qv_subB s.st r (T + 2) := fun r T h => by
      refine ExecLe.pop_same (b := x1) (s := x2 :: X') (by simp [hXe]) ?_
      simp only [hv_u12]
      exact ExecLe.pop_same (b := x2) (s := X') (by simp) (by simpa using h)
    rcases b with _ | b
    · have h1 : ExecLe qv_dec {s with XC := X'}.st (.halt false) 2 :=
        ExecLe.pop_nil (by simp [hH]) (ExecLe.halt false _)
      rw [if_neg (by omega)]
      exact (ExecLe.loop_halt (pre _ _ h1)).cast rfl (by omega)
    · have h1 : ExecLe qv_dec {s with XC := X'}.st
          (.norm {s with XC := X', H := List.replicate b true}.st) 2 :=
        ExecLe.pop_cons (b := true) (s := List.replicate b true) (by simp [hH, List.replicate_succ])
          ((ExecLe.skip _).cast (by simp) le_rfl)
      have ih := qv_ex_subL d b {s with XC := X', H := List.replicate b true} hl rfl
      refine (ExecLe.loop_norm (pre _ _ h1) ih).cast ?_ (by omega)
      by_cases hd : d ≤ b
      · rw [if_pos hd, if_pos (by omega)]; simp
      · rw [if_neg hd, if_neg (by omega)]

/-! ## One unit of cost: scan and subtract -/

/-- The scan invariant (stacks used by `tv_scan`, and an empty `XC`). -/
structure qv_ScI (D : List (List SatSym)) (s : hv_HS) : Prop where
  hM : s.M = enc D
  hQ : s.Q = []
  hCC : s.CC = []
  hG : s.G = []
  hT : s.T = []
  hRF : s.RF = []
  hCT : s.CT = []
  hXC : s.XC = []

def qv_unit : Bool → Cmd
  | true => .seq tv_scan qv_subL
  | false => .skip

/-- Cost of a unit. -/
def qv_Tu (n : ℕ) (D : List (List SatSym)) : ℕ := 9 * (enc D).length + 26 * n + hv_Tsc n D + 30

theorem qv_length_goE_le (Y X : Str) (D : List (List SatSym)) :
    (tv_goE Y D X).length ≤ (enc D).length := by
  have := tv_length_goE Y D X
  rw [siv_length_enc]; omega

theorem qv_ex_unit (D : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ D, sep ∉ r) (s : hv_HS)
    (hi : qv_ScI D s) (hX : s.X.length ≤ n) (hY : s.Y.length ≤ n) (b : ℕ)
    (hH : s.H = List.replicate b true) :
    ExecLe (qv_unit true) s.st (if (tv_goE s.Y D s.X).length ≤ b then
      .norm {s with H := List.replicate (b - (tv_goE s.Y D s.X).length) true}.st else .halt false)
      (qv_Tu n D) := by
  have h1 := tv_ex_scan D n s hsep hi.hM hi.hQ hi.hCC hi.hG hi.hT hi.hRF hi.hCT hX hY
  have h2 := qv_ex_subL (tv_goE s.Y D s.X).length b
    {s with XC := ((tv_goE s.Y D s.X).flatMap ic).reverse ++ s.XC}
    (by simp only [hi.hXC, List.append_nil, List.length_reverse, length_flatMap_ic]) hH
  have hd := qv_length_goE_le s.Y s.X D
  have hMl : s.M.length = (enc D).length := by rw [hi.hM]
  refine (h1.seq_norm h2).cast ?_ (by unfold qv_Tu; omega)
  split_ifs
  · congr 1; have := hi.hXC; cases s; simp_all
  · rfl

/-! ## The column loop -/

def qv_colB (chk : Bool) : Cmd :=
  .pop 2 .brk
    (.pop 2 .brk (.seq (.push 2 false) (.seq (.push 2 false) .brk)) (qv_unit chk))
    (.pop 2 .brk (qv_unit chk) .brk)

/-- Process the current chunk of the cost row on `P`. -/
def qv_colL (chk : Bool) : Cmd := .loop (qv_colB chk)

theorem qv_wchunk_nil : wchunk [] 0 = [] := rfl

theorem qv_ex_colR (chk : Bool) (D : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ D, sep ∉ r)
    (Q : Str) : ∀ (r : List SatSym) (s : hv_HS) (b : ℕ), sep ∉ r → qv_ScI D s →
    s.X.length ≤ n → s.Y.length ≤ n → s.P = r.flatMap ic ++ false :: false :: Q →
    s.H = List.replicate b true →
    ExecLe (qv_colL chk) s.st (if qv_cc chk D s.X s.Y (some r) ≤ b then
      .norm {s with P := siv_pc (qv_nx (some r)) Q,
                    H := List.replicate (b - qv_cc chk D s.X s.Y (some r)) true}.st
      else .halt false)
      ((r.length + 1) * (qv_Tu n D + 4))
  | [], s, b, _, hi, hX, hY, hP, hH => by
    have hc : qv_cc chk D s.X s.Y (some []) = 0 := by
      simp [qv_cc, qv_hd, qv_wchunk_nil]
    rw [hc, if_pos (Nat.zero_le _)]
    refine (ExecLe.loop_brk (ExecLe.pop_cons (b := false) (s := false :: Q) (by simp [hP])
      (ExecLe.pop_cons (b := false) (s := Q) (by simp)
        (((ExecLe.push 2 false _).seq_norm ((ExecLe.push 2 false _).seq_norm
          (ExecLe.brk _))))))).cast ?_ (by simp [qv_Tu])
    simp only [Bool.false_eq_true, if_false, hv_u2, hv_st2, Nat.sub_zero]
    congr 1; cases s; simp_all [siv_pc, qv_nx, qv_drop]
  | x :: r, s, b, hr, hi, hX, hY, hP, hH => by
    have hx : x ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    have hr' : sep ∉ r := fun e => hr (List.mem_cons_of_mem _ e)
    set P1 := r.flatMap ic ++ false :: false :: Q
    by_cases hn : x = neg
    · subst hn
      have hc : qv_cc chk D s.X s.Y (some (neg :: r)) = 0 := by
        simp [qv_cc, qv_hd, wchunk]
      rw [hc, if_pos (Nat.zero_le _)]
      refine (ExecLe.loop_brk (ExecLe.pop_cons (b := true) (s := true :: P1)
        (by simp [hP, ic, P1]) (ExecLe.pop_cons (b := true) (s := P1) (by simp)
          (ExecLe.brk _)))).cast ?_ (by unfold qv_Tu; nlinarith)
      simp only [if_true, hv_u2, Nat.sub_zero]
      congr 1; cases s; simp_all [siv_pc, qv_nx, qv_drop, P1]
    · have hx' : x = zero ∨ x = pos := by cases x <;> simp_all
      have hcx : qv_cc chk D s.X s.Y (some (x :: r)) =
          (if chk then (tv_goE s.Y D s.X).length else 0) + qv_cc chk D s.X s.Y (some r) := by
        cases chk <;> simp [qv_cc, qv_hd, wchunk, hn] <;> ring
      have hnx : qv_nx (some (x :: r)) = qv_nx (some r) := by simp [qv_nx, qv_drop, hn]
      rw [hcx, hnx]
      have pre : ∀ (res : Res) (T : ℕ), ExecLe (qv_unit chk) {s with P := P1}.st res T →
          ExecLe (qv_colB chk) s.st res (T + 2) := fun res T h => by
        rcases hx' with rfl | rfl
        · exact ExecLe.pop_cons (b := false) (s := true :: P1) (by simp [hP, ic, P1])
            (ExecLe.pop_cons (b := true) (s := P1) (by simp) (by simpa using h))
        · exact ExecLe.pop_cons (b := true) (s := false :: P1) (by simp [hP, ic, P1])
            (ExecLe.pop_cons (b := false) (s := P1) (by simp) (by simpa using h))
      cases chk
      · have h1 : ExecLe (qv_unit false) {s with P := P1}.st (.norm {s with P := P1}.st) 1 :=
          ExecLe.skip _
        have hi1 : qv_ScI D {s with P := P1} := by obtain ⟨⟩ := hi; constructor <;> assumption
        have ih := qv_ex_colR false D n hsep Q r {s with P := P1} b hr' hi1 hX hY rfl hH
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        refine (ExecLe.loop_norm (pre _ _ h1) ih).cast ?_ ?_
        · split_ifs <;> rfl
        · simp only [List.length_cons]; nlinarith
      · set d := (tv_goE s.Y D s.X).length
        have hi1 : qv_ScI D {s with P := P1} := by obtain ⟨⟩ := hi; constructor <;> assumption
        have h1 := qv_ex_unit D n hsep {s with P := P1} hi1 hX hY b hH
        simp only [if_true]
        by_cases hdb : d ≤ b
        · rw [if_pos hdb] at h1
          have hi2 : qv_ScI D {s with P := P1, H := List.replicate (b - d) true} := by
            obtain ⟨⟩ := hi; constructor <;> assumption
          have ih := qv_ex_colR true D n hsep Q r {s with P := P1, H := List.replicate (b - d) true}
            (b - d) hr' hi2 hX hY rfl rfl
          refine (ExecLe.loop_norm (pre _ _ h1) ih).cast ?_ ?_
          · by_cases hc : qv_cc true D s.X s.Y (some r) ≤ b - d
            · rw [if_pos hc, if_pos (by omega)]
              congr 2
              simp only [Nat.sub_sub]
            · rw [if_neg hc, if_neg (by omega)]
          · simp only [List.length_cons]; nlinarith
        · rw [if_neg hdb] at h1
          rw [if_neg (by omega)]
          exact (ExecLe.loop_halt (pre _ _ h1)).cast rfl (by simp only [List.length_cons]; nlinarith)

theorem qv_ex_col (chk : Bool) (D : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ D, sep ∉ r)
    (o : Option (List SatSym)) (ho : ∀ r, o = some r → sep ∉ r) (Q : Str) (s : hv_HS) (b : ℕ)
    (hi : qv_ScI D s) (hX : s.X.length ≤ n) (hY : s.Y.length ≤ n) (hP : s.P = siv_pc o Q)
    (hH : s.H = List.replicate b true) :
    ExecLe (qv_colL chk) s.st (if qv_cc chk D s.X s.Y o ≤ b then
      .norm {s with P := siv_pc (qv_nx o) Q,
                    H := List.replicate (b - qv_cc chk D s.X s.Y o) true}.st
      else .halt false)
      ((s.P.length + 1) * (qv_Tu n D + 4)) := by
  rcases o with _ | r
  · have hc : qv_cc chk D s.X s.Y none = 0 := by simp [qv_cc, qv_hd]
    rw [hc, if_pos (Nat.zero_le _)]
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simpa [siv_pc] using hP) (ExecLe.brk _))).cast
      ?_ (by nlinarith)
    congr 1; cases s; simp_all [siv_pc, qv_nx]
  · refine (qv_ex_colR chk D n hsep Q r s b (ho r rfl) hi hX hY (by simpa [siv_pc] using hP)
      hH).cast rfl ?_
    have : r.length ≤ s.P.length := by
      rw [hP]; simp only [siv_pc, List.length_append, length_flatMap_ic]; omega
    exact Nat.mul_le_mul_right _ (by omega)

/-! ## One step of the inner loop -/

/-- Read block `Y`, the diagonal bit, and process the column. -/
def qv_ib : Cmd :=
  .seq hv_takeN (.seq (.pop 23 (qv_colL true) (qv_colL true) (qv_colL false)) (drain 7))

def qv_Tib (n : ℕ) (D : List (List SatSym)) (LP : ℕ) : ℕ := (LP + 1) * (qv_Tu n D + 4) + 12 * n + 12

theorem qv_ex_p23 (t : siv_S) (Dg : Str) (F : Bool → Str → Res) (T : ℕ)
    (hs : ∀ chk D', ExecLe (qv_colL chk) {t with DC := D'}.st (F chk D') T) :
    ExecLe (.pop 23 (qv_colL true) (qv_colL true) (qv_colL false)) {t with DC := Dg}.st
      (F (!(Dg.headD false)) Dg.tail) (T + 1) := by
  rcases Dg with _ | ⟨d, Dg⟩
  · exact ExecLe.pop_nil (by simp) (hs true [])
  · refine ExecLe.pop_cons (b := d) (s := Dg) (by simp) ?_
    simp only [siv_u23]
    cases d
    · exact hs true Dg
    · exact hs false Dg

theorem qv_ex_ib (D : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ D, sep ∉ r)
    (o : Option (List SatSym)) (ho : ∀ r, o = some r → sep ∉ r) (Q : Str) (LP b : ℕ) (s : siv_S)
    (hi : qv_ScI D s.b) (hN : s.b.N = List.replicate n true) (hK : s.b.K = [])
    (hY : s.b.Y = []) (hX : s.b.X.length ≤ n) (hP : s.b.P = siv_pc o Q)
    (hLP : (siv_pc o Q).length ≤ LP) (hH : s.b.H = List.replicate b true) :
    ExecLe qv_ib s.st
      (if qv_cc (!(s.DC.headD false)) D s.b.X (hv_tk n s.b.R) o ≤ b then
        .norm {s with
          b := {s.b with
            R := s.b.R.drop n, P := siv_pc (qv_nx o) Q,
            H := List.replicate (b - qv_cc (!(s.DC.headD false)) D s.b.X (hv_tk n s.b.R) o) true},
          DC := s.DC.tail}.st
      else .halt false)
      (qv_Tib n D LP) := by
  have h1 := siv_lift (c := hv_takeN) (by decide) (s := s) (hv_ex_takeN n s.b hN hK hi.hT hY)
  simp only [siv_glR_norm] at h1
  set s1 : siv_S := {s with b := {s.b with R := s.b.R.drop n, Y := hv_tk n s.b.R}}
  have hi1 : qv_ScI D s1.b := by obtain ⟨⟩ := hi; constructor <;> assumption
  set Y1 := hv_tk n s.b.R
  have hY1 : Y1.length ≤ n := by simp [Y1, hv_length_tk]
  have hs : ∀ chk (D' : Str), ExecLe (qv_colL chk) {s1 with DC := D'}.st
      (if qv_cc chk D s.b.X Y1 o ≤ b then
        .norm {s1 with
          b := {s1.b with
            P := siv_pc (qv_nx o) Q, H := List.replicate (b - qv_cc chk D s.b.X Y1 o) true},
          DC := D'}.st
        else .halt false) ((LP + 1) * (qv_Tu n D + 4)) := by
    intro chk D'
    have hc := siv_lift (c := qv_colL chk) (by cases chk <;> decide) (s := {s1 with DC := D'})
      (qv_ex_col chk D n hsep o ho Q s1.b b hi1 hX hY1 hP hH)
    rw [siv_glR_ite] at hc
    simp only [siv_glR_norm, siv_glR_halt] at hc
    refine hc.cast ?_ (Nat.mul_le_mul_right _ (by rw [hP]; omega))
    rfl
  have h2 := qv_ex_p23 s1 s.DC _ _ hs
  unfold qv_ib qv_Tib
  by_cases hok : qv_cc (!(s.DC.headD false)) D s.b.X Y1 o ≤ b
  · rw [if_pos hok] at h2 ⊢
    have h3 := hv_ex_drain 7 {s1 with
      b := {s1.b with
        P := siv_pc (qv_nx o) Q,
        H := List.replicate (b - qv_cc (!(s.DC.headD false)) D s.b.X Y1 o) true},
      DC := s.DC.tail}.st
    simp only [siv_st7, siv_u7] at h3
    refine (h1.seq_norm (h2.seq_norm h3)).cast ?_ ?_
    · congr 1; rcases s with ⟨b, _, _, _, _, _⟩; cases b; simp_all [s1]
    · simp [s1, Y1, hv_length_tk]; omega
  · rw [if_neg hok] at h2 ⊢
    exact (h1.seq_norm (ExecLe.seq_halt h2)).cast rfl (by omega)

/-! ## The inner loop -/

/-- The cost accumulated by the inner loop. -/
def qv_inC (D : List (List SatSym)) (n : ℕ) (X : Str) :
    ℕ → Str → Str → Option (List SatSym) → ℕ
  | 0, _, _, _ => 0
  | k + 1, R, Dg, o => qv_cc (!(Dg.headD false)) D X (hv_tk n R) o +
      qv_inC D n X k (R.drop n) Dg.tail (qv_nx o)

def qv_inL : Cmd := .loop (.pop 22 .brk qv_ib qv_ib)

theorem qv_ex_inL (D : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ D, sep ∉ r) (Q : Str)
    (LP : ℕ) : ∀ (k : ℕ) (o : Option (List SatSym)) (b : ℕ) (s : siv_S),
    (∀ r, o = some r → sep ∉ r) → qv_ScI D s.b → s.b.N = List.replicate n true →
    s.b.K = [] → s.b.Y = [] → s.b.X.length ≤ n → s.b.P = siv_pc o Q →
    (siv_pc o Q).length ≤ LP → s.b.H = List.replicate b true → s.K2 = List.replicate k true →
    ExecLe qv_inL s.st
      (if qv_inC D n s.b.X k s.b.R s.DC o ≤ b then
        .norm {s with
          b := {s.b with
            R := s.b.R.drop (k * n), P := siv_pc (qv_nx^[k] o) Q,
            H := List.replicate (b - qv_inC D n s.b.X k s.b.R s.DC o) true},
          DC := s.DC.drop k, K2 := []}.st
      else .halt false)
      ((k + 1) * (qv_Tib n D LP + 1))
  | 0, o, b, s, ho, hi, hN, hK, hY, hX, hP, hLP, hH, hK2 => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hK2]) (ExecLe.brk _))).cast ?_
      (by unfold qv_Tib; omega)
    simp only [qv_inC, if_pos (Nat.zero_le _)]
    congr 1; rcases s with ⟨b, _, _, _, _, _⟩; cases b; simp_all
  | k + 1, o, b, s, ho, hi, hN, hK, hY, hX, hP, hLP, hH, hK2 => by
    have hb := qv_ex_ib D n hsep o ho Q LP b {s with K2 := List.replicate k true} hi hN hK hY hX
      hP hLP hH
    simp only at hb
    have hpre : ∀ (r : Res) (T : ℕ), ExecLe qv_ib {s with K2 := List.replicate k true}.st r T →
        ExecLe (.pop 22 .brk qv_ib qv_ib) s.st r (T + 1) := fun r T h =>
      ExecLe.pop_cons (b := true) (s := List.replicate k true)
        (by simp [hK2, List.replicate_succ]) (by simpa using h)
    simp only [qv_inC]
    set c := qv_cc (!(s.DC.headD false)) D s.b.X (hv_tk n s.b.R) o
    by_cases hok : c ≤ b
    · rw [if_pos hok] at hb
      set s' : siv_S := {s with
        K2 := List.replicate k true,
        b := {s.b with
          R := s.b.R.drop n, P := siv_pc (qv_nx o) Q, H := List.replicate (b - c) true},
        DC := s.DC.tail} with hs'
      have ih := qv_ex_inL D n hsep Q LP k (qv_nx o) (b - c) s' (qv_nx_sep ho)
        (by obtain ⟨⟩ := hi; constructor <;> assumption) hN hK hY hX rfl
        (le_trans (qv_length_pc_nx o Q) hLP) rfl rfl
      refine (ExecLe.loop_norm (hpre _ _ hb) ih).cast ?_ ?_
      · simp only [hs', List.drop_drop, List.drop_tail, ← iterate_succ_apply]
        by_cases hc : qv_inC D n s.b.X k (s.b.R.drop n) s.DC.tail (qv_nx o) ≤ b - c
        · rw [if_pos hc, if_pos (by omega)]
          congr 1; rcases s with ⟨b, _, _, _, _, _⟩; cases b
          simp_all [show n + k * n = (k + 1) * n by ring, Nat.add_comm, Nat.sub_sub]
        · rw [if_neg hc, if_neg (by omega)]
      · nlinarith
    · rw [if_neg hok] at hb
      rw [if_neg (by omega)]
      exact (ExecLe.loop_halt (hpre _ _ hb)).cast rfl (by nlinarith)

end Pnp.Karp.QAP
