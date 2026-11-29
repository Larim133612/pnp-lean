import Pnp.Karp.ConnDS
import Pnp.Karp.KCenterVerD

/-!
# CONNECTED DOMINATING SET ∈ NP: restricted BFS rounds

Built on the K-center verifier (`Pnp/Karp/KCenterVer*.lean`, layout `kcv_st`).

* `cdv_andL`: pops the new layer (stack `13`, reversed) and the mask `P` (stack `12`,
  reversed), pushes the conjunction onto stack `0` and the mask onto stack `10`;
* `cdv_fL`: pops `X` (stack `4`) and pushes (reversed, stack `13`) the indicator of its first
  `true` bit (flag on stack `9`);
* `cdv_round`: a K-center round whose new layer is intersected with the mask `P`
  (`cdv_rstep rows P V = kcv_step rows V ∧ P`); `cdv_rL`: one round per mark of stack `11`.
-/

namespace Pnp.Karp.ConnDS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.HittingSet Pnp.Karp.DomSet Pnp.Karp.KCenter

/-! ## The conjunction loop -/

def cdv_pp (a b : Bool) : Cmd := .seq (.push 0 a) (.push 10 b)

def cdv_aB : Cmd :=
  .pop 13 .brk (.pop 12 (.halt false) (cdv_pp false false) (cdv_pp false true))
    (.pop 12 (.halt false) (cdv_pp false false) (cdv_pp true true))

def cdv_andL : Cmd := .loop cdv_aB

theorem cdv_ex_pp (a b : Bool) (R Q V W K C D E F G H I : Str) :
    ExecLe (cdv_pp a b) (kcv_st R Q V W K C D E F G H I)
      (.norm (kcv_st (a :: R) Q V W K C D E (b :: F) G H I)) 2 := by
  have h1 := ExecLe.push 0 a (kcv_st R Q V W K C D E F G H I)
  rw [kcv_st_0, kcv_u0] at h1
  have h2 := ExecLe.push 10 b (kcv_st (a :: R) Q V W K C D E F G H I)
  rw [kcv_st_10, kcv_u10] at h2
  exact h1.seq_norm h2

theorem cdv_ex_and (Q V W K C D E G : Str) : ∀ (A B R F : Str), A.length = B.length →
    ExecLe cdv_andL (kcv_st R Q V W K C D E F G B A)
      (.norm (kcv_st ((List.zipWith (· && ·) A B).reverse ++ R) Q V W K C D E (B.reverse ++ F)
        G [] [])) (4 * A.length + 2)
  | [], [], R, F, _ => (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast
      (by simp) (by simp)
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: A, b :: B, R, F, h => by
    have ih := cdv_ex_and Q V W K C D E G A B ((a && b) :: R) (b :: F) (by simpa using h)
    have hb : ExecLe cdv_aB (kcv_st R Q V W K C D E F G (b :: B) (a :: A))
        (.norm (kcv_st ((a && b) :: R) Q V W K C D E (b :: F) G B A)) 4 := by
      refine (ExecLe.pop_cons (b := a) (s := A) rfl ?_).cast rfl (le_refl 4)
      rw [kcv_u13]
      cases a <;> cases b <;>
      · simp only [Bool.false_eq_true, if_true, if_false, Bool.and_true, Bool.and_false]
        refine ExecLe.pop_cons rfl ?_
        simp only [kcv_u12, Bool.false_eq_true, if_true, if_false]
        exact cdv_ex_pp _ _ _ _ _ _ _ _ _ _ _ _ _ _
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    simp

/-! ## The first `true` bit -/

/-- The indicator of the first `true` bit of `X` (none if the flag `f` is set). -/
def cdv_first : Bool → Str → Str
  | _, [] => []
  | f, x :: X => (x && !f) :: cdv_first (f || x) X

theorem cdv_first_length : ∀ (f : Bool) (X : Str), (cdv_first f X).length = X.length
  | _, [] => rfl
  | f, _ :: X => by simp [cdv_first, cdv_first_length _ X]

/-- The flag stack. -/
def cdv_fl (f : Bool) : Str := if f then [true] else []

def cdv_fB : Cmd :=
  .pop 4 .brk (.push 13 false)
    (.pop 9 (.seq (.push 9 true) (.push 13 true)) (.seq (.push 9 true) (.push 13 false))
      (.seq (.push 9 true) (.push 13 false)))

def cdv_fL : Cmd := .loop cdv_fB

theorem cdv_ex_fL (R Q W K C D F G H : Str) : ∀ (X : Str) (f : Bool) (I : Str),
    ExecLe cdv_fL (kcv_st R Q X W K C D (cdv_fl f) F G H I)
      (.norm (kcv_st R Q [] W K C D (cdv_fl (f || X.any id)) F G H
        ((cdv_first f X).reverse ++ I))) (4 * X.length + 2)
  | [], f, I => (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast
      (by simp [cdv_first]) (by simp)
  | x :: X, f, I => by
    have ih := cdv_ex_fL R Q W K C D F G H X (f || x) ((x && !f) :: I)
    have hb : ExecLe cdv_fB (kcv_st R Q (x :: X) W K C D (cdv_fl f) F G H I)
        (.norm (kcv_st R Q X W K C D (cdv_fl (f || x)) F G H ((x && !f) :: I))) 4 := by
      refine (ExecLe.pop_cons (b := x) (s := X) rfl ?_).cast rfl (le_refl 4)
      rw [kcv_u4]
      cases x
      · have := ExecLe.push 13 false (kcv_st R Q X W K C D (cdv_fl f) F G H I)
        rw [kcv_st_13, kcv_u13] at this
        exact (this.cast (by simp) (by omega))
      · cases f
        · refine ExecLe.pop_nil rfl ?_
          have h1 := ExecLe.push 9 true (kcv_st R Q X W K C D [] F G H I)
          rw [kcv_st_9, kcv_u9] at h1
          have h2 := ExecLe.push 13 true (kcv_st R Q X W K C D [true] F G H I)
          rw [kcv_st_13, kcv_u13] at h2
          exact (h1.seq_norm h2).cast (by simp [cdv_fl]) (by omega)
        · refine ExecLe.pop_cons (b := true) (s := []) rfl ?_
          rw [kcv_u9]
          have h1 := ExecLe.push 9 true (kcv_st R Q X W K C D [] F G H I)
          rw [kcv_st_9, kcv_u9] at h1
          have h2 := ExecLe.push 13 false (kcv_st R Q X W K C D [true] F G H I)
          rw [kcv_st_13, kcv_u13] at h2
          exact (h1.seq_norm h2).cast (by simp [cdv_fl]) (by omega)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    simp [cdv_first, Bool.or_assoc]

/-! ## A restricted round -/

/-- The next restricted layer: the BFS layer intersected with the mask `P`. -/
def cdv_rstep (rows : List (List SatSym)) (P V : Str) : Str :=
  List.zipWith (· && ·) (kcv_step rows V) P

theorem cdv_rstep_length (rows : List (List SatSym)) (P V : Str) (hP : P.length = rows.length) :
    (cdv_rstep rows P V).length = rows.length := by
  simp [cdv_rstep, kcv_step_length, hP]

def cdv_round : Cmd :=
  .seq (move 3 2) (.seq (moveTwo 2 3 7) (.seq (kcv_lyL false) (.seq (move 7 2) (.seq (move 2 3)
    (.seq (drain 4) (.seq (drain 8) (.seq (drain 9) (.seq cdv_andL (.seq (move 10 12)
    (.seq dsv_aL (.seq (move 7 3) (.seq (move 5 4) (move 10 9)))))))))))))

/-- Time bound of a restricted round. -/
def cdv_Tr (rows : List (List SatSym)) : ℕ := 40 * (enc rows).length + 40

theorem cdv_ex_round (R G : Str) (rows : List (List SatSym))
    (hrs : ∀ r ∈ rows, sep ∉ r) (P V : Str) (hP : P.length = rows.length)
    (hV : V.length = rows.length) (k : ℕ) :
    ExecLe cdv_round
      (kcv_st R (enc rows) V [] (List.replicate k true) [] (dsv_dm rows V []) V [] G
        P.reverse [])
      (.norm (kcv_st R (enc rows) (cdv_rstep rows P V) []
          (List.replicate (rows.length + k - (cdv_rstep rows P V).count true) true) []
          (dsv_dm rows (cdv_rstep rows P V) []) (cdv_rstep rows P V) [] G P.reverse []))
      (cdv_Tr rows) := by
  obtain ⟨n, hn⟩ : ∃ n, rows.length = n := ⟨_, rfl⟩
  rw [hn] at hV hP
  rw [hn]
  set L := enc rows
  set Dm := dsv_dm rows V []
  set H := P.reverse
  have hEl : L.length = 2 * ((rows.map List.length).sum + n) := by
    rw [← hn]; exact dsv_enc_length rows
  have hDm : Dm.length ≤ (rows.map List.length).sum := by
    have := kcv_dm_length rows V []; simp only [List.length_nil, Nat.zero_add] at this
    exact this
  have hTr : cdv_Tr rows = 40 * L.length + 40 := rfl
  have hM1 := exec_move (a := 3) (b := 2) (by decide) L
    (kcv_st R L V [] (List.replicate k true) [] Dm V [] G H []) rfl
  simp only [kcv_u3, kcv_st_2, List.append_nil] at hM1
  have hM2 := exec_moveTwo (s := 2) (a := 3) (b := 7) (by decide) (by decide) (by decide)
    L.reverse (update (kcv_st R [] V [] (List.replicate k true) [] Dm V [] G H []) 2 L.reverse)
    (by simp)
  simp only [List.reverse_reverse] at hM2
  simp [kcv_u2] at hM2
  have hL := kcv_ex_ly false R V L G rows (List.replicate k true) Dm V H [] hrs
  rw [hn, List.drop_eq_nil_of_le (as := V) (by omega)] at hL
  simp only [List.append_nil, List.replicate_append_replicate] at hL
  have hc0 : kcv_cost false n V = 0 := by simp [kcv_cost]
  rw [hc0, if_pos (Nat.zero_le _), List.drop_zero] at hL
  unfold cdv_round
  set S := kcv_step rows V
  have hS : kcv_lay V rows Dm V = S := rfl
  rw [hS] at hL
  have hSl : S.length = n := by rw [← hn]; exact kcv_step_length rows V
  have hM3 := exec_move (a := 7) (b := 2) (by decide) L
    (kcv_st R [] V [] (List.replicate (n + k) true) L (Dm.drop n) [] [] G H S.reverse) rfl
  simp only [kcv_u7, kcv_st_2, List.append_nil] at hM3
  have hM4 := exec_move (a := 2) (b := 3) (by decide) L.reverse
    (update (kcv_st R [] V [] (List.replicate (n + k) true) [] (Dm.drop n)
      [] [] G H S.reverse) 2 L.reverse) (by simp)
  simp only [List.reverse_reverse] at hM4
  simp [kcv_u2] at hM4
  have hD4 := exec_drain 4 V _ (kcv_st_4 (R := R) (Q := L) (W := [])
    (K := List.replicate (n + k) true) (C := []) (D := Dm.drop n) (E := [])
    (F := []) (G := G) (H := H) (I := S.reverse))
  rw [kcv_u4] at hD4
  have hD8 := exec_drain 8 (Dm.drop n) _ (kcv_st_8 (R := R) (Q := L) (V := []) (W := [])
    (K := List.replicate (n + k) true) (C := []) (E := [])
    (F := []) (G := G) (H := H) (I := S.reverse))
  rw [kcv_u8] at hD8
  have hD9 := exec_drain 9 [] _ (kcv_st_9 (R := R) (Q := L) (V := []) (W := [])
    (K := List.replicate (n + k) true) (C := []) (D := []) (F := [])
    (G := G) (H := H) (I := S.reverse))
  rw [kcv_u9] at hD9
  -- the conjunction
  have hA := cdv_ex_and L [] [] (List.replicate (n + k) true) [] [] [] G S.reverse H R []
    (by simp [H, hSl, hP])
  set S' := cdv_rstep rows P V
  have hzw : List.zipWith (· && ·) S.reverse H = S'.reverse := by
    simp only [H, S', cdv_rstep]
    rw [List.reverse_zipWith (by rw [hSl, hP])]
  rw [hzw, List.reverse_reverse, List.reverse_reverse, List.append_nil] at hA
  have hS'l : S'.length = n := by rw [← hn]; exact cdv_rstep_length rows P V (hP.trans hn.symm)
  have hM5 := exec_move (a := 10) (b := 12) (by decide) P
    (kcv_st (S' ++ R) L [] [] (List.replicate (n + k) true) [] [] [] P G [] []) rfl
  simp only [kcv_u10, kcv_u12, kcv_st_12, List.append_nil] at hM5
  have hP1 := kcv_frame (c := dsv_aL) (by decide) G H []
    (dsv_ex_pass1 rows (S' ++ R) [] [] [] [] (n + k) hrs)
  rw [hn, ← hS'l, kcv_pad_app, List.drop_left, hS'l,
    kcv_dm_app rows S' R [] (hS'l.trans hn.symm)] at hP1
  have hcnt : S'.count true ≤ n + k := by
    have := List.count_le_length (a := true) (l := S'); omega
  rw [if_pos hcnt] at hP1
  simp only [kcv_gres, kcv_st_glue, List.append_nil] at hP1
  have hM6 := exec_move (a := 7) (b := 3) (by decide) _ _ (kcv_st_7 (R := R) (Q := [])
    (V := []) (W := S'.reverse) (C := L.reverse) (K := List.replicate (n + k - S'.count true) true)
    (D := dsv_dm rows S' []) (E := []) (F := S'.reverse) (G := G) (H := H) (I := []))
  simp only [kcv_u7, kcv_u3, kcv_st_3, List.reverse_reverse, List.append_nil] at hM6
  have hM7 := exec_move (a := 5) (b := 4) (by decide) _ _ (kcv_st_5 (R := R) (Q := L)
    (V := []) (W := S'.reverse) (K := List.replicate (n + k - S'.count true) true) (C := [])
    (D := dsv_dm rows S' []) (E := []) (F := S'.reverse) (G := G) (H := H) (I := []))
  simp only [kcv_u5, kcv_u4, kcv_st_4, List.reverse_reverse, List.append_nil] at hM7
  have hM8 := exec_move (a := 10) (b := 9) (by decide) _ _ (kcv_st_10 (R := R) (Q := L)
    (V := S') (W := []) (K := List.replicate (n + k - S'.count true) true)
    (C := []) (D := dsv_dm rows S' []) (E := []) (F := S'.reverse) (G := G) (H := H) (I := []))
  simp only [kcv_u10, kcv_u9, kcv_st_9, List.reverse_reverse, List.append_nil] at hM8
  have := (ExecLe.of hM1).seq_norm ((ExecLe.of hM2).seq_norm (hL.seq_norm
    ((ExecLe.of hM3).seq_norm ((ExecLe.of hM4).seq_norm
    ((ExecLe.of hD4).seq_norm ((ExecLe.of hD8).seq_norm ((ExecLe.of hD9).seq_norm
    (hA.seq_norm ((ExecLe.of hM5).seq_norm (hP1.seq_norm ((ExecLe.of hM6).seq_norm
    ((ExecLe.of hM7).seq_norm (ExecLe.of hM8)))))))))))))
  refine this.cast rfl ?_
  have hdl : (Dm.drop n).length ≤ (rows.map List.length).sum := by
    rw [List.length_drop]; omega
  rw [hTr]
  simp only [List.length_reverse, List.length_nil, hV, hSl, hS'l, hP]
  omega

/-! ## The rounds -/

def cdv_rB : Cmd := .pop 11 .brk cdv_round cdv_round

def cdv_rL : Cmd := .loop cdv_rB

/-- `t` restricted rounds from `V`. -/
def cdv_rit (rows : List (List SatSym)) (P : Str) : ℕ → Str → Str
  | 0, V => V
  | t + 1, V => cdv_rit rows P t (cdv_rstep rows P V)

theorem cdv_rit_length (rows : List (List SatSym)) (P : Str) (hP : P.length = rows.length) :
    ∀ (t : ℕ) (V : Str), V.length = rows.length → (cdv_rit rows P t V).length = rows.length
  | 0, _, h => h
  | t + 1, V, _ => cdv_rit_length rows P hP t _ (cdv_rstep_length rows P V hP)

theorem cdv_ex_rL (R : Str) (rows : List (List SatSym)) (hrs : ∀ r ∈ rows, sep ∉ r)
    (P : Str) (hP : P.length = rows.length) :
    ∀ (G : Str) (V : Str) (k : ℕ), V.length = rows.length → ∃ k',
    ExecLe cdv_rL
      (kcv_st R (enc rows) V [] (List.replicate k true) [] (dsv_dm rows V []) V [] G
        P.reverse [])
      (.norm (kcv_st R (enc rows) (cdv_rit rows P G.length V) [] (List.replicate k' true) []
          (dsv_dm rows (cdv_rit rows P G.length V) []) (cdv_rit rows P G.length V) [] []
          P.reverse []))
      (G.length * (cdv_Tr rows + 1) + 2)
  | [], V, k, _ => ⟨k, (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast
      (by simp [cdv_rit]) (by omega)⟩
  | g :: G, V, k, hV => by
    have hr := cdv_ex_round R G rows hrs P V hP hV k
    obtain ⟨k', ih⟩ := cdv_ex_rL R rows hrs P hP G (cdv_rstep rows P V) _
      (cdv_rstep_length rows P V hP)
    have hb : ExecLe cdv_rB (kcv_st R (enc rows) V [] (List.replicate k true) []
        (dsv_dm rows V []) V [] (g :: G) P.reverse []) _ _ :=
      ExecLe.pop_same (b := g) (s := G) rfl (by rw [kcv_u11]; exact hr)
    refine ⟨k', (ExecLe.loop_norm hb ih).cast ?_ ?_⟩
    swap
    · simp only [List.length_cons, Nat.succ_mul]; omega
    simp only [cdv_rit, List.length_cons]

end Pnp.Karp.ConnDS
