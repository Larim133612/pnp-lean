import Pnp.Karp.TwoFlowVerC

/-!
# DIRECTED TWO-COMMODITY INTEGRAL FLOW ∈ NP: the whole verifier program

`tcv_ver`: `phaseA`, `trimC 2`, `move 2 3` (the code of the rows `s₁ :: t₁ :: s₂ :: t₂ :: r₁ ::
r₂ :: M` on stack `3`), then `tcv_main`: read the markers of `s₁, t₁, s₂, t₂` and the unary
`r₁, r₂` (halt `false` if a row is missing), count the rows of `M` (`n`), compute the arc bits
`A`, set `E := [true]`, `Nv := true^n`, run the vertex loop and the final check.

`tcv_exec_ver`: the program halts with `tcv_vres (dec z).1 (dec z).2` within `tcv_Tver |z|`
steps.
-/

namespace Pnp.Karp.TwoFlow

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.GraphPart Classical

/-! ## Semantics -/

/-- The arc bits of the matrix `M` (`n` per row). -/
def tcv_Am (M : List (List SatSym)) : Str := M.flatMap (tcv_pb M.length)

/-- The data of the instance rows `s₁ :: t₁ :: s₂ :: t₂ :: r₁ :: r₂ :: M` and certificate `y`. -/
def tcv_p (s1 t1 s2 t2 r1 r2 : List SatSym) (M : List (List SatSym)) (y : Str) : TI :=
  ⟨y, tcv_Am M, M.length, s1.length, t1.length, s2.length, t2.length, r1.length, r2.length⟩

/-- What the verifier accepts. -/
def tcv_ok (p : TI) : Prop :=
  ((p.n = 0 ∨ ¬ tcv_rbad p.y p.A p.n p.n) ∧ ∀ j < p.n, tcv_vok p j) ∧
    ((tcv_mk p.t1 p.n = [] ∨ p.r1 = 0) ∧ (tcv_mk p.t2 p.n = [] ∨ p.r2 = 0))

/-- The answer of the verifier on the rows `rows` and the certificate `y`. -/
noncomputable def tcv_vc (rows : List (List SatSym)) (y : Str) : Bool :=
  match rows with
  | s1 :: t1 :: s2 :: t2 :: r1 :: r2 :: M => decide (tcv_ok (tcv_p s1 t1 s2 t2 r1 r2 M y))
  | _ => false

/-- The answer of the verifier on `(w, y)`. -/
noncomputable def tcv_vres (w : List SatSym) (y : Str) : Bool := tcv_vc (clauses w) y

/-! ## Reading rows, on records -/

/-- `(r ++ [sep])`'s code, reversed (the junk of a row read). -/
def tcv_J (r : List SatSym) : Str := (r.flatMap ic ++ [false, false]).reverse

theorem tcv_J_length (r : List SatSym) : (tcv_J r).length = 2 * r.length + 2 := by
  simp only [tcv_J, List.length_reverse, List.length_append, length_flatMap_ic]; simp

theorem tcv_ex_rd4 (s : TS) (r : List SatSym) (t : List (List SatSym)) (hs : sep ∉ r)
    (h : s.Q = enc (r :: t)) (hk : s.S1 = []) :
    ExecLe (tcv_rdM 4) s.st (.norm
      { s with Q := enc t, G := tcv_J r ++ s.G, S1 := List.replicate r.length true ++ [false] }.st) (6 * r.length + 8) := by
  have := tcv_ex_rdM 4 (by decide) (by decide) s r t hs h hk
  simp only [tcv_u3, tcv_u2, tcv_u4] at this; exact this

theorem tcv_ex_rd5 (s : TS) (r : List SatSym) (t : List (List SatSym)) (hs : sep ∉ r)
    (h : s.Q = enc (r :: t)) (hk : s.T1 = []) :
    ExecLe (tcv_rdM 5) s.st (.norm
      { s with Q := enc t, G := tcv_J r ++ s.G, T1 := List.replicate r.length true ++ [false] }.st) (6 * r.length + 8) := by
  have := tcv_ex_rdM 5 (by decide) (by decide) s r t hs h hk
  simp only [tcv_u3, tcv_u2, tcv_u5] at this; exact this

theorem tcv_ex_rd6 (s : TS) (r : List SatSym) (t : List (List SatSym)) (hs : sep ∉ r)
    (h : s.Q = enc (r :: t)) (hk : s.S2 = []) :
    ExecLe (tcv_rdM 6) s.st (.norm
      { s with Q := enc t, G := tcv_J r ++ s.G, S2 := List.replicate r.length true ++ [false] }.st) (6 * r.length + 8) := by
  have := tcv_ex_rdM 6 (by decide) (by decide) s r t hs h hk
  simp only [tcv_u3, tcv_u2, tcv_u6] at this; exact this

theorem tcv_ex_rd7 (s : TS) (r : List SatSym) (t : List (List SatSym)) (hs : sep ∉ r)
    (h : s.Q = enc (r :: t)) (hk : s.T2 = []) :
    ExecLe (tcv_rdM 7) s.st (.norm
      { s with Q := enc t, G := tcv_J r ++ s.G, T2 := List.replicate r.length true ++ [false] }.st) (6 * r.length + 8) := by
  have := tcv_ex_rdM 7 (by decide) (by decide) s r t hs h hk
  simp only [tcv_u3, tcv_u2, tcv_u7] at this; exact this

theorem tcv_ex_rd8 (s : TS) (r : List SatSym) (t : List (List SatSym)) (hs : sep ∉ r)
    (h : s.Q = enc (r :: t)) (hk : s.R1 = []) :
    ExecLe (gpv_rd 8 [true]) s.st (.norm
      { s with Q := enc t, G := tcv_J r ++ s.G, R1 := List.replicate r.length true }.st) (6 * r.length + 7) := by
  have := gpv_ex_rd 8 [true] (by decide) (by decide) r t s.st hs (by simpa using h)
  simp only [tcv_u3, tcv_u2, tcv_u8, tcv_s2, tcv_s8, hk, List.flatten_replicate_singleton,
    List.append_nil] at this
  exact this

theorem tcv_ex_rd9 (s : TS) (r : List SatSym) (t : List (List SatSym)) (hs : sep ∉ r)
    (h : s.Q = enc (r :: t)) (hk : s.R2 = []) :
    ExecLe (gpv_rd 9 [true]) s.st (.norm
      { s with Q := enc t, G := tcv_J r ++ s.G, R2 := List.replicate r.length true }.st) (6 * r.length + 7) := by
  have := gpv_ex_rd 9 [true] (by decide) (by decide) r t s.st hs (by simpa using h)
  simp only [tcv_u3, tcv_u2, tcv_u9, tcv_s2, tcv_s9, hk, List.flatten_replicate_singleton,
    List.append_nil] at this
  exact this


/-! ## After the reads -/

theorem tcv_pb_length : ∀ (k : ℕ) (r : List SatSym), (tcv_pb k r).length = k
  | 0, _ => rfl
  | k + 1, r => by simp [tcv_pb, tcv_pb_length k]

theorem tcv_fpb_length (k : ℕ) : ∀ M : List (List SatSym),
    (M.flatMap (tcv_pb k)).length = M.length * k
  | [] => by simp
  | r :: M => by
    simp only [List.flatMap_cons, List.length_append, tcv_pb_length, tcv_fpb_length k M,
      List.length_cons, Nat.succ_mul]
    omega

theorem tcv_Am_length (M : List (List SatSym)) : (tcv_Am M).length = M.length * M.length :=
  tcv_fpb_length _ M

/-- The state after the reads. -/
def tcv_st6 (y G : Str) (M : List (List SatSym)) (a b c d e f : ℕ) : TS :=
  ⟨y, G, enc M, List.replicate a true ++ [false], List.replicate b true ++ [false],
    List.replicate c true ++ [false], List.replicate d true ++ [false], List.replicate e true,
    List.replicate f true, [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩

def tcv_post : Cmd :=
  .seq (copyVia 3 19 1) (.seq tcv_cntL (.seq tcv_aL (.seq (move 19 11) (.seq (drain 2)
    (.seq (.push 15 true) (.seq (copyVia 10 14 1) (.seq tcv_vL tcv_fin)))))))

theorem tcv_enc_sum (M : List (List SatSym)) :
    (M.map List.length).sum + M.length ≤ (enc M).length := by
  rw [gpv_enc_length]; omega

theorem tcv_ex_post (y G : Str) (M : List (List SatSym)) (a b c d e f : ℕ)
    (hs : ∀ r ∈ M, sep ∉ r) :
    ExecLe tcv_post (tcv_st6 y G M a b c d e f).st
      (.halt (decide (tcv_ok ⟨y, tcv_Am M, M.length, a, b, c, d, e, f⟩)))
      (200 * ((enc M).length + y.length + e + f + G.length + 1) ^ 3) := by
  set n := M.length with hn
  set p : TI := ⟨y, tcv_Am M, n, a, b, c, d, e, f⟩
  set s6 := tcv_st6 y G M a b c d e f
  have c1 := tcv_ex_cv0 (a := 3) (b := 19) (by decide) (by decide) (by decide) s6 (enc M) rfl rfl
  rw [tcv_u19] at c1
  have hc := tcv_ex_cntL M { s6 with Ac := enc M } hs rfl
  set s8 : TS := { { s6 with Ac := enc M } with
    Ac := [], G := (enc M).reverse ++ G, N := List.replicate n true ++ [] }
  have ha := tcv_ex_aL n M s8 hs rfl rfl (by simp [s8])
  set s9 : TS := { s8 with
    Q := [], Ac := (M.flatMap (tcv_pb n)).reverse ++ [], G := tcv_jk n M ++ ((enc M).reverse ++ G) }
  have hm := ExecLe.of (exec_move (a := 19) (b := 11) (by decide) _ s9.st rfl)
  rw [tcv_u19, tcv_u11] at hm
  set s10 : TS := { { s9 with Ac := [] } with A := (s9.st 19).reverse ++ s9.st 11 }
  have hd := tcv_ex_dr 2 s10
  rw [tcv_u2] at hd
  have hp := ExecLe.push 15 true { s10 with G := [] }.st
  rw [tcv_u15] at hp
  set s12 : TS := { { s10 with G := [] } with E := true :: { s10 with G := [] }.st 15 }
  have hv := tcv_ex_cv0 (a := 10) (b := 14) (by decide) (by decide) (by decide) s12
    (List.replicate n true) (by simp [s12, s10, s9, s8]) rfl
  rw [tcv_u14, List.length_replicate] at hv
  have e13 : { s12 with Nv := List.replicate n true } = tcv_cs p 0 n := by
    simp [s12, s10, s9, s8, s6, tcv_st6, tcv_cs, p, tcv_mk, tcv_E, tcv_Am, hn]
  rw [e13] at hv
  have hL := tcv_ex_vL p n 0 (by simp [p])
  simp only [Nat.zero_add] at hL
  have hf := tcv_ex_fin (tcv_cs p n 0)
  have hpre : ∀ (r : Res) (T : ℕ), ExecLe (.seq tcv_vL tcv_fin) (tcv_cs p 0 n).st r T →
      ExecLe tcv_post s6.st r (5 * (enc M).length + 4 + (5 * (M.map List.length).sum +
        8 * M.length + 2 + (M.length * (11 * n + 15) + 5 * (M.map List.length).sum + 2 +
        (2 * (s9.st 19).length + 2 + (2 * (s10.st 2).length + 2 + (1 + (5 * n + 4 + T))))))) :=
    fun r T h => c1.seq_norm (hc.seq_norm (ha.seq_norm (hm.seq_norm (hd.seq_norm
      (hp.seq_norm (hv.seq_norm h))))))
  have h19 : (s9.st 19).length = n * n := by
    show ((M.flatMap (tcv_pb n)).reverse ++ []).length = n * n
    rw [List.length_append, List.length_reverse, tcv_fpb_length]; simp [hn]
  have h2 : (s10.st 2).length ≤ 2 * (enc M).length + G.length := by
    have := tcv_jk_length n M
    simp [s10, s9]; omega
  have hS := tcv_enc_sum M
  have hCv : tcv_Cv p ≤ 7 * y.length + 67 * (n * n) + 60 * n + 8 * e + 8 * f + 100 := by
    unfold tcv_Cv; simp only [p, tcv_Am_length, ← hn]; nlinarith
  set K := (enc M).length + y.length + e + f + G.length with hK
  have hnK : n ≤ K := by omega
  have hnn : n * n ≤ K * K := Nat.mul_le_mul hnK hnK
  have hnnn : n * (n * n) ≤ K * (K * K) := Nat.mul_le_mul hnK hnn
  have hCvK : tcv_Cv p + 1 ≤ 200 * (K + 1) * (K + 1) := by nlinarith
  have hvl : n * (tcv_Cv p + 1) ≤ (K + 1) * (200 * (K + 1) * (K + 1)) :=
    Nat.mul_le_mul (by omega) hCvK
  have hcost : ∀ T, T ≤ n * (tcv_Cv p + 1) + 2 + 7 →
      5 * (enc M).length + 4 + (5 * (M.map List.length).sum +
        8 * M.length + 2 + (M.length * (11 * n + 15) + 5 * (M.map List.length).sum + 2 +
        (2 * (s9.st 19).length + 2 + (2 * (s10.st 2).length + 2 + (1 + (5 * n + 4 + T)))))) ≤
      200 * ((enc M).length + y.length + e + f + G.length + 1) ^ 3 := by
    intro T hT
    rw [← hK, h19, ← hn]
    have e3 : (K + 1) ^ 3 = (K + 1) * ((K + 1) * (K + 1)) := by ring
    rw [e3]
    nlinarith
  by_cases hc0 : (n = 0 ∨ ¬ tcv_rbad p.y p.A p.n p.n) ∧ ∀ j < n, tcv_vok p j
  · rw [if_pos hc0] at hL
    refine (hpre _ _ (hL.seq_norm hf)).cast ?_ (hcost _ le_rfl)
    congr 1
    rw [decide_eq_decide]
    exact ⟨fun h => ⟨hc0, by simpa [tcv_cs, List.replicate_eq_nil_iff] using h⟩,
      fun h => by simpa [tcv_cs, List.replicate_eq_nil_iff] using h.2⟩
  · rw [if_neg hc0] at hL
    refine (hpre _ _ (ExecLe.seq_halt hL)).cast ?_ (hcost _ (by omega))
    congr 1
    symm
    rw [decide_eq_false_iff_not]
    exact fun h => hc0 h.1


/-! ## The whole verifier -/

def tcv_main : Cmd :=
  .seq (tcv_rdM 4) (.seq (tcv_rdM 5) (.seq (tcv_rdM 6) (.seq (tcv_rdM 7)
    (.seq (gpv_rd 8 [true]) (.seq (gpv_rd 9 [true]) tcv_post)))))

def tcv_ver : Cmd := .seq phaseA (.seq (trimC 2) (.seq (move 2 3) tcv_main))

/-- The fresh record with the certificate `y`, junk `G` and the code `Q` of the rows. -/
def tcv_fresh (y G Q : Str) : TS :=
  ⟨y, G, Q, [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩

theorem tcv_ex_main (y : Str) (rows : List (List SatSym)) (hs : ∀ r ∈ rows, sep ∉ r) :
    ExecLe tcv_main (tcv_fresh y [] (enc rows)).st (.halt (tcv_vc rows y))
      (20000 * ((enc rows).length + y.length + 1) ^ 3) := by
  have hE := gpv_enc_length rows
  have hp3 : (enc rows).length + y.length + 1 ≤ ((enc rows).length + y.length + 1) ^ 3 := by
    calc (enc rows).length + y.length + 1 = ((enc rows).length + y.length + 1) ^ 1 :=
          (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  rcases rows with _ | ⟨s1, _ | ⟨t1, _ | ⟨s2, _ | ⟨t2, _ | ⟨r1, _ | ⟨r2, M⟩⟩⟩⟩⟩⟩
  · exact (ExecLe.seq_halt (tcv_ex_rdM_nil 4 (by decide) _ rfl)).cast rfl (by omega)
  · have h1 := tcv_ex_rd4 (tcv_fresh y [] (enc [s1])) s1 [] (hs _ (by simp)) rfl rfl
    refine (h1.seq_norm (ExecLe.seq_halt (tcv_ex_rdM_nil 5 (by decide) _ ?_))).cast rfl ?_
    · rfl
    · simp at hE; linarith
  · have h1 := tcv_ex_rd4 (tcv_fresh y [] (enc [s1, t1])) s1 _ (hs _ (by simp)) rfl rfl
    refine (h1.seq_norm ((tcv_ex_rd5 _ t1 [] (hs _ (by simp)) ?_ ?_).seq_norm
      (ExecLe.seq_halt (tcv_ex_rdM_nil 6 (by decide) _ ?_)))).cast rfl ?_
    all_goals first | exact rfl | (simp at hE; linarith)
  · have h1 := tcv_ex_rd4 (tcv_fresh y [] (enc [s1, t1, s2])) s1 _ (hs _ (by simp)) rfl rfl
    refine (h1.seq_norm ((tcv_ex_rd5 _ t1 [s2] (hs _ (by simp)) ?_ ?_).seq_norm
      ((tcv_ex_rd6 _ s2 [] (hs _ (by simp)) ?_ ?_).seq_norm
      (ExecLe.seq_halt (tcv_ex_rdM_nil 7 (by decide) _ ?_))))).cast rfl ?_
    all_goals first | exact rfl | (simp at hE; linarith)
  · have h1 := tcv_ex_rd4 (tcv_fresh y [] (enc [s1, t1, s2, t2])) s1 _ (hs _ (by simp)) rfl rfl
    refine (h1.seq_norm ((tcv_ex_rd5 _ t1 [s2, t2] (hs _ (by simp)) ?_ ?_).seq_norm
      ((tcv_ex_rd6 _ s2 [t2] (hs _ (by simp)) ?_ ?_).seq_norm
      ((tcv_ex_rd7 _ t2 [] (hs _ (by simp)) ?_ ?_).seq_norm
      (ExecLe.seq_halt (gpv_ex_rd_nil 8 [true] _ ?_)))))).cast rfl ?_
    all_goals first | exact rfl | (simp at hE; linarith)
  · have h1 := tcv_ex_rd4 (tcv_fresh y [] (enc [s1, t1, s2, t2, r1])) s1 _ (hs _ (by simp)) rfl
      rfl
    refine (h1.seq_norm ((tcv_ex_rd5 _ t1 [s2, t2, r1] (hs _ (by simp)) ?_ ?_).seq_norm
      ((tcv_ex_rd6 _ s2 [t2, r1] (hs _ (by simp)) ?_ ?_).seq_norm
      ((tcv_ex_rd7 _ t2 [r1] (hs _ (by simp)) ?_ ?_).seq_norm
      ((tcv_ex_rd8 _ r1 [] (hs _ (by simp)) ?_ ?_).seq_norm
      (ExecLe.seq_halt (gpv_ex_rd_nil 9 [true] _ ?_))))))).cast rfl ?_
    all_goals first | exact rfl | (simp at hE; linarith)
  · have hM : ∀ r ∈ M, sep ∉ r := fun r hr => hs r (by simp [hr])
    have h1 := tcv_ex_rd4 (tcv_fresh y [] (enc (s1 :: t1 :: s2 :: t2 :: r1 :: r2 :: M))) s1 _
      (hs _ (by simp)) rfl rfl
    set G0 := tcv_J r2 ++ (tcv_J r1 ++ (tcv_J t2 ++ (tcv_J s2 ++ (tcv_J t1 ++ (tcv_J s1 ++ [])))))
    have hP := tcv_ex_post y G0 M s1.length t1.length s2.length t2.length r1.length r2.length hM
    have e6 : tcv_st6 y G0 M s1.length t1.length s2.length t2.length r1.length r2.length =
        { { { { { { tcv_fresh y [] (enc (s1 :: t1 :: s2 :: t2 :: r1 :: r2 :: M)) with
          Q := enc (t1 :: s2 :: t2 :: r1 :: r2 :: M), G := tcv_J s1 ++ [],
          S1 := List.replicate s1.length true ++ [false] } with
          Q := enc (s2 :: t2 :: r1 :: r2 :: M), G := tcv_J t1 ++ (tcv_J s1 ++ []),
          T1 := List.replicate t1.length true ++ [false] } with
          Q := enc (t2 :: r1 :: r2 :: M), G := tcv_J s2 ++ (tcv_J t1 ++ (tcv_J s1 ++ [])),
          S2 := List.replicate s2.length true ++ [false] } with
          Q := enc (r1 :: r2 :: M), G := tcv_J t2 ++ (tcv_J s2 ++ (tcv_J t1 ++ (tcv_J s1 ++ []))),
          T2 := List.replicate t2.length true ++ [false] } with
          Q := enc (r2 :: M),
          G := tcv_J r1 ++ (tcv_J t2 ++ (tcv_J s2 ++ (tcv_J t1 ++ (tcv_J s1 ++ [])))),
          R1 := List.replicate r1.length true } with
          Q := enc M, G := G0, R2 := List.replicate r2.length true } := rfl
    rw [e6] at hP
    refine (h1.seq_norm ((tcv_ex_rd5 _ t1 (s2 :: t2 :: r1 :: r2 :: M) (hs _ (by simp)) ?_ ?_).seq_norm
      ((tcv_ex_rd6 _ s2 (t2 :: r1 :: r2 :: M) (hs _ (by simp)) ?_ ?_).seq_norm
      ((tcv_ex_rd7 _ t2 (r1 :: r2 :: M) (hs _ (by simp)) ?_ ?_).seq_norm
      ((tcv_ex_rd8 _ r1 (r2 :: M) (hs _ (by simp)) ?_ ?_).seq_norm
      ((tcv_ex_rd9 _ r2 M (hs _ (by simp)) ?_ ?_).seq_norm hP)))))).cast rfl ?_
    all_goals try exact rfl
    have hG : G0.length ≤ (enc (s1 :: t1 :: s2 :: t2 :: r1 :: r2 :: M)).length := by
      simp only [G0, List.length_append, tcv_J_length, List.length_nil]
      simp at hE; omega
    have hEM : (enc M).length + 2 * (s1.length + t1.length + s2.length + t2.length + r1.length +
        r2.length) ≤ (enc (s1 :: t1 :: s2 :: t2 :: r1 :: r2 :: M)).length := by
      rw [gpv_enc_length M]; simp at hE; omega
    set L := (enc (s1 :: t1 :: s2 :: t2 :: r1 :: r2 :: M)).length + y.length
    have hK : (enc M).length + y.length + r1.length + r2.length + G0.length + 1 ≤ 4 * (L + 1) := by
      omega
    have hK3 : ((enc M).length + y.length + r1.length + r2.length + G0.length + 1) ^ 3 ≤
        (4 * (L + 1)) ^ 3 := Nat.pow_le_pow_left hK 3
    have e64 : (4 * (L + 1)) ^ 3 = 64 * (L + 1) ^ 3 := by ring
    rw [e64] at hK3
    have hsm : 6 * s1.length + 8 + (6 * t1.length + 8 + (6 * s2.length + 8 + (6 * t2.length + 8 +
        (6 * r1.length + 7 + (6 * r2.length + 7))))) ≤ 46 * (L + 1) ^ 3 := by
      have : L + 1 ≤ (L + 1) ^ 3 := by
        calc L + 1 = (L + 1) ^ 1 := (pow_one _).symm
          _ ≤ (L + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have : 200 * ((enc M).length + y.length + r1.length + r2.length + G0.length + 1) ^ 3 ≤
        12800 * (L + 1) ^ 3 := by omega
    omega

/-- The cost bound of the verifier. -/
def tcv_Tver (L : ℕ) : ℕ := 3 * L + 4 + (4 * L + 6 + (2 * L + 2 + 20000 * (L + 1) ^ 3))

theorem tcv_init (z : Str) : (init [z]).stk = (tcv_fresh z [] []).st := by
  funext j
  rcases j with _ | j
  · rfl
  · have e : (init [z]).stk (j + 1) = [] := by simp [init]
    rw [e]
    simp only [TS.st, tcv_fresh, Nat.add_one_ne_zero, if_false, ite_self]

theorem tcv_exec_ver (z : Str) :
    ExecLe tcv_ver (init [z]).stk (.halt (tcv_vres (dec z).1 (dec z).2)) (tcv_Tver z.length) := by
  have hl := dec_length z
  set w := (dec z).1
  set y := (dec z).2
  rw [tcv_init]
  have h1 : ExecLe phaseA (tcv_fresh z [] []).st
      (.norm (tcv_fresh y (w.flatMap ic).reverse []).st) (3 * z.length + 4) :=
    (exec_phaseA z _ rfl).cast (by simp [tcv_fresh, w, y]) le_rfl
  have h2 : ExecLe (trimC 2) (tcv_fresh y (w.flatMap ic).reverse []).st
      (.norm (tcv_fresh y ((trunc w).flatMap ic).reverse []).st) (4 * w.length + 6) :=
    (exec_trimC_word 2 w _ (by simp [tcv_fresh])).cast (by simp [tcv_fresh]) le_rfl
  have hc : (trunc w).flatMap ic = enc (clauses w) := rfl
  have h3 : ExecLe (move 2 3) (tcv_fresh y ((trunc w).flatMap ic).reverse []).st
      (.norm (tcv_fresh y [] (enc (clauses w))).st)
      (2 * ((trunc w).flatMap ic).length + 2) :=
    (ExecLe.of (exec_move (a := 2) (b := 3) (by decide) _ _ rfl)).cast
      (by simp [tcv_fresh, hc]) (by simp [tcv_fresh])
  have h4 := tcv_ex_main y (clauses w) (sep_not_mem_clauses w)
  have hL : (enc (clauses w)).length + y.length ≤ z.length := by
    rw [← hc, length_flatMap_ic]
    have := length_trunc_le w
    omega
  have hL' : ((trunc w).flatMap ic).length ≤ z.length := by rw [hc]; omega
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm h4))).cast rfl ?_
  unfold tcv_Tver
  have : 20000 * ((enc (clauses w)).length + y.length + 1) ^ 3 ≤ 20000 * (z.length + 1) ^ 3 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
  omega

theorem tcv_Tver_le (n : ℕ) : tcv_Tver n ≤ tb 18 n := by
  unfold tcv_Tver tb
  have h15 : 32768 ≤ (n + 2) ^ 15 := by
    calc 32768 = 2 ^ 15 := by norm_num
      _ ≤ (n + 2) ^ 15 := Nat.pow_le_pow_left (by omega) 15
  have e : (n + 2) ^ 18 = (n + 2) ^ 15 * (n + 2) ^ 3 := by ring
  rw [e]
  have h2 : 32768 * (n + 2) ^ 3 ≤ (n + 2) ^ 15 * (n + 2) ^ 3 := Nat.mul_le_mul_right _ h15
  have h3 : (n + 1) ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h4 : n + 2 ≤ (n + 2) ^ 3 := by
    calc n + 2 = (n + 2) ^ 1 := (pow_one _).symm
      _ ≤ (n + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

end Pnp.Karp.TwoFlow
