import Pnp.Karp.QAPVer

/-!
# QUADRATIC ASSIGNMENT ∈ NP: the outer loop

One step of the outer loop (`qv_ob`, as `siv_ob` of SUBGRAPH ISOMORPHISM) reads the block `X` of
the next facility `i`, checks it (one-hot, not used before), and runs the inner loop
`qv_inL` over all blocks `Y` of the certificate with the cost row `i`, decrementing the budget.
-/

namespace Pnp.Karp.QAP

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubIso Pnp.Karp.Tsp

theorem qv_nx_iter (o : Option (List SatSym)) : ∀ k, qv_nx^[k] o = o.map (qv_drop^[k])
  | 0 => by simp
  | k + 1 => by
    rw [iterate_succ_apply', qv_nx_iter o k, qv_nx, Option.map_map, iterate_succ']

/-- One step of the outer loop. -/
def qv_ob : Cmd :=
  .seq siv_obA (.seq (hv_mvo 0 21) (.seq (copyVia 20 0 10) (.seq (copyVia 19 22 10)
    (.seq (copyVia 8 23 10) (.seq qv_inL (.seq (siv_skR 2) (.seq (drain 23) (.seq (drain 0)
      (.seq (hv_mvo 21 0) (.seq (.push 8 false) (drain 6)))))))))))

/-- The invariant of the outer loop (apart from `R`, `P`, `I`, `Z`, `S`, `H`). -/
structure qv_OI (D : List (List SatSym)) (n h : ℕ) (C : Str) (s : siv_S) : Prop where
  hsc : qv_ScI D s.b
  hN : s.b.N = List.replicate n true
  hK : s.b.K = []
  hY : s.b.Y = []
  hX : s.b.X = []
  hF : s.b.F = []
  hS : s.b.S.length = n
  hNH : s.NH = List.replicate h true
  hC0 : s.C0 = C
  hRS : s.RS = []
  hK2 : s.K2 = []
  hDC : s.DC = []

/-- What the outer loop computes. -/
def qv_outF (D : List (List SatSym)) (n h : ℕ) (C : Str) :
    ℕ → Str → Str → Str → List (List SatSym) → ℕ → Bool
  | 0, _, _, _, _, _ => true
  | m + 1, R, S, Z, rs, b =>
      (hv_permOk (hv_tk n R) S && decide (qv_inC D n (hv_tk n R) h C Z rs.head? ≤ b)) &&
        qv_outF D n h C m (R.drop n) (hv_orV (hv_tk n R) S) (false :: Z) rs.tail
          (b - qv_inC D n (hv_tk n R) h C Z rs.head?)

theorem qv_ex_ob (D : List (List SatSym)) (n h : ℕ) (C : Str) (hsep : ∀ r ∈ D, sep ∉ r)
    (Lr LP b : ℕ) (rs : List (List SatSym)) (hrs : ∀ r ∈ rs, sep ∉ r) (s : siv_S)
    (hi : qv_OI D n h C s) (hP : s.b.P = enc rs) (hH : s.b.H = List.replicate b true)
    (hZ : s.b.Z.length ≤ h) (hR : s.b.R.length ≤ Lr) (hC : C.length ≤ Lr)
    (hLP : (enc rs).length ≤ LP) :
    ExecLe qv_ob s.st
      (if (hv_permOk (hv_tk n s.b.R) s.b.S &&
          decide (qv_inC D n (hv_tk n s.b.R) h C s.b.Z rs.head? ≤ b)) then
        .norm {s with
          b := {s.b with
            R := s.b.R.drop n, S := hv_orV (hv_tk n s.b.R) s.b.S, Z := false :: s.b.Z,
            P := enc rs.tail,
            H := List.replicate (b - qv_inC D n (hv_tk n s.b.R) h C s.b.Z rs.head?) true}}.st
      else .halt false)
      (siv_Tob n h Lr LP (qv_Tib n D LP)) := by
  obtain ⟨⟨hM, hQ, hCC, hG, hT, hRF, hCT, hXC⟩, hN, hK, hY, hX, hF, hS, hNH, hC0, hRS, hK2,
    hDC⟩ := hi
  rcases s with ⟨⟨R, M, P, Q, N, I, X, Y, Z, S, T, K, XC, F, H, RF, CT, CC, GG⟩, NH, C0, RS, K2, DC⟩
  simp only at *
  subst M Q CC GG T RF CT N K Y X XC F NH C0 RS K2 DC P H
  have hA := siv_lift (c := siv_obA) (by decide)
    (s := ⟨⟨R, enc D, enc rs, [], List.replicate n true, I, [], [], Z, S, [], [], [], [],
      List.replicate b true, [], [], [], []⟩, List.replicate h true, C, [], [], []⟩)
    (siv_ex_obA n _ rfl rfl rfl rfl rfl rfl rfl hS)
  rw [siv_glR_ite] at hA
  simp only [siv_glR_norm, siv_glR_halt] at hA
  unfold qv_ob
  by_cases hp : hv_permOk (hv_tk n R) S = true
  swap
  · rw [if_neg hp] at hA
    rw [if_neg (by simp [hp])]
    exact (ExecLe.seq_halt hA).cast rfl (by unfold siv_Tob; omega)
  rw [if_pos hp] at hA
  set X1 := hv_tk n R
  set R1 := R.drop n
  set S1 := hv_orV X1 S
  let mk : Str → Str → Str → Str → Str → Str → Str → siv_S := fun R P X RS K2 DC H =>
    ⟨⟨R, enc D, P, [], List.replicate n true, I, X, [], Z, S1, [], [], [], [], H, [], [], [], []⟩,
      List.replicate h true, C, RS, K2, DC⟩
  set Hb := List.replicate b true
  have h2 : ExecLe (hv_mvo 0 21) (mk R1 (enc rs) X1 [] [] [] Hb).st
      (.norm (mk [] (enc rs) X1 R1 [] [] Hb).st) (4 * R1.length + 4) :=
    (hv_ex_mvo (a := 0) (b := 21) (by decide) (by decide) (by decide)
      (mk R1 (enc rs) X1 [] [] [] Hb).st rfl).cast (by simp [mk]) (by simp [mk])
  have h3 : ExecLe (copyVia 20 0 10) (mk [] (enc rs) X1 R1 [] [] Hb).st
      (.norm (mk C (enc rs) X1 R1 [] [] Hb).st) (5 * C.length + 4) :=
    (hv_ex_copy (a := 20) (b := 0) (by decide) (by decide) (by decide)
      (mk [] (enc rs) X1 R1 [] [] Hb).st rfl).cast (by simp [mk]) (by simp [mk])
  have h4 : ExecLe (copyVia 19 22 10) (mk C (enc rs) X1 R1 [] [] Hb).st
      (.norm (mk C (enc rs) X1 R1 (List.replicate h true) [] Hb).st) (5 * h + 4) :=
    (hv_ex_copy (a := 19) (b := 22) (by decide) (by decide) (by decide)
      (mk C (enc rs) X1 R1 [] [] Hb).st rfl).cast (by simp [mk]) (by simp [mk])
  have h5 : ExecLe (copyVia 8 23 10) (mk C (enc rs) X1 R1 (List.replicate h true) [] Hb).st
      (.norm (mk C (enc rs) X1 R1 (List.replicate h true) Z Hb).st) (5 * Z.length + 4) :=
    (hv_ex_copy (a := 8) (b := 23) (by decide) (by decide) (by decide)
      (mk C (enc rs) X1 R1 (List.replicate h true) [] Hb).st rfl).cast (by simp [mk])
      (by simp [mk])
  have h6 := qv_ex_inL D n hsep (enc rs.tail) LP h rs.head? b
    (mk C (enc rs) X1 R1 (List.replicate h true) Z Hb)
    (fun r hr => hrs r (List.mem_of_mem_head? hr)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
    rfl (by simp [mk, X1, hv_length_tk]) (by simp [mk, siv_pc_head])
    (by rw [siv_pc_head]; exact hLP) rfl rfl
  simp only [mk] at h6
  have hR1 : R1.length ≤ Lr := by simp only [R1, List.length_drop]; omega
  unfold siv_Tob
  set cst := qv_inC D n X1 h C Z rs.head?
  by_cases hin : cst ≤ b
  swap
  · rw [if_neg hin] at h6
    rw [if_neg (by simp [hin])]
    refine (hA.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm
      (ExecLe.seq_halt h6)))))).cast rfl ?_
    generalize (h + 1) * (qv_Tib n D LP + 1) = W
    omega
  rw [if_pos hin] at h6
  rw [if_pos (by simp [hp, hin])]
  set C1 := C.drop (h * n)
  set P1 := siv_pc (qv_nx^[h] rs.head?) (enc rs.tail)
  set D1 := Z.drop h
  set H1 := List.replicate (b - cst) true
  have h6' : ExecLe qv_inL (mk C (enc rs) X1 R1 (List.replicate h true) Z Hb).st
      (.norm (mk C1 P1 X1 R1 [] D1 H1).st) ((h + 1) * (qv_Tib n D LP + 1)) :=
    h6.cast rfl le_rfl
  have hP1 : P1.length ≤ LP :=
    le_trans (by simpa [siv_pc_head] using qv_length_pc_iter rs.head? (enc rs.tail) h) hLP
  have h7 : ExecLe (siv_skR 2) (mk C1 P1 X1 R1 [] D1 H1).st
      (.norm (mk C1 (enc rs.tail) X1 R1 [] D1 H1).st) (3 * P1.length + 3) :=
    (siv_ex_skR_pc _ (qv_nx_iter_sep (fun r hr => hrs r (List.mem_of_mem_head? hr)) h)
      (enc rs.tail) (fun h0 => by
        rw [qv_nx_iter, Option.map_eq_none_iff] at h0
        rcases rs with _ | ⟨r, rs⟩ <;> simp_all [enc]) _ rfl).cast
      (by simp [mk]) (by simp [mk])
  have h8 : ExecLe (drain 23) (mk C1 (enc rs.tail) X1 R1 [] D1 H1).st
      (.norm (mk C1 (enc rs.tail) X1 R1 [] [] H1).st) (2 * D1.length + 2) :=
    (hv_ex_drain 23 _).cast (by simp [mk]) (by simp [mk])
  have h9 : ExecLe (drain 0) (mk C1 (enc rs.tail) X1 R1 [] [] H1).st
      (.norm (mk [] (enc rs.tail) X1 R1 [] [] H1).st) (2 * C1.length + 2) :=
    (hv_ex_drain 0 _).cast (by simp [mk]) (by simp [mk])
  have h10 : ExecLe (hv_mvo 21 0) (mk [] (enc rs.tail) X1 R1 [] [] H1).st
      (.norm (mk R1 (enc rs.tail) X1 [] [] [] H1).st) (4 * R1.length + 4) :=
    (hv_ex_mvo (a := 21) (b := 0) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [mk]) (by simp [mk])
  have h11 := ExecLe.push 8 false (mk R1 (enc rs.tail) X1 [] [] [] H1).st
  have h12 := hv_ex_drain 6 (update (mk R1 (enc rs.tail) X1 [] [] [] H1).st 8
    (false :: (mk R1 (enc rs.tail) X1 [] [] [] H1).st 8))
  have hD1 : D1.length ≤ h := by simp only [D1, List.length_drop]; omega
  have hC1 : C1.length ≤ Lr := by simp only [C1, List.length_drop]; omega
  refine (hA.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm (h6'.seq_norm
    (h7.seq_norm (h8.seq_norm (h9.seq_norm (h10.seq_norm (h11.seq_norm h12))))))))))).cast
    (by simp [mk]) ?_
  have hX1 : X1.length = n := hv_length_tk _ _
  simp [mk, hX1]
  generalize (h + 1) * (qv_Tib n D LP + 1) = W
  omega

def qv_outL : Cmd := .loop (.pop 5 (.halt true) qv_ob qv_ob)

theorem qv_ex_outL (D : List (List SatSym)) (n h : ℕ) (C : Str) (hsep : ∀ r ∈ D, sep ∉ r)
    (Lr LP : ℕ) (hC : C.length ≤ Lr) : ∀ (m : ℕ) (rs : List (List SatSym)) (b : ℕ) (s : siv_S),
    (∀ r ∈ rs, sep ∉ r) → qv_OI D n h C s → s.b.P = enc rs → s.b.I = List.replicate m true →
    s.b.H = List.replicate b true →
    s.b.Z.length + m ≤ h + 1 → s.b.R.length ≤ Lr → (enc rs).length ≤ LP →
    ExecLe qv_outL s.st (.halt (qv_outF D n h C m s.b.R s.b.S s.b.Z rs b))
      ((m + 1) * (siv_Tob n h Lr LP (qv_Tib n D LP) + 2))
  | 0, rs, b, s, _, _, _, hI, _, _, _, _ =>
    (ExecLe.loop_halt (ExecLe.pop_nil (by simp [hI]) (ExecLe.halt true _))).cast
      (by simp [qv_outF]) (by nlinarith)
  | m + 1, rs, b, s, hrs, hi, hP, hI, hH, hZ, hR, hLP => by
    set s' : siv_S := {s with b := {s.b with I := List.replicate m true}}
    have hi' : qv_OI D n h C s' := by
      obtain ⟨⟨⟩⟩ := hi; constructor <;> first | assumption | constructor <;> assumption
    have hb := qv_ex_ob D n h C hsep Lr LP b rs hrs s' hi' hP hH (by simp [s']; omega) hR hC hLP
    have hpre : ∀ (r : Res) (T : ℕ), ExecLe qv_ob s'.st r T →
        ExecLe (.pop 5 (.halt true) qv_ob qv_ob) s.st r (T + 1) := fun r T h =>
      ExecLe.pop_cons (b := true) (s := List.replicate m true)
        (by simp [hI, List.replicate_succ]) (by simpa [s'] using h)
    simp only [qv_outF]
    simp only [s'] at hb
    by_cases hok : (hv_permOk (hv_tk n s.b.R) s.b.S &&
        decide (qv_inC D n (hv_tk n s.b.R) h C s.b.Z rs.head? ≤ b)) = true
    · rw [if_pos hok] at hb
      rw [hok, Bool.true_and]
      set s'' : siv_S := {s with
        b := {s.b with
          I := List.replicate m true, R := s.b.R.drop n, S := hv_orV (hv_tk n s.b.R) s.b.S,
          Z := false :: s.b.Z, P := enc rs.tail,
          H := List.replicate (b - qv_inC D n (hv_tk n s.b.R) h C s.b.Z rs.head?) true}}
      have hi'' : qv_OI D n h C s'' := by
        obtain ⟨⟨⟩⟩ := hi; constructor <;> (try constructor) <;>
          simp_all [s'', hv_length_orV, hv_length_tk]
      have ih := qv_ex_outL D n h C hsep Lr LP hC m rs.tail _ s''
        (fun r hr => hrs r (List.mem_of_mem_tail hr)) hi'' rfl rfl rfl
        (by simp [s'']; omega) (by simp [s'']; omega)
        (le_trans (by simpa using siv_length_enc_drop rs 1) hLP)
      refine (ExecLe.loop_norm (hpre _ _ hb) ih).cast rfl ?_
      generalize siv_Tob n h Lr LP (qv_Tib n D LP) = W
      nlinarith
    · rw [if_neg hok] at hb
      rw [Bool.eq_false_iff.mpr hok, Bool.false_and]
      refine (ExecLe.loop_halt (hpre _ _ hb)).cast rfl ?_
      generalize siv_Tob n h Lr LP (qv_Tib n D LP) = W
      nlinarith

end Pnp.Karp.QAP
