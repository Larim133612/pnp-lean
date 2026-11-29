import Pnp.Karp.GraphHomVerA

/-!
# GRAPH HOMOMORPHISM ∈ NP: the outer loop and the whole verifier

For `clauses w = hr :: rest`, `m = |hr|`, `H = rest.take m`, `G = rest.drop m` and
`L = |enc rest|`, the certificate is read as blocks of `L` bits.  Stack layout after the
preparation `ghx_preC`: `M` (stack `1`) the code of `H`, `P` (stack `2`) the code of `G`,
`N` (`4`) and `NH` (`19`) hold `L` marks, `I` (`5`) the outer counter (`L` marks), `C0` (`20`)
the certificate.  The outer loop (`ghx_ob`, `L` times) reads the block `X` of the next row `i`,
checks that it has at most one `true` bit (`ghx_amo`), and runs the inner loop
(`Pnp/Karp/GraphHomVerA.lean`, `L` times) over the row of `G` and the blocks of the columns.

`ghx_exec_ver`: the program halts with `ghx_res (dec z).1 (dec z).2` within `ghx_Tver |z|` steps.
-/

namespace Pnp.Karp.GraphHom

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubIso

/-! ## The outer loop -/

/-- One step of the outer loop. -/
def ghx_ob : Cmd :=
  .seq ghx_obA (.seq (hv_mvo 0 21) (.seq (copyVia 20 0 10) (.seq (copyVia 19 22 10)
    (.seq ghx_inL (.seq (siv_skR 2) (.seq (drain 0) (.seq (hv_mvo 21 0) (drain 6))))))))

/-- The invariant of the outer loop (apart from `R`, `P`, `I`). -/
structure ghx_OI (Hs : List (List SatSym)) (n : ℕ) (C : Str) (s : siv_S) : Prop where
  hsc : siv_ScI Hs n s.b
  hN : s.b.N = List.replicate n true
  hK : s.b.K = []
  hY : s.b.Y = []
  hX : s.b.X = []
  hXC : s.b.XC = []
  hF : s.b.F = []
  hS : s.b.S = []
  hZ : s.b.Z = []
  hNH : s.NH = List.replicate n true
  hC0 : s.C0 = C
  hRS : s.RS = []
  hK2 : s.K2 = []
  hDC : s.DC = []

/-- What the outer loop computes. -/
def ghx_outF (Hs : List (List SatSym)) (n : ℕ) (C : Str) :
    ℕ → Str → List (List SatSym) → Bool
  | 0, _, _ => true
  | m + 1, R, rs =>
      (hv_zok (hv_tk n R) [] false && ghx_inF Hs n (hv_tk n R) n C rs.head?) &&
        ghx_outF Hs n C m (R.drop n) rs.tail

def ghx_Tob (n Lr LP Ti : ℕ) : ℕ := 40 * n + 20 * Lr + 3 * LP + 60 + (n + 1) * (Ti + 1)

theorem ghx_ex_ob (Hs : List (List SatSym)) (n : ℕ) (C : Str) (hsep : ∀ r ∈ Hs, sep ∉ r)
    (Lr LP : ℕ) (rs : List (List SatSym)) (hrs : ∀ r ∈ rs, sep ∉ r) (s : siv_S)
    (hi : ghx_OI Hs n C s) (hP : s.b.P = enc rs)
    (hR : s.b.R.length ≤ Lr) (hC : C.length ≤ Lr) (hLP : (enc rs).length ≤ LP) :
    ExecLe ghx_ob s.st
      (if (hv_zok (hv_tk n s.b.R) [] false && ghx_inF Hs n (hv_tk n s.b.R) n C rs.head?)
        then .norm {s with b := {s.b with R := s.b.R.drop n, P := enc rs.tail}}.st
        else .halt false)
      (ghx_Tob n Lr LP (ghx_Tib n s.b.M.length (hv_Tsc n Hs))) := by
  obtain ⟨⟨hM, hQ, hCC, hG, hT, hH, hRF, hCT⟩, hN, hK, hY, hX, hXC, hF, hS, hZ, hNH, hC0, hRS,
    hK2, hDC⟩ := hi
  rcases s with ⟨⟨R, M, P, Q, N, I, X, Y, Z, S, T, K, XC, F, H, RF, CT, CC, GG⟩, NH, C0, RS, K2, DC⟩
  simp only at *
  subst M Q CC GG T H RF CT N K Y X XC F S Z NH C0 RS K2 DC P
  have hA := siv_lift (c := ghx_obA) (by decide)
    (s := ⟨⟨R, enc Hs, enc rs, [], List.replicate n true, I, [], [], [], [], [], [], [], [], [], [],
      [], [], []⟩, List.replicate n true, C, [], [], []⟩)
    (ghx_ex_obA n _ rfl rfl rfl rfl rfl rfl rfl rfl)
  rw [siv_glR_ite] at hA
  simp only [siv_glR_norm, siv_glR_halt] at hA
  unfold ghx_ob
  by_cases hp : hv_zok (hv_tk n R) [] false = true
  swap
  · rw [if_neg hp] at hA
    rw [if_neg (by simp [hp])]
    exact (ExecLe.seq_halt hA).cast rfl (by unfold ghx_Tob; omega)
  rw [if_pos hp] at hA
  set X1 := hv_tk n R
  set R1 := R.drop n
  let mk : Str → Str → Str → Str → Str → siv_S := fun R P X RS K2 =>
    ⟨⟨R, enc Hs, P, [], List.replicate n true, I, X, [], [], [], [], [], [], [], [], [], [], [], []⟩,
      List.replicate n true, C, RS, K2, []⟩
  have h2 : ExecLe (hv_mvo 0 21) (mk R1 (enc rs) X1 [] []).st
      (.norm (mk [] (enc rs) X1 R1 []).st) (4 * R1.length + 4) :=
    (hv_ex_mvo (a := 0) (b := 21) (by decide) (by decide) (by decide)
      (mk R1 (enc rs) X1 [] []).st rfl).cast (by simp [mk]) (by simp [mk])
  have h3 : ExecLe (copyVia 20 0 10) (mk [] (enc rs) X1 R1 []).st
      (.norm (mk C (enc rs) X1 R1 []).st) (5 * C.length + 4) :=
    (hv_ex_copy (a := 20) (b := 0) (by decide) (by decide) (by decide)
      (mk [] (enc rs) X1 R1 []).st rfl).cast (by simp [mk]) (by simp [mk])
  have h4 : ExecLe (copyVia 19 22 10) (mk C (enc rs) X1 R1 []).st
      (.norm (mk C (enc rs) X1 R1 (List.replicate n true)).st) (5 * n + 4) :=
    (hv_ex_copy (a := 19) (b := 22) (by decide) (by decide) (by decide)
      (mk C (enc rs) X1 R1 []).st rfl).cast (by simp [mk]) (by simp [mk])
  have h6 := ghx_ex_inL Hs n hsep (enc rs.tail) n rs.head?
    (mk C (enc rs) X1 R1 (List.replicate n true))
    (fun r hr => hrs r (List.mem_of_mem_head? hr)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
    rfl (by simp [mk, X1, hv_length_tk]) (by simp [mk, siv_pc_head]) rfl
  simp only [mk] at h6
  have hR1 : R1.length ≤ Lr := by simp only [R1, List.length_drop]; omega
  unfold ghx_Tob
  by_cases hin : ghx_inF Hs n X1 n C rs.head? = true
  swap
  · rw [if_neg (by simpa using hin)] at h6
    rw [if_neg (by simp [hin])]
    refine (hA.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm
      (ExecLe.seq_halt h6))))).cast rfl ?_
    generalize (n + 1) * (ghx_Tib n (List.length (enc Hs)) (hv_Tsc n Hs) + 1) = W
    omega
  rw [if_pos (by simpa using hin)] at h6
  rw [if_pos (by simp [hp, hin])]
  set C1 := C.drop (n * n)
  set P1 := siv_pc (rs.head?.map (List.drop n)) (enc rs.tail)
  have h6' : ExecLe ghx_inL (mk C (enc rs) X1 R1 (List.replicate n true)).st
      (.norm (mk C1 P1 X1 R1 []).st) ((n + 1) * (ghx_Tib n (enc Hs).length (hv_Tsc n Hs) + 1)) :=
    h6.cast rfl le_rfl
  have hP1 : P1.length ≤ LP :=
    le_trans (by simpa [siv_pc_head] using siv_length_pc_drop rs.head? (enc rs.tail) n) hLP
  have h7 : ExecLe (siv_skR 2) (mk C1 P1 X1 R1 []).st
      (.norm (mk C1 (enc rs.tail) X1 R1 []).st) (3 * P1.length + 3) :=
    (siv_ex_skR_pc _ (fun r hr => by
        obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.1 hr
        exact fun hm => hrs r' (List.mem_of_mem_head? hr') (List.mem_of_mem_drop hm))
      (enc rs.tail) (fun h0 => by rcases rs with _ | ⟨r, rs⟩ <;> simp_all [enc]) _ rfl).cast
      (by simp [mk]) (by simp [mk])
  have h9 : ExecLe (drain 0) (mk C1 (enc rs.tail) X1 R1 []).st
      (.norm (mk [] (enc rs.tail) X1 R1 []).st) (2 * C1.length + 2) :=
    (hv_ex_drain 0 _).cast (by simp [mk]) (by simp [mk])
  have h10 : ExecLe (hv_mvo 21 0) (mk [] (enc rs.tail) X1 R1 []).st
      (.norm (mk R1 (enc rs.tail) X1 [] []).st) (4 * R1.length + 4) :=
    (hv_ex_mvo (a := 21) (b := 0) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [mk]) (by simp [mk])
  have h12 : ExecLe (drain 6) (mk R1 (enc rs.tail) X1 [] []).st
      (.norm (mk R1 (enc rs.tail) [] [] []).st) (2 * X1.length + 2) :=
    (hv_ex_drain 6 _).cast (by simp [mk]) (by simp [mk])
  have hC1 : C1.length ≤ Lr := by simp only [C1, List.length_drop]; omega
  refine (hA.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h6'.seq_norm
    (h7.seq_norm (h9.seq_norm (h10.seq_norm h12)))))))).cast (by simp [mk]) ?_
  have hX1 : X1.length = n := hv_length_tk _ _
  rw [hX1]
  generalize (n + 1) * (ghx_Tib n (List.length (enc Hs)) (hv_Tsc n Hs) + 1) = W
  omega

def ghx_outL : Cmd := .loop (.pop 5 (.halt true) ghx_ob ghx_ob)

theorem ghx_ex_outL (Hs : List (List SatSym)) (n : ℕ) (C : Str) (hsep : ∀ r ∈ Hs, sep ∉ r)
    (Lr LP : ℕ) (hC : C.length ≤ Lr) : ∀ (m : ℕ) (rs : List (List SatSym)) (s : siv_S),
    (∀ r ∈ rs, sep ∉ r) → ghx_OI Hs n C s → s.b.P = enc rs → s.b.I = List.replicate m true →
    s.b.R.length ≤ Lr → (enc rs).length ≤ LP →
    ExecLe ghx_outL s.st (.halt (ghx_outF Hs n C m s.b.R rs))
      ((m + 1) * (ghx_Tob n Lr LP (ghx_Tib n s.b.M.length (hv_Tsc n Hs)) + 2))
  | 0, rs, s, _, _, _, hI, _, _ =>
    (ExecLe.loop_halt (ExecLe.pop_nil (by simp [hI]) (ExecLe.halt true _))).cast
      (by simp [ghx_outF]) (by nlinarith)
  | m + 1, rs, s, hrs, hi, hP, hI, hR, hLP => by
    set s' : siv_S := {s with b := {s.b with I := List.replicate m true}}
    have hi' : ghx_OI Hs n C s' := by
      obtain ⟨⟨⟩⟩ := hi; constructor <;> first | assumption | constructor <;> assumption
    have hb := ghx_ex_ob Hs n C hsep Lr LP rs hrs s' hi' hP hR hC hLP
    have hpre : ∀ (r : Res) (T : ℕ), ExecLe ghx_ob s'.st r T →
        ExecLe (.pop 5 (.halt true) ghx_ob ghx_ob) s.st r (T + 1) := fun r T h =>
      ExecLe.pop_cons (b := true) (s := List.replicate m true)
        (by simp [hI, List.replicate_succ]) (by simpa [s'] using h)
    simp only [ghx_outF]
    simp only [s'] at hb
    by_cases hok : (hv_zok (hv_tk n s.b.R) [] false &&
        ghx_inF Hs n (hv_tk n s.b.R) n C rs.head?) = true
    · rw [if_pos hok] at hb
      rw [hok, Bool.true_and]
      set s'' : siv_S := {s with b := {s.b with I := List.replicate m true, R := s.b.R.drop n, P := enc rs.tail}}
      have hi'' : ghx_OI Hs n C s'' := by
        obtain ⟨⟨⟩⟩ := hi; constructor <;> (try constructor) <;> simp_all [s'']
      have ih := ghx_ex_outL Hs n C hsep Lr LP hC m rs.tail s''
        (fun r hr => hrs r (List.mem_of_mem_tail hr)) hi'' rfl rfl
        (by simp [s'']; omega)
        (le_trans (by simpa using siv_length_enc_drop rs 1) hLP)
      refine (ExecLe.loop_norm (hpre _ _ hb) ih).cast rfl ?_
      simp only [s'']
      generalize ghx_Tob n Lr LP (ghx_Tib n (List.length s.b.M) (hv_Tsc n Hs)) = W
      nlinarith
    · rw [if_neg hok] at hb
      rw [Bool.eq_false_iff.mpr hok, Bool.false_and]
      refine (ExecLe.loop_halt (hpre _ _ hb)).cast rfl ?_
      generalize ghx_Tob n Lr LP (ghx_Tib n (List.length s.b.M) (hv_Tsc n Hs)) = W
      nlinarith

end Pnp.Karp.GraphHom
