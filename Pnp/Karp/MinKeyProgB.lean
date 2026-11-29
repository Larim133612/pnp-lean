import Pnp.Karp.MinKeyProgA

/-!
# MINIMUM CARDINALITY KEY, the program (part B): rows and the vertex loop

`mkp_row g f` prints `mkp_rowL g f rows n i ++ [sep]` (`P = dp_oh i`); `mkp_vtxL` prints the
vertex rows `i < n` (counter `I`, `P` advanced by one each time).
-/

namespace Pnp.Karp.MinKey

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

section Row
variable (g : Bool → SatSym) (f : Bool → Bool → Bool → Bool → SatSym)

/-- One row. -/
def mkp_row : Cmd :=
  .seq (copyVia 2 9 10) (.seq (copyVia 4 11 10) (.seq (mkp_pL g) (.seq (drain 9)
    (.seq (.push 6 true) (.seq (.push 6 false) (.seq (copyVia 2 13 10) (.seq (copyVia 4 8 10)
    (.seq (mkp_uL f) (.seq (drain 6) (.seq (drain 13) (dp_em [sep])))))))))))

/-- The printed row. -/
def mkp_rowL (rows : List (List SatSym)) (n i : ℕ) : List SatSym :=
  (List.range n).map (fun k => g (decide (k = i))) ++ mkp_useg f rows n i 0 n

/-- The cost of one row. -/
def mkp_Pr (L : List (List SatSym)) (n : ℕ) : ℕ := n * (mkp_Pu L n + 1) + 40 * n + 60

theorem mkp_ex_row (kr : List SatSym) (rows : List (List SatSym))
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) (i : ℕ) (hi : i ≤ rows.length) (s : hv_HS)
    (E : List SatSym) (hC : mkp_C kr rows i s) (hX : s.X = []) (hZ : s.Z = []) (hF : s.F = [])
    (hR : s.R = rv E) :
    ExecLe (mkp_row g f) s.st
      (.norm {s with R := rv (E ++ mkp_rowL g f rows rows.length i ++ [sep])}.st)
      (mkp_Pr (kr :: rows) rows.length) := by
  obtain ⟨⟨hM, hQ, hCC, hG, hT, hH, hRF, hCT⟩, hN, hP, hY, hS, hXC, hK⟩ := hC
  rcases s with ⟨R, M, P, Q, N, I, X, Y, Z, S, T, K, XC, F, H, RF, CT, CC, G⟩
  simp only at hM hQ hCC hG hT hH hRF hCT hN hP hY hS hXC hK hX hZ hF hR
  subst hM hQ hCC hG hT hH hRF hCT hN hP hY hS hXC hK hX hZ hF hR
  set n := rows.length with hn
  set s : hv_HS := ⟨rv E, enc (kr :: rows), dp_oh i, [], List.replicate n true, I,
    [], [], [], [], [], [], [], [], [], [], [], [], []⟩ with hs
  have h1 := hv_ex_copy (a := 2) (b := 9) (by decide) (by decide) (by decide) s.st rfl
  simp only [hv_st2, hv_st9, hv_u9] at h1
  rw [show s.P ++ s.S = dp_oh i by simp [hs]] at h1
  have h2 := hv_ex_copy (a := 4) (b := 11) (by decide) (by decide) (by decide)
    {s with S := dp_oh i}.st rfl
  simp only [hv_st4, hv_st11, hv_u11] at h2
  rw [show s.N ++ ({s with S := dp_oh i} : hv_HS).K = List.replicate n true by simp [hs]] at h2
  have h3 := mkp_ex_pL g (dp_oh i) n 0 {s with S := dp_oh i, K := List.replicate n true} E rfl
    (by simp) rfl
  simp only [Nat.zero_add] at h3
  set W := E ++ (List.range' 0 n).map fun t => g ((dp_oh i).getD t false)
  have h4 := hv_ex_drain 9 {s with S := (dp_oh i).drop n, K := [], R := rv W}.st
  simp only [hv_st9, hv_u9] at h4
  have h5 := ExecLe.push 6 true {s with S := [], K := [], R := rv W}.st
  rw [hv_u6, hv_st6] at h5
  have h6 := ExecLe.push 6 false {s with S := [], K := [], R := rv W, X := [true]}.st
  rw [hv_u6, hv_st6] at h6
  have h7 := hv_ex_copy (a := 2) (b := 13) (by decide) (by decide) (by decide)
    {s with S := [], K := [], R := rv W, X := [false, true]}.st rfl
  simp only [hv_st2, hv_st13, hv_u13] at h7
  rw [show s.P ++ ({s with S := [], K := [], R := rv W, X := [false, true]} : hv_HS).F =
    dp_oh i by simp [hs]] at h7
  have h8 := hv_ex_copy (a := 4) (b := 8) (by decide) (by decide) (by decide)
    {s with S := [], K := [], R := rv W, X := [false, true], F := dp_oh i}.st rfl
  simp only [hv_st4, hv_st8, hv_u8] at h8
  rw [show s.N ++ ({s with S := [], K := [], R := rv W, X := [false, true], F := dp_oh i} :
    hv_HS).Z = List.replicate n true by simp [hs]] at h8
  have h9 := mkp_ex_uL f kr rows hsep i hi n 0
    {s with S := [], K := [], R := rv W, X := [false, true], F := dp_oh i,
            Z := List.replicate n true} W (by omega) rfl
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (by simp) rfl
  simp only [Nat.zero_add] at h9
  set W2 := W ++ mkp_useg f rows n i 0 n
  have h10 := hv_ex_drain 6
    {s with S := [], K := [], R := rv W2, X := dp_oh (n + 1), F := (dp_oh i).drop n,
            Z := []}.st
  simp only [hv_st6, hv_u6] at h10
  have h11 := hv_ex_drain 13
    {s with S := [], K := [], R := rv W2, X := [], F := (dp_oh i).drop n, Z := []}.st
  simp only [hv_st13, hv_u13] at h11
  have h12 := dp_ex_em [sep] W2
    {s with S := [], K := [], R := rv W2, X := [], F := [], Z := []} rfl
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm (h6.seq_norm
    (h7.seq_norm (h8.seq_norm (h9.seq_norm (h10.seq_norm (h11.seq_norm
    h12))))))))))).cast ?_ ?_
  · congr 1
    simp only [hs, W2, W, mkp_rowL, List.append_assoc, UFVS.ufp_oh_getD, List.range_eq_range']
  · simp only [mkp_Pr, hs, dp_length_oh, List.length_drop, List.length_replicate,
      List.length_cons, List.length_nil]
    simp only [hn] at *
    omega

end Row

/-! ## The vertex rows -/

/-- The prefix symbol of a vertex row. -/
def mkp_gv (b : Bool) : SatSym := if b then pos else zero

/-- The pair symbol of a vertex row. -/
def mkp_fv (a b c h : Bool) : SatSym := if (a || b) && !c && h then neg else zero

def mkp_vS : Cmd := .seq (mkp_row mkp_gv mkp_fv) (.push 2 false)

def mkp_vtxL : Cmd := .loop (.pop 5 .brk mkp_vS mkp_vS)

/-- The vertex rows `i, …, i + k - 1`, each followed by `sep`. -/
def mkp_vrows (rows : List (List SatSym)) (i k : ℕ) : List SatSym :=
  (List.range' i k).flatMap fun i => mkp_rowL mkp_gv mkp_fv rows rows.length i ++ [sep]

theorem mkp_ex_vtxL (kr : List SatSym) (rows : List (List SatSym))
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) :
    ∀ (k i : ℕ) (s : hv_HS) (E : List SatSym), i + k ≤ rows.length →
    s.I = List.replicate k true → mkp_C kr rows i s → s.X = [] → s.Z = [] → s.F = [] →
    s.R = rv E →
    ExecLe mkp_vtxL s.st
      (.norm {s with R := rv (E ++ mkp_vrows rows i k), P := dp_oh (i + k), I := []}.st)
      (k * (mkp_Pr (kr :: rows) rows.length + 2) + 2)
  | 0, i, s, E, _, hI, hC, _, _, _, hR => by
    have hP := hC.hP
    exact (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hI]) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all [mkp_vrows]) (by omega)
  | k + 1, i, s, E, hk, hI, hC, hX, hZ, hF, hR => by
    have hC' : mkp_C kr rows i {s with I := List.replicate k true} :=
      ⟨⟨hC.hc.hM, hC.hc.hQ, hC.hc.hCC, hC.hc.hG, hC.hc.hT, hC.hc.hH, hC.hc.hRF, hC.hc.hCT⟩,
        hC.hN, hC.hP, hC.hY, hC.hS, hC.hXC, hC.hK⟩
    have hr := mkp_ex_row mkp_gv mkp_fv kr rows hsep i (by omega)
      {s with I := List.replicate k true} E hC' hX hZ hF hR
    set W := E ++ mkp_rowL mkp_gv mkp_fv rows rows.length i ++ [sep]
    have hp := ExecLe.push 2 false {s with I := List.replicate k true, R := rv W}.st
    rw [hv_u2, hv_st2] at hp
    have ih := mkp_ex_vtxL kr rows hsep k (i + 1)
      {s with I := List.replicate k true, R := rv W, P := dp_oh (i + 1)} W (by omega) rfl
      ⟨⟨hC.hc.hM, hC.hc.hQ, hC.hc.hCC, hC.hc.hG, hC.hc.hT, hC.hc.hH, hC.hc.hRF, hC.hc.hCT⟩,
        hC.hN, rfl, hC.hY, hC.hS, hC.hXC, hC.hK⟩ hX hZ hF rfl
    have hb : ExecLe (.pop 5 .brk mkp_vS mkp_vS) s.st (.norm
        {s with I := List.replicate k true, R := rv W, P := dp_oh (i + 1)}.st)
        (mkp_Pr (kr :: rows) rows.length + 2) := by
      refine ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hI, List.replicate_succ]) ?_
      rw [hv_u5]
      exact (hr.seq_norm hp).cast (by simp [hC.hP, dp_oh]) le_rfl
    refine (ExecLe.loop_norm hb ih).cast ?_ (by rw [Nat.succ_mul]; omega)
    simp only [mkp_vrows, List.range'_succ, List.flatMap_cons, List.append_assoc, W,
      show i + 1 + k = i + (k + 1) by omega]

end Pnp.Karp.MinKey
