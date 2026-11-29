import Pnp.Karp.MinKey
import Pnp.Karp.UFVSProg

/-!
# MINIMUM CARDINALITY KEY, the program (part A): one generic row

Layout `hv_HS` (`Pnp/Karp/HamVer.lean`); stack `1` holds `enc (kr :: rows)`, `N = n` in unary,
`P = dp_oh i`.  `mkp_row g f` prints the row
`[g (k = i) | k < n] ++ [f (u = i) (v = i) (v = u) (entry (u, v) is pos) | u < n, v < n]`
followed by `sep` (`mkp_ex_row`):

* the prefix loop `mkp_pL` pops a copy `S` of `P`;
* the pair loops `mkp_uL` (over `u`, `X = dp_oh (u + 1)`, counter `Z`, `F` a copy of `P` popped
  once per `u`) and `mkp_vL` (over `v`, `Y = dp_oh v`, counter `K`, `S` a copy of `P` and
  `XC = dp_oh u`, popped once per `v`); one scan `hv_scanP 6 7` per pair sets `H`, and the
  decision tree `mkp_dec f` prints `f` of the heads of `F` (kept), `S`, `XC`, `H` (popped).
-/

namespace Pnp.Karp.MinKey

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

theorem mkp_popD {k : ℕ} {C : Bool → Cmd} {σ : ℕ → Str} {r : Res} {T : ℕ}
    (h : ExecLe (C ((σ k).getD 0 false)) (update σ k ((σ k).drop 1)) r T) :
    ExecLe (.pop k (C false) (C false) (C true)) σ r (T + 1) := by
  cases hk : σ k with
  | nil =>
    rw [hk] at h
    simp only [List.getD_nil, List.drop_nil] at h
    rw [← hk, update_eq_self] at h
    exact ExecLe.pop_nil hk h
  | cons b l =>
    rw [hk] at h
    simp only [List.getD_cons_zero, List.drop_succ_cons, List.drop_zero] at h
    refine ExecLe.pop_cons hk ?_
    cases b <;> simpa using h

theorem mkp_getD_drop (A : Str) (v : ℕ) : (A.drop v).getD 0 false = A.getD v false := by
  simp [List.getD_eq_getElem?_getD]

theorem mkp_fl_getD (h : Bool) : (CookLevin.fl h).getD 0 false = h := by
  cases h <;> rfl

theorem mkp_fl_drop (h : Bool) : (CookLevin.fl h).drop 1 = [] := by
  cases h <;> rfl

/-! ## The decision tree -/

section Dec
variable (f : Bool → Bool → Bool → Bool → SatSym)

def mkp_d3 (a b c : Bool) : Cmd :=
  .pop 14 (dp_em [f a b c false]) (dp_em [f a b c false]) (dp_em [f a b c true])

def mkp_d2 (a b : Bool) : Cmd :=
  .pop 12 (mkp_d3 f a b false) (mkp_d3 f a b false) (mkp_d3 f a b true)

def mkp_d1 (a : Bool) : Cmd :=
  .pop 9 (mkp_d2 f a false) (mkp_d2 f a false) (mkp_d2 f a true)

def mkp_dec : Cmd :=
  .pop 13 (mkp_d1 f false) (.seq (.push 13 false) (mkp_d1 f false))
    (.seq (.push 13 true) (mkp_d1 f true))

theorem mkp_ex_d3 (a b c h : Bool) (s : hv_HS) (E : List SatSym) (hH : s.H = CookLevin.fl h)
    (hR : s.R = rv E) :
    ExecLe (mkp_d3 f a b c) s.st (.norm {s with H := [], R := rv (E ++ [f a b c h])}.st) 4 := by
  have h1 := dp_ex_em [f a b c h] E {s with H := []} hR
  have e1 : (s.st 14).getD 0 false = h := by rw [hv_st14, hH, mkp_fl_getD]
  have e2 : update s.st 14 ((s.st 14).drop 1) = {s with H := []}.st := by
    rw [hv_u14, hv_st14, hH, mkp_fl_drop]
  exact mkp_popD (C := fun h' => dp_em [f a b c h']) (by rw [e1, e2]; exact h1)

theorem mkp_ex_d2 (a b h : Bool) (s : hv_HS) (E : List SatSym) (hH : s.H = CookLevin.fl h)
    (hR : s.R = rv E) :
    ExecLe (mkp_d2 f a b) s.st (.norm {s with XC := s.XC.drop 1, H := [],
                                              R := rv (E ++ [f a b (s.XC.getD 0 false) h])}.st) 5 := by
  have h1 := mkp_ex_d3 f a b (s.XC.getD 0 false) h {s with XC := s.XC.drop 1} E hH hR
  exact mkp_popD (C := fun c => mkp_d3 f a b c) (by rw [hv_u12, hv_st12]; exact h1)

theorem mkp_ex_d1 (a h : Bool) (s : hv_HS) (E : List SatSym) (hH : s.H = CookLevin.fl h)
    (hR : s.R = rv E) :
    ExecLe (mkp_d1 f a) s.st (.norm {s with S := s.S.drop 1, XC := s.XC.drop 1, H := [],
                                            R := rv (E ++ [f a (s.S.getD 0 false) (s.XC.getD 0 false) h])}.st) 6 := by
  have h1 := mkp_ex_d2 f a (s.S.getD 0 false) h {s with S := s.S.drop 1} E hH hR
  exact mkp_popD (C := fun b => mkp_d2 f a b) (by rw [hv_u9, hv_st9]; exact h1)

theorem mkp_ex_dec (h : Bool) (s : hv_HS) (E : List SatSym) (hH : s.H = CookLevin.fl h)
    (hR : s.R = rv E) :
    ExecLe (mkp_dec f) s.st (.norm {s with S := s.S.drop 1, XC := s.XC.drop 1, H := [],
                                           R := rv (E ++ [f (s.F.getD 0 false) (s.S.getD 0 false) (s.XC.getD 0 false) h])}.st) 8 := by
  rcases hF : s.F with _ | ⟨b, t⟩
  · have h1 := mkp_ex_d1 f false h s E hH hR
    exact (ExecLe.pop_nil (by simpa using hF) h1).cast (by simp [hF]) (by omega)
  · refine ExecLe.pop_cons (b := b) (s := t) (by simpa using hF) ?_
    rw [hv_u13]
    have hp := ExecLe.push 13 b {s with F := t}.st
    rw [hv_st13, hv_u13] at hp
    have e : ({{s with F := t} with F := b :: t} : hv_HS) = s := by cases s; simp_all
    rw [e] at hp
    have h1 := mkp_ex_d1 f b h s E hH hR
    cases b
    · exact (hp.seq_norm h1).cast (by simp [hF]) (by omega)
    · exact (hp.seq_norm h1).cast (by simp [hF]) (by omega)

end Dec

/-! ## The loop over `v` -/

theorem mkp_scan_eq (kr : List SatSym) (rows : List (List SatSym)) (u v : ℕ) :
    hv_goS (dp_oh v) (kr :: rows) (dp_oh (u + 1)) = isPos (ent rows u v) := by
  simp [dp_oh, hv_goS, dp_goS_oh, dp_anyHit_oh, ent]

section Loops
variable (f : Bool → Bool → Bool → Bool → SatSym)

def mkp_vB : Cmd := .seq (hv_scanP 6 7) (.seq (mkp_dec f) (.push 7 false))

def mkp_vL : Cmd := .loop (.pop 11 .brk (mkp_vB f) (mkp_vB f))

/-- The cost of one pair. -/
def mkp_Pp (L : List (List SatSym)) (Nb : ℕ) : ℕ :=
  5 * (enc L).length + 26 * Nb + hv_Tsc Nb L + 34

theorem mkp_ex_vB (kr : List SatSym) (rows : List (List SatSym)) (Nb : ℕ)
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) (s : hv_HS) (E : List SatSym) (u v : ℕ)
    (hc : dp_Cl (kr :: rows) s) (hX : s.X = dp_oh (u + 1)) (hY : s.Y = dp_oh v)
    (hu : u + 2 ≤ Nb) (hv : v < Nb) (hR : s.R = rv E) :
    ExecLe (mkp_vB f) s.st
      (.norm {s with R := rv (E ++ [f (s.F.getD 0 false) (s.S.getD 0 false)
                (s.XC.getD 0 false) (isPos (ent rows u v))]),
                     S := s.S.drop 1, XC := s.XC.drop 1, Y := dp_oh (v + 1)}.st)
      (mkp_Pp (kr :: rows) Nb) := by
  obtain ⟨hM, hQ, hCC, hG, hT, hH, hRF, hCT⟩ := hc
  have hXl : s.X.length ≤ Nb := by rw [hX, dp_length_oh]; omega
  have hYl : s.Y.length ≤ Nb := by rw [hY, dp_length_oh]; omega
  have h1 := hv_ex_scan67 (kr :: rows) Nb s false hsep hM hQ hCC hG hT
    (by simp [hH, CookLevin.fl]) hRF hCT hXl hYl
  have e1 : ({s with H := CookLevin.fl (false || hv_goS s.Y (kr :: rows) s.X)} : hv_HS) =
      {s with H := CookLevin.fl (isPos (ent rows u v))} := by
    rw [hX, hY, mkp_scan_eq]; simp
  have h1' := h1.cast (congrArg (fun t : hv_HS => Res.norm t.st) e1) le_rfl
  have h2 := mkp_ex_dec f (isPos (ent rows u v))
    {s with H := CookLevin.fl (isPos (ent rows u v))} E rfl hR
  have h3 := ExecLe.push 7 false
    ({s with S := s.S.drop 1, XC := s.XC.drop 1, H := [],
             R := rv (E ++ [f (s.F.getD 0 false) (s.S.getD 0 false) (s.XC.getD 0 false)
        (isPos (ent rows u v))])} : hv_HS).st
  rw [hv_u7] at h3
  refine (h1'.seq_norm (h2.seq_norm h3)).cast ?_ ?_
  · congr 1; cases s; simp_all [dp_oh]
  · simp only [mkp_Pp, hM]; omega

/-- The symbols printed for `v, …, v + k - 1`. -/
def mkp_vseg (rows : List (List SatSym)) (a : Bool) (A B : Str) (u v k : ℕ) : List SatSym :=
  (List.range' v k).map fun v => f a (A.getD v false) (B.getD v false) (isPos (ent rows u v))

theorem mkp_ex_vL (kr : List SatSym) (rows : List (List SatSym)) (Nb : ℕ)
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) (u : ℕ) (hu : u + 2 ≤ Nb) (A B : Str) :
    ∀ (k v : ℕ) (s : hv_HS) (E : List SatSym), v + k ≤ Nb →
    s.K = List.replicate k true → dp_Cl (kr :: rows) s → s.X = dp_oh (u + 1) →
    s.Y = dp_oh v → s.S = A.drop v → s.XC = B.drop v → s.R = rv E →
    ExecLe (mkp_vL f) s.st
      (.norm {s with R := rv (E ++ mkp_vseg f rows (s.F.getD 0 false) A B u v k),
                     Y := dp_oh (v + k), K := [], S := A.drop (v + k), XC := B.drop (v + k)}.st)
      (k * (mkp_Pp (kr :: rows) Nb + 1) + 2)
  | 0, v, s, E, _, hK, _, _, hY, hS, hXC, hR =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hK]) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all [mkp_vseg]) (by omega)
  | k + 1, v, s, E, hk, hK, hc, hX, hY, hS, hXC, hR => by
    have hp := mkp_ex_vB f kr rows Nb hsep {s with K := List.replicate k true} E u v
      ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩ hX hY hu (by omega) hR
    set e := f (s.F.getD 0 false) (A.getD v false) (B.getD v false) (isPos (ent rows u v))
      with he
    have ih := mkp_ex_vL kr rows Nb hsep u hu A B k (v + 1)
      {s with K := List.replicate k true, R := rv (E ++ [e]), S := A.drop (v + 1),
              XC := B.drop (v + 1), Y := dp_oh (v + 1)} (E ++ [e]) (by omega) rfl
      ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩ hX rfl rfl rfl rfl
    have hb : ExecLe (.pop 11 .brk (mkp_vB f) (mkp_vB f)) s.st (.norm
        {s with K := List.replicate k true, R := rv (E ++ [e]), S := A.drop (v + 1),
                XC := B.drop (v + 1), Y := dp_oh (v + 1)}.st) (mkp_Pp (kr :: rows) Nb + 1) :=
      ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hK, List.replicate_succ])
        (by simpa [hS, hXC, he, mkp_getD_drop, List.drop_drop, Nat.add_comm 1 v] using hp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by rw [Nat.succ_mul]; omega)
    simp only [mkp_vseg, List.range'_succ, List.map_cons, List.append_assoc, List.singleton_append,
      show v + 1 + k = v + (k + 1) by omega, e]

/-! ## The loop over `u` -/

def mkp_uB : Cmd :=
  .seq (copyVia 6 12 10) (.seq (.pop 12 .skip .skip .skip) (.seq (copyVia 2 9 10)
    (.seq (.push 7 true) (.seq (copyVia 4 11 10) (.seq (mkp_vL f) (.seq (drain 7)
    (.seq (drain 9) (.seq (drain 12) (.seq (.pop 13 .skip .skip .skip) (.push 6 false))))))))))

def mkp_uL : Cmd := .loop (.pop 8 .brk (mkp_uB f) (mkp_uB f))

/-- The symbols of the pairs `(u, v)`, `v < n`. -/
def mkp_urow (rows : List (List SatSym)) (n i u : ℕ) : List SatSym :=
  (List.range n).map fun v =>
    f (decide (u = i)) (decide (v = i)) (decide (v = u)) (isPos (ent rows u v))

/-- The cost of one `u`. -/
def mkp_Pu (L : List (List SatSym)) (n : ℕ) : ℕ := n * (mkp_Pp L (n + 1) + 1) + 30 * n + 60

theorem mkp_vseg_eq (rows : List (List SatSym)) (n i u : ℕ) :
    mkp_vseg f rows (((dp_oh i).drop u).getD 0 false) (dp_oh i) (dp_oh u) u 0 n =
      mkp_urow f rows n i u := by
  simp only [mkp_vseg, mkp_urow, mkp_getD_drop, UFVS.ufp_oh_getD, List.range_eq_range']

/-- The clean part of a row state. -/
structure mkp_C (kr : List SatSym) (rows : List (List SatSym)) (i : ℕ) (s : hv_HS) : Prop where
  hc : dp_Cl (kr :: rows) s
  hN : s.N = List.replicate rows.length true
  hP : s.P = dp_oh i
  hY : s.Y = []
  hS : s.S = []
  hXC : s.XC = []
  hK : s.K = []

theorem mkp_ex_uB (kr : List SatSym) (rows : List (List SatSym))
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) (i : ℕ) (hi : i ≤ rows.length) (u : ℕ)
    (hu : u < rows.length) (s : hv_HS) (E : List SatSym) (hC : mkp_C kr rows i s)
    (hX : s.X = dp_oh (u + 1)) (hF : s.F = (dp_oh i).drop u) (hR : s.R = rv E) :
    ExecLe (mkp_uB f) s.st
      (.norm {s with R := rv (E ++ mkp_urow f rows rows.length i u), X := dp_oh (u + 2),
                     F := (dp_oh i).drop (u + 1)}.st)
      (mkp_Pu (kr :: rows) rows.length) := by
  obtain ⟨⟨hM, hQ, hCC, hG, hT, hH, hRF, hCT⟩, hN, hP, hY, hS, hXC, hK⟩ := hC
  rcases s with ⟨R, M, P, Q, N, I, X, Y, Z, S, T, K, XC, F, H, RF, CT, CC, G⟩
  simp only at hM hQ hCC hG hT hH hRF hCT hN hP hY hS hXC hK hX hF hR
  subst hM hQ hCC hG hT hH hRF hCT hN hP hY hS hXC hK hX hF hR
  set n := rows.length
  set s : hv_HS := ⟨rv E, enc (kr :: rows), dp_oh i, [], List.replicate n true, I,
    dp_oh (u + 1), [], Z, [], [], [], [], (dp_oh i).drop u, [], [], [], [], []⟩ with hs
  have h1 := hv_ex_copy (a := 6) (b := 12) (by decide) (by decide) (by decide) s.st rfl
  simp only [hv_st6, hv_st12, hv_u12] at h1
  rw [show s.X ++ s.XC = dp_oh (u + 1) by simp [hs]] at h1
  have h2 : ExecLe (.pop 12 .skip .skip .skip) {s with XC := dp_oh (u + 1)}.st
      (.norm {s with XC := dp_oh u}.st) 2 := by
    refine (hv_pop3 (ExecLe.skip _)).cast ?_ le_rfl
    simp [dp_oh]
  have h3 := hv_ex_copy (a := 2) (b := 9) (by decide) (by decide) (by decide)
    {s with XC := dp_oh u}.st rfl
  simp only [hv_st2, hv_st9, hv_u9] at h3
  rw [show s.P ++ ({s with XC := dp_oh u} : hv_HS).S = dp_oh i by simp [hs]] at h3
  have h4 := ExecLe.push 7 true {s with XC := dp_oh u, S := dp_oh i}.st
  rw [hv_u7, hv_st7] at h4
  have h5 := hv_ex_copy (a := 4) (b := 11) (by decide) (by decide) (by decide)
    {s with XC := dp_oh u, S := dp_oh i, Y := [true]}.st rfl
  simp only [hv_st4, hv_st11, hv_u11] at h5
  rw [show s.N ++ ({s with XC := dp_oh u, S := dp_oh i, Y := [true]} : hv_HS).K =
    List.replicate n true by simp [hs]] at h5
  have h6 := mkp_ex_vL f kr rows (n + 1) hsep u (by omega) (dp_oh i) (dp_oh u)
    n 0 {s with XC := dp_oh u, S := dp_oh i, Y := [true], K := List.replicate n true} E
    (by omega) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl (by simp) (by simp) rfl
  rw [show (({s with XC := dp_oh u, S := dp_oh i, Y := [true], K := List.replicate n true} :
    hv_HS).F.getD 0 false) = ((dp_oh i).drop u).getD 0 false from rfl, mkp_vseg_eq] at h6
  simp only [Nat.zero_add] at h6
  set W := E ++ mkp_urow f rows n i u
  have h7 := hv_ex_drain 7
    {s with XC := (dp_oh u).drop n, S := (dp_oh i).drop n,
            Y := dp_oh n, K := [], R := rv W}.st
  simp only [hv_st7, hv_u7] at h7
  have h8 := hv_ex_drain 9
    {s with XC := (dp_oh u).drop n, S := (dp_oh i).drop n,
            Y := [], K := [], R := rv W}.st
  simp only [hv_st9, hv_u9] at h8
  have h9 := hv_ex_drain 12
    {s with XC := (dp_oh u).drop n, S := [], Y := [], K := [], R := rv W}.st
  simp only [hv_st12, hv_u12] at h9
  have h10 : ExecLe (.pop 13 .skip .skip .skip)
      {s with XC := [], S := [], Y := [], K := [], R := rv W}.st
      (.norm {s with XC := [], S := [], Y := [], K := [], R := rv W,
                     F := (dp_oh i).drop (u + 1)}.st) 2 := by
    refine (hv_pop3 (ExecLe.skip _)).cast ?_ le_rfl
    simp [hs, List.tail_drop]
  have h11 := ExecLe.push 6 false
    {s with XC := [], S := [], Y := [], K := [], R := rv W, F := (dp_oh i).drop (u + 1)}.st
  rw [hv_u6, hv_st6] at h11
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm (h6.seq_norm
    (h7.seq_norm (h8.seq_norm (h9.seq_norm (h10.seq_norm h11)))))))))).cast ?_ ?_
  · congr 1
  · simp only [mkp_Pu, hs, dp_length_oh, List.length_drop, List.length_replicate]
    omega

/-- The symbols of the pairs `(u, v)`, `u ∈ [u₀, u₀ + k)`, `v < n`. -/
def mkp_useg (rows : List (List SatSym)) (n i u k : ℕ) : List SatSym :=
  (List.range' u k).flatMap (mkp_urow f rows n i)

theorem mkp_ex_uL (kr : List SatSym) (rows : List (List SatSym))
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) (i : ℕ) (hi : i ≤ rows.length) :
    ∀ (k u : ℕ) (s : hv_HS) (E : List SatSym), u + k ≤ rows.length →
    s.Z = List.replicate k true → mkp_C kr rows i s → s.X = dp_oh (u + 1) →
    s.F = (dp_oh i).drop u → s.R = rv E →
    ExecLe (mkp_uL f) s.st
      (.norm {s with R := rv (E ++ mkp_useg f rows rows.length i u k), X := dp_oh (u + k + 1),
                     Z := [], F := (dp_oh i).drop (u + k)}.st)
      (k * (mkp_Pu (kr :: rows) rows.length + 1) + 2)
  | 0, u, s, E, _, hZ, _, hX, hF, hR =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hZ]) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all [mkp_useg]) (by omega)
  | k + 1, u, s, E, hk, hZ, hC, hX, hF, hR => by
    have hC' : mkp_C kr rows i {s with Z := List.replicate k true} :=
      ⟨⟨hC.hc.hM, hC.hc.hQ, hC.hc.hCC, hC.hc.hG, hC.hc.hT, hC.hc.hH, hC.hc.hRF, hC.hc.hCT⟩,
        hC.hN, hC.hP, hC.hY, hC.hS, hC.hXC, hC.hK⟩
    have hp := mkp_ex_uB f kr rows hsep i hi u (by omega) {s with Z := List.replicate k true} E
      hC' hX hF hR
    set W := E ++ mkp_urow f rows rows.length i u
    have ih := mkp_ex_uL kr rows hsep i hi k (u + 1)
      {s with Z := List.replicate k true, R := rv W, X := dp_oh (u + 2),
              F := (dp_oh i).drop (u + 1)} W (by omega) rfl
      ⟨⟨hC.hc.hM, hC.hc.hQ, hC.hc.hCC, hC.hc.hG, hC.hc.hT, hC.hc.hH, hC.hc.hRF, hC.hc.hCT⟩,
        hC.hN, hC.hP, hC.hY, hC.hS, hC.hXC, hC.hK⟩ rfl rfl rfl
    have hb : ExecLe (.pop 8 .brk (mkp_uB f) (mkp_uB f)) s.st (.norm
        {s with Z := List.replicate k true, R := rv W, X := dp_oh (u + 2),
                F := (dp_oh i).drop (u + 1)}.st) (mkp_Pu (kr :: rows) rows.length + 1) :=
      ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hZ, List.replicate_succ]) (by simpa using hp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by rw [Nat.succ_mul]; omega)
    simp only [mkp_useg, List.range'_succ, List.flatMap_cons, List.append_assoc, W,
      show u + 1 + k = u + (k + 1) by omega]

end Loops

/-! ## The prefix loop -/

section Pre
variable (g : Bool → SatSym)

def mkp_pB : Cmd := .pop 9 (dp_em [g false]) (dp_em [g false]) (dp_em [g true])

def mkp_pL : Cmd := .loop (.pop 11 .brk (mkp_pB g) (mkp_pB g))

theorem mkp_ex_pB (s : hv_HS) (E : List SatSym) (hR : s.R = rv E) :
    ExecLe (mkp_pB g) s.st
      (.norm {s with S := s.S.drop 1, R := rv (E ++ [g (s.S.getD 0 false)])}.st) 4 := by
  have h1 := dp_ex_em [g (s.S.getD 0 false)] E {s with S := s.S.drop 1} hR
  exact mkp_popD (C := fun b => dp_em [g b]) (by rw [hv_u9, hv_st9]; exact h1)

theorem mkp_ex_pL (A : Str) : ∀ (k v : ℕ) (s : hv_HS) (E : List SatSym),
    s.K = List.replicate k true → s.S = A.drop v → s.R = rv E →
    ExecLe (mkp_pL g) s.st
      (.norm {s with K := [], S := A.drop (v + k),
                     R := rv (E ++ (List.range' v k).map fun t => g (A.getD t false))}.st) (6 * k + 2)
  | 0, v, s, E, hK, hS, hR =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hK]) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all) (by omega)
  | k + 1, v, s, E, hK, hS, hR => by
    have hp := mkp_ex_pB g {s with K := List.replicate k true} E hR
    have ih := mkp_ex_pL A k (v + 1)
      {s with K := List.replicate k true, S := A.drop (v + 1),
              R := rv (E ++ [g (A.getD v false)])} (E ++ [g (A.getD v false)]) rfl rfl rfl
    have hb : ExecLe (.pop 11 .brk (mkp_pB g) (mkp_pB g)) s.st (.norm
        {s with K := List.replicate k true, S := A.drop (v + 1),
                R := rv (E ++ [g (A.getD v false)])}.st) 5 :=
      ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hK, List.replicate_succ])
        (by simpa [hS, mkp_getD_drop, List.drop_drop, Nat.add_comm 1 v] using hp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by omega)
    simp only [List.range'_succ, List.map_cons, List.append_assoc, List.singleton_append,
      show v + 1 + k = v + (k + 1) by omega]

end Pre

end Pnp.Karp.MinKey
