import Pnp.Karp.SplitDSProgB
import Pnp.Karp.VertexCover

/-!
# The split DOMINATING SET reduction program: VERTEX COVER ≤ₚ split DOMINATING SET

`sdp_redCmd`, on the bit string `x` on stack `0`, prints `sdp_T w` (`w = dec2 x`) on stack `0`,
in the layout `hv_HS` (as the triangle-free IS program `Pnp/Karp/TFISProg.lean`):

1. `parseLoop`, `trimC 4`, `move 4 1`: stack `1` holds `enc (clauses w)`, `clauses w = kr :: rows`;
2. `sdp_hdL` prints `zero ^ (|kr| + 1)` and `sep` (only `sep` when there is no row at all);
3. `hv_cntL` counts the rows (`N`); `sdp_cqL` and `sdp_cqB` print the rows `pos ^ u`, `u ≤ n`;
4. `sdp_toutL` prints the `n²` pair rows (`Pnp/Karp/SplitDSProgA.lean`);
5. the row `zero ^ n ++ [pos]` of `z'`.

The printed word is `sdp_W (clauses w)`, equivalent to `SDI w` (`sdp_lang`,
`Pnp/Karp/SplitDSProgB.lean`), so `vc_le_sds_of` follows from `FunBridge.computable_of_cmd_code`
(time bound `tb 17`).
-/

namespace Pnp.Karp.SplitDS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.POKnap Pnp.Karp.TFIS Pnp.Karp.VertexCover

/-! ## The header `zero ^ (|kr| + 1)`, `sep` -/

def sdp_hdB : Cmd :=
  .pop 3 (.seq (dp_em [sep]) .brk)
    (.pop 3 (.halt false) (.seq (dp_em [zero, sep]) .brk) (dp_em [zero]))
    (.pop 3 (.halt false) (dp_em [zero]) (dp_em [zero]))

def sdp_hdL : Cmd := .loop sdp_hdB

theorem sdp_ex_hdL_nil (s : hv_HS) (E : List SatSym) (hQ : s.Q = []) (hR : s.R = rv E) :
    ExecLe sdp_hdL s.st (.norm {s with R := rv (E ++ [sep])}.st) 6 := by
  have h1 := (dp_ex_em [sep] E s hR).seq_norm (ExecLe.brk _)
  exact (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using hQ) h1)).cast rfl (by simp)

theorem sdp_ex_hdL : ∀ (kr rest : List SatSym) (s : hv_HS) (E : List SatSym), sep ∉ kr →
    s.Q = (kr ++ sep :: rest).flatMap ic → s.R = rv E →
    ExecLe sdp_hdL s.st
      (.norm {s with Q := rest.flatMap ic,
                     R := rv (E ++ List.replicate kr.length zero ++ [zero, sep])}.st)
      (6 * kr.length + 10)
  | [], rest, s, E, _, hQ, hR => by
    have h1 := (dp_ex_em [zero, sep] E {s with Q := rest.flatMap ic} hR).seq_norm (ExecLe.brk _)
    have hb : ExecLe sdp_hdB s.st
        (.brk {s with Q := rest.flatMap ic, R := rv (E ++ [zero, sep])}.st) 9 := by
      refine ExecLe.pop_cons (b := false) (s := false :: rest.flatMap ic)
        (by simp [hQ, ic]) (ExecLe.pop_cons (b := false) (s := rest.flatMap ic) (by simp) ?_)
      simp only [Bool.false_eq_true, if_false, hv_u3]
      exact h1.cast (by simp) (by simp)
    exact (ExecLe.loop_brk hb).cast (by congr 1; cases s; simp_all) (by simp)
  | x :: kr, rest, s, E, hk, hQ, hR => by
    have hx : x ≠ sep := fun e => hk (e ▸ List.mem_cons_self ..)
    have hk' : sep ∉ kr := fun e => hk (List.mem_cons_of_mem _ e)
    have h1 := dp_ex_em [zero] E {s with Q := (kr ++ sep :: rest).flatMap ic} hR
    have ih := sdp_ex_hdL kr rest
      {s with Q := (kr ++ sep :: rest).flatMap ic, R := rv (E ++ [zero])}
      (E ++ [zero]) hk' rfl rfl
    have hb : ExecLe sdp_hdB s.st
        (.norm {s with Q := (kr ++ sep :: rest).flatMap ic, R := rv (E ++ [zero])}.st) 5 := by
      cases x with
      | sep => exact absurd rfl hx
      | zero =>
        refine ExecLe.pop_cons (b := false) (s := true :: (kr ++ sep :: rest).flatMap ic)
          (by simp [hQ, ic]) (ExecLe.pop_cons (b := true) (s := (kr ++ sep :: rest).flatMap ic)
            (by simp) ?_)
        simp only [Bool.false_eq_true, if_false, if_true, hv_u3]
        exact h1.cast (by simp) (by simp)
      | pos =>
        refine ExecLe.pop_cons (b := true) (s := false :: (kr ++ sep :: rest).flatMap ic)
          (by simp [hQ, ic]) (ExecLe.pop_cons (b := false) (s := (kr ++ sep :: rest).flatMap ic)
            (by simp) ?_)
        simp only [Bool.false_eq_true, if_false, if_true, hv_u3]
        exact h1.cast (by simp) (by simp)
      | neg =>
        refine ExecLe.pop_cons (b := true) (s := true :: (kr ++ sep :: rest).flatMap ic)
          (by simp [hQ, ic]) (ExecLe.pop_cons (b := true) (s := (kr ++ sep :: rest).flatMap ic)
            (by simp) ?_)
        simp only [Bool.false_eq_true, if_false, if_true, hv_u3]
        exact h1.cast (by simp) (by simp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    simp [List.replicate_succ, List.append_assoc]

/-! ## The clique rows `pos ^ u` -/

/-- Print `pos ^ |Z|`, emptying `Z`. -/
def sdp_pL : Cmd := .loop (.pop 8 .brk (dp_em [pos]) (dp_em [pos]))

theorem sdp_ex_pL : ∀ (k : ℕ) (s : hv_HS) (E : List SatSym), s.Z = List.replicate k true →
    s.R = rv E →
    ExecLe sdp_pL s.st (.norm {s with Z := [], R := rv (E ++ List.replicate k pos)}.st)
      (5 * k + 2)
  | 0, s, E, hZ, hR =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using hZ) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all) (by omega)
  | k + 1, s, E, hZ, hR => by
    have h1 := dp_ex_em [pos] E {s with Z := List.replicate k true} hR
    have hb : ExecLe (.pop 8 .brk (dp_em [pos]) (dp_em [pos])) s.st
        (.norm {s with Z := List.replicate k true, R := rv (E ++ [pos])}.st) 4 :=
      (ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hZ, List.replicate_succ]) (by simpa using h1)).cast rfl (by simp)
    have ih := sdp_ex_pL k {s with Z := List.replicate k true, R := rv (E ++ [pos])}
      (E ++ [pos]) rfl rfl
    refine (ExecLe.loop_norm hb ih).cast ?_ (by omega)
    simp [List.replicate_succ, List.append_assoc]

/-- Print `pos ^ |F|`, `sep`, and grow `F`. -/
def sdp_cqB : Cmd := .seq (copyVia 13 8 10) (.seq sdp_pL (.seq (dp_em [sep]) (.push 13 true)))

theorem sdp_ex_cqB (m : ℕ) (s : hv_HS) (E : List SatSym) (hF : s.F = List.replicate m true)
    (hZ : s.Z = []) (hT : s.T = []) (hR : s.R = rv E) :
    ExecLe sdp_cqB s.st
      (.norm {s with F := List.replicate (m + 1) true,
                     R := rv (E ++ (List.replicate m pos ++ [sep]))}.st) (10 * m + 20) := by
  have h1 := hv_ex_copy (a := 13) (b := 8) (by decide) (by decide) (by decide) s.st (by simpa)
  simp only [hv_st13, hv_st8, hv_u8, hZ, List.append_nil] at h1
  have h2 := sdp_ex_pL m {s with Z := s.F} E (by simp [hF]) hR
  have h3 := dp_ex_em [sep] (E ++ List.replicate m pos)
    {s with Z := [], R := rv (E ++ List.replicate m pos)} rfl
  have h4 := ExecLe.push 13 true
    {s with Z := [], R := rv (E ++ List.replicate m pos ++ [sep])}.st
  rw [hv_u13] at h4
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm h4))).cast ?_ ?_
  · congr 1; cases s; simp_all [List.replicate_succ, List.append_assoc]
  · simp [hF]; omega

/-- The clique rows `pos ^ m, …, pos ^ (m + k - 1)`. -/
def sdp_tri (m k : ℕ) : List SatSym :=
  (List.range' m k).flatMap fun u => List.replicate u pos ++ [sep]

def sdp_cqL : Cmd := .loop (.pop 5 .brk sdp_cqB sdp_cqB)

theorem sdp_ex_cqL : ∀ (k m : ℕ) (s : hv_HS) (E : List SatSym), s.I = List.replicate k true →
    s.F = List.replicate m true → s.Z = [] → s.T = [] → s.R = rv E →
    ExecLe sdp_cqL s.st
      (.norm {s with I := [], F := List.replicate (m + k) true,
                     R := rv (E ++ sdp_tri m k)}.st)
      (k * (10 * (m + k) + 22) + 2)
  | 0, m, s, E, hI, hF, _, _, hR =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using hI) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all [sdp_tri]) (by omega)
  | k + 1, m, s, E, hI, hF, hZ, hT, hR => by
    have h1 := sdp_ex_cqB m {s with I := List.replicate k true} E hF hZ hT hR
    have hb : ExecLe (.pop 5 .brk sdp_cqB sdp_cqB) s.st
        (.norm {s with I := List.replicate k true, F := List.replicate (m + 1) true,
                       R := rv (E ++ (List.replicate m pos ++ [sep]))}.st)
        (10 * m + 21) :=
      (ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hI, List.replicate_succ]) (by simpa using h1)).cast rfl le_rfl
    have ih := sdp_ex_cqL k (m + 1)
      {s with I := List.replicate k true, F := List.replicate (m + 1) true,
              R := rv (E ++ (List.replicate m pos ++ [sep]))}
      (E ++ (List.replicate m pos ++ [sep])) rfl rfl hZ hT rfl
    refine (ExecLe.loop_norm hb ih).cast ?_ ?_
    · congr 1
      simp only [sdp_tri, List.range'_succ, List.flatMap_cons, List.append_assoc,
        show m + 1 + k = m + (k + 1) by omega]
    · rw [show m + 1 + k = m + (k + 1) by omega,
        show (k + 1) * (10 * (m + (k + 1)) + 22) = k * (10 * (m + (k + 1)) + 22) +
          (10 * (m + (k + 1)) + 22) by ring]
      omega

/-! ## After the header -/

def sdp_post : Cmd :=
  .seq hv_cntL (.seq (copyVia 4 5 10) (.seq sdp_cqL (.seq sdp_cqB (.seq (copyVia 4 5 10)
    (.seq (.push 6 true) (.seq (.push 6 false) (.seq sdp_toutL (.seq (copyVia 4 8 10)
    (.seq pkp_zL (dp_em [pos, sep]))))))))))

/-- What is printed after the header. -/
def sdp_body (rows : List (List SatSym)) : List SatSym :=
  sdp_tri 0 rows.length ++ ((List.replicate rows.length pos ++ [sep]) ++
    (sdp_pRows rows 0 rows.length ++ (List.replicate rows.length zero ++ [pos, sep])))

/-- The cost after the header. -/
def sdp_Cp (L rows : List (List SatSym)) : ℕ :=
  3 * (rows.flatMap (· ++ [sep])).length + 2 + (5 * rows.length + 4 +
    (rows.length * (10 * rows.length + 22) + 2 + (10 * rows.length + 20 +
    (5 * rows.length + 4 + (1 + (1 + (rows.length * (sdp_Ptr L rows + 1) + 2 +
    (5 * rows.length + 4 + (5 * rows.length + 2 + 5)))))))))

theorem sdp_ex_post (kr : List SatSym) (rows : List (List SatSym))
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) (Mv : Str) (hM : rows = [] ∨ Mv = enc (kr :: rows))
    (E : List SatSym) :
    ∃ s : hv_HS, ExecLe sdp_post
      {hv_s0 (rv E) Mv with Q := (rows.flatMap (· ++ [sep])).flatMap ic}.st (.norm s.st)
      (sdp_Cp (kr :: rows) rows) ∧ s.R = rv (E ++ sdp_body rows) := by
  have hrs : ∀ r ∈ rows, sep ∉ r := fun r h => hsep r (List.mem_cons_of_mem _ h)
  set rest := rows.flatMap (· ++ [sep])
  set n := rows.length
  set s0 : hv_HS := {hv_s0 (rv E) Mv with Q := rest.flatMap ic}
  have h1 := hv_ex_cntL rest s0 rfl
  rw [hv_count_sep rows hrs] at h1
  set s1 : hv_HS := {s0 with Q := [], N := List.replicate n true}
  have h1' : ExecLe hv_cntL s0.st (.norm s1.st) (3 * rest.length + 2) :=
    h1.cast (by simp [s1, s0, n]) le_rfl
  have h2 := hv_ex_copy (a := 4) (b := 5) (by decide) (by decide) (by decide) s1.st rfl
  simp only [hv_st4, hv_st5, hv_u5] at h2
  have h3 := sdp_ex_cqL n 0 {s1 with I := s1.N ++ s1.I} E (by simp [s1, s0]) rfl rfl rfl rfl
  set E3 := E ++ sdp_tri 0 n
  set s3 : hv_HS := {s1 with I := [], F := List.replicate (0 + n) true, R := rv E3}
  have h4 := sdp_ex_cqB n s3 E3 (by simp [s3]) rfl rfl rfl
  set E4 := E3 ++ (List.replicate n pos ++ [sep])
  set s4 : hv_HS := {s3 with F := List.replicate (n + 1) true, R := rv E4}
  have h5 := hv_ex_copy (a := 4) (b := 5) (by decide) (by decide) (by decide) s4.st rfl
  simp only [hv_st4, hv_st5, hv_u5] at h5
  have h8 := ExecLe.push 6 true {s4 with I := s4.N ++ s4.I}.st
  rw [hv_u6] at h8
  have h9 := ExecLe.push 6 false {s4 with I := s4.N ++ s4.I, X := true :: s4.X}.st
  rw [hv_u6] at h9
  set s9 : hv_HS := {s4 with I := s4.N ++ s4.I, X := false :: true :: s4.X}
  have h10 : ∃ s' : hv_HS, ExecLe sdp_toutL s9.st (.norm s'.st)
      (n * (sdp_Ptr (kr :: rows) rows + 1) + 2) ∧ s'.R = rv (E4 ++ sdp_pRows rows 0 n) ∧
      s'.N = List.replicate n true ∧ s'.T = [] ∧ s'.Z = [] := by
    by_cases hr : rows = []
    · refine ⟨s9, pkp_ex_I0 sdp_trow s9 (by simp [s9, s4, s3, s1, s0, n, hr]) |>.cast rfl
        (by omega), ?_, rfl, rfl, rfl⟩
      simp [s9, s4, hr, sdp_pRows, n]
    · have hMv : Mv = enc (kr :: rows) := hM.resolve_left hr
      exact ⟨_, sdp_ex_toutL kr rows hsep n 0 s9 E4 (by omega) (by simp [s9, s4, s3, s1, s0])
        rfl rfl rfl ⟨⟨hMv, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ rfl rfl,
        rfl, rfl, rfl, rfl⟩
  obtain ⟨s', h10, hs', hN', hT', hZ'⟩ := h10
  have h11 := hv_ex_copy (a := 4) (b := 8) (by decide) (by decide) (by decide) s'.st
    (by simpa using hT')
  simp only [hv_st4, hv_st8, hv_u8, hZ', List.append_nil] at h11
  set E10 := E4 ++ sdp_pRows rows 0 n
  have h12 := pkp_ex_zL n {s' with Z := s'.N} E10 (by simp [hN']) hs'
  have h13 := dp_ex_em [pos, sep] (E10 ++ List.replicate n zero)
    {s' with Z := [], R := rv (E10 ++ List.replicate n zero)} rfl
  have hall := h1'.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm (h8.seq_norm
    (h9.seq_norm (h10.seq_norm (h11.seq_norm (h12.seq_norm h13)))))))))
  refine ⟨_, hall.cast rfl ?_, ?_⟩
  · simp only [sdp_Cp, s9, s4, s3, s1, s0, List.length_replicate, List.length_append,
      List.length_nil, Nat.add_zero, List.length_singleton, hN', Nat.zero_add, List.length_cons]
    simp only [rest, n]
    omega
  · simp [E10, E4, E3, sdp_body, List.append_assoc, n]

/-! ## The whole program -/

def sdp_main : Cmd := .seq (copyVia 1 3 10) (.seq sdp_hdL sdp_post)

/-- The printed word of the rows. -/
def sdp_out : List (List SatSym) → List SatSym
  | [] => [sep] ++ sdp_body []
  | kr :: rows => List.replicate kr.length zero ++ [zero, sep] ++ sdp_body rows

theorem sdp_body_eq (rows : List (List SatSym)) :
    sdp_body rows = (sdp_M rows).flatMap (· ++ [sep]) := by
  have e2 : ∀ p ∈ List.range (rows.length * rows.length),
      sdp_item rows rows.length (p / rows.length) (p % rows.length) = sdp_P rows p ++ [sep] :=
    fun p _ => sdp_item_eq rows p
  simp only [sdp_body, sdp_M, sdp_pRows_eq, List.flatMap_congr e2, sdp_tri, List.flatMap_append,
    List.range_succ, List.map_append, List.flatMap_map, ← List.range_eq_range']
  simp [List.append_assoc]

theorem sdp_out_eq (L : List (List SatSym)) : sdp_out L = sdp_W L := by
  rcases L with _ | ⟨kr, rows⟩
  · simp only [sdp_out, sdp_W, sdp_body_eq]
  · simp only [sdp_out, sdp_W, sdp_body_eq, List.replicate_succ', List.append_assoc]
    rfl

theorem sdp_PT_bd (L rows : List (List SatSym)) (n : ℕ) (hl : L.length = n + 1)
    (hr : rows.length = n) (hn : n + 1 ≤ (enc L).length + 2) :
    sdp_PT L rows ≤ 200 * (((enc L).length + 2) * ((enc L).length + 2)) := by
  have h1 := pkp_Pt_bd L n hl hn
  have : sdp_PT L rows ≤ pkp_Pt L (n + 1) := by
    simp only [sdp_PT, sdp_Pt, pkp_Pt, hr]; omega
  omega

theorem sdp_Ptr_bd (L rows : List (List SatSym)) (n : ℕ) (hl : L.length = n + 1)
    (hr : rows.length = n) (hn : n + 1 ≤ (enc L).length + 2) :
    sdp_Ptr L rows + 1 ≤ 240 * (((enc L).length + 2) * (((enc L).length + 2) *
      ((enc L).length + 2))) := by
  have h1 := sdp_PT_bd L rows n hl hr hn
  simp only [sdp_Ptr, hr]
  generalize hA : (enc L).length + 2 = A at h1 hn
  have hA2 : 2 ≤ A := by omega
  have := Nat.mul_le_mul (show n ≤ A by omega)
    (show sdp_PT L rows + 1 ≤ 230 * (A * A) + 1 by omega)
  have h3 : 15 * A + 41 ≤ 10 * (A * (A * A)) := by
    nlinarith [Nat.mul_le_mul hA2 hA2, Nat.mul_le_mul (Nat.mul_le_mul hA2 hA2) hA2]
  have e : A * (230 * (A * A) + 1) = 230 * (A * (A * A)) + A := by ring
  omega

theorem sdp_bd (E k r n Ptr : ℕ) (hE : E = 2 * (k + 1 + r)) (hnr : n ≤ r)
    (hPtr : Ptr + 1 ≤ 240 * ((E + 2) * ((E + 2) * (E + 2)))) :
    5 * E + 4 + (6 * k + 10 + (3 * r + 2 + (5 * n + 4 + (n * (10 * n + 22) + 2 +
      (10 * n + 20 + (5 * n + 4 + (1 + (1 + (n * (Ptr + 1) + 2 +
      (5 * n + 4 + (5 * n + 2 + 5))))))))))) ≤
    UFVS.ufp_B (E + 2) := by
  unfold UFVS.ufp_B
  generalize hA : E + 2 = A at hPtr
  have hA2 : 2 ≤ A := by omega
  have m1 := Nat.mul_le_mul (show n ≤ A by omega) hPtr
  have m2 := Nat.mul_le_mul (show n ≤ A by omega) (show 10 * n + 22 ≤ 30 * A by omega)
  have e4 : A ^ 4 = A * (A * (A * A)) := by ring
  have hm : A * (240 * (A * (A * A))) = 240 * (A * (A * (A * A))) := by ring
  have hm2 : A * (30 * A) = 30 * (A * A) := by ring
  have h2 : A * A ≤ A * (A * (A * A)) := by
    nlinarith [Nat.mul_le_mul hA2 hA2]
  have h4 : 80 * A ≤ A * (A * (A * A)) + 60 * (A * A) := by nlinarith
  rw [e4]
  omega

theorem sdp_ex_main (L : List (List SatSym)) (hsep : ∀ r ∈ L, sep ∉ r) :
    ∃ s : hv_HS, ExecLe sdp_main (hv_s0 [] (enc L)).st (.norm s.st)
      (UFVS.ufp_B ((enc L).length + 2)) ∧ s.R = rv (sdp_out L) := by
  have h1 := hv_ex_copy (a := 1) (b := 3) (by decide) (by decide) (by decide)
    (hv_s0 [] (enc L)).st rfl
  simp only [hv_st1, hv_st3, hv_u3, List.append_nil] at h1
  rcases L with _ | ⟨kr, rows⟩
  · have h2 := sdp_ex_hdL_nil {hv_s0 [] (enc []) with Q := enc []} [] rfl rfl
    obtain ⟨s, h3, hs⟩ := sdp_ex_post [] [] (by simp) (enc []) (Or.inl rfl) ([] ++ [sep])
    have h3' : ExecLe sdp_post {hv_s0 [] (enc []) with Q := enc [], R := rv ([] ++ [sep])}.st
        (.norm s.st) (sdp_Cp [[]] []) := h3.cast rfl le_rfl
    refine ⟨s, (h1.seq_norm (h2.seq_norm h3')).cast rfl ?_, ?_⟩
    · simp [UFVS.ufp_B, sdp_Cp, sdp_Ptr, enc]
    · rw [hs]; rfl
  · have hrs : ∀ r ∈ rows, sep ∉ r := fun r h => hsep r (List.mem_cons_of_mem _ h)
    have hkr : sep ∉ kr := hsep kr List.mem_cons_self
    set rest := rows.flatMap (· ++ [sep])
    have hencL : enc (kr :: rows) = (kr ++ sep :: rest).flatMap ic := by simp [enc, rest]
    have h2 := sdp_ex_hdL kr rest {hv_s0 [] (enc (kr :: rows)) with Q := enc (kr :: rows)} []
      hkr hencL rfl
    obtain ⟨s, h3, hs⟩ := sdp_ex_post kr rows hsep (enc (kr :: rows)) (Or.inr rfl)
      ([] ++ List.replicate kr.length zero ++ [zero, sep])
    have h3' : ExecLe sdp_post
        {hv_s0 [] (enc (kr :: rows)) with
          Q := rest.flatMap ic, R := rv ([] ++ List.replicate kr.length zero ++ [zero, sep])}.st
        (.norm s.st) (sdp_Cp (kr :: rows) rows) := h3.cast rfl le_rfl
    refine ⟨s, (h1.seq_norm (h2.seq_norm h3')).cast rfl ?_, ?_⟩
    · have hsl := sum_length_le rows
      have hE : (enc (kr :: rows)).length = 2 * (kr.length + 1 + rest.length) := by
        rw [hencL, length_flatMap_ic]; simp; omega
      have hrl : rest.length = (rows.map List.length).sum + rows.length := by
        simp only [rest]; omega
      have hb := sdp_bd (enc (kr :: rows)).length kr.length rest.length rows.length
        (sdp_Ptr (kr :: rows) rows) hE (by omega)
        (sdp_Ptr_bd (kr :: rows) rows rows.length rfl rfl (by omega))
      simp only [sdp_Cp]
      omega
    · rw [hs]; simp [sdp_out]

/-- The reduction program. -/
def sdp_redCmd : Cmd := .seq parseLoop (.seq (trimC 4) (.seq (move 4 1) sdp_main))

theorem sdp_exec_redCmd (x : Str) : ∃ σ', ExecLe sdp_redCmd (init [x]).stk (.norm σ')
    (tb 17 x.length) ∧ σ' 0 = ((sdp_T (FunBridge.dec2 x)).flatMap ic).reverse := by
  set w := FunBridge.dec2 x
  have hwx : w.length ≤ x.length := FunBridge.length_dec2_le x
  have h0 : (init [x]).stk 0 = x := rfl
  have he : ∀ j, j ≠ 0 → (init [x]).stk j = [] := by
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [init]
  have p1 := ex_parseLoop x _ h0
  set σ₁ := update (update (init [x]).stk 0 []) 4 ((w.flatMap ic).reverse ++ (init [x]).stk 4)
  have p2 := exec_trimC_word 4 w σ₁ (by simp [σ₁, he 4 (by decide)])
  set σ₂ := update σ₁ 4 (((trunc w).flatMap ic).reverse)
  have p3 := exec_move (a := 4) (b := 1) (by decide) _ σ₂ rfl
  have hσ : update (update σ₂ 4 []) 1 ((σ₂ 4).reverse ++ σ₂ 1) =
      (hv_s0 [] (enc (clauses w))).st := by
    funext j
    by_cases hj : j < 19
    · interval_cases j <;> simp [σ₂, σ₁, he, enc, trunc, hv_HS.st]
    · rw [hv_st_big _ _ (by omega)]
      simp [σ₂, σ₁, he j (by omega), show j ≠ 0 by omega, show j ≠ 1 by omega,
        show j ≠ 4 by omega]
  rw [hσ] at p3
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  obtain ⟨s, p4, hs⟩ := sdp_ex_main (clauses w) (sep_not_mem_clauses w)
  refine ⟨_, (p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm p4))).cast rfl ?_, ?_⟩
  · have htl : (σ₂ 4).length = 2 * (trunc w).length := by
      simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
    have hen : (enc (clauses w)).length = 2 * (trunc w).length := by
      simp only [enc, trunc, length_flatMap_ic]
    rw [htl, hen]
    have := UFVS.ufp_tb x.length (trunc w).length (by omega)
    omega
  · rw [hv_st0, hs, sdp_T, sdp_out_eq]; rfl

/-- **VERTEX COVER ≤ₚ split DOMINATING SET** (official polynomial-time many-one reducibility),
given the correctness of the reduction instance `SDI`. -/
theorem vc_le_sds_of (h : ∀ x, VCLang x ↔ SDSLang (SDI x)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) VCLang SDSLang := by
  obtain ⟨hc⟩ := FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    sdp_redCmd 0 17 (fun x => sdp_T (FunBridge.dec2 x))
    (fun x => sdp_exec_redCmd x)
    sdp_T (fun t => (congrArg sdp_T (FunBridge.dec2_flatMap_ic t)).symm)
  exact ⟨sdp_T, hc, fun x => (h x).trans (sdp_lang x).symm⟩

end Pnp.Karp.SplitDS
