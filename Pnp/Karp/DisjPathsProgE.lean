import Pnp.Karp.DisjPathsProgD

/-!
# The DISJOINT CONNECTING PATHS reduction program, part 5: header, pair rows, counting

* `dpp_cnt`: `L += |trunc w|`, `M += #clauses`;
* `dpp_hd`: the header row (`nV` zeros);
* `dpp_pvL`, `dpp_pcL`: the pair rows of the variables and of the clauses.
-/

namespace Pnp.Karp.DisjPaths

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-! ## Counting -/

def dpp_cntB : SatSym → Cmd
  | sep => .seq (.push 5 true) (.push 6 true)
  | _ => .push 5 true

def dpp_cnt : Cmd := .loop (disp 4 dpp_cntB)

theorem dpp_ex_cnt (W O : Str) : ∀ (l E : List SatSym) (s : dpp_R),
    ExecLe dpp_cnt (dpp_S W O (l.flatMap ic) E s)
      (.norm (dpp_S W O [] E {s with L := s.L + l.length, M := s.M + (l.flatMap hg).length}))
      (4 * l.length + 2)
  | [], E, s => (ex_disp_nil rfl).cast (by simp) (by simp)
  | a :: l, E, s => by
    have hb : ExecLe (dpp_cntB a) (dpp_S W O (l.flatMap ic) E s)
        (.norm (dpp_S W O (l.flatMap ic) E {s with L := s.L + 1, M := s.M + (hg a).length})) 2 := by
      cases a with
      | sep =>
        exact ((dpp_push W O _ E s dpp_ok5).seq_norm (dpp_push W O _ E _ dpp_ok6)).cast
          (by simp [hg]) le_rfl
      | zero => exact (dpp_push W O _ E s dpp_ok5).cast (by simp [hg]) (by omega)
      | pos => exact (dpp_push W O _ E s dpp_ok5).cast (by simp [hg]) (by omega)
      | neg => exact (dpp_push W O _ E s dpp_ok5).cast (by simp [hg]) (by omega)
    have hd := ex_disp (k := 4) (f := dpp_cntB) (s := a) (Q' := l.flatMap ic)
      (σ := dpp_S W O ((a :: l).flatMap ic) E s) (by simp) (by rw [dpp_updS4]; exact hb)
    have ih := dpp_ex_cnt W O l E {s with L := s.L + 1, M := s.M + (hg a).length}
    refine (ExecLe.loop_norm hd ih).cast ?_ (by simp; omega)
    congr 2; simp only [List.length_cons, List.flatMap_cons, List.length_append]; congr 1 <;> omega

/-! ## Blocks of zeros -/

def dpp_z3 : Cmd := .seq (dpp_zs 5) (.seq (dpp_zs 5) (dpp_zs 5))

/-- Print `M · 3L` zeros (counter `r`, which must be `0`). -/
def dpp_obZ (r : ℕ) : Cmd := .seq (copyVia 6 r 11) (.loop (.pop r .brk dpp_z3 dpp_z3))

theorem dpp_em_obZ {r : ℕ} (h : dpp_ok r) (hr : r ≠ 6) (hr5 : r ≠ 5) (V : ℕ) (st : dpp_R)
    (h0 : dpp_rg st r = 0) (hL : st.L ≤ V) (hM : st.M ≤ V) :
    dpp_Em (dpp_obZ r) st (List.replicate (st.M * (3 * st.L)) zero) (V * (27 * V + 19) + 5 * V + 6) := by
  intro W O Q E
  have p1 := dpp_copy W O Q E st dpp_ok6 h hr.symm
  rw [h0, Nat.zero_add] at p1
  have p2 := dpp_rep (o := List.replicate (3 * st.L) zero) (B := 27 * st.L + 18) h W O Q st.M E
    (dpp_set st r (dpp_rg st 6)) (by rw [dpp_rg_set h]; simp)
    (fun k => by
      have q := (dpp_em_zs dpp_ok5 (dpp_set (dpp_set st r (dpp_rg st 6)) r k)).seq
        ((dpp_em_zs dpp_ok5 (dpp_set (dpp_set st r (dpp_rg st 6)) r k)).seq
          (dpp_em_zs dpp_ok5 (dpp_set (dpp_set st r (dpp_rg st 6)) r k)))
      have e5 : dpp_rg (dpp_set (dpp_set st r (dpp_rg st 6)) r k) 5 = st.L := by
        rw [dpp_set_set h]
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
      rw [e5] at q
      exact q.cast (by rw [← List.replicate_add, ← List.replicate_add]; congr 1; omega)
        (by omega))
  rw [dpp_set_set h, ← h0, dpp_set_self h] at p2
  refine (p1.seq_norm p2).cast ?_ ?_
  · rw [List.flatten_replicate_replicate]
  · have : st.M * (27 * st.L + 18 + 1) ≤ V * (27 * V + 19) := Nat.mul_le_mul hM (by omega)
    simp only [dpp_rg6]; omega

/-! ## The header -/

def dpp_hd : Cmd := .seq (dpp_z2 5) (.seq (dpp_z2 6) (.seq (dpp_obZ 8) (emL [sep])))

/-- The printed header. -/
def dpp_hdO (L M : ℕ) : List SatSym :=
  List.replicate (2 * L) zero ++ List.replicate (2 * M) zero ++
    List.replicate (M * (3 * L)) zero ++ [sep]

theorem dpp_em_hd (V : ℕ) (st : dpp_R) (hC : st.C = 0) (hL : st.L ≤ V) (hM : st.M ≤ V) :
    dpp_Em dpp_hd st (dpp_hdO st.L st.M) (V * (27 * V + 19) + 50 * V + 40) :=
  ((dpp_em_z2 dpp_ok5 st).seq ((dpp_em_z2 dpp_ok6 st).seq
    ((dpp_em_obZ dpp_ok8 (by norm_num) (by norm_num) V st (by simp [hC]) hL hM).seq
      (dpp_em_emL [sep] st)))).cast (by simp only [dpp_hdO, dpp_rg5, dpp_rg6, List.append_assoc])
    (by simp only [dpp_rg5, dpp_rg6, List.length_cons, List.length_nil]; omega)

/-! ## The pair rows -/

def dpp_pvB : Cmd :=
  .seq (.seq (dpp_z2 12) (.seq (emL [pos, pos]) (.seq (dpp_z2 10) (.seq (dpp_z2 6) (.seq (dpp_obZ 13)
    (emL [sep])))))) (.push 12 true)

def dpp_pvL : Cmd := .loop (.pop 10 .brk dpp_pvB dpp_pvB)

/-- The pair row of variable `j`. -/
def dpp_rPV (L M j : ℕ) : List SatSym :=
  List.replicate (2 * j) zero ++ [pos, pos] ++ List.replicate (2 * (L - 1 - j)) zero ++
    List.replicate (2 * M) zero ++ List.replicate (M * (3 * L)) zero ++ [sep]

def dpp_oPV (L M : ℕ) : List SatSym := (List.range L).flatMap (dpp_rPV L M)

/-- The bound of a pair row. -/
def dpp_BP (V : ℕ) : ℕ := V * (27 * V + 19) + 80 * V + 60

theorem dpp_ex_pvL (V : ℕ) (W O : Str) (E : List SatSym) (st : dpp_R) (hJ : st.J = 0)
    (hD : st.D = st.L) (hC2 : st.C2 = 0) (hL : st.L ≤ V) (hM : st.M ≤ V) :
    ExecLe dpp_pvL (dpp_S W O [] E st)
      (.norm (dpp_S W O [] (E ++ dpp_oPV st.L st.M) {st with J := st.L, D := 0}))
      (V * (dpp_BP V + 1) + 2) := by
  set o : dpp_R → List SatSym := fun st' => dpp_rPV st.L st.M st'.J
  set nx : dpp_R → dpp_R := fun st => {st with J := st.J + 1}
  have p := dpp_repS dpp_ok10 o nx
    (fun n st' => st'.J + n = st.L ∧ st'.L = st.L ∧ st'.M = st.M ∧ st'.C2 = 0)
    (dpp_BP V) W O []
    (fun n st' ⟨h1, h2, h3, h4⟩ h5 => by
      refine ⟨⟨by simp [nx]; omega, by simp [nx, h2], by simp [nx, h3], by simp [nx, h4]⟩,
        by simp [nx], fun E' => ?_⟩
      set s' := dpp_set st' 10 n
      have q := (dpp_em_z2 dpp_ok12 s').seq ((dpp_em_emL [pos, pos] s').seq
        ((dpp_em_z2 dpp_ok10 s').seq ((dpp_em_z2 dpp_ok6 s').seq
        ((dpp_em_obZ dpp_ok13 (by norm_num) (by norm_num) V s' (by simp [s', h4])
          (by simp [s']; omega) (by simp [s']; omega)).seq (dpp_em_emL [sep] s')))))
      refine ((q W O [] E').seq_norm (dpp_push W O [] _ s' dpp_ok12)).cast ?_ ?_
      · simp only [o, nx, s', dpp_set10, dpp_rg12, dpp_rg10, dpp_rg6, dpp_set12, dpp_rPV, h2, h3,
          List.append_assoc]
        rw [show st.L - 1 - st'.J = n by omega]
      · simp only [s', dpp_rg12, dpp_rg10, dpp_rg6, dpp_set10, List.length_cons,
          List.length_nil, dpp_BP]
        omega)
    st.L E st (by simp [hD]) ⟨by omega, rfl, rfl, hC2⟩
  have e1 : dpp_ro 10 o nx st.L st = dpp_oPV st.L st.M := by
    rw [dpp_oPV, List.range_eq_range']
    have := dpp_ro_eq dpp_ok10 o nx (dpp_rPV st.L st.M) (fun st' => st'.J) (fun _ => True) st.L
      (fun st' m _ hm => by simp [o]) (fun st' m _ _ => by simp [nx])
      (fun st' m _ _ => trivial) st.L st trivial (by omega)
    rw [this, hJ]
  rw [e1, dpp_rn10 nx rfl _ st hD, hJ, Nat.zero_add] at p
  exact p.cast rfl (Nat.add_le_add_right (Nat.mul_le_mul hL le_rfl) _)

def dpp_pcB : Cmd :=
  .seq (.seq (dpp_z2 5) (.seq (dpp_z2 9) (.seq (emL [pos, pos]) (.seq (dpp_z2 8) (.seq (dpp_obZ 13)
    (emL [sep])))))) (.push 9 true)

def dpp_pcL : Cmd := .loop (.pop 8 .brk dpp_pcB dpp_pcB)

/-- The pair row of clause `k`. -/
def dpp_rPC (L M k : ℕ) : List SatSym :=
  List.replicate (2 * L) zero ++ List.replicate (2 * k) zero ++ [pos, pos] ++
    List.replicate (2 * (M - 1 - k)) zero ++ List.replicate (M * (3 * L)) zero ++ [sep]

def dpp_oPC (L M : ℕ) : List SatSym := (List.range M).flatMap (dpp_rPC L M)

theorem dpp_ex_pcL (V : ℕ) (W O : Str) (E : List SatSym) (st : dpp_R) (hK : st.K = 0)
    (hC : st.C = st.M) (hC2 : st.C2 = 0) (hL : st.L ≤ V) (hM : st.M ≤ V) :
    ExecLe dpp_pcL (dpp_S W O [] E st)
      (.norm (dpp_S W O [] (E ++ dpp_oPC st.L st.M) {st with K := st.M, C := 0}))
      (V * (dpp_BP V + 1) + 2) := by
  set o : dpp_R → List SatSym := fun st' => dpp_rPC st.L st.M st'.K
  set nx : dpp_R → dpp_R := fun st => {st with K := st.K + 1}
  have p := dpp_repS dpp_ok8 o nx
    (fun n st' => st'.K + n = st.M ∧ st'.L = st.L ∧ st'.M = st.M ∧ st'.C2 = 0)
    (dpp_BP V) W O []
    (fun n st' ⟨h1, h2, h3, h4⟩ h5 => by
      refine ⟨⟨by simp [nx]; omega, by simp [nx, h2], by simp [nx, h3], by simp [nx, h4]⟩,
        by simp [nx], fun E' => ?_⟩
      set s' := dpp_set st' 8 n
      have q := (dpp_em_z2 dpp_ok5 s').seq ((dpp_em_z2 dpp_ok9 s').seq
        ((dpp_em_emL [pos, pos] s').seq ((dpp_em_z2 dpp_ok8 s').seq
        ((dpp_em_obZ dpp_ok13 (by norm_num) (by norm_num) V s' (by simp [s', h4])
          (by simp [s']; omega) (by simp [s']; omega)).seq (dpp_em_emL [sep] s')))))
      refine ((q W O [] E').seq_norm (dpp_push W O [] _ s' dpp_ok9)).cast ?_ ?_
      · simp only [o, nx, s', dpp_set8, dpp_rg5, dpp_rg9, dpp_rg8, dpp_set9, dpp_rPC, h2, h3,
          List.append_assoc]
        rw [show st.M - 1 - st'.K = n by omega]
      · simp only [s', dpp_rg5, dpp_rg9, dpp_rg8, dpp_set8, List.length_cons,
          List.length_nil, dpp_BP]
        omega)
    st.M E st (by simp [hC]) ⟨by omega, rfl, rfl, hC2⟩
  have e1 : dpp_ro 8 o nx st.M st = dpp_oPC st.L st.M := by
    rw [dpp_oPC, List.range_eq_range']
    have := dpp_ro_eq dpp_ok8 o nx (dpp_rPC st.L st.M) (fun st' => st'.K) (fun _ => True) st.M
      (fun st' m _ hm => by simp [o]) (fun st' m _ _ => by simp [nx])
      (fun st' m _ _ => trivial) st.M st trivial (by omega)
    rw [this, hK]
  have e2 : ∀ n (st' : dpp_R), st'.C = n →
      dpp_rn 8 nx n st' = {st' with K := st'.K + n, C := 0} := by
    intro n
    induction n with
    | zero => intro st' h; cases st'; simp_all [dpp_rn]
    | succ n ih =>
      intro st' h
      rw [dpp_rn, ih _ (by simp [nx])]
      simp only [nx, dpp_set8]; congr 1; omega
  rw [e1, e2 st.M st hC, hK, Nat.zero_add] at p
  exact p.cast rfl (Nat.add_le_add_right (Nat.mul_le_mul hM le_rfl) _)

end Pnp.Karp.DisjPaths
