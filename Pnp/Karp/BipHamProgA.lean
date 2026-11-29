import Pnp.Karp.BipHam
import Pnp.Karp.DHamProg

/-!
# The bipartite HAMILTONIAN CYCLE reduction program, part A: the rows

Stack layout `hv_HS` (as in `Pnp/Karp/DHamProg.lean`).  For the vertex `u` (one-hot `X`), a row
of the split graph is printed by a loop over `v < n` (one-hot `Y`, counter `K`); the diagonal
detector `Z := X = false^u true` is popped once per `v`: `false`/empty (`v ≠ u`) runs the
command `A`, `true` (`v = u`) runs `B`.
-/

namespace Pnp.Karp.BipHam

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-! ## The diagonal detector -/

theorem bhp_oh_lt : ∀ {u v : ℕ}, v < u → (dp_oh u).drop v = false :: (dp_oh u).drop (v + 1)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | u + 1, 0, _ => by simp [dp_oh]
  | u + 1, v + 1, h => by
    simp only [dp_oh, List.drop_succ_cons]; exact bhp_oh_lt (by omega)

theorem bhp_oh_eq : ∀ u : ℕ, (dp_oh u).drop u = [true]
  | 0 => rfl
  | u + 1 => by simp only [dp_oh, List.drop_succ_cons]; exact bhp_oh_eq u

theorem bhp_oh_gt : ∀ {u v : ℕ}, u < v → (dp_oh u).drop v = []
  | 0, v + 1, _ => by simp [dp_oh]
  | u + 1, v + 1, h => by
    simp only [dp_oh, List.drop_succ_cons]; exact bhp_oh_gt (by omega)

theorem bhp_oh_ge {u v : ℕ} (h : u ≤ v) : (dp_oh u).drop (v + 1) = [] := bhp_oh_gt (by omega)

/-! ## The generic entry commands -/

/-- `A` prints `f v` for the column `v` (vertex `u` on `X`), within time `P`. -/
def bhp_Spec (rows : List (List SatSym)) (Nb u : ℕ) (A : Cmd) (f : ℕ → List SatSym)
    (P : ℕ) : Prop :=
  ∀ (s : hv_HS) (E : List SatSym) (v : ℕ), dp_Cl rows s → s.X = dp_oh u → s.Y = dp_oh v →
    v < Nb → s.R = rv E → ExecLe A s.st (.norm {s with R := rv (E ++ f v)}.st) P

theorem bhp_spec_em (rows : List (List SatSym)) (Nb u : ℕ) (L : List SatSym) :
    bhp_Spec rows Nb u (dp_em L) (fun _ => L) (2 * L.length + 1) :=
  fun s E _ _ _ _ _ hR => dp_ex_em L E s hR

/-- The entry block of the column `v`. -/
def bhp_g (u : ℕ) (fa fb : ℕ → List SatSym) (v : ℕ) : List SatSym :=
  if v = u then fb v else fa v

def bhp_body (A B : Cmd) : Cmd := .seq (.pop 8 A A B) (.push 7 false)

theorem bhp_ex_body (rows : List (List SatSym)) (Nb u : ℕ) {A B : Cmd} {fa fb : ℕ → List SatSym}
    {P : ℕ} (hA : bhp_Spec rows Nb u A fa P) (hB : bhp_Spec rows Nb u B fb P)
    (s : hv_HS) (E : List SatSym) (v : ℕ) (hc : dp_Cl rows s) (hX : s.X = dp_oh u)
    (hY : s.Y = dp_oh v) (hv : v < Nb) (hZ : s.Z = (dp_oh u).drop v) (hR : s.R = rv E) :
    ExecLe (bhp_body A B) s.st (.norm
      {s with R := rv (E ++ bhp_g u fa fb v), Y := dp_oh (v + 1),
              Z := (dp_oh u).drop (v + 1)}.st) (P + 2) := by
  have hc' : ∀ Z : Str, dp_Cl rows {s with Z := Z} :=
    fun Z => ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩
  have hp : ExecLe (.pop 8 A A B) s.st
      (.norm {s with R := rv (E ++ bhp_g u fa fb v), Z := (dp_oh u).drop (v + 1)}.st) (P + 1) := by
    rcases lt_trichotomy v u with h | rfl | h
    · rw [bhp_oh_lt h] at hZ
      refine ExecLe.pop_cons (b := false) (by simpa using hZ) ?_
      rw [if_neg (by decide), hv_u8]
      have := hA {s with Z := (dp_oh u).drop (v + 1)} E v (hc' _) hX hY hv hR
      simpa [bhp_g, show v ≠ u by omega] using this
    · rw [bhp_oh_eq] at hZ
      refine ExecLe.pop_cons (b := true) (s := []) (by simpa using hZ) ?_
      rw [if_pos rfl, hv_u8]
      have := hB {s with Z := []} E v (hc' _) hX hY hv hR
      simpa [bhp_g, bhp_oh_ge (le_refl v)] using this
    · rw [bhp_oh_gt h] at hZ
      refine ExecLe.pop_nil (by simpa using hZ) ((hA s E v hc hX hY hv hR).cast ?_ le_rfl)
      have hz : (dp_oh u).drop (v + 1) = [] := bhp_oh_ge (by omega)
      rw [hz]; congr 1; cases s; simp_all [bhp_g, show v ≠ u by omega]
  have h2 := ExecLe.push 7 false
    ({s with R := rv (E ++ bhp_g u fa fb v), Z := (dp_oh u).drop (v + 1)} : hv_HS).st
  rw [hv_u7] at h2
  refine (hp.seq_norm h2).cast ?_ (by omega)
  congr 1; cases s; simp_all [dp_oh]

/-- The inner loop over `v`, counter `K`. -/
def bhp_inL (A B : Cmd) : Cmd := .loop (.pop 11 .brk (bhp_body A B) (bhp_body A B))

/-- The columns `v, …, v + k - 1`. -/
def bhp_seg (u : ℕ) (fa fb : ℕ → List SatSym) (v k : ℕ) : List SatSym :=
  (List.range' v k).flatMap (bhp_g u fa fb)

theorem bhp_ex_inL (rows : List (List SatSym)) (Nb u : ℕ) {A B : Cmd} {fa fb : ℕ → List SatSym}
    {P : ℕ} (hA : bhp_Spec rows Nb u A fa P) (hB : bhp_Spec rows Nb u B fb P) :
    ∀ (k v : ℕ) (s : hv_HS) (E : List SatSym), v + k ≤ Nb →
    s.K = List.replicate k true → dp_Cl rows s → s.X = dp_oh u → s.Y = dp_oh v →
    s.Z = (dp_oh u).drop v → s.R = rv E →
    ExecLe (bhp_inL A B) s.st
      (.norm {s with R := rv (E ++ bhp_seg u fa fb v k), Y := dp_oh (v + k), K := [],
                     Z := (dp_oh u).drop (v + k)}.st)
      (k * (P + 3) + 2)
  | 0, v, s, E, _, hK, _, _, hY, hZ, hR =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hK]) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all [bhp_seg]) (by omega)
  | k + 1, v, s, E, hk, hK, hc, hX, hY, hZ, hR => by
    have hp := bhp_ex_body rows Nb u hA hB {s with K := List.replicate k true} E v
      ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩ hX hY (by omega) hZ hR
    have ih := bhp_ex_inL rows Nb u hA hB k (v + 1)
      {s with K := List.replicate k true, R := rv (E ++ bhp_g u fa fb v),
              Y := dp_oh (v + 1), Z := (dp_oh u).drop (v + 1)} (E ++ bhp_g u fa fb v)
      (by omega) rfl ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩ hX rfl rfl rfl
    have hb : ExecLe (.pop 11 .brk (bhp_body A B) (bhp_body A B)) s.st (.norm
        {s with K := List.replicate k true, R := rv (E ++ bhp_g u fa fb v),
                Y := dp_oh (v + 1), Z := (dp_oh u).drop (v + 1)}.st) (P + 2 + 1) :=
      ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hK, List.replicate_succ]) (by simpa using hp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by rw [Nat.succ_mul]; omega)
    simp only [bhp_seg, List.range'_succ, List.flatMap_cons, List.append_assoc,
      show v + 1 + k = v + (k + 1) by omega]

/-- One row of the split graph (vertex `u` on `X`). -/
def bhp_row (A B : Cmd) : Cmd :=
  .seq (.push 7 true) (.seq (copyVia 6 8 10) (.seq (copyVia 4 11 10) (.seq (bhp_inL A B)
    (.seq (drain 7) (dp_em [sep])))))

theorem bhp_ex_row (rows : List (List SatSym)) (Nb u : ℕ) {A B : Cmd} {fa fb : ℕ → List SatSym}
    {P : ℕ} (hA : bhp_Spec rows Nb u A fa P) (hB : bhp_Spec rows Nb u B fb P)
    (hu : u < rows.length) (hn : rows.length ≤ Nb) (s : hv_HS) (E : List SatSym)
    (hN : s.N = List.replicate rows.length true) (hK : s.K = []) (hYe : s.Y = [])
    (hZe : s.Z = []) (hc : dp_Cl rows s) (hX : s.X = dp_oh u) (hR : s.R = rv E) :
    ExecLe (bhp_row A B) s.st
      (.norm {s with R := rv (E ++ bhp_seg u fa fb 0 rows.length ++ [sep])}.st)
      (rows.length * (P + 3) + 15 * Nb + 30) := by
  have h1 := ExecLe.push 7 true s.st
  rw [hv_u7, hv_st7, hYe] at h1
  have h2 := hv_ex_copy (a := 6) (b := 8) (by decide) (by decide) (by decide)
    {s with Y := [true]}.st (by simpa using hc.hT)
  simp only [hv_st6, hv_st8, hv_u8] at h2
  have h2' := hv_ex_copy (a := 4) (b := 11) (by decide) (by decide) (by decide)
    {s with Y := [true], Z := s.X ++ s.Z}.st (by simpa using hc.hT)
  simp only [hv_st4, hv_st11, hv_u11] at h2'
  have h3 := bhp_ex_inL rows Nb u hA hB rows.length 0
    {s with Y := [true], Z := s.X ++ s.Z, K := s.N ++ s.K} E (by omega)
    (by simp [hK, hN]) ⟨hc.hM, hc.hQ, hc.hCC, hc.hG, hc.hT, hc.hH, hc.hRF, hc.hCT⟩ hX rfl
    (by simp [hX, hZe]) hR
  have h4 := hv_ex_drain 7
    {s with Y := dp_oh (0 + rows.length), K := [], Z := (dp_oh u).drop (0 + rows.length),
            R := rv (E ++ bhp_seg u fa fb 0 rows.length)}.st
  simp only [hv_st7, hv_u7] at h4
  have h5 := dp_ex_em [sep] (E ++ bhp_seg u fa fb 0 rows.length)
    {s with Y := [], K := [], Z := (dp_oh u).drop (0 + rows.length),
            R := rv (E ++ bhp_seg u fa fb 0 rows.length)} rfl
  refine (h1.seq_norm (h2.seq_norm (h2'.seq_norm
    (h3.seq_norm (h4.seq_norm h5))))).cast ?_ ?_
  · have hz : (dp_oh u).drop (0 + rows.length) = [] := bhp_oh_gt (by omega)
    rw [hz]
    congr 1; cases s; simp_all
  · simp only [hX, hN, List.length_replicate, dp_length_oh]
    simp; omega

end Pnp.Karp.BipHam
