import Pnp.Karp.GraphPartVerC

/-!
# GRAPH PARTITIONING ∈ NP: one class, and the class loop

A pass of the verifier of `GPLang` (`Pnp/Karp/GraphPartVer.lean`) handles one class: copy the
vertex counter and the weight budget `K`, run the vertex loop `gpv_vL`, restore the weight
rows, turn the new union and the class vector around, run the edge loop `gpv_eL` against the
global budget, restore the edge rows and clear the work stacks (`gpv_ex_pass`).

The class loop `gpv_pL` runs `n` passes (counter on stack `11`); when the counter is empty it
checks that the union of the classes contains every vertex and halts (`gpv_ex_pL`).

* `gpv_pgo`: what the class loop computes;
* `gpv_Inv`: the stacks between two passes.
-/

namespace Pnp.Karp.GraphPart

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique

/-! ## Semantics -/

/-- The class loop: `k` classes left, `R` the unread certificate, `U` the union so far, `b` the
remaining cut budget. -/
def gpv_pgo (n K : ℕ) (Wr Er : List (List SatSym)) : ℕ → Str → Str → ℕ → Bool
  | 0, _, U, _ => U.all id
  | k + 1, R, U, b =>
      (gpv_vdis n R U && decide (gpv_vsum n R Wr ≤ K) &&
        decide (gpv_ecost (gpv_pad n R) Er ≤ b)) &&
      gpv_pgo n K Wr Er k (R.drop n) (gpv_vor n R U) (b - gpv_ecost (gpv_pad n R) Er)

theorem gpv_enc_length : ∀ rows : List (List SatSym),
    (enc rows).length = 2 * ((rows.map List.length).sum + rows.length)
  | [] => rfl
  | r :: rows => by
    rw [enc_cons]
    simp only [List.length_append, length_flatMap_ic, List.length_cons, gpv_enc_length rows,
      List.map_cons, List.sum_cons]
    ring

theorem gpv_vor_length : ∀ (m : ℕ) (R U : Str), (gpv_vor m R U).length = m
  | 0, _, _ => rfl
  | m + 1, R, U => by simp [gpv_vor, gpv_vor_length m]

theorem gpv_pad_length : ∀ (m : ℕ) (R : Str), (gpv_pad m R).length = m
  | 0, _ => rfl
  | m + 1, R => by simp [gpv_pad, gpv_pad_length m]

/-! ## Commands -/

def gpv_pass : Cmd :=
  .seq (copyVia 10 12 20) (.seq (copyVia 7 8 20) (.seq gpv_vL (.seq (move 6 5)
    (.seq (move 14 13) (.seq (move 15 16) (.seq gpv_eL (.seq (move 4 3)
      (.seq (drain 16) (drain 8)))))))))

/-- Accept iff stack `13` holds only set bits. -/
def gpv_fin : Cmd := .seq (.loop (.pop 13 .brk (.halt false) .skip)) (.halt true)

def gpv_pB : Cmd := .pop 11 gpv_fin gpv_pass gpv_pass

/-- The class loop. -/
def gpv_pL : Cmd := .loop gpv_pB

theorem gpv_ex_finL : ∀ (U : Str) (σ : ℕ → Str), σ 13 = U →
    ExecLe (.loop (.pop 13 .brk (.halt false) .skip)) σ
      (if U.all id then .norm (update σ 13 []) else .halt false) (2 * U.length + 2)
  | [], σ, h => (ExecLe.loop_brk (ExecLe.pop_nil h (ExecLe.brk _))).cast
      (by simp only [List.all_nil, if_true]; rw [← h, update_eq_self]) (by simp)
  | b :: U, σ, h => by
    cases b
    · exact (ExecLe.loop_halt (ExecLe.pop_cons (b := false) h (ExecLe.halt false _))).cast
        (by simp) (by simp)
    · have ih := gpv_ex_finL U (update σ 13 U) (by simp)
      refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true) h (ExecLe.skip _)) ih).cast
        (by simp [update_idem]) (by simp; omega)

theorem gpv_ex_fin (σ : ℕ → Str) :
    ExecLe gpv_fin σ (.halt ((σ 13).all id)) (2 * (σ 13).length + 3) := by
  have h := gpv_ex_finL (σ 13) σ rfl
  by_cases hU : (σ 13).all id = true
  · rw [if_pos hU] at h
    exact (h.seq_norm (ExecLe.halt true _)).cast (by rw [hU]) (by omega)
  · rw [if_neg hU] at h
    exact (ExecLe.seq_halt h).cast (by simp only [Bool.not_eq_true] at hU; rw [hU]) (by omega)

/-! ## One pass -/

/-- The stacks between two passes. -/
structure gpv_Inv (s : GS) (n K : ℕ) (Wr Er : List (List SatSym)) (b : ℕ) : Prop where
  hW : s.W = enc Wr
  hWs : s.Ws = []
  hE : s.E = enc Er
  hEs : s.Es = []
  hK : s.K = List.replicate K true
  hB : s.B = []
  hJ : s.J = List.replicate b true
  hN : s.N = List.replicate n true
  hV : s.V = []
  hU : s.U.length ≤ n
  hUs : s.Us = []
  hS : s.S = []
  hP : s.P = []
  hQ : s.Q = []
  hA : s.A = []
  hF : s.F = []
  hWl : Wr.length ≤ n
  hsW : ∀ r ∈ Wr, sep ∉ r
  hsE : ∀ r ∈ Er, sep ∉ r

/-- The cost bound of one pass. -/
def gpv_Tp (n K : ℕ) (Wr Er : List (List SatSym)) : ℕ :=
  50 * (n + K + (enc Wr).length + (enc Er).length) + 40

theorem gpv_ex_pass (s : GS) (n K b : ℕ) (Wr Er : List (List SatSym))
    (I : gpv_Inv s n K Wr Er b) :
    ExecLe gpv_pass s.st
      (if gpv_vdis n s.R s.U && decide (gpv_vsum n s.R Wr ≤ K) &&
          decide (gpv_ecost (gpv_pad n s.R) Er ≤ b) then
        .norm { s with R := s.R.drop n, U := gpv_vor n s.R s.U,
                       J := List.replicate (b - gpv_ecost (gpv_pad n s.R) Er) true }.st
      else .halt false)
      (gpv_Tp n K Wr Er) := by
  have hencW := gpv_enc_length Wr
  have hencE := gpv_enc_length Er
  have hEl : Er.length ≤ (enc Er).length := by omega
  have hEs' : (Er.map List.length).sum ≤ (enc Er).length := by omega
  have hWs' : (Wr.map List.length).sum ≤ (enc Wr).length := by omega
  set s1 : GS := { s with V := List.replicate n true }
  have h1 : ExecLe (copyVia 10 12 20) s.st (.norm s1.st) (5 * n + 4) :=
    (ExecLe.of (exec_copyVia (a := 10) (b := 12) (t := 20) (by decide) (by decide) (by decide)
      s.st rfl)).cast (by simp [s1, I.hN, I.hV]) (by simp [I.hN])
  set s2 : GS := { s1 with B := List.replicate K true }
  have h2 : ExecLe (copyVia 7 8 20) s1.st (.norm s2.st) (5 * K + 4) :=
    (ExecLe.of (exec_copyVia (a := 7) (b := 8) (t := 20) (by decide) (by decide) (by decide)
      s1.st rfl)).cast (by simp [s1, s2, I.hK, I.hB]) (by simp [s1, I.hK])
  have h3 := gpv_ex_vL n s2 Wr K I.hsW (by simp [s2, s1]) (by simpa [s2, s1] using I.hW)
    (by simp [s2])
  have eR : s2.R = s.R := rfl
  have eU : s2.U = s.U := rfl
  rw [eR, eU] at h3
  have htk : Wr.take n = Wr := List.take_of_length_le I.hWl
  have hdr : Wr.drop n = [] := List.drop_eq_nil_of_le I.hWl
  have hUd : s.U.drop n = [] := List.drop_eq_nil_of_le I.hU
  set s3 : GS := { s with V := [], R := s.R.drop n, U := [],
                          Us := (gpv_vor n s.R s.U).reverse,
                          S := (gpv_pad n s.R).reverse, W := [],
                          Ws := (enc Wr).reverse,
                          B := List.replicate (K - gpv_vsum n s.R Wr) true }
  have e3 : gpv_vend s2 n Wr K = s3 := by
    simp only [gpv_vend, s2, s1, s3, htk, hdr, hUd, I.hUs, I.hS, I.hWs, List.append_nil]
    rfl
  rw [e3] at h3
  by_cases c1 : (gpv_vdis n s.R s.U && decide (gpv_vsum n s.R Wr ≤ K)) = true
  · rw [if_pos c1] at h3
    set s4 : GS := { s3 with W := enc Wr, Ws := [] }
    have h4 : ExecLe (move 6 5) s3.st (.norm s4.st) (2 * (enc Wr).length + 2) :=
      (ExecLe.of (exec_move (a := 6) (b := 5) (by decide) _ s3.st rfl)).cast
        (by simp [s3, s4]) (by simp [s3])
    set s5 : GS := { s4 with U := gpv_vor n s.R s.U, Us := [] }
    have h5 : ExecLe (move 14 13) s4.st (.norm s5.st) (2 * n + 2) :=
      (ExecLe.of (exec_move (a := 14) (b := 13) (by decide) _ s4.st rfl)).cast
        (by simp [s3, s4, s5]) (by simp [s3, s4, gpv_vor_length])
    set s6 : GS := { s5 with P := gpv_pad n s.R, S := [] }
    have h6 : ExecLe (move 15 16) s5.st (.norm s6.st) (2 * n + 2) :=
      (ExecLe.of (exec_move (a := 15) (b := 16) (by decide) _ s5.st rfl)).cast
        (by simp [s3, s4, s5, s6, I.hP]) (by simp [s3, s4, s5, gpv_pad_length])
    have h7 := gpv_ex_eL Er.length Er s6 b le_rfl I.hsE (by simpa [s6, s5, s4, s3] using I.hE)
      (by simpa [s6, s5, s4, s3] using I.hQ) (by simpa [s6, s5, s4, s3] using I.hA)
      (by simpa [s6, s5, s4, s3] using I.hF) (by simpa [s6, s5, s4, s3] using I.hJ)
    have eP : s6.P = gpv_pad n s.R := rfl
    rw [eP] at h7
    by_cases c2 : gpv_ecost (gpv_pad n s.R) Er ≤ b
    · rw [if_pos c2] at h7
      set s7 : GS := { s6 with E := [], Es := (enc Er).reverse ++ s6.Es,
                               J := List.replicate (b - gpv_ecost (gpv_pad n s.R) Er) true }
      set s8 : GS := { s7 with E := enc Er, Es := [] }
      have h8 : ExecLe (move 4 3) s7.st (.norm s8.st) (2 * (enc Er).length + 2) :=
        (ExecLe.of (exec_move (a := 4) (b := 3) (by decide) _ s7.st rfl)).cast
          (by simp [s7, s8, s6, s5, s4, s3, I.hEs]) (by simp [s7, s6, s5, s4, s3, I.hEs])
      set s9 : GS := { s8 with P := [] }
      have h9 : ExecLe (drain 16) s8.st (.norm s9.st) (2 * n + 2) :=
        (ExecLe.of (exec_drain 16 _ s8.st rfl)).cast (by simp [s9])
          (by simp [s8, s7, s6, gpv_pad_length])
      set s10 : GS := { s9 with B := [] }
      have h10 : ExecLe (drain 8) s9.st (.norm s10.st) (2 * K + 2) :=
        (ExecLe.of (exec_drain 8 _ s9.st rfl)).cast (by simp [s10])
          (by simp [s9, s8, s7, s6, s5, s4, s3])
      refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm (h6.seq_norm
        (h7.seq_norm (h8.seq_norm (h9.seq_norm h10))))))))).cast ?_ ?_
      · rw [c1, Bool.true_and, decide_eq_true c2, if_pos rfl]
        congr 1
        have := I.hB; have := I.hP; have := I.hV; have := I.hS; have := I.hUs; have := I.hW
        have := I.hWs; have := I.hE; have := I.hEs
        cases s; simp_all [s10, s9, s8, s7, s6, s5, s4, s3]
      · unfold gpv_Tp; omega
    · rw [if_neg c2] at h7
      refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm (h6.seq_norm
        (ExecLe.seq_halt h7))))))).cast ?_ ?_
      · rw [c1, Bool.true_and, decide_eq_false c2, if_neg (by decide)]
      · unfold gpv_Tp; omega
  · rw [if_neg c1] at h3
    refine (h1.seq_norm (h2.seq_norm (ExecLe.seq_halt h3))).cast ?_ ?_
    · simp only [Bool.not_eq_true] at c1
      rw [c1, Bool.false_and, if_neg (by decide)]
    · unfold gpv_Tp; omega

/-! ## The class loop -/

theorem gpv_ex_pL (n K : ℕ) (Wr Er : List (List SatSym)) : ∀ (k : ℕ) (s : GS) (b : ℕ),
    gpv_Inv s n K Wr Er b → s.C = List.replicate k true →
    ExecLe gpv_pL s.st (.halt (gpv_pgo n K Wr Er k s.R s.U b))
      (k * (gpv_Tp n K Wr Er + 1) + 2 * n + 4)
  | 0, s, b, I, hC => by
    have h := gpv_ex_fin s.st
    refine (ExecLe.loop_halt (ExecLe.pop_nil (by simpa using hC) h)).cast (by simp [gpv_pgo])
      (by simp; have := I.hU; omega)
  | k + 1, s, b, I, hC => by
    set s0 : GS := { s with C := List.replicate k true }
    have I0 : gpv_Inv s0 n K Wr Er b := ⟨I.hW, I.hWs, I.hE, I.hEs, I.hK, I.hB, I.hJ, I.hN, I.hV,
      I.hU, I.hUs, I.hS, I.hP, I.hQ, I.hA, I.hF, I.hWl, I.hsW, I.hsE⟩
    have hp := gpv_ex_pass s0 n K b Wr Er I0
    have hb : ExecLe gpv_pB s.st _ (gpv_Tp n K Wr Er + 1) :=
      ExecLe.pop_cons (b := true) (s := List.replicate k true) (by rw [gpv_s11, hC]; rfl)
        (gpv_cast_st hp (by simp [s0]))
    have eR : s0.R = s.R := rfl
    have eU : s0.U = s.U := rfl
    rw [eR, eU] at hb
    by_cases c : (gpv_vdis n s.R s.U && decide (gpv_vsum n s.R Wr ≤ K) &&
        decide (gpv_ecost (gpv_pad n s.R) Er ≤ b)) = true
    · rw [if_pos c] at hb
      set s1 : GS := { s0 with R := s.R.drop n, U := gpv_vor n s.R s.U,
                               J := List.replicate (b - gpv_ecost (gpv_pad n s.R) Er) true }
      have I1 : gpv_Inv s1 n K Wr Er (b - gpv_ecost (gpv_pad n s.R) Er) :=
        ⟨I.hW, I.hWs, I.hE, I.hEs, I.hK, I.hB, rfl, I.hN, I.hV,
          by simp [s1, gpv_vor_length], I.hUs, I.hS, I.hP, I.hQ, I.hA, I.hF, I.hWl, I.hsW, I.hsE⟩
      have ih := gpv_ex_pL n K Wr Er k s1 _ I1 rfl
      refine (ExecLe.loop_norm hb ih).cast ?_ (by rw [Nat.add_mul, Nat.one_mul]; omega)
      simp only [gpv_pgo, c, Bool.true_and]
      rfl
    · rw [if_neg c] at hb
      refine (ExecLe.loop_halt hb).cast ?_ (by rw [Nat.add_mul, Nat.one_mul]; omega)
      simp only [Bool.not_eq_true] at c
      simp only [gpv_pgo, c, Bool.false_and]

end Pnp.Karp.GraphPart
