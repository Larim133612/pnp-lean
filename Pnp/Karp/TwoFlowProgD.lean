import Pnp.Karp.TwoFlowProgC

/-!
# The DIRECTED TWO-COMMODITY INTEGRAL FLOW reduction program, part 4: the lane rows

For every lane `(j, p)` (`U = u + 2` for the current lane vertex `u`, `CC = L + 4 + k` for the
current clause `k`): for every clause the rows of `zV j p (2k)` (target `u + 1`) and
`zV j p (2k + 1)` (targets `u + 1` and, if the literal is falsified by the lane, `c_k`), then
the row of `zV j p (2M)` (target `u_{j+1}`).
-/

namespace Pnp.Karp.TwoFlow

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-- Run `copyVia 17 9 11` iff `G ≠ 0`. -/
theorem tcp_ex_ifG (W O Q : Str) (E : List SatSym) (s : tcp_R) (hG : s.G ≤ 1) :
    ExecLe (tcp_ifG (copyVia 17 9 11)) (tcp_S W O Q E s)
      (.norm (tcp_S W O Q E {s with G := 0, X2 := s.X2 + if s.G = 0 then 0 else s.CC}))
      (5 * s.CC + 6) := by
  rcases hs : s.G with _ | _ | n
  · refine (ExecLe.pop_nil (by rw [tcp_Sreg _ _ _ _ _ (by norm_num), tcp_rg20, hs]; rfl)
      (ExecLe.skip _)).cast ?_ (by omega)
    congr 2; cases s; simp_all
  · refine ExecLe.pop_same (b := true) (s := [])
      (by rw [tcp_Sreg _ _ _ _ _ (by norm_num), tcp_rg20, hs]; rfl) ?_
    rw [show ([] : Str) = List.replicate 0 true from rfl, tcp_updS _ _ _ _ _ tcp_ok20]
    refine (tcp_copy W O Q E _ tcp_ok17 tcp_ok9 (by norm_num)).cast ?_ (by simp)
    congr 2; try (cases s; simp_all)
  · omega

def tcp_kb (p : ℕ) : Cmd :=
  .seq (tcp_rc p) (.seq (copyVia 13 8 11) (.seq tcp_prow (.seq (.push 13 true)
    (.seq (copyVia 13 8 11) (.seq (tcp_ifG (copyVia 17 9 11)) (.seq tcp_prow
      (.seq (.push 13 true) (.push 17 true))))))))

/-- The bound of `tcp_kb`. -/
def tcp_BK (V : ℕ) : ℕ := 2 * tcp_BR V + 30 * V + 40

theorem tcp_ex_kb (p V : ℕ) (W O : Str) (c rest E : List SatSym) (hc : sep ∉ c)
    (s : tcp_R) (hX1 : s.X1 = 0) (hX2 : s.X2 = 0) (hF : s.F = 0) (hR : s.RC = 0) (hG : s.G = 0)
    (j : ℕ) (hj : s.J1 = j + 1) (hJV : s.J1 ≤ V) (hcV : c.length ≤ V) (hN : s.N ≤ V)
    (hU : s.U + 1 ≤ V) (hCC : s.CC ≤ V) :
    ExecLe (tcp_kb p) (tcp_S W O ((c ++ sep :: rest).flatMap ic) E s)
      (.norm (tcp_S W O (rest.flatMap ic) (E ++ (tcp_row s.N s.U 0 ++ [sep] ++
          (tcp_row s.N (s.U + 1) (if tcp_gc p j c = 0 then 0 else s.CC) ++ [sep])))
        {s with U := s.U + 2, CC := s.CC + 1})) (tcp_BK V) := by
  have hg := tcp_gc_le p j c
  refine ((tcp_ex_rc p V W O c rest E hc s hX1 hG j hj hJV hcV).seq_norm
    ((tcp_copy W O _ E _ tcp_ok13 tcp_ok8 (by norm_num)).seq_norm
    ((tcp_ex_prow V W O _ E _ (by simp [hF]) (by simp [hR]) (by simp; omega)
      (by simp [hX1]; omega) (by simp [hX2])).seq_norm
    ((tcp_push W O _ _ _ tcp_ok13).seq_norm
    ((tcp_copy W O _ _ _ tcp_ok13 tcp_ok8 (by norm_num)).seq_norm
    ((tcp_ex_ifG W O _ _ _ (by simp; omega)).seq_norm
    ((tcp_ex_prow V W O _ _ _ (by simp [hF]) (by simp [hR]) (by simp; omega)
      (by simp; omega) (by simp [hX2]; split_ifs <;> omega)).seq_norm
    ((tcp_push W O _ _ _ tcp_ok13).seq_norm
    (tcp_push W O _ _ _ tcp_ok17))))))))).cast ?_ ?_
  · congr 2
    · simp [hX1, hX2, List.append_assoc]
    · cases s; simp_all
  · simp only [tcp_rg13, tcp_rg17, tcp_set8, tcp_set13, tcp_set9, tcp_rg8, tcp_BK]
    omega

def tcp_lane (p : ℕ) : Cmd :=
  .seq (copyVia 2 4 11) (.seq (copyVia 6 15 11) (.seq (.loop (.pop 15 .brk (tcp_kb p) (tcp_kb p)))
    (.seq (copyVia 16 8 11) (.seq (.push 8 true) (.seq tcp_prow (.seq (.push 13 true)
      (.seq (drain 17) (.seq (copyVia 5 17 11) (tcp_pushN 17 4)))))))))

/-- The printed rows of lane `(j, p)`, from the vertex `U - 2`. -/
def tcp_laneo (N L : ℕ) (cs : List (List SatSym)) (p j U : ℕ) : List SatSym :=
  (List.range cs.length).flatMap (fun k => tcp_row N (U + 2 * k) 0 ++ [sep] ++
    (tcp_row N (U + 2 * k + 1) (if tcp_gc p j (cs.getD k []) = 0 then 0 else L + 4 + k) ++ [sep]))
  ++ (tcp_row N (j + 2) 0 ++ [sep])

/-- The bound of a lane. -/
def tcp_BL (V : ℕ) : ℕ := V * (tcp_BK V + 1) + tcp_BR V + 40 * V + 40

theorem tcp_ex_lane (p V : ℕ) (cs : List (List SatSym)) (O : Str) (E : List SatSym) (s : tcp_R)
    (hcs : ∀ c ∈ cs, sep ∉ c ∧ c.length ≤ V) (hM : s.M = cs.length) (hMV : s.M ≤ V)
    (hKC : s.KC = 0) (hX1 : s.X1 = 0) (hX2 : s.X2 = 0) (hF : s.F = 0) (hR : s.RC = 0)
    (hG : s.G = 0) (j : ℕ) (hj : s.J1 = j + 1) (hJV : s.J1 + 1 ≤ V) (hN : s.N ≤ V)
    (hU : s.U + 2 * s.M + 1 ≤ V) (hCC : s.CC = s.L + 4) (hCV : s.L + 4 + s.M ≤ V)
    (hW : (tcp_code cs).length ≤ V) :
    ExecLe (tcp_lane p) (tcp_S (tcp_code cs) O [] E s)
      (.norm (tcp_S (tcp_code cs) O [] (E ++ tcp_laneo s.N s.L cs p j s.U)
        {s with U := s.U + 2 * s.M + 1})) (tcp_BL V) := by
  set W := tcp_code cs
  set S : ℕ → tcp_R := fun k => {s with U := s.U + 2 * k, CC := s.CC + k}
  have p3 := tcp_loop0 tcp_ok15 S (fun k => tcp_code (cs.drop k))
    (fun k => tcp_row s.N (s.U + 2 * k) 0 ++ [sep] ++
      (tcp_row s.N (s.U + 2 * k + 1) (if tcp_gc p j (cs.getD k []) = 0 then 0 else s.L + 4 + k)
        ++ [sep])) (tcp_BK V) W O s.M (fun k hk E' => by
      have hk' : k < cs.length := hM ▸ hk
      have hc := hcs (cs.getD k []) (by rw [List.getD_eq_getElem _ _ hk']; exact List.getElem_mem _)
      rw [tcp_code_drop cs k hk']
      refine (tcp_ex_kb p V W O (cs.getD k []) _ E' hc.1 _ (by simp [S, hX1]) (by simp [S, hX2])
        (by simp [S, hF]) (by simp [S, hR]) (by simp [S, hG]) j (by simp [S, hj])
        (by simp [S]; omega) hc.2 (by simp [S]; omega) (by simp [S]; omega)
        (by simp [S]; omega)).cast ?_ le_rfl
      simp only [tcp_code]; congr 2 <;> simp [S, hCC] <;> omega)
    (E)
  have e0 : tcp_set (S 0) 15 s.M = {s with KC := s.M} := by simp [S]
  rw [e0, show tcp_code (cs.drop s.M) = [] by rw [hM]; exact tcp_code_drop_len cs,
    List.drop_zero] at p3
  refine ((tcp_copyW W O [] E s rfl).seq_norm
    ((tcp_pre (tcp_copy W O W E s tcp_ok6 tcp_ok15 (by norm_num)) rfl).seq_norm
    ((tcp_pre p3 (by simp [W, hKC])).seq_norm
    ((tcp_copy W O [] _ _ tcp_ok16 tcp_ok8 (by norm_num)).seq_norm
    ((tcp_push W O [] _ _ tcp_ok8).seq_norm
    ((tcp_ex_prow V W O [] _ _ (by simp [S, hF]) (by simp [S, hR]) (by simp [S]; omega)
      (by simp [S, hX1]; omega) (by simp [S, hX2])).seq_norm
    ((tcp_push W O [] _ _ tcp_ok13).seq_norm
    ((tcp_drain W O [] _ _ tcp_ok17).seq_norm
    ((tcp_copy W O [] _ _ tcp_ok5 tcp_ok17 (by norm_num)).seq_norm
    (tcp_ex_pushN tcp_ok17 W O [] _ 4 _)))))))))).cast ?_ ?_
  · congr 2
    · simp [tcp_laneo, S, hM, hX1, hX2, hj, List.append_assoc]
    · cases s; simp_all [S]
  · simp only [S, tcp_rg6, tcp_rg16, tcp_rg8, tcp_rg13, tcp_rg17, tcp_rg5, tcp_set8, tcp_set13,
      tcp_set17, tcp_set15, tcp_BL]
    have : s.M * (tcp_BK V + 1) ≤ V * (tcp_BK V + 1) := Nat.mul_le_mul_right _ hMV
    omega

def tcp_bF : Cmd := .seq (tcp_lane 0) (.seq (tcp_lane 1) (.push 16 true))

def tcp_LF : Cmd := .loop (.pop 14 .brk tcp_bF tcp_bF)

theorem tcp_ex_LF (V : ℕ) (cs : List (List SatSym)) (O : Str) (E : List SatSym) (s : tcp_R)
    (hcs : ∀ c ∈ cs, sep ∉ c ∧ c.length ≤ V) (hM : s.M = cs.length) (hMV : s.M ≤ V)
    (hT : s.T = 2 * s.M + 1) (hJC : s.JC = s.L) (hJ : s.J1 = 1)
    (hKC : s.KC = 0) (hX1 : s.X1 = 0) (hX2 : s.X2 = 0) (hF : s.F = 0) (hR : s.RC = 0)
    (hG : s.G = 0) (hLV : s.L + 2 ≤ V) (hN : s.N ≤ V)
    (hU : s.U + s.L * (2 * s.T) ≤ V) (hCC : s.CC = s.L + 4) (hCV : s.L + 4 + s.M ≤ V)
    (hW : (tcp_code cs).length ≤ V) :
    ExecLe tcp_LF (tcp_S (tcp_code cs) O [] E s)
      (.norm (tcp_S (tcp_code cs) O [] (E ++ (List.range s.L).flatMap (fun j =>
          tcp_laneo s.N s.L cs 0 j (s.U + j * (2 * s.T)) ++
          tcp_laneo s.N s.L cs 1 j (s.U + j * (2 * s.T) + s.T)))
        {s with JC := 0, J1 := s.L + 1, U := s.U + s.L * (2 * s.T)}))
      (V * (2 * tcp_BL V + 2) + 2) := by
  set W := tcp_code cs
  set S : ℕ → tcp_R := fun j => {s with J1 := j + 1, U := s.U + j * (2 * s.T)}
  have p := tcp_loop0 tcp_ok14 S (fun _ => [])
    (fun j => tcp_laneo s.N s.L cs 0 j (s.U + j * (2 * s.T)) ++
          tcp_laneo s.N s.L cs 1 j (s.U + j * (2 * s.T) + s.T))
    (2 * tcp_BL V + 1) W O s.L (fun j hj E' => by
      have hjT : (j + 1) * (2 * s.T) ≤ s.L * (2 * s.T) := Nat.mul_le_mul_right _ hj
      have e1 : (j + 1) * (2 * s.T) = j * (2 * s.T) + s.T + s.T := by rw [Nat.add_mul]; omega
      have q1 := tcp_ex_lane 0 V cs O E' (tcp_set (S j) 14 (s.L - 1 - j)) hcs (by simp [S, hM])
        (by simp [S, hMV]) (by simp [S, hKC]) (by simp [S, hX1]) (by simp [S, hX2])
        (by simp [S, hF]) (by simp [S, hR]) (by simp [S, hG]) j (by simp [S])
        (by simp [S]; omega) (by simp [S]; omega) (by simp [S]; omega) (by simp [S, hCC])
        (by simp [S]; omega) hW
      have q2 := tcp_ex_lane 1 V cs O (E' ++ tcp_laneo s.N s.L cs 0 j (s.U + j * (2 * s.T)))
        {tcp_set (S j) 14 (s.L - 1 - j) with U := s.U + j * (2 * s.T) + 2 * s.M + 1} hcs
        (by simp [S, hM])
        (by simp [S, hMV]) (by simp [S, hKC]) (by simp [S, hX1]) (by simp [S, hX2])
        (by simp [S, hF]) (by simp [S, hR]) (by simp [S, hG]) j (by simp [S])
        (by simp [S]; omega) (by simp [S]; omega) (by simp [S]; omega) (by simp [S, hCC])
        (by simp [S]; omega) hW
      refine (q1.seq_norm ((tcp_pre q2 (by simp [S])).seq_norm
        (tcp_push W O [] _ _ tcp_ok16))).cast ?_ (by omega)
      congr 2
      · simp only [S, tcp_set14, hT, List.append_assoc, ← Nat.add_assoc]
      · simp [S]; omega) E
  have e0 : tcp_set (S 0) 14 s.L = s := by cases s; simp_all [S]
  rw [e0] at p
  refine p.cast ?_ (le_of_eq_of_le rfl ?_)
  · congr 2
  · have : s.L * (2 * tcp_BL V + 1 + 1) ≤ V * (2 * tcp_BL V + 2) := Nat.mul_le_mul (by omega) le_rfl
    omega

end Pnp.Karp.TwoFlow
