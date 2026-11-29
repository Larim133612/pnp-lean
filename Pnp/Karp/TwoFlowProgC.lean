import Pnp.Karp.TwoFlowProgB

/-!
# The DIRECTED TWO-COMMODITY INTEGRAL FLOW reduction program, part 3: the first rows

* `tcp_LA`: the rows of the chain vertices `u_j` (`j < L`), targets `ZZ`, `ZZ + T`
  (`ZZ = zV j 0 0 + 1`, `T = 2M + 1`);
* `tcp_rowC`: the row of `s₂` (for every lane, the occurrence flags of the clauses);
* `tcp_LE`: the rows of the clause vertices (target `L + 2`).
-/

namespace Pnp.Karp.TwoFlow

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

theorem tcp_pre {c : Cmd} {σ σ' : ℕ → Str} {r : Res} {T : ℕ} (h : ExecLe c σ r T) (e : σ = σ') :
    ExecLe c σ' r T := e ▸ h

/-! ## The chain rows -/

def tcp_bA : Cmd :=
  .seq (copyVia 18 8 11) (.seq (copyVia 18 9 11) (.seq (copyVia 19 9 11) (.seq tcp_prow
    (.seq (copyVia 19 18 11) (copyVia 19 18 11)))))

def tcp_LA : Cmd := .loop (.pop 14 .brk tcp_bA tcp_bA)

theorem tcp_ex_LA (V : ℕ) (W O : Str) (E : List SatSym) (s : tcp_R) (hJC : s.JC = s.L)
    (hX1 : s.X1 = 0) (hX2 : s.X2 = 0) (hF : s.F = 0) (hR : s.RC = 0) (hN : s.N ≤ V)
    (hZ : s.ZZ + s.L * (2 * s.T) ≤ V) :
    ExecLe tcp_LA (tcp_S W O [] E s)
      (.norm (tcp_S W O [] (E ++ (List.range s.L).flatMap (fun j =>
          tcp_row s.N (s.ZZ + j * (2 * s.T)) (s.ZZ + j * (2 * s.T) + s.T) ++ [sep]))
        {s with JC := 0, ZZ := s.ZZ + s.L * (2 * s.T)}))
      (s.L * (tcp_BR V + 30 * V + 30) + 2) := by
  set S : ℕ → tcp_R := fun j => {s with ZZ := s.ZZ + j * (2 * s.T)}
  have p := tcp_loop0 tcp_ok14 S (fun _ => []) (fun j =>
      tcp_row s.N (s.ZZ + j * (2 * s.T)) (s.ZZ + j * (2 * s.T) + s.T) ++ [sep])
    (tcp_BR V + 30 * V + 29) W O s.L (fun j hj E' => by
      have hjT : (j + 1) * (2 * s.T) ≤ s.L * (2 * s.T) := Nat.mul_le_mul_right _ hj
      have e1 : (j + 1) * (2 * s.T) = j * (2 * s.T) + s.T + s.T := by rw [Nat.add_mul]; omega
      refine ((tcp_copy W O [] E' _ tcp_ok18 tcp_ok8 (by norm_num)).seq_norm
        ((tcp_copy W O [] E' _ tcp_ok18 tcp_ok9 (by norm_num)).seq_norm
        ((tcp_copy W O [] E' _ tcp_ok19 tcp_ok9 (by norm_num)).seq_norm
        ((tcp_ex_prow V W O [] E' _ (by simp [S, hF]) (by simp [S, hR]) (by simp [S]; omega)
          (by simp [S, hX1]; omega) (by simp [S, hX2]; omega)).seq_norm
        ((tcp_copy W O [] _ _ tcp_ok19 tcp_ok18 (by norm_num)).seq_norm
        (tcp_copy W O [] _ _ tcp_ok19 tcp_ok18 (by norm_num))))))).cast ?_ ?_
      · congr 2
        · simp [S, hX1, hX2]
        · simp only [S, tcp_set14, tcp_set8, tcp_set9, tcp_set18, tcp_rg18, tcp_rg8, tcp_rg9,
            tcp_rg19]
          cases s; simp_all; omega
      · simp only [S, tcp_set14, tcp_set8, tcp_set9, tcp_set18, tcp_rg18, tcp_rg8, tcp_rg9,
          tcp_rg19, hX1, hX2]
        omega) E
  have e0 : tcp_set (S 0) 14 s.L = s := by cases s; simp_all [S]
  rw [e0] at p
  refine p.cast ?_ (le_of_eq (by ring))
  simp [S]

/-! ## The row of `s₂` -/

/-- The occurrence part of lane `(j, p)` in the row of `s₂`. -/
def tcp_lzo (cs : List (List SatSym)) (p j : ℕ) : List SatSym :=
  (List.range cs.length).flatMap (fun k =>
    [if tcp_gc p j (cs.getD k []) = 0 then zero else pos, zero]) ++ [zero]

theorem tcp_code_drop (cs : List (List SatSym)) (k : ℕ) (hk : k < cs.length) :
    tcp_code (cs.drop k) =
      (cs.getD k [] ++ sep :: (cs.drop (k + 1)).flatMap (· ++ [sep])).flatMap ic := by
  rw [List.drop_eq_getElem_cons hk, tcp_code_cons, List.getD_eq_getElem _ _ hk]

theorem tcp_code_drop_len (cs : List (List SatSym)) : tcp_code (cs.drop cs.length) = [] := by
  simp [tcp_code]

def tcp_lzB (p : ℕ) : Cmd := .seq (tcp_rc p) tcp_outG

def tcp_lz (p : ℕ) : Cmd :=
  .seq (copyVia 2 4 11) (.seq (copyVia 6 15 11) (.seq (.loop (.pop 15 .brk (tcp_lzB p) (tcp_lzB p)))
    (emL [zero])))

theorem tcp_gc_le (p j : ℕ) (c : List SatSym) : tcp_gc p j c ≤ 1 := by
  unfold tcp_gc; split_ifs <;> omega

theorem tcp_ex_lz (p V : ℕ) (cs : List (List SatSym)) (O : Str) (E : List SatSym) (s : tcp_R)
    (hcs : ∀ c ∈ cs, sep ∉ c ∧ c.length ≤ V) (hM : s.M = cs.length) (hMV : s.M ≤ V)
    (hKC : s.KC = 0) (hX1 : s.X1 = 0) (hG : s.G = 0) (j : ℕ) (hj : s.J1 = j + 1) (hJV : s.J1 ≤ V)
    (hW : (tcp_code cs).length ≤ V) :
    ExecLe (tcp_lz p) (tcp_S (tcp_code cs) O [] E s)
      (.norm (tcp_S (tcp_code cs) O [] (E ++ tcp_lzo cs p j) s)) (V * (12 * V + 26) + 20 * V + 20) := by
  have p1 := tcp_copyW (tcp_code cs) O [] E s rfl
  have p2 := tcp_copy (tcp_code cs) O (tcp_code cs) E s tcp_ok6 tcp_ok15 (by norm_num)
  simp only [tcp_rg15, tcp_rg6, hKC, Nat.zero_add, tcp_set15] at p2
  have p3 := tcp_loop0 tcp_ok15 (fun _ => s) (fun k => tcp_code (cs.drop k))
    (fun k => [if tcp_gc p j (cs.getD k []) = 0 then zero else pos, zero]) (12 * V + 24)
    (tcp_code cs) O s.M (fun k hk E' => by
      have hk' : k < cs.length := hM ▸ hk
      have hc := hcs (cs.getD k []) (by rw [List.getD_eq_getElem _ _ hk']; exact List.getElem_mem _)
      rw [tcp_code_drop cs k hk']
      refine ((tcp_ex_rc p V (tcp_code cs) O (cs.getD k []) _ E' hc.1 _ (by simp [hX1])
        (by simp [hG]) j (by simp [hj]) (by simp [hJV]) hc.2).seq_norm
        (tcp_ex_outG (tcp_code cs) O _ E' _)).cast ?_ ?_
      · simp only [tcp_code]; congr 2; cases s; simp_all
      · simp only; have := tcp_gc_le p j (cs.getD k []); omega) E
  have e0 : tcp_set s 15 s.M = {s with KC := s.M} := by simp
  rw [e0, show tcp_code (cs.drop s.M) = [] by rw [hM]; exact tcp_code_drop_len cs,
    show tcp_set s 15 0 = s by cases s; simp_all, List.drop_zero] at p3
  have p4 := tcp_emL (tcp_code cs) O [] (E ++ (List.range s.M).flatMap (fun k =>
    [if tcp_gc p j (cs.getD k []) = 0 then zero else pos, zero])) s [zero]
  refine (p1.seq_norm (p2.seq_norm (p3.seq_norm p4))).cast ?_ ?_
  · rw [hM]; simp [tcp_lzo, List.append_assoc]
  · simp only [tcp_rg6, List.length_cons, List.length_nil]
    have : s.M * (12 * V + 24 + 1) ≤ V * (12 * V + 26) :=
      Nat.mul_le_mul hMV (by omega)
    omega

def tcp_bC : Cmd := .seq (tcp_lz 0) (.seq (tcp_lz 1) (.push 16 true))

def tcp_rowC : Cmd :=
  .seq (tcp_zs 5) (.seq (emL [zero, zero, zero]) (.seq (tcp_zs 6) (.seq (.push 16 true)
    (.seq (copyVia 5 14 11) (.seq (.loop (.pop 14 .brk tcp_bC tcp_bC)) (.seq (drain 16)
      (emL [sep])))))))

/-- The printed row of `s₂`. -/
def tcp_oC (L : ℕ) (cs : List (List SatSym)) : List SatSym :=
  List.replicate L zero ++ [zero, zero, zero] ++ List.replicate cs.length zero ++
    (List.range L).flatMap (fun j => tcp_lzo cs 0 j ++ tcp_lzo cs 1 j) ++ [sep]

/-- The bound of the row of `s₂`. -/
def tcp_BC (V : ℕ) : ℕ := V * (2 * (V * (12 * V + 26) + 20 * V + 20) + 2) + 40 * V + 40

theorem tcp_ex_rowC (V : ℕ) (cs : List (List SatSym)) (O : Str) (E : List SatSym) (s : tcp_R)
    (hcs : ∀ c ∈ cs, sep ∉ c ∧ c.length ≤ V) (hM : s.M = cs.length) (hMV : s.M ≤ V)
    (hLV : s.L + 1 ≤ V) (hKC : s.KC = 0) (hX1 : s.X1 = 0) (hG : s.G = 0) (hJ : s.J1 = 0)
    (hJC : s.JC = 0) (hR : s.RC = 0) (hW : (tcp_code cs).length ≤ V) :
    ExecLe tcp_rowC (tcp_S (tcp_code cs) O [] E s)
      (.norm (tcp_S (tcp_code cs) O [] (E ++ tcp_oC s.L cs) s)) (tcp_BC V) := by
  set W := tcp_code cs
  set S : ℕ → tcp_R := fun j => {s with J1 := j + 1}
  have p4 := tcp_loop0 tcp_ok14 S (fun _ => []) (fun j => tcp_lzo cs 0 j ++ tcp_lzo cs 1 j)
    (2 * (V * (12 * V + 26) + 20 * V + 20) + 1) W O s.L (fun j hj E' => by
      have q1 := tcp_ex_lz 0 V cs O E' (tcp_set (S j) 14 (s.L - 1 - j)) hcs (by simp [S, hM])
        (by simp [S]; omega) (by simp [S, hKC]) (by simp [S, hX1]) (by simp [S, hG]) j
        (by simp [S]) (by simp [S]; omega) hW
      have q2 := tcp_ex_lz 1 V cs O (E' ++ tcp_lzo cs 0 j) (tcp_set (S j) 14 (s.L - 1 - j)) hcs
        (by simp [S, hM]) (by simp [S]; omega) (by simp [S, hKC]) (by simp [S, hX1])
        (by simp [S, hG]) j (by simp [S]) (by simp [S]; omega) hW
      refine (q1.seq_norm (q2.seq_norm (tcp_push W O [] _ _ tcp_ok16))).cast ?_ (by omega)
      congr 2 <;> simp [S]) (E ++ List.replicate s.L zero ++ [zero, zero, zero] ++
        List.replicate s.M zero)
  have e0 : tcp_set (S 0) 14 s.L = {s with J1 := 1, JC := s.L} := by simp [S]
  rw [e0] at p4
  refine ((tcp_ex_zs tcp_ok5 (by norm_num) W O [] E s hR).seq_norm
    ((tcp_emL W O [] _ s [zero, zero, zero]).seq_norm
    ((tcp_ex_zs tcp_ok6 (by norm_num) W O [] _ s hR).seq_norm
    ((tcp_push W O [] _ s tcp_ok16).seq_norm
    ((tcp_copy W O [] _ _ tcp_ok5 tcp_ok14 (by norm_num)).seq_norm
    ((tcp_pre p4 ?_).seq_norm
    ((tcp_drain W O [] _ _ tcp_ok16).seq_norm
    (tcp_emL W O [] _ _ [sep])))))))).cast ?_ ?_
  · simp only [tcp_rg5, tcp_rg6, tcp_rg16, tcp_rg14, tcp_set16, tcp_set14, hJ, hJC, Nat.zero_add]
  · simp only [S, tcp_rg5, tcp_rg6, tcp_rg16, tcp_rg14, tcp_set16, tcp_set14, hJ, hJC]
    congr 2
    · simp [tcp_oC, hM, List.append_assoc]
    · cases s; simp_all
  · simp only [S, tcp_rg5, tcp_rg6, tcp_rg16, tcp_set16, tcp_set14, List.length_cons,
      List.length_nil, tcp_BC]
    have : s.L * (2 * (V * (12 * V + 26) + 20 * V + 20) + 1 + 1) ≤
      V * (2 * (V * (12 * V + 26) + 20 * V + 20) + 2) := Nat.mul_le_mul (by omega) le_rfl
    omega

/-! ## The rows of the clause vertices -/

def tcp_bE : Cmd := .seq (copyVia 5 8 11) (.seq (tcp_pushN 8 3) tcp_prow)

def tcp_LE : Cmd := .seq (copyVia 6 15 11) (.loop (.pop 15 .brk tcp_bE tcp_bE))

theorem tcp_ex_LE (V : ℕ) (W O : Str) (E : List SatSym) (s : tcp_R) (hKC : s.KC = 0)
    (hX1 : s.X1 = 0) (hX2 : s.X2 = 0) (hF : s.F = 0) (hR : s.RC = 0) (hN : s.N ≤ V)
    (hL : s.L + 3 ≤ V) (hM : s.M ≤ V) :
    ExecLe tcp_LE (tcp_S W O [] E s)
      (.norm (tcp_S W O [] (E ++ (List.range s.M).flatMap (fun _ =>
          tcp_row s.N (s.L + 3) 0 ++ [sep])) s))
      (V * (tcp_BR V + 10 * V + 10) + 5 * V + 6) := by
  have p := tcp_loop0 tcp_ok15 (fun _ => s) (fun _ => []) (fun _ => tcp_row s.N (s.L + 3) 0 ++ [sep])
    (tcp_BR V + 10 * V + 9) W O s.M (fun j hj E' => by
      refine ((tcp_copy W O [] E' _ tcp_ok5 tcp_ok8 (by norm_num)).seq_norm
        ((tcp_ex_pushN tcp_ok8 W O [] E' 3 _).seq_norm
        (tcp_ex_prow V W O [] E' _ (by simp [hF]) (by simp [hR]) (by simp; omega)
          (by simp [hX1]; omega) (by simp [hX2])))).cast ?_ ?_
      · congr 2
        · simp [hX1, hX2]
        · cases s; simp_all
      · simp only [tcp_rg5, tcp_set15]; omega) E
  refine ((tcp_copy W O [] E s tcp_ok6 tcp_ok15 (by norm_num)).seq_norm (tcp_pre p ?_)).cast ?_ ?_
  · congr 2; simp [hKC]
  · congr 2; cases s; simp_all
  · simp only [tcp_rg6]
    have : s.M * (tcp_BR V + 10 * V + 9 + 1) ≤ V * (tcp_BR V + 10 * V + 10) :=
      Nat.mul_le_mul hM le_rfl
    omega

end Pnp.Karp.TwoFlow
