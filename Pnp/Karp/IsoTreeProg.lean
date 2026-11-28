import Pnp.Karp.IsoTree
import Pnp.Karp.HPath
import Pnp.Karp.LongestProg
import Pnp.Karp.ThreeDMGen

/-!
# ISOMORPHIC SPANNING TREE: the reduction program

`isp_redCmd`, on the bit string `x` on stack `0`, prints `istT w` (`w = dec2 x`) on stack `1`
(layout `st2`, after the common prefix `lgp_wrap` of `Pnp/Karp/LongestProg.lean`):

1. count the rows `n` of `w` (register `8`), print `zero^n sep` and copy `trunc w`;
2. the path rows: if `n ≥ 1` print `sep` (row `0`, with `n - 1` left in register `12`), then
   for `j < n - 1` print `zero^j pos sep` (row `j + 1`; `j` in register `15`).

`isp_istT_computable` follows from `FunBridge.computable_of_cmd_code`.
-/

namespace Pnp.Karp.IsoTree

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubIso Pnp.Karp.CommonSub Pnp.Karp.Ham Pnp.Karp.Longest Pnp.Karp.ThreeDM
  Pnp.Karp.SubsetSum

/-! ## The closed form of the path rows -/

/-- The printed path rows (with their `sep`s). -/
def isp_pathO : ℕ → List SatSym
  | 0 => []
  | m + 1 => [sep] ++ (List.range' 0 m).flatMap fun j => List.replicate j zero ++ [pos, sep]

theorem isp_path_eq (n : ℕ) :
    ((List.range n).map pRow).flatMap (· ++ [sep]) = isp_pathO n := by
  rcases n with _ | m
  · rfl
  · rw [List.range_succ_eq_map, List.map_cons, List.flatMap_cons, isp_pathO,
      List.range'_eq_map_range, List.map_map, List.flatMap_map, List.flatMap_map]
    simp [pRow]

theorem isp_out_eq (w : List SatSym) :
    [] ++ List.replicate (clauses w).length zero ++ [sep] ++ (trunc w).flatMap (fun s => [s]) ++
      isp_pathO (clauses w).length = istT w := by
  rw [istT, ← isp_path_eq]
  simp [trunc, List.flatMap_append]

/-! ## The path rows -/

def isp_B : Cmd := .seq (mg_zsL [15]) (.seq (emL [pos, sep]) (.push 15 true))

def isp_pathC : Cmd :=
  .seq (copyVia 8 12 11) (.seq (.pop 12 .skip (emL [sep]) (emL [sep]))
    (.loop (.pop 12 .brk isp_B isp_B)))

theorem isp_ex_B (U j : ℕ) (hj : j ≤ U) (W O Q : Str) (E : List SatSym) (v : ℕ → ℕ)
    (h7 : v 7 = 0) (h11 : v 11 = 0) (h15 : v 15 = j) :
    ExecLe isp_B (st2 W O Q (rv E) v)
      (.norm (st2 W O Q (rv (E ++ (List.replicate j zero ++ [pos, sep])))
        (update v 15 (v 15 + 1)))) (9 * U + 14) := by
  have a := mg_em_zsL U h7 h11 [15] (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr; exact ⟨by norm_num, by norm_num, by norm_num, by omega⟩)
  have c1 := a W O Q E
  have c2 := sg_em_emL [pos, sep] v W O Q (E ++ List.replicate (mg_sum v [15]) zero)
  have p := ex_push_reg (W := W) (O := O) (Q := Q) (r := 15) (by norm_num)
    (rv (E ++ List.replicate (mg_sum v [15]) zero ++ [pos, sep])) v
  refine (c1.seq_norm (c2.seq_norm p)).cast ?_ ?_
  · simp [mg_sum, h15]
  · simp

theorem isp_ex_path (U n : ℕ) (hn : n ≤ U) (W O Q : Str) (E : List SatSym) (v : ℕ → ℕ)
    (h7 : v 7 = 0) (h8 : v 8 = n) (h11 : v 11 = 0) (h12 : v 12 = 0) (h15 : v 15 = 0) :
    ∃ v', ExecLe isp_pathC (st2 W O Q (rv E) v)
      (.norm (st2 W O Q (rv (E ++ isp_pathO n)) v')) (U * (9 * U + 15) + 5 * U + 12) := by
  have p1 := ex_copy_reg (W := W) (O := O) (Q := Q) (a := 8) (b := 12) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (rv E) v h11
  rw [h8, h12, Nat.zero_add] at p1
  set x1 := update v 12 n with hx1
  rcases n with _ | m
  · have p2 : ExecLe (.pop 12 .skip (emL [sep]) (emL [sep])) (st2 W O Q (rv E) x1)
        (.norm (st2 W O Q (rv E) x1)) 2 :=
      ExecLe.pop_nil (by rw [st2_reg (by norm_num)]; simp [hx1]) (ExecLe.skip _)
    have p3 : ExecLe (.loop (.pop 12 .brk isp_B isp_B)) (st2 W O Q (rv E) x1)
        (.norm (st2 W O Q (rv E) x1)) 2 :=
      Ham.hg_cend (by rw [st2_reg (by norm_num)]; simp [hx1])
    exact ⟨x1, (p1.seq_norm (p2.seq_norm p3)).cast (by simp [isp_pathO]) (by omega)⟩
  · have p2 : ExecLe (.pop 12 .skip (emL [sep]) (emL [sep])) (st2 W O Q (rv E) x1)
        (.norm (st2 W O Q (rv (E ++ [sep])) (update x1 12 m))) 4 := by
      refine ExecLe.pop_cons (b := true) (s := List.replicate m true)
        (by rw [st2_reg (by norm_num)]; simp [hx1, List.replicate_succ]) ?_
      rw [if_pos rfl, upd2_reg (by norm_num)]
      exact (ex_emL [sep] E _).cast rfl (by simp)
    set x2 := update x1 12 m with hx2
    obtain ⟨v', -, -, p3⟩ := mg_loop (c := 12) (B := isp_B) (by norm_num) W Q
      (fun _ => O) (fun j u => u 7 = 0 ∧ u 11 = 0 ∧ u 15 = j)
      (fun j => List.replicate j zero ++ [pos, sep]) (9 * U + 14) m
      (fun j u x ⟨a, b, c⟩ => ⟨by simp [a], by simp [b], by simp [c]⟩)
      (fun j u E' hj ⟨a, b, c⟩ => ⟨_, ⟨by simp [a], by simp [b], by simp [c]⟩,
        by simp, isp_ex_B U j (by omega) W O Q E' u a b c⟩)
      m 0 (E ++ [sep]) x2 (by omega)
      ⟨by simp [hx2, hx1, h7], by simp [hx2, hx1, h11], by simp [hx2, hx1, h15]⟩
      (by simp [hx2])
    refine ⟨v', (p1.seq_norm (p2.seq_norm p3)).cast (by simp [isp_pathO]) ?_⟩
    have : m * (9 * U + 14 + 1) ≤ U * (9 * U + 15) := Nat.mul_le_mul (by omega) le_rfl
    omega

/-! ## The whole program -/

def isp_main : Cmd :=
  .seq csp_nl (.seq (copyVia 2 4 11) (.seq (csp_line 8 zero) (.seq (mapLoop fun s => [s])
    isp_pathC)))

def isp_redCmd : Cmd := lgp_wrap isp_main

theorem isp_exec_redCmd (x : Str) : ∃ σ', ExecLe isp_redCmd (init [x]).stk (.norm σ')
    (200 * (x.length + 2) ^ 2) ∧ σ' 1 = ((istT (FunBridge.dec2 x)).flatMap ic).reverse := by
  set w := FunBridge.dec2 x
  set L := trunc w
  set W := L.flatMap ic
  set n := (clauses w).length
  have hwx : w.length ≤ x.length := FunBridge.length_dec2_le x
  have hLw : L.length ≤ w.length := length_trunc_le w
  have hW : W.length = 2 * L.length := length_flatMap_ic L
  have hnL : n ≤ L.length := by
    have h1 : L.count sep = n := lgp_cnt_trunc w
    have := List.count_le_length (a := sep) (l := L); omega
  have m1 := csp_ex_nl (W := W) (O := []) (rv []) L (fun _ => 0)
  rw [lgp_cnt_trunc] at m1
  set va := update (fun _ : ℕ => (0 : ℕ)) 8 n
  have m1' : ExecLe csp_nl (st2 W [] W (rv []) fun _ => 0) (.norm (st2 W [] [] (rv []) va))
      (4 * L.length + 2) := m1.cast (by simp [va, n]) le_rfl
  have m2 := ex_copyW (W := W) (O := []) (rv []) va (by simp [va])
  have m3 := csp_ex_line (W := W) (O := []) (Q := W) (a := 8) (by norm_num)
      (by norm_num) (by norm_num) zero va n (by simp [va]) (by simp [va]) (by simp [va]) []
  have m4 := ex_mapLoop W [] va (fun s => [s]) (by simp) L
    ([] ++ List.replicate n zero ++ [sep])
  obtain ⟨v', m5⟩ := isp_ex_path L.length n hnL W [] [] _ va (by simp [va]) (by simp [va])
    (by simp [va]) (by simp [va]) (by simp [va])
  have mm := m1'.seq_norm (m2.seq_norm (m3.seq_norm (m4.seq_norm m5)))
  refine ⟨_, (lgp_ex_wrap x isp_main _ _ mm).mono ?_, ?_⟩
  · rw [hW]; nlinarith
  · simp only [st2_1, rv]
    congr 2
    exact isp_out_eq w

/-- **`istT` is polynomial-time computable.** -/
theorem isp_istT_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    istT) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    isp_redCmd 1 10 (fun x => istT (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := isp_exec_redCmd x
      exact ⟨σ', h1.mono (csp_T_le _), h2⟩)
    istT (fun t => (congrArg istT (FunBridge.dec2_flatMap_ic t)).symm)

/-- **HAMILTONIAN PATH ≤ₚ ISOMORPHIC SPANNING TREE**, given the correctness of `istT`. -/
theorem uhp_le_ist_of (h : ∀ x, UHPathLang x ↔ ISTLang (istT x)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) UHPathLang ISTLang := by
  obtain ⟨hc⟩ := isp_istT_computable
  exact ⟨istT, hc, h⟩

end Pnp.Karp.IsoTree
