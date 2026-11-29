import Pnp.Karp.TwoFlowProgF

/-!
# The DIRECTED TWO-COMMODITY INTEGRAL FLOW reduction program, part 7: counting and the header

* `tcp_cnt`: `L += |trunc w|`, `M += #clauses`;
* `tcp_TN`: `T = 2M + 1`, `N = L + 3 + M + L · 2T` (the number of vertices);
* `tcp_hd`: the header rows.
-/

namespace Pnp.Karp.TwoFlow

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-! ## Counting -/

def tcp_cntB : SatSym → Cmd
  | sep => .seq (.push 5 true) (.push 6 true)
  | _ => .push 5 true

def tcp_cnt : Cmd := .loop (disp 4 tcp_cntB)

theorem tcp_ex_cnt (W O : Str) : ∀ (l E : List SatSym) (s : tcp_R),
    ExecLe tcp_cnt (tcp_S W O (l.flatMap ic) E s)
      (.norm (tcp_S W O [] E {s with L := s.L + l.length, M := s.M + (l.flatMap hg).length}))
      (4 * l.length + 2)
  | [], E, s => (ex_disp_nil rfl).cast (by simp) (by simp)
  | a :: l, E, s => by
    have hb : ExecLe (tcp_cntB a) (tcp_S W O (l.flatMap ic) E s)
        (.norm (tcp_S W O (l.flatMap ic) E {s with L := s.L + 1, M := s.M + (hg a).length})) 2 := by
      cases a with
      | sep =>
        exact ((tcp_push W O _ E s tcp_ok5).seq_norm (tcp_push W O _ E _ tcp_ok6)).cast
          (by simp [hg]) le_rfl
      | zero => exact (tcp_push W O _ E s tcp_ok5).cast (by simp [hg]) (by omega)
      | pos => exact (tcp_push W O _ E s tcp_ok5).cast (by simp [hg]) (by omega)
      | neg => exact (tcp_push W O _ E s tcp_ok5).cast (by simp [hg]) (by omega)
    have hd := ex_disp (k := 4) (f := tcp_cntB) (s := a) (Q' := l.flatMap ic)
      (σ := tcp_S W O ((a :: l).flatMap ic) E s) (by simp) (by rw [tcp_updS4]; exact hb)
    have ih := tcp_ex_cnt W O l E {s with L := s.L + 1, M := s.M + (hg a).length}
    refine (ExecLe.loop_norm hd ih).cast ?_ (by simp; omega)
    congr 2; simp only [List.length_cons, List.flatMap_cons, List.length_append]; congr 1 <;> omega

/-! ## `T` and `N` -/

def tcp_nB : Cmd := .seq (copyVia 19 7 11) (copyVia 19 7 11)

def tcp_TN : Cmd :=
  .seq (copyVia 6 19 11) (.seq (copyVia 6 19 11) (.seq (.push 19 true) (.seq (copyVia 5 7 11)
    (.seq (tcp_pushN 7 3) (.seq (copyVia 6 7 11) (.seq (copyVia 5 14 11)
      (.loop (.pop 14 .brk tcp_nB tcp_nB))))))))

theorem tcp_ex_TN (V : ℕ) (W O : Str) (E : List SatSym) (L M : ℕ) (hL : L ≤ V) (hM : M ≤ V) :
    ExecLe tcp_TN (tcp_S W O [] E ⟨L, M, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)
      (.norm (tcp_S W O [] E ⟨L, M, tcp_N L M, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2 * M + 1, 0⟩))
      (V * (20 * V + 20) + 40 * V + 40) := by
  set s1 : tcp_R := ⟨L, M, L + 3 + M, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2 * M + 1, 0⟩
  have p := tcp_loop0 tcp_ok14 (fun j => {s1 with N := L + 3 + M + j * (2 * (2 * M + 1))})
    (fun _ => []) (fun _ => []) (20 * V + 18) W O L (fun j hj E' => by
      refine ((tcp_copy W O [] E' _ tcp_ok19 tcp_ok7 (by norm_num)).seq_norm
        (tcp_copy W O [] E' _ tcp_ok19 tcp_ok7 (by norm_num))).cast ?_ (by simp [s1]; omega)
      congr 2
      · simp
      · simp only [s1, tcp_set7, tcp_set14, tcp_rg7, tcp_rg19]; congr 1; ring) E
  refine ((tcp_copy W O [] E _ tcp_ok6 tcp_ok19 (by norm_num)).seq_norm
    ((tcp_copy W O [] E _ tcp_ok6 tcp_ok19 (by norm_num)).seq_norm
    ((tcp_push W O [] E _ tcp_ok19).seq_norm
    ((tcp_copy W O [] E _ tcp_ok5 tcp_ok7 (by norm_num)).seq_norm
    ((tcp_ex_pushN tcp_ok7 W O [] E 3 _).seq_norm
    ((tcp_copy W O [] E _ tcp_ok6 tcp_ok7 (by norm_num)).seq_norm
    ((tcp_copy W O [] E _ tcp_ok5 tcp_ok14 (by norm_num)).seq_norm
    (tcp_pre p ?_)))))))).cast ?_ ?_
  · congr 2 <;> (try simp [s1]) <;> omega
  · congr 2 <;> (try simp [s1, tcp_N]) <;> ring
  · simp only [tcp_rg6, tcp_rg5, tcp_set19, tcp_set7, tcp_set14, tcp_rg19, tcp_rg7, tcp_rg14]
    have : L * (20 * V + 18 + 1) ≤ V * (20 * V + 20) := Nat.mul_le_mul hL (by omega)
    omega

/-! ## The header -/

def tcp_hd : Cmd :=
  .seq (emL [sep]) (.seq (tcp_zs 5) (.seq (emL [sep]) (.seq (tcp_zs 5) (.seq (emL [zero, sep])
    (.seq (tcp_zs 5) (.seq (emL [zero, zero, sep]) (.seq (emL [zero, sep]) (.seq (tcp_zs 6)
      (emL [sep])))))))))

theorem tcp_ex_hd (V : ℕ) (W O : Str) (E : List SatSym) (s : tcp_R) (hR : s.RC = 0)
    (hL : s.L ≤ V) (hM : s.M ≤ V) :
    ExecLe tcp_hd (tcp_S W O [] E s) (.norm (tcp_S W O [] (E ++ tcp_hdr s.L s.M) s))
      (40 * V + 60) := by
  refine ((tcp_emL W O [] E s [sep]).seq_norm
    ((tcp_ex_zs tcp_ok5 (by norm_num) W O [] _ s hR).seq_norm
    ((tcp_emL W O [] _ s [sep]).seq_norm
    ((tcp_ex_zs tcp_ok5 (by norm_num) W O [] _ s hR).seq_norm
    ((tcp_emL W O [] _ s [zero, sep]).seq_norm
    ((tcp_ex_zs tcp_ok5 (by norm_num) W O [] _ s hR).seq_norm
    ((tcp_emL W O [] _ s [zero, zero, sep]).seq_norm
    ((tcp_emL W O [] _ s [zero, sep]).seq_norm
    ((tcp_ex_zs tcp_ok6 (by norm_num) W O [] _ s hR).seq_norm
    (tcp_emL W O [] _ s [sep])))))))))).cast ?_ ?_
  · simp [tcp_hdr, List.append_assoc]
  · simp only [tcp_rg5, tcp_rg6, List.length_cons, List.length_nil]; omega

end Pnp.Karp.TwoFlow
