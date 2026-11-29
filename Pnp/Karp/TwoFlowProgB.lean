import Pnp.Karp.TwoFlowProgA

/-!
# The DIRECTED TWO-COMMODITY INTEGRAL FLOW reduction program, part 2: rows and clause reads

* `tcp_zs r`: print `rg r` zeros;
* `tcp_prow`: print the row `tcp_row N X1 X2` (entry `v` is `pos` iff `v + 1 = X1` or
  `v + 1 = X2`, countdowns on `X1`, `X2`) and `sep`, then clear `X1`, `X2`;
* `tcp_rc p`: read the next clause `c` from stack `4` and set `G = 1` iff the literal at
  position `J1 - 1` of `c` is falsified by lane `p` (`tcp_occb`).
-/

namespace Pnp.Karp.TwoFlow

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

theorem tcp_set_eq {r : ℕ} (h : tcp_ok r) (s : tcp_R) {n : ℕ} (hs : tcp_rg s r = n) :
    tcp_set s r n = s := by rw [← hs, tcp_set_self h]

theorem tcp_fm1 {α β : Type} (f : α → β) : ∀ l : List α, l.flatMap (fun x => [f x]) = l.map f
  | [] => rfl
  | a :: l => by simp [tcp_fm1 f l]

/-! ## Zeros -/

def tcp_zs (r : ℕ) : Cmd := .seq (copyVia r 12 11) (.loop (.pop 12 .brk (emL [zero]) (emL [zero])))

theorem tcp_ex_zs {r : ℕ} (h : tcp_ok r) (hr : r ≠ 12) (W O Q : Str) (E : List SatSym)
    (s : tcp_R) (h0 : s.RC = 0) :
    ExecLe (tcp_zs r) (tcp_S W O Q E s)
      (.norm (tcp_S W O Q (E ++ List.replicate (tcp_rg s r) zero) s)) (9 * tcp_rg s r + 6) := by
  have p1 := tcp_copy W O Q E s h tcp_ok12 hr
  simp only [tcp_rg12, h0, Nat.zero_add] at p1
  have p2 := tcp_loop0 tcp_ok12 (fun _ => s) (fun _ => Q) (fun _ => [zero]) 3 W O (tcp_rg s r)
    (fun i _ E' => (tcp_emL W O Q E' _ [zero]).cast rfl (by simp)) E
  rw [tcp_set_eq tcp_ok12 s (n := 0) (by simpa using h0)] at p2
  refine (p1.seq_norm p2).cast ?_ (by omega)
  congr 2; rw [tcp_fm1 (fun _ => zero), List.map_const', List.length_range]

/-! ## The row printer -/

/-- The row with targets `a - 1`, `b - 1` (`0`: no target). -/
def tcp_row (n a b : ℕ) : List SatSym :=
  (List.range n).map fun v => if v + 1 = a ∨ v + 1 = b then pos else zero

def tcp_tst8 : Cmd :=
  .pop 8 .skip (.pop 8 (.push 10 true) (.push 8 true) (.push 8 true))
    (.pop 8 (.push 10 true) (.push 8 true) (.push 8 true))

def tcp_tst9 : Cmd :=
  .pop 9 .skip (.pop 9 (.push 10 true) (.push 9 true) (.push 9 true))
    (.pop 9 (.push 10 true) (.push 9 true) (.push 9 true))

theorem tcp_ex_tst8 (W O Q : Str) (E : List SatSym) (s : tcp_R) :
    ExecLe tcp_tst8 (tcp_S W O Q E s)
      (.norm (tcp_S W O Q E {s with X1 := s.X1 - 1, F := s.F + if s.X1 = 1 then 1 else 0})) 3 := by
  rcases hs : s.X1 with _ | _ | n
  · refine (ExecLe.pop_nil (by rw [tcp_Sreg _ _ _ _ _ (by norm_num), tcp_rg8, hs]; rfl)
      (ExecLe.skip _)).cast ?_ (by omega)
    congr 2; try (cases s; simp_all)
  · refine ExecLe.pop_cons (b := true) (s := []) (by rw [tcp_Sreg _ _ _ _ _ (by norm_num), tcp_rg8, hs]; rfl) ?_
    rw [if_pos rfl, show ([] : Str) = List.replicate 0 true from rfl, tcp_updS _ _ _ _ _ tcp_ok8]
    refine (ExecLe.pop_nil (by rw [tcp_Sreg _ _ _ _ _ (by norm_num)]; simp)
      (tcp_push W O Q E _ tcp_ok10)).cast ?_ (by omega)
    congr 2; try (cases s; simp_all)
  · refine ExecLe.pop_cons (b := true) (s := List.replicate (n + 1) true)
      (by rw [tcp_Sreg _ _ _ _ _ (by norm_num), tcp_rg8, hs]; rfl) ?_
    rw [if_pos rfl, tcp_updS _ _ _ _ _ tcp_ok8]
    refine ExecLe.pop_cons (b := true) (s := List.replicate n true)
      (by rw [tcp_Sreg _ _ _ _ _ (by norm_num)]; simp [List.replicate_succ]) ?_
    rw [if_pos rfl, tcp_updS _ _ _ _ _ tcp_ok8]
    refine (tcp_push W O Q E _ tcp_ok8).cast ?_ (by omega)
    congr 2; try (cases s; simp_all)

theorem tcp_ex_tst9 (W O Q : Str) (E : List SatSym) (s : tcp_R) :
    ExecLe tcp_tst9 (tcp_S W O Q E s)
      (.norm (tcp_S W O Q E {s with X2 := s.X2 - 1, F := s.F + if s.X2 = 1 then 1 else 0})) 3 := by
  rcases hs : s.X2 with _ | _ | n
  · refine (ExecLe.pop_nil (by rw [tcp_Sreg _ _ _ _ _ (by norm_num), tcp_rg9, hs]; rfl)
      (ExecLe.skip _)).cast ?_ (by omega)
    congr 2; try (cases s; simp_all)
  · refine ExecLe.pop_cons (b := true) (s := []) (by rw [tcp_Sreg _ _ _ _ _ (by norm_num), tcp_rg9, hs]; rfl) ?_
    rw [if_pos rfl, show ([] : Str) = List.replicate 0 true from rfl, tcp_updS _ _ _ _ _ tcp_ok9]
    refine (ExecLe.pop_nil (by rw [tcp_Sreg _ _ _ _ _ (by norm_num)]; simp)
      (tcp_push W O Q E _ tcp_ok10)).cast ?_ (by omega)
    congr 2; try (cases s; simp_all)
  · refine ExecLe.pop_cons (b := true) (s := List.replicate (n + 1) true)
      (by rw [tcp_Sreg _ _ _ _ _ (by norm_num), tcp_rg9, hs]; rfl) ?_
    rw [if_pos rfl, tcp_updS _ _ _ _ _ tcp_ok9]
    refine ExecLe.pop_cons (b := true) (s := List.replicate n true)
      (by rw [tcp_Sreg _ _ _ _ _ (by norm_num)]; simp [List.replicate_succ]) ?_
    rw [if_pos rfl, tcp_updS _ _ _ _ _ tcp_ok9]
    refine (tcp_push W O Q E _ tcp_ok9).cast ?_ (by omega)
    congr 2; try (cases s; simp_all)

def tcp_outF : Cmd := .pop 10 (emL [zero]) (.seq (emL [pos]) (drain 10)) (.seq (emL [pos]) (drain 10))

theorem tcp_ex_outF (W O Q : Str) (E : List SatSym) (s : tcp_R) :
    ExecLe tcp_outF (tcp_S W O Q E s)
      (.norm (tcp_S W O Q (E ++ [if s.F = 0 then zero else pos]) {s with F := 0}))
      (2 * s.F + 8) := by
  rcases hs : s.F with _ | n
  · refine (ExecLe.pop_nil (by rw [tcp_Sreg _ _ _ _ _ (by norm_num), tcp_rg10, hs]; rfl)
      (tcp_emL W O Q E s [zero])).cast ?_ (by simp)
    congr 2; try (cases s; simp_all)
  · refine ExecLe.pop_same (b := true) (s := List.replicate n true)
      (by rw [tcp_Sreg _ _ _ _ _ (by norm_num), tcp_rg10, hs, List.replicate_succ]) ?_
    rw [tcp_updS _ _ _ _ _ tcp_ok10]
    refine ((tcp_emL W O Q E _ [pos]).seq_norm (tcp_drain W O Q _ _ tcp_ok10)).cast ?_ ?_
    · simp
    · simp; omega

def tcp_pb : Cmd := .seq tcp_tst8 (.seq tcp_tst9 tcp_outF)

theorem tcp_ex_pb (W O Q : Str) (E : List SatSym) (s : tcp_R) (hF : s.F = 0) :
    ExecLe tcp_pb (tcp_S W O Q E s)
      (.norm (tcp_S W O Q (E ++ [if s.X1 = 1 ∨ s.X2 = 1 then pos else zero])
        {s with X1 := s.X1 - 1, X2 := s.X2 - 1})) 18 := by
  have p1 := tcp_ex_tst8 W O Q E s
  have p2 := tcp_ex_tst9 W O Q E {s with X1 := s.X1 - 1, F := s.F + if s.X1 = 1 then 1 else 0}
  have p3 := tcp_ex_outF W O Q E
    {s with X1 := s.X1 - 1, X2 := s.X2 - 1, F := (s.F + if s.X1 = 1 then 1 else 0) + if s.X2 = 1 then 1 else 0}
  refine (p1.seq_norm (p2.seq_norm p3)).cast ?_ ?_
  · congr 2
    · congr 1; simp only [hF]; split_ifs <;> simp_all
    · cases s; simp_all
  · simp only [hF]; split_ifs <;> simp

/-- Print a row and `sep`. -/
def tcp_prow : Cmd :=
  .seq (copyVia 7 12 11) (.seq (.loop (.pop 12 .brk tcp_pb tcp_pb))
    (.seq (emL [sep]) (.seq (drain 8) (drain 9))))

/-- The bound of a row. -/
def tcp_BR (V : ℕ) : ℕ := 30 * V + 20

theorem tcp_ex_prow (V : ℕ) (W O Q : Str) (E : List SatSym) (s : tcp_R) (hF : s.F = 0)
    (hR : s.RC = 0) (hN : s.N ≤ V) (h1 : s.X1 ≤ V) (h2 : s.X2 ≤ V) :
    ExecLe tcp_prow (tcp_S W O Q E s)
      (.norm (tcp_S W O Q (E ++ (tcp_row s.N s.X1 s.X2 ++ [sep])) {s with X1 := 0, X2 := 0}))
      (tcp_BR V) := by
  have p1 := tcp_copy W O Q E s tcp_ok7 tcp_ok12 (by norm_num)
  simp only [tcp_rg12, hR, Nat.zero_add, tcp_rg7, tcp_set12] at p1
  set S : ℕ → tcp_R := fun i => {s with X1 := s.X1 - i, X2 := s.X2 - i}
  have p2 := tcp_loop0 tcp_ok12 S (fun _ => Q)
    (fun i => [if s.X1 - i = 1 ∨ s.X2 - i = 1 then pos else zero]) 18 W O s.N
    (fun i _ E' => by
      have q := tcp_ex_pb W O Q E' (tcp_set (S i) 12 (s.N - 1 - i)) (by simp [S, hF])
      refine q.cast ?_ le_rfl
      congr 2) E
  have e0 : tcp_set (S 0) 12 s.N = {s with RC := s.N} := by simp [S]
  rw [e0] at p2
  have p3 := tcp_emL W O Q (E ++ (List.range s.N).flatMap
    (fun i => [if s.X1 - i = 1 ∨ s.X2 - i = 1 then pos else zero])) (tcp_set (S s.N) 12 0) [sep]
  have p4 := tcp_drain W O Q (E ++ (List.range s.N).flatMap
    (fun i => [if s.X1 - i = 1 ∨ s.X2 - i = 1 then pos else zero]) ++ [sep])
    (tcp_set (S s.N) 12 0) tcp_ok8
  have p5 := tcp_drain W O Q (E ++ (List.range s.N).flatMap
    (fun i => [if s.X1 - i = 1 ∨ s.X2 - i = 1 then pos else zero]) ++ [sep])
    (tcp_set (tcp_set (S s.N) 12 0) 8 0) tcp_ok9
  refine (p1.seq_norm (p2.seq_norm (p3.seq_norm (p4.seq_norm p5)))).cast ?_ ?_
  · congr 2
    · rw [List.append_assoc]; congr 1; congr 1
      unfold tcp_row; rw [tcp_fm1 (fun i => if s.X1 - i = 1 ∨ s.X2 - i = 1 then pos else zero)]
      refine List.map_congr_left fun v _ => ?_
      by_cases h1 : v + 1 = s.X1 <;> by_cases h2 : v + 1 = s.X2 <;> simp [h1, h2] <;> omega
    · cases s; simp_all [S]
  · simp only [S, tcp_set12, tcp_set8, tcp_rg8, tcp_rg9, List.length_cons, List.length_nil]
    unfold tcp_BR
    have : s.N * (18 + 1) ≤ V * 19 := Nat.mul_le_mul_right _ hN
    omega

/-! ## Reading one clause -/

/-- The literal `a` is falsified by lane `p`. -/
def tcp_occb (p : ℕ) (a : SatSym) : Bool := decide ((p = 0 ∧ a = neg) ∨ (p = 1 ∧ a = pos))

def tcp_tg (b : Bool) : Cmd :=
  .pop 8 .skip (.pop 8 (if b then .push 20 true else .skip) (.push 8 true) (.push 8 true))
    (.pop 8 (if b then .push 20 true else .skip) (.push 8 true) (.push 8 true))

theorem tcp_ex_tg (b : Bool) (W O Q : Str) (E : List SatSym) (s : tcp_R) :
    ExecLe (tcp_tg b) (tcp_S W O Q E s)
      (.norm (tcp_S W O Q E
        {s with X1 := s.X1 - 1, G := s.G + if s.X1 = 1 ∧ b = true then 1 else 0})) 3 := by
  rcases hs : s.X1 with _ | _ | n
  · refine (ExecLe.pop_nil (by rw [tcp_Sreg _ _ _ _ _ (by norm_num), tcp_rg8, hs]; rfl)
      (ExecLe.skip _)).cast ?_ (by omega)
    congr 2; try (cases s; simp_all)
  · refine ExecLe.pop_cons (b := true) (s := []) (by rw [tcp_Sreg _ _ _ _ _ (by norm_num), tcp_rg8, hs]; rfl) ?_
    rw [if_pos rfl, show ([] : Str) = List.replicate 0 true from rfl, tcp_updS _ _ _ _ _ tcp_ok8]
    cases b
    · refine (ExecLe.pop_nil (by rw [tcp_Sreg _ _ _ _ _ (by norm_num)]; simp)
        (ExecLe.skip _)).cast ?_ (by omega)
      congr 2; try (cases s; simp_all)
    · refine (ExecLe.pop_nil (by rw [tcp_Sreg _ _ _ _ _ (by norm_num)]; simp)
        (tcp_push W O Q E _ tcp_ok20)).cast ?_ (by omega)
      congr 2; try (cases s; simp_all)
  · refine ExecLe.pop_cons (b := true) (s := List.replicate (n + 1) true)
      (by rw [tcp_Sreg _ _ _ _ _ (by norm_num), tcp_rg8, hs]; rfl) ?_
    rw [if_pos rfl, tcp_updS _ _ _ _ _ tcp_ok8]
    refine ExecLe.pop_cons (b := true) (s := List.replicate n true)
      (by rw [tcp_Sreg _ _ _ _ _ (by norm_num)]; simp [List.replicate_succ]) ?_
    rw [if_pos rfl, tcp_updS _ _ _ _ _ tcp_ok8]
    refine (tcp_push W O Q E _ tcp_ok8).cast ?_ (by omega)
    congr 2; try (cases s; simp_all)

def tcp_g (p : ℕ) (a : SatSym) : Cmd := if a = sep then .brk else tcp_tg (tcp_occb p a)

/-- The value added to `G` by a scan of `c` from the countdown `x`. -/
def tcp_gv (p : ℕ) : ℕ → List SatSym → ℕ
  | _, [] => 0
  | x, a :: c => (if x = 1 ∧ tcp_occb p a = true then 1 else 0) + tcp_gv p (x - 1) c

theorem tcp_gv_zero (p : ℕ) : ∀ c : List SatSym, tcp_gv p 0 c = 0
  | [] => rfl
  | a :: c => by simp [tcp_gv, tcp_gv_zero p c]

theorem tcp_gv_eq (p : ℕ) : ∀ (c : List SatSym) (j : ℕ),
    tcp_gv p (j + 1) c = if tcp_occb p (c.getD j zero) = true then 1 else 0
  | [], j => by simp [tcp_gv, tcp_occb]
  | a :: c, 0 => by simp [tcp_gv, tcp_gv_zero]
  | a :: c, j + 1 => by
    simp only [tcp_gv, Nat.add_sub_cancel, tcp_gv_eq p c j, List.getD_cons_succ]
    rw [if_neg (by omega), Nat.zero_add]

theorem tcp_ex_scan (p : ℕ) (W O : Str) : ∀ (c : List SatSym), sep ∉ c →
    ∀ (rest E : List SatSym) (s : tcp_R),
    ExecLe (.loop (disp 4 (tcp_g p))) (tcp_S W O ((c ++ sep :: rest).flatMap ic) E s)
      (.norm (tcp_S W O (rest.flatMap ic) E
        {s with X1 := s.X1 - c.length, G := s.G + tcp_gv p s.X1 c})) (c.length * 5 + 3)
  | [], _, rest, E, s => by
    have h := ex_disp (k := 4) (f := tcp_g p) (s := sep) (Q' := rest.flatMap ic)
      (σ := tcp_S W O (([] ++ sep :: rest).flatMap ic) E s) (by simp)
      (by simp only [tcp_g]; exact ExecLe.brk _)
    refine (ExecLe.loop_brk h).cast ?_ (by simp)
    rw [tcp_updS4]; congr 2
  | a :: c, hc, rest, E, s => by
    have ha : a ≠ sep := fun e => hc (e ▸ List.mem_cons_self ..)
    have hc' : sep ∉ c := fun e => hc (List.mem_cons_of_mem _ e)
    have hd := ex_disp (k := 4) (f := tcp_g p) (s := a) (Q' := (c ++ sep :: rest).flatMap ic)
      (σ := tcp_S W O ((a :: c ++ sep :: rest).flatMap ic) E s) (by simp)
      (by rw [tcp_updS4]; simp only [tcp_g, if_neg ha]; exact tcp_ex_tg _ W O _ E s)
    have ih := tcp_ex_scan p W O c hc' rest E
      {s with X1 := s.X1 - 1, G := s.G + if s.X1 = 1 ∧ tcp_occb p a = true then 1 else 0}
    refine (ExecLe.loop_norm hd ih).cast ?_ ?_
    · congr 2; cases s; simp only [tcp_gv, List.length_cons]; congr 1
      · omega
      · omega
    · simp only [List.length_cons]; nlinarith

/-- Read the next clause. -/
def tcp_rc (p : ℕ) : Cmd := .seq (copyVia 16 8 11) (.seq (.loop (disp 4 (tcp_g p))) (drain 8))

/-- The flag of a clause. -/
def tcp_gc (p j : ℕ) (c : List SatSym) : ℕ := if tcp_occb p (c.getD j zero) = true then 1 else 0

theorem tcp_ex_rc (p V : ℕ) (W O : Str) (c rest E : List SatSym) (hc : sep ∉ c)
    (s : tcp_R) (hX : s.X1 = 0) (hG : s.G = 0) (j : ℕ) (hj : s.J1 = j + 1) (hJV : s.J1 ≤ V)
    (hcV : c.length ≤ V) :
    ExecLe (tcp_rc p) (tcp_S W O ((c ++ sep :: rest).flatMap ic) E s)
      (.norm (tcp_S W O (rest.flatMap ic) E {s with G := tcp_gc p j c})) (12 * V + 12) := by
  have p1 := tcp_copy W O ((c ++ sep :: rest).flatMap ic) E s tcp_ok16 tcp_ok8 (by norm_num)
  simp only [tcp_rg8, tcp_rg16, hX, Nat.zero_add, tcp_set8] at p1
  have p2 := tcp_ex_scan p W O c hc rest E {s with X1 := s.J1}
  have p3 := tcp_drain W O (rest.flatMap ic) E
    {s with X1 := s.J1 - c.length, G := s.G + tcp_gv p s.J1 c} tcp_ok8
  refine (p1.seq_norm (p2.seq_norm p3)).cast ?_ ?_
  · congr 2; simp only [tcp_set8]; cases s; simp_all [tcp_gv_eq, tcp_gc]
  · simp only [tcp_rg8]; omega

/-- Print `[G ? pos : zero, zero]`, clear `G`. -/
def tcp_outG : Cmd :=
  .pop 20 (emL [zero, zero]) (.seq (emL [pos, zero]) (drain 20)) (.seq (emL [pos, zero]) (drain 20))

theorem tcp_ex_outG (W O Q : Str) (E : List SatSym) (s : tcp_R) :
    ExecLe tcp_outG (tcp_S W O Q E s)
      (.norm (tcp_S W O Q (E ++ [if s.G = 0 then zero else pos, zero]) {s with G := 0}))
      (2 * s.G + 10) := by
  rcases hs : s.G with _ | n
  · refine (ExecLe.pop_nil (by rw [tcp_Sreg _ _ _ _ _ (by norm_num), tcp_rg20, hs]; rfl)
      (tcp_emL W O Q E s [zero, zero])).cast ?_ (by simp)
    congr 2; try (cases s; simp_all)
  · refine ExecLe.pop_same (b := true) (s := List.replicate n true)
      (by rw [tcp_Sreg _ _ _ _ _ (by norm_num), tcp_rg20, hs, List.replicate_succ]) ?_
    rw [tcp_updS _ _ _ _ _ tcp_ok20]
    refine ((tcp_emL W O Q E _ [pos, zero]).seq_norm (tcp_drain W O Q _ _ tcp_ok20)).cast ?_ ?_
    · simp
    · simp; omega

/-- Run `c` iff `G ≠ 0` (and decrement `G`). -/
def tcp_ifG (c : Cmd) : Cmd := .pop 20 .skip c c

end Pnp.Karp.TwoFlow
