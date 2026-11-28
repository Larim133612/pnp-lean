import Pnp.Karp.KernelProgA

/-!
# A polynomial-time program for `kerT`, part 2: the row printers and the two main loops

* `kp_rowC k`: print the row `zeros(v 6) ++ trip k ++ zeros(v 8) ++ dbl c ++ [sep]` of the
  current clause `c` (the first clause of stack `3`);
* `kp_clLoop`: for every clause (register `7` counts down) print its three rows, then skip the
  clause on stack `3`;  registers `6 = 3m`, `8 = 3(M - 1 - m)`;
* `kp_litLoop`: for every `i < |w|` (register `5` counts down) print the two literal rows,
  register `6 = 3M + 2i`.
-/

namespace Pnp.Karp.Kernel

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SetSplit

/-! ## Small helpers -/

def kp_dec3 (r : ℕ) : Cmd := .seq (kp_dec r) (.seq (kp_dec r) (kp_dec r))

theorem ex_kp_dec3 {r : ℕ} (hr : 5 ≤ r) (W O Q o : Str) (v : ℕ → ℕ) :
    ExecLe (kp_dec3 r) (st2 W O Q o v) (.norm (st2 W O Q o (update v r (v r - 3)))) 6 := by
  have h1 := ex_kp_dec hr W O Q o v
  have h2 := ex_kp_dec hr W O Q o (update v r (v r - 1))
  have h3 := ex_kp_dec hr W O Q o (update (update v r (v r - 1)) r
    (update v r (v r - 1) r - 1))
  refine (h1.seq_norm (h2.seq_norm h3)).cast ?_ le_rfl
  congr 2; funext j; simp only [update_apply]; split_ifs <;> simp_all <;> omega

def kp_push2 (r : ℕ) : Cmd := .seq (.push r true) (.push r true)

theorem ex_kp_push2 {r : ℕ} (hr : 5 ≤ r) (W O Q o : Str) (v : ℕ → ℕ) :
    ExecLe (kp_push2 r) (st2 W O Q o v) (.norm (st2 W O Q o (update v r (v r + 2)))) 2 := by
  have h1 := ex_push_reg (W := W) (O := O) (Q := Q) hr o v
  have h2 := ex_push_reg (W := W) (O := O) (Q := Q) hr o (update v r (v r + 1))
  refine (h1.seq_norm h2).cast ?_ le_rfl
  congr 2; funext j; simp only [update_apply]; split_ifs <;> simp_all

def kp_push3 (r : ℕ) : Cmd := .seq (.push r true) (kp_push2 r)

theorem ex_kp_push3 {r : ℕ} (hr : 5 ≤ r) (W O Q o : Str) (v : ℕ → ℕ) :
    ExecLe (kp_push3 r) (st2 W O Q o v) (.norm (st2 W O Q o (update v r (v r + 3)))) 3 := by
  have h1 := ex_push_reg (W := W) (O := O) (Q := Q) hr o v
  have h2 := ex_kp_push2 hr W O Q o (update v r (v r + 1))
  refine (h1.seq_norm h2).cast ?_ le_rfl
  congr 2; funext j; simp only [update_apply]; split_ifs <;> simp_all

theorem trip_len (k : ℕ) : (trip k).length = 3 := by unfold trip; split_ifs <;> rfl

theorem ex_copy34 (W O E : Str) (v : ℕ → ℕ) (hv : v 11 = 0) :
    ExecLe (copyVia 3 4 11) (st2 W O [] E v) (.norm (st2 W O O E v)) (5 * O.length + 4) := by
  refine (ExecLe.of (exec_copyVia (by decide) (by decide) (by decide) _
    (by rw [st2_reg (by norm_num), hv]; rfl))).cast ?_ (by simp)
  rw [st2_3, st2_4, List.append_nil, upd2_4]

theorem ex_copy23 (W E : Str) (v : ℕ → ℕ) (hv : v 11 = 0) :
    ExecLe (copyVia 2 3 11) (st2 W [] [] E v) (.norm (st2 W W [] E v)) (5 * W.length + 4) := by
  refine (ExecLe.of (exec_copyVia (by decide) (by decide) (by decide) _
    (by rw [st2_reg (by norm_num), hv]; rfl))).cast ?_ (by simp)
  rw [st2_2, st2_3, List.append_nil, upd2_3]

/-! ## One clause row -/

def kp_rowC (k : ℕ) : Cmd :=
  .seq (kp_emZ 6) (.seq (emL (trip k)) (.seq (kp_emZ 8) (.seq (copyVia 3 4 11)
    (.seq kp_rowL (.seq (emL [sep]) (drain 4))))))

theorem ex_kp_rowC (k : ℕ) (W : Str) (c rest E : List SatSym) (v : ℕ → ℕ) (hc : sep ∉ c)
    (hv : v 11 = 0) :
    ExecLe (kp_rowC k) (st2 W ((c ++ sep :: rest).flatMap ic) [] (rv E) v)
      (.norm (st2 W ((c ++ sep :: rest).flatMap ic) [] (rv (E ++ (List.replicate (v 6) zero ++
        trip k ++ List.replicate (v 8) zero ++ SetSplit.dbl c ++ [sep]))) v))
      (8 * v 6 + 8 * v 8 + 5 * ((c ++ sep :: rest).flatMap ic).length + 7 * c.length +
        2 * (rest.flatMap ic).length + 40) := by
  set O := (c ++ sep :: rest).flatMap ic
  have h1 := ex_kp_emZ (r := 6) (by norm_num) (by norm_num) W O [] E v hv
  have h2 := ex_emL (W := W) (O := O) (Q := []) (trip k) (E ++ List.replicate (v 6) zero) v
  have h3 := ex_kp_emZ (r := 8) (by norm_num) (by norm_num) W O []
    (E ++ List.replicate (v 6) zero ++ trip k) v hv
  have h4 := ex_copy34 W O (rv (E ++ List.replicate (v 6) zero ++ trip k ++
    List.replicate (v 8) zero)) v hv
  have h5 := ex_kp_rowL W O v c rest (E ++ List.replicate (v 6) zero ++ trip k ++
    List.replicate (v 8) zero) hc
  have h6 := ex_emL (W := W) (O := O) (Q := rest.flatMap ic) [sep]
    (E ++ List.replicate (v 6) zero ++ trip k ++ List.replicate (v 8) zero ++ SetSplit.dbl c) v
  have h7 : ExecLe (drain 4) (st2 W O (rest.flatMap ic) (rv (E ++ List.replicate (v 6) zero ++
      trip k ++ List.replicate (v 8) zero ++ SetSplit.dbl c ++ [sep])) v)
      (.norm (st2 W O [] (rv (E ++ List.replicate (v 6) zero ++
      trip k ++ List.replicate (v 8) zero ++ SetSplit.dbl c ++ [sep])) v))
      (2 * (rest.flatMap ic).length + 2) :=
    (ExecLe.of (exec_drain 4 _ _ rfl)).cast (by rw [upd2_4]) le_rfl
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm
    (h6.seq_norm h7)))))).cast ?_ ?_
  · simp [List.append_assoc]
  · rw [trip_len]; simp; omega

/-! ## The clause loop -/

/-- The three rows (with separators) of clause `c` (index `m`, `M` clauses). -/
def blk (M m : ℕ) (c : List SatSym) : List SatSym :=
  ((List.range 3).map fun k => cRow M m k c).flatMap (· ++ [sep])

def outC (M : ℕ) : ℕ → List (List SatSym) → List SatSym
  | _, [] => []
  | m, c :: r => blk M m c ++ outC M (m + 1) r

def kp_clB : Cmd :=
  .seq (kp_dec3 8) (.seq (kp_rowC 0) (.seq (kp_rowC 1) (.seq (kp_rowC 2)
    (.seq kp_skipL (kp_push3 6)))))

def kp_clLoop : Cmd := .loop (.pop 7 .brk kp_clB kp_clB)

/-- Code of the rows `rest` (with separators). -/
def rcode (rest : List (List SatSym)) : Str := (rest.flatMap (· ++ [sep])).flatMap ic

theorem ex_kp_clLoop (W : Str) (M P : ℕ) : ∀ (rest : List (List SatSym)) (m : ℕ)
    (E : List SatSym) (v : ℕ → ℕ), (∀ c ∈ rest, sep ∉ c) → m + rest.length = M →
    v 7 = rest.length → v 8 = 3 * rest.length → v 6 = 3 * m → v 11 = 0 → 3 * M ≤ P →
    2 * (rest.flatMap (· ++ [sep])).length ≤ P →
    ExecLe kp_clLoop (st2 W (rcode rest) [] (rv E) v)
      (.norm (st2 W [] [] (rv (E ++ outC M m rest))
        (update (update (update v 6 (3 * M)) 7 0) 8 0)))
      (rest.length * (100 * P + 200) + 2)
  | [], m, E, v, _, hM, h7, h8, h6, _, _, _ => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by rw [st2_reg (by norm_num), h7]; rfl)
      (ExecLe.brk _))).cast ?_ (by simp)
    simp only [outC, List.append_nil, rcode, List.flatMap_nil]
    congr 1; apply st2_congr; intro j _; simp only [update_apply]
    split_ifs <;> simp_all
  | c :: r, m, E, v, hs, hM, h7, h8, h6, h11, hP, hL => by
    have hc : sep ∉ c := hs c (by simp)
    have hr : ∀ c ∈ r, sep ∉ c := fun c' hc' => hs c' (by simp [hc'])
    simp only [List.length_cons] at hM h7 h8
    set R := r.flatMap (· ++ [sep])
    have hRc : rcode (c :: r) = (c ++ sep :: R).flatMap ic := by
      simp [rcode, R, List.append_assoc]
    have hFl : ((c :: r).flatMap (· ++ [sep])).length = c.length + 1 + R.length := by
      simp [R]; omega
    have hS7 : st2 W (rcode (c :: r)) [] (rv E) v 7 = true :: List.replicate r.length true := by
      rw [st2_reg (by norm_num), h7]; rfl
    set u := update (update v 7 r.length) 8 (3 * r.length)
    have hu6 : u 6 = 3 * m := by simp [u, h6]
    have hu8 : u 8 = 3 * r.length := by simp [u]
    have hu11 : u 11 = 0 := by simp [u, h11]
    have hM' : M - 1 - m = r.length := by omega
    set O := (c ++ sep :: R).flatMap ic
    have p0 := ex_kp_dec3 (r := 8) (by norm_num) W O [] (rv E) (update v 7 r.length)
    have e0 : update (update v 7 r.length) 8 (update v 7 r.length 8 - 3) = u := by
      simp only [u]; congr 1
      simp only [update_of_ne (show (8:ℕ) ≠ 7 by norm_num), h8]; omega
    rw [e0] at p0
    have p1 := ex_kp_rowC 0 W c R E u hc hu11
    have p2 := ex_kp_rowC 1 W c R (E ++ (List.replicate (u 6) zero ++
        trip 0 ++ List.replicate (u 8) zero ++ SetSplit.dbl c ++ [sep])) u hc hu11
    have p3 := ex_kp_rowC 2 W c R (E ++ (List.replicate (u 6) zero ++
        trip 0 ++ List.replicate (u 8) zero ++ SetSplit.dbl c ++ [sep]) ++
        (List.replicate (u 6) zero ++
        trip 1 ++ List.replicate (u 8) zero ++ SetSplit.dbl c ++ [sep])) u hc hu11
    set E' := E ++ (List.replicate (u 6) zero ++
        trip 0 ++ List.replicate (u 8) zero ++ SetSplit.dbl c ++ [sep]) ++
        (List.replicate (u 6) zero ++
        trip 1 ++ List.replicate (u 8) zero ++ SetSplit.dbl c ++ [sep]) ++
        (List.replicate (u 6) zero ++
        trip 2 ++ List.replicate (u 8) zero ++ SetSplit.dbl c ++ [sep])
    have p4 := ex_kp_skipL W [] (rv E') u c R hc
    have p5 := ex_kp_push3 (r := 6) (by norm_num) W (R.flatMap ic) [] (rv E') u
    have hb : ExecLe kp_clB (st2 W O [] (rv E) (update v 7 r.length))
        (.norm (st2 W (rcode r) [] (rv E') (update u 6 (u 6 + 3)))) (69 * P + 140) := by
      refine (p0.seq_norm (p1.seq_norm (p2.seq_norm (p3.seq_norm (p4.seq_norm p5))))).cast
        rfl ?_
      have hOl : O.length = 2 * (c.length + 1 + R.length) := by
        simp only [O, length_flatMap_ic]; simp; omega
      have hRl : (R.flatMap ic).length = 2 * R.length := length_flatMap_ic R
      have hRR : R.length = (r.flatMap (· ++ [sep])).length := rfl
      rw [hOl, hRl, hu6, hu8]
      omega
    have hb' : ExecLe (.pop 7 .brk kp_clB kp_clB) (st2 W (rcode (c :: r)) [] (rv E) v) _ _ :=
      ExecLe.pop_same hS7 (by rw [upd2_reg (by norm_num), hRc]; exact hb)
    have ih := ex_kp_clLoop W M P r (m + 1) E' (update u 6 (u 6 + 3)) hr (by omega)
      (by simp [u]) (by simp [u]) (by simp [hu6]; ring) (by simp [hu11]) hP
      (by have := hFl; have : R.length = (r.flatMap (· ++ [sep])).length := rfl; omega)
    refine (ExecLe.loop_norm hb' ih).cast ?_ (by simp only [List.length_cons]; nlinarith)
    congr 1
    have eo : E' ++ outC M (m + 1) r = E ++ outC M m (c :: r) := by
      simp only [E', outC, blk, cRow, hu6, hu8, hM', List.append_assoc]
      simp [List.range_succ, List.append_assoc]
    rw [eo]
    congr 1
    funext j; simp only [u, update_apply]; split_ifs <;> simp_all

/-! ## The literal loop -/

def kp_litB : Cmd :=
  .seq (kp_emZ 6) (.seq (emL [zero, pos, sep]) (.seq (kp_emZ 6) (.seq (emL [pos, sep])
    (kp_push2 6))))

def kp_litLoop : Cmd := .loop (.pop 5 .brk kp_litB kp_litB)

def litO : ℕ → ℕ → List SatSym
  | _, 0 => []
  | A, n + 1 => List.replicate A zero ++ [zero, pos, sep] ++ (List.replicate A zero ++ [pos, sep])
      ++ litO (A + 2) n

theorem ex_kp_litLoop (W O Q : Str) (P : ℕ) : ∀ (n A : ℕ) (E : List SatSym) (v : ℕ → ℕ),
    v 5 = n → v 6 = A → v 11 = 0 → A + 2 * n ≤ P →
    ExecLe kp_litLoop (st2 W O Q (rv E) v)
      (.norm (st2 W O Q (rv (E ++ litO A n)) (update (update v 5 0) 6 (A + 2 * n))))
      (n * (16 * P + 30) + 2)
  | 0, A, E, v, h5, h6, _, _ => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by rw [st2_reg (by norm_num), h5]; rfl)
      (ExecLe.brk _))).cast ?_ (by simp)
    simp only [litO, List.append_nil]
    congr 1; apply st2_congr; intro j _; simp only [update_apply]
    split_ifs <;> simp_all
  | n + 1, A, E, v, h5, h6, h11, hP => by
    have hS5 : st2 W O Q (rv E) v 5 = true :: List.replicate n true := by
      rw [st2_reg (by norm_num), h5]; rfl
    set u := update v 5 n
    have hu6 : u 6 = A := by simp [u, h6]
    have hu11 : u 11 = 0 := by simp [u, h11]
    have p1 := ex_kp_emZ (r := 6) (by norm_num) (by norm_num) W O Q E u hu11
    have p2 := ex_emL (W := W) (O := O) (Q := Q) [zero, pos, sep]
      (E ++ List.replicate (u 6) zero) u
    have p3 := ex_kp_emZ (r := 6) (by norm_num) (by norm_num) W O Q
      (E ++ List.replicate (u 6) zero ++ [zero, pos, sep]) u hu11
    have p4 := ex_emL (W := W) (O := O) (Q := Q) [pos, sep]
      (E ++ List.replicate (u 6) zero ++ [zero, pos, sep] ++ List.replicate (u 6) zero) u
    have p5 := ex_kp_push2 (r := 6) (by norm_num) W O Q (rv (E ++ List.replicate (u 6) zero ++
      [zero, pos, sep] ++ List.replicate (u 6) zero ++ [pos, sep])) u
    have hb : ExecLe kp_litB (st2 W O Q (rv E) u) (.norm (st2 W O Q (rv (E ++
        List.replicate A zero ++ [zero, pos, sep] ++ List.replicate A zero ++ [pos, sep]))
        (update u 6 (A + 2)))) (16 * A + 22) := by
      refine (p1.seq_norm (p2.seq_norm (p3.seq_norm (p4.seq_norm p5)))).cast ?_ ?_
      · rw [hu6]
      · rw [hu6]; simp; omega
    have hb' : ExecLe (.pop 5 .brk kp_litB kp_litB) (st2 W O Q (rv E) v) _ _ :=
      ExecLe.pop_same hS5 (by rw [upd2_reg (by norm_num)]; exact hb)
    have ih := ex_kp_litLoop W O Q P n (A + 2) (E ++
        List.replicate A zero ++ [zero, pos, sep] ++ List.replicate A zero ++ [pos, sep]) (update u 6 (A + 2)) (by simp [u])
      (by simp) (by simp [hu11]) (by omega)
    refine (ExecLe.loop_norm hb' ih).cast ?_ (by nlinarith)
    congr 1
    have eo : E ++ List.replicate A zero ++ [zero, pos, sep] ++ List.replicate A zero ++
        [pos, sep] ++ litO (A + 2) n = E ++ litO A (n + 1) := by
      simp [litO, List.append_assoc]
    rw [eo]
    congr 1
    funext j; simp only [u, update_apply]; split_ifs <;> simp_all <;> omega

end Pnp.Karp.Kernel
