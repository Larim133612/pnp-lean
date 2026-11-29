import Pnp.Karp.GraphPartVerD

/-!
# GRAPH PARTITIONING ∈ NP: the verifier program

The verifier decides the bit code `w.flatMap ec ++ false :: false :: y` of an instance `w`
(rows `kr :: jr :: nr :: rest`, `Pnp/Karp/GraphPart.lean`) and a certificate `y : List Bool`,
read as `n = |nr|` blocks of `n` bits (missing bits `false`): block `c` is the indicator vector
of the class `c`.  It accepts iff the blocks are pairwise disjoint and cover `[0, n)`, every
block has total weight `≤ K`, and the edges cut by the blocks, summed over the blocks (so every
cut edge counts twice), have total length `≤ 2 J`.

## Program (`gpv_ver`)

1. `phaseA`, `trimC 2`, `move 2 3`: the code of the rows is on stack `3`;
2. `gpv_rd`: read `kr`, `jr`, `nr` into the unary `K` (stack `7`), `2 J` (stack `9`) and `n`
   (stack `10`); halt `false` if a row is missing;
3. `gpv_sL`: move the first `n` remaining rows (the weights) to stack `5` (via `21`); the rest
   (the edges) stays on `3`;
4. `gpv_pL`: the class loop (`Pnp/Karp/GraphPartVerD.lean`).

`gpv_exec_ver`: the program halts with `gpv_vres (dec z).1 (dec z).2` on every input `z`, within
`gpv_Tver |z|` steps.
-/

namespace Pnp.Karp.GraphPart

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique

/-! ## Semantics -/

/-- The answer of the verifier on the rows `cl` and the certificate `y`. -/
def gpv_vc (cl : List (List SatSym)) (y : Str) : Bool :=
  match cl with
  | kr :: jr :: nr :: rest =>
      gpv_pgo nr.length kr.length (rest.take nr.length) (rest.drop nr.length) nr.length y []
        (2 * jr.length)
  | _ => false

/-- The answer of the verifier on `(w, y)`. -/
def gpv_vres (w : List SatSym) (y : Str) : Bool := gpv_vc (clauses w) y

/-! ## Reading a row into a counter -/

def gpv_rd (k : ℕ) (l : Str) : Cmd := .seq (gpv_peek 3) (gpv_rowL 3 2 (pushList k l))

theorem gpv_ex_rd_nil (k : ℕ) (l : Str) (σ : ℕ → Str) (h : σ 3 = []) :
    ExecLe (gpv_rd k l) σ (.halt false) 2 :=
  ExecLe.seq_halt (gpv_ex_peek_nil 3 σ h)

theorem gpv_ex_rd (k : ℕ) (l : Str) (h3 : k ≠ 3) (h2 : k ≠ 2) (r : List SatSym)
    (t : List (List SatSym)) (σ : ℕ → Str) (hs : sep ∉ r) (h : σ 3 = enc (r :: t)) :
    ExecLe (gpv_rd k l) σ
      (.norm (update (update (update σ 3 (enc t)) 2
        ((r.flatMap ic ++ [false, false]).reverse ++ σ 2))
        k ((List.replicate r.length l).flatten ++ σ k)))
      ((l.length + 5) * r.length + 7) := by
  obtain ⟨x, L, hxl⟩ := gpv_enc_cons_ne r t
  refine ((gpv_ex_peek_cons 3 σ x L (h.trans hxl)).seq_norm
    (gpv_ex_rowP 3 2 k l (by decide) (Ne.symm h3) (Ne.symm h2) r (enc t) σ hs
      (by rw [h, enc_cons]))).cast rfl (by omega)

theorem gpv_flat1 (m : ℕ) : (List.replicate m [true]).flatten = List.replicate m true := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, ih]

theorem gpv_flat2 (m : ℕ) :
    (List.replicate m [true, true]).flatten = List.replicate (2 * m) true := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
    simp [List.replicate_succ]

/-! ## Splitting off the weight rows -/

def gpv_sL : Cmd :=
  .loop (.pop 11 .brk (gpv_rowL 3 21 (pushList 20 [])) (gpv_rowL 3 21 (pushList 20 [])))

theorem gpv_ex_sL : ∀ (m : ℕ) (rows : List (List SatSym)) (s : GS),
    (∀ r ∈ rows, sep ∉ r) → s.C = List.replicate m true → s.E = enc rows →
    ExecLe gpv_sL s.st
      (.norm { s with C := [], E := enc (rows.drop m),
                      H := (enc (rows.take m)).reverse ++ s.H }.st)
      (6 * (rows.map List.length).sum + 7 * m + 2)
  | 0, rows, s, _, hC, hE => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using hC) (ExecLe.brk _))).cast ?_
      (by omega)
    congr 1; cases s; simp_all
  | m + 1, rows, s, hs, hC, hE => by
    have hr := gpv_ex_rowsP 3 21 20 [] (by decide) (by decide) (by decide) rows
      { s with C := List.replicate m true }.st hs (by simpa using hE)
    have hb : ExecLe (.pop 11 .brk (gpv_rowL 3 21 (pushList 20 []))
        (gpv_rowL 3 21 (pushList 20 []))) s.st
        (.norm { s with C := List.replicate m true, E := enc rows.tail,
                        H := (enc (rows.take 1)).reverse ++ s.H }.st)
        (5 * (rows.headD []).length + 5 + 1) :=
      ExecLe.pop_cons (b := true) (s := List.replicate m true) (by rw [gpv_s11, hC]; rfl)
        ((gpv_cast_st hr (by simp)).cast (by simp) (by simp))
    have ih := gpv_ex_sL m rows.tail
      { s with C := List.replicate m true, E := enc rows.tail,
               H := (enc (rows.take 1)).reverse ++ s.H } (gpv_mem_tail hs) rfl rfl
    refine (ExecLe.loop_norm hb ih).cast ?_ (by rw [gpv_sum_headD rows]; omega)
    congr 1
    simp only [gpv_drop_succ rows m, gpv_take_succ rows m, gpv_enc_append, List.reverse_append,
      List.append_assoc]

/-! ## The whole verifier -/

def gpv_main : Cmd :=
  .seq (gpv_rd 7 [true]) (.seq (gpv_rd 9 [true, true]) (.seq (gpv_rd 10 [true])
    (.seq (copyVia 10 11 20) (.seq gpv_sL (.seq (move 21 5) (.seq (copyVia 10 11 20)
      gpv_pL))))))

def gpv_ver : Cmd := .seq phaseA (.seq (trimC 2) (.seq (move 2 3) gpv_main))

/-- The fresh record with the code `E` of the rows, the certificate `R` and junk `G`. -/
def gpv_fresh (R G E : Str) : GS :=
  ⟨R, G, E, [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩

theorem gpv_ex_main (y G : Str) (rows : List (List SatSym)) (hs : ∀ r ∈ rows, sep ∉ r) :
    ExecLe gpv_main (gpv_fresh y G (enc rows)).st (.halt (gpv_vc rows y))
      (250 * ((enc rows).length + 1) * ((enc rows).length + 1)) := by
  have hM := gpv_enc_length rows
  rcases rows with _ | ⟨kr, _ | ⟨jr, _ | ⟨nr, rest⟩⟩⟩
  · exact (ExecLe.seq_halt (gpv_ex_rd_nil 7 [true] _ rfl)).cast rfl (by nlinarith)
  · have h1 := gpv_ex_rd 7 [true] (by decide) (by decide) kr []
      (gpv_fresh y G (enc [kr])).st (hs kr (by simp)) rfl
    refine (h1.seq_norm (ExecLe.seq_halt (gpv_ex_rd_nil 9 [true, true] _ (by simp)))).cast rfl
      ?_
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.map_nil, List.sum_nil,
      List.length_nil] at hM
    simp only [List.length_cons, List.length_nil]; nlinarith
  · have h1 := gpv_ex_rd 7 [true] (by decide) (by decide) kr [jr]
      (gpv_fresh y G (enc [kr, jr])).st (hs kr (by simp)) rfl
    refine (h1.seq_norm ((gpv_ex_rd 9 [true, true] (by decide) (by decide) jr [] _
      (hs jr (by simp)) (by simp)).seq_norm (ExecLe.seq_halt
      (gpv_ex_rd_nil 10 [true] _ (by simp))))).cast rfl ?_
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.map_nil, List.sum_nil,
      List.length_nil] at hM
    simp only [List.length_cons, List.length_nil]; nlinarith
  · set M := (enc (kr :: jr :: nr :: rest)).length
    set n := nr.length
    have hsr : ∀ r ∈ rest, sep ∉ r := fun r hr => hs r (by simp [hr])
    have h1 := gpv_ex_rd 7 [true] (by decide) (by decide) kr (jr :: nr :: rest)
      (gpv_fresh y G (enc (kr :: jr :: nr :: rest))).st (hs kr (by simp)) rfl
    set s3 : GS := { gpv_fresh y G (enc rest) with
      G := (nr.flatMap ic ++ [false, false]).reverse ++ ((jr.flatMap ic ++ [false, false]).reverse
        ++ ((kr.flatMap ic ++ [false, false]).reverse ++ G)),
      K := List.replicate kr.length true, J := List.replicate (2 * jr.length) true,
      N := List.replicate n true }
    have h4 : ExecLe (copyVia 10 11 20) s3.st (.norm { s3 with C := List.replicate n true }.st)
        (5 * n + 4) :=
      (ExecLe.of (exec_copyVia (a := 10) (b := 11) (t := 20) (by decide) (by decide)
        (by decide) s3.st rfl)).cast (by simp [s3, gpv_fresh]) (by simp [s3])
    have h5 := gpv_ex_sL n rest { s3 with C := List.replicate n true } hsr rfl (by simp [s3, gpv_fresh])
    set s5 : GS := { s3 with E := enc (rest.drop n), H := (enc (rest.take n)).reverse }
    have h5' : ExecLe gpv_sL { s3 with C := List.replicate n true }.st (.norm s5.st)
        (6 * (rest.map List.length).sum + 7 * n + 2) :=
      h5.cast (by simp [s5, s3, gpv_fresh]) le_rfl
    set s6 : GS := { s5 with W := enc (rest.take n), H := [] }
    have h6 : ExecLe (move 21 5) s5.st (.norm s6.st) (2 * (enc (rest.take n)).length + 2) :=
      (ExecLe.of (exec_move (a := 21) (b := 5) (by decide) _ s5.st rfl)).cast
        (by simp [s5, s6, s3, gpv_fresh]) (by simp [s5])
    set s7 : GS := { s6 with C := List.replicate n true }
    have h7 : ExecLe (copyVia 10 11 20) s6.st (.norm s7.st) (5 * n + 4) :=
      (ExecLe.of (exec_copyVia (a := 10) (b := 11) (t := 20) (by decide) (by decide)
        (by decide) s6.st rfl)).cast (by simp [s7, s6, s5, s3, gpv_fresh]) (by simp [s6, s5, s3])
    have I : gpv_Inv s7 n kr.length (rest.take n) (rest.drop n) (2 * jr.length) :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [s7, s6, s5, s3, gpv_fresh], rfl, rfl,
        rfl, rfl, rfl, rfl, List.length_take_le _ _,
        fun r hr => hsr r (List.mem_of_mem_take hr), fun r hr => hsr r (List.mem_of_mem_drop hr)⟩
    have h8 := gpv_ex_pL n kr.length (rest.take n) (rest.drop n) n s7 _ I rfl
    have e8 : gpv_pgo n kr.length (rest.take n) (rest.drop n) n s7.R s7.U (2 * jr.length) =
        gpv_vc (kr :: jr :: nr :: rest) y := rfl
    rw [e8] at h8
    refine (h1.seq_norm ((gpv_ex_rd 9 [true, true] (by decide) (by decide) jr (nr :: rest) _
      (hs jr (by simp)) (by simp)).seq_norm ((gpv_ex_rd 10 [true] (by decide) (by decide) nr rest _
      (hs nr (by simp)) (by simp)).seq_norm ((gpv_cast_st h4 ?_).seq_norm
      (h5'.seq_norm (h6.seq_norm (h7.seq_norm h8))))))).cast rfl ?_
    · simp [s3, gpv_fresh, gpv_flat2] <;> rfl
    · have hTp : gpv_Tp n kr.length (rest.take n) (rest.drop n) ≤ 200 * M + 40 := by
        have ea := gpv_enc_length (rest.take n)
        have eb := gpv_enc_length (rest.drop n)
        have ec := gpv_enc_length rest
        have ed : (enc rest).length = (enc (rest.take n)).length + (enc (rest.drop n)).length := by
          rw [← List.length_append, ← gpv_enc_append, List.take_append_drop]
        simp only [List.map_cons, List.sum_cons, List.length_cons] at hM
        unfold gpv_Tp; omega
      have ea := gpv_enc_length (rest.take n)
      have ec := gpv_enc_length rest
      have ed : (enc rest).length = (enc (rest.take n)).length + (enc (rest.drop n)).length := by
        rw [← List.length_append, ← gpv_enc_append, List.take_append_drop]
      simp only [List.map_cons, List.sum_cons, List.length_cons] at hM
      have hn : n ≤ M := by omega
      have hnT : n * (gpv_Tp n kr.length (rest.take n) (rest.drop n) + 1) ≤ M * (200 * M + 41) :=
        Nat.mul_le_mul hn (by omega)
      simp only [List.length_cons, List.length_nil]
      have hed := ed
      clear h1 h4 h5 h5' h6 h7 h8 I hs hsr
      clear_value M n s3 s5 s6 s7
      have hlin : 6 * kr.length + 7 + (7 * jr.length + 7 + (6 * nr.length + 7 + (5 * n + 4 +
          (6 * (List.map List.length rest).sum + 7 * n + 2 + (2 * (enc (rest.take n)).length + 2 +
          (5 * n + 4 + 2 * n + 4)))))) ≤ 50 * M + 50 := by omega
      have e1 : M * (200 * M + 41) = 200 * (M * M) + 41 * M := by ring
      have e2 : 250 * (M + 1) * (M + 1) = 250 * (M * M) + 500 * M + 250 := by ring
      omega

/-- The cost bound of the verifier. -/
def gpv_Tver (L : ℕ) : ℕ := 3 * L + 4 + (4 * L + 6 + (2 * L + 2 + 250 * (L + 1) * (L + 1)))

theorem gpv_init (z : Str) : (init [z]).stk = (gpv_fresh z [] []).st := by
  funext j
  rcases j with _ | j
  · rfl
  · have e : (init [z]).stk (j + 1) = [] := by simp [init]
    rw [e]
    simp only [GS.st, gpv_fresh, Nat.add_one_ne_zero, if_false, ite_self]

theorem gpv_exec_ver (z : Str) :
    ExecLe gpv_ver (init [z]).stk (.halt (gpv_vres (dec z).1 (dec z).2)) (gpv_Tver z.length) := by
  have hl := dec_length z
  set w := (dec z).1
  set y := (dec z).2
  rw [gpv_init]
  have h1 : ExecLe phaseA (gpv_fresh z [] []).st
      (.norm (gpv_fresh y (w.flatMap ic).reverse []).st) (3 * z.length + 4) :=
    (exec_phaseA z _ rfl).cast (by simp [gpv_fresh, w, y]) le_rfl
  have h2 : ExecLe (trimC 2) (gpv_fresh y (w.flatMap ic).reverse []).st
      (.norm (gpv_fresh y ((trunc w).flatMap ic).reverse []).st) (4 * w.length + 6) :=
    (exec_trimC_word 2 w _ (by simp [gpv_fresh])).cast (by simp [gpv_fresh]) le_rfl
  have hc : (trunc w).flatMap ic = enc (clauses w) := rfl
  have h3 : ExecLe (move 2 3) (gpv_fresh y ((trunc w).flatMap ic).reverse []).st
      (.norm (gpv_fresh y [] (enc (clauses w))).st)
      (2 * ((trunc w).flatMap ic).length + 2) :=
    (ExecLe.of (exec_move (a := 2) (b := 3) (by decide) _ _ rfl)).cast
      (by simp [gpv_fresh, hc]) (by simp [gpv_fresh])
  have h4 := gpv_ex_main y [] (clauses w) (sep_not_mem_clauses w)
  have hL : (enc (clauses w)).length ≤ z.length := by
    rw [← hc, length_flatMap_ic]
    have := length_trunc_le w
    omega
  have hL' : ((trunc w).flatMap ic).length ≤ z.length := by rw [hc]; exact hL
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm h4))).cast rfl ?_
  unfold gpv_Tver
  have : 250 * ((enc (clauses w)).length + 1) * ((enc (clauses w)).length + 1) ≤
      250 * (z.length + 1) * (z.length + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  exact Nat.add_le_add le_rfl (Nat.add_le_add (by omega) (Nat.add_le_add (by omega) this))

theorem gpv_Tver_le (n : ℕ) : gpv_Tver n ≤ tb 12 n := by
  unfold gpv_Tver tb
  have h10 : 1024 ≤ (n + 2) ^ 10 := by
    calc 1024 = 2 ^ 10 := by norm_num
      _ ≤ (n + 2) ^ 10 := Nat.pow_le_pow_left (by omega) 10
  have e : (n + 2) ^ 12 = (n + 2) ^ 10 * ((n + 2) * (n + 2)) := by ring
  rw [e]
  have h2 : 1024 * ((n + 2) * (n + 2)) ≤ (n + 2) ^ 10 * ((n + 2) * (n + 2)) :=
    Nat.mul_le_mul_right _ h10
  have e3 : 250 * (n + 1) * (n + 1) = 250 * (n * n) + 500 * n + 250 := by ring
  have e4 : (n + 2) * (n + 2) = n * n + 4 * n + 4 := by ring
  rw [e4] at h2
  rw [e3, e4]
  refine le_trans ?_ h2
  have h0 := Nat.zero_le (n * n)
  linarith

end Pnp.Karp.GraphPart
