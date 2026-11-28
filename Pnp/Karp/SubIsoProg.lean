import Pnp.Karp.SubIso
import Pnp.Karp.CliqueProg

/-!
# SUBGRAPH ISOMORPHISM: the reduction program and SAT ≤ₚ SUBGRAPH ISOMORPHISM

`sip_redCmd`, on the bit string `x` on stack `0`, prints `siT w` (`w = dec2 x`) on stack `1`,
in the layout `st2` of `Pnp/Karp/CliqueGen.lean`:

1. `parseLoop`, `trimC 4`, `move 4 2`, `copyVia 2 4 11`: stack `4` holds the code of
   `trunc w = (kr :: rows).flatMap (· ++ [sep])`;
2. if it is empty (`clauses w = []`) nothing is printed; otherwise
3. `sip_cnt` counts the first row `kr` into register `5` (`k = |kr|`), leaving the code of the
   remaining rows on stack `4`;
4. `sip_hdr` prints `zero^k sep`, `sip_rows` prints `k` rows `pos^k sep`;
5. `mapLoop` copies the remaining rows.

`siT_computable` follows from `FunBridge.computable_of_cmd_code`; `sat_le_si_of` composes it with
the CLIQUE reduction `G` (`Pnp/Karp/CliqueProg.lean`).
-/

namespace Pnp.Karp.SubIso

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique

/-! ## Repetition on a register -/

/-- Run `c` once per mark of register `r` (consuming the marks). -/
def sip_rep (r : ℕ) (c : Cmd) : Cmd := .loop (.pop r .brk c c)

theorem sip_ex_rep {W O Q : Str} {r : ℕ} (hr : 5 ≤ r) (c : Cmd) (F : List SatSym)
    (v : ℕ → ℕ) (T : ℕ)
    (hc : ∀ (E : List SatSym) (m : ℕ), ExecLe c (st2 W O Q (rv E) (update v r m))
      (.norm (st2 W O Q (rv (E ++ F)) (update v r m))) T) :
    ∀ (n : ℕ) (E : List SatSym), ExecLe (sip_rep r c) (st2 W O Q (rv E) (update v r n))
      (.norm (st2 W O Q (rv (E ++ (List.replicate n F).flatten)) (update v r 0)))
      (n * (T + 1) + 2)
  | 0, E => (ExecLe.loop_brk (ExecLe.pop_nil (by rw [st2_reg hr]; simp) (ExecLe.brk _))).cast
      (by simp) (by omega)
  | n + 1, E => by
    have h1 : ExecLe (.pop r .brk c c) (st2 W O Q (rv E) (update v r (n + 1)))
        (.norm (st2 W O Q (rv (E ++ F)) (update v r n))) (T + 1) := by
      refine ExecLe.pop_cons (b := true) (s := List.replicate n true)
        (by rw [st2_reg hr]; simp [List.replicate_succ]) ?_
      simp only [if_true]
      rw [upd2_reg hr, update_idem]
      exact hc E n
    have ih := sip_ex_rep hr c F v T hc n (E ++ F)
    refine (ExecLe.loop_norm h1 ih).cast
      (by simp [List.replicate_succ, List.append_assoc]) (le_of_eq (by ring))

/-! ## Counting the first row -/

def sip_cntB : SatSym → Cmd
  | sep => .brk
  | _ => .push 5 true

def sip_cnt : Cmd := .loop (disp 4 sip_cntB)

theorem sip_ex_cnt {W O : Str} (o : Str) (rest : List SatSym) :
    ∀ (r : List SatSym) (v : ℕ → ℕ), sep ∉ r →
    ExecLe sip_cnt (st2 W O ((r ++ sep :: rest).flatMap ic) o v)
      (.norm (st2 W O (rest.flatMap ic) o (update v 5 (v 5 + r.length)))) (3 * r.length + 3)
  | [], v, _ => by
    have := ex_disp (k := 4) (f := sip_cntB) (s := sep) (Q' := rest.flatMap ic)
      (σ := st2 W O (([] ++ sep :: rest).flatMap ic) o v) (by simp)
      (by rw [upd2_4]; exact ExecLe.brk _)
    exact (ExecLe.loop_brk this).cast (by simp) (by omega)
  | s :: r, v, h => by
    have hs : s ≠ sep := fun e => h (e ▸ List.mem_cons_self ..)
    have hr : sep ∉ r := fun e => h (List.mem_cons_of_mem _ e)
    have hb : ExecLe (disp 4 sip_cntB) (st2 W O ((s :: r ++ sep :: rest).flatMap ic) o v)
        (.norm (st2 W O ((r ++ sep :: rest).flatMap ic) o (update v 5 (v 5 + 1)))) 3 := by
      refine ex_disp (s := s) (Q' := (r ++ sep :: rest).flatMap ic) (by simp) ?_
      rw [upd2_4]
      have e : sip_cntB s = .push 5 true := by cases s <;> simp_all [sip_cntB]
      rw [e]; exact ex_push_reg (by norm_num) o v
    have ih := sip_ex_cnt (W := W) (O := O) o rest r (update v 5 (v 5 + 1)) hr
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    simp only [update_self, update_idem, List.length_cons]
    congr 3; omega

/-! ## Header and pattern rows -/

def sip_line (s : SatSym) : Cmd := .seq (copyVia 5 6 11) (.seq (sip_rep 6 (emL [s])) (emL [sep]))

theorem sip_ex_line {W O Q : Str} (s : SatSym) (v : ℕ → ℕ) (k : ℕ) (h5 : v 5 = k)
    (h6 : v 6 = 0) (h11 : v 11 = 0) (E : List SatSym) :
    ExecLe (sip_line s) (st2 W O Q (rv E) v)
      (.norm (st2 W O Q (rv (E ++ (List.replicate k [s]).flatten ++ [sep])) v))
      (9 * k + 9) := by
  have q1 := ex_copy_reg (W := W) (O := O) (Q := Q) (a := 5) (b := 6) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (rv E) v h11
  rw [h5, h6, Nat.zero_add] at q1
  have q2 := sip_ex_rep (W := W) (O := O) (Q := Q) (r := 6) (by norm_num) (emL [s]) [s] v 3
    (fun E m => (ex_emL [s] E _).cast rfl (by simp)) k E
  have hv : update v 6 0 = v := by rw [← h6]; exact update_eq_self _ _
  rw [hv] at q2
  have q3 := ex_emL (W := W) (O := O) (Q := Q) [sep] (E ++ (List.replicate k [s]).flatten) v
  refine (q1.seq_norm (q2.seq_norm q3)).cast rfl ?_
  simp only [List.length_cons, List.length_nil]; nlinarith

def sip_rows : Cmd := .seq (copyVia 5 7 11) (sip_rep 7 (sip_line pos))

theorem sip_ex_rows {W O Q : Str} (v : ℕ → ℕ) (k : ℕ) (h5 : v 5 = k)
    (h6 : v 6 = 0) (h7 : v 7 = 0) (h11 : v 11 = 0) (E : List SatSym) :
    ExecLe sip_rows (st2 W O Q (rv E) v)
      (.norm (st2 W O Q (rv (E ++ (List.replicate k
        ((List.replicate k [pos]).flatten ++ [sep])).flatten)) v))
      (5 * k + 4 + (k * (9 * k + 10) + 2)) := by
  have q1 := ex_copy_reg (W := W) (O := O) (Q := Q) (a := 5) (b := 7) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (rv E) v h11
  rw [h5, h7, Nat.zero_add] at q1
  have q2 := sip_ex_rep (W := W) (O := O) (Q := Q) (r := 7) (by norm_num) (sip_line pos)
    ((List.replicate k [pos]).flatten ++ [sep]) v (9 * k + 9)
    (fun E m => (sip_ex_line pos (update v 7 m) k (by simp [h5]) (by simp [h6])
      (by simp [h11]) E).cast (by simp [List.append_assoc]) le_rfl) k E
  have hv : update v 7 0 = v := by rw [← h7]; exact update_eq_self _ _
  rw [hv] at q2
  exact (q1.seq_norm q2).cast rfl (le_of_eq (by ring))

/-! ## The whole program -/

def sip_main : Cmd :=
  .seq sip_cnt (.seq (sip_line zero) (.seq sip_rows (mapLoop fun s => [s])))

def sip_redCmd : Cmd :=
  .seq parseLoop (.seq (trimC 4) (.seq (move 4 2) (.seq (copyVia 2 4 11)
    (.pop 4 .skip (.seq (.push 4 false) sip_main) (.seq (.push 4 true) sip_main)))))

theorem sip_flatten_rep (f : List SatSym → List SatSym) (l : List SatSym) :
    ∀ n : ℕ, (List.replicate n l).flatMap f = (List.replicate n (f l)).flatten
  | 0 => rfl
  | n + 1 => by simp [List.replicate_succ, sip_flatten_rep f l n]

theorem sip_flatten_single (a : SatSym) :
    ∀ n : ℕ, (List.replicate n [a]).flatten = List.replicate n a
  | 0 => rfl
  | n + 1 => by simp [List.replicate_succ, sip_flatten_single a n]

theorem sip_out_eq (w : List SatSym) (kr : List SatSym) (rows : List (List SatSym))
    (h : clauses w = kr :: rows) :
    [] ++ (List.replicate kr.length [zero]).flatten ++ [sep] ++
      (List.replicate kr.length ((List.replicate kr.length [pos]).flatten ++ [sep])).flatten ++
      (rows.flatMap (· ++ [sep])).flatMap (fun s => [s]) = siT w := by
  simp only [siT, h, List.cons_append, List.flatMap_cons, List.flatMap_append,
    sip_flatten_rep, sip_flatten_single, List.nil_append, List.append_assoc]
  simp

theorem sip_exec_redCmd (x : Str) : ∃ σ', ExecLe sip_redCmd (init [x]).stk (.norm σ')
    (100 * (x.length + 2) ^ 2) ∧ σ' 1 = ((siT (FunBridge.dec2 x)).flatMap ic).reverse := by
  set w := FunBridge.dec2 x
  set L := trunc w
  set W := L.flatMap ic
  have hwx : w.length ≤ x.length := FunBridge.length_dec2_le x
  have hLw : L.length ≤ w.length := length_trunc_le w
  have hW : W.length = 2 * L.length := length_flatMap_ic L
  have h0 : (init [x]).stk 0 = x := rfl
  have he : ∀ j, j ≠ 0 → (init [x]).stk j = [] := by
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [init]
  have p1 := ex_parseLoop x _ h0
  set σ1 := update (update (init [x]).stk 0 []) 4 ((w.flatMap ic).reverse ++ (init [x]).stk 4)
  have p2 := exec_trimC_word 4 w σ1 (by simp [σ1, he 4 (by decide)])
  set σ2 := update σ1 4 ((L.flatMap ic).reverse)
  have p3 := exec_move (a := 4) (b := 2) (by decide) _ σ2 rfl
  have e3 : update (update σ2 4 []) 2 ((σ2 4).reverse ++ σ2 2) =
      st2 W [] [] (rv []) fun _ => 0 := by
    funext j
    simp only [σ2, σ1, Clique.st2, update_apply, rv_nil, W, L]
    split_ifs <;> simp_all
  rw [e3] at p3
  have p4 := ex_copyW (W := W) (O := []) (rv []) (fun _ => 0) rfl
  have hpre := p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm p4))
  have hT0 : 2 * x.length + 3 + (4 * w.length + 6 + (2 * (σ2 4).length + 2 +
      (5 * W.length + 4))) ≤ 30 * x.length + 15 := by
    simp only [σ2, update_self, List.length_reverse]
    rw [← show W = L.flatMap ic from rfl, hW]; omega
  set S := st2 W [] W (rv []) fun _ => 0
  have key : ∀ σ' T, ExecLe (.pop 4 .skip (.seq (.push 4 false) sip_main)
      (.seq (.push 4 true) sip_main)) S (.norm σ') T →
      ExecLe sip_redCmd (init [x]).stk (.norm σ') (30 * x.length + 15 + T) := fun σ' T q =>
    (p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm (p4.seq_norm q)))).mono (by omega)
  rcases hcl : clauses w with _ | ⟨kr, rows⟩
  · have hL : W = [] := by simp [W, L, trunc, hcl]
    refine ⟨S, (key S 2 (ExecLe.pop_nil (by simp [S, hL]) (ExecLe.skip _))).mono ?_, ?_⟩
    · nlinarith
    · simp [S, siT, hcl]
  · set R := rows.flatMap (· ++ [sep])
    set k := kr.length
    have hWe : W = (kr ++ sep :: R).flatMap ic := by simp [W, L, trunc, hcl, R]
    have hLe : L = kr ++ sep :: R := by simp [L, trunc, hcl, R]
    have hLl : L.length = k + 1 + R.length := by rw [hLe]; simp [k]; omega
    obtain ⟨b, W', hb⟩ : ∃ b W', W = b :: W' := by
      rcases hW' : W with _ | ⟨b, W'⟩
      · have h2 := hW; rw [hW'] at h2; simp only [List.length_nil] at h2; omega
      · exact ⟨b, W', rfl⟩
    have hsk : sep ∉ kr := sep_not_mem_clauses w kr (by simp [hcl])
    have m1 := sip_ex_cnt (W := W) (O := []) (rv []) R kr (fun _ => 0) hsk
    rw [← hWe] at m1
    set v1 := update (fun _ : ℕ => (0 : ℕ)) 5 k
    have m1' : ExecLe sip_cnt S (.norm (st2 W [] (R.flatMap ic) (rv []) v1)) (3 * k + 3) :=
      m1.cast (by simp [v1, k]) le_rfl
    have m2 := sip_ex_line (W := W) (O := []) (Q := R.flatMap ic) zero v1 k (by simp [v1])
      (by simp [v1]) (by simp [v1]) []
    have m3 := sip_ex_rows (W := W) (O := []) (Q := R.flatMap ic) v1 k (by simp [v1])
      (by simp [v1]) (by simp [v1]) (by simp [v1])
      ([] ++ (List.replicate k [zero]).flatten ++ [sep])
    have m4 := ex_mapLoop W [] v1 (fun s => [s]) (by simp) R
      ([] ++ (List.replicate k [zero]).flatten ++ [sep] ++
        (List.replicate k ((List.replicate k [pos]).flatten ++ [sep])).flatten)
    have mm := m1'.seq_norm (m2.seq_norm (m3.seq_norm m4))
    have q0 : ExecLe (.push 4 b) (update S 4 W') (.norm S) 1 :=
      (ExecLe.push 4 b _).cast (by rw [update_self, update_idem, ← hb]; simp [S, upd2_4]) le_rfl
    have h := q0.seq_norm (d := sip_main) mm
    have q := ExecLe.pop_cons (cn := .skip) (cf := .seq (.push 4 false) sip_main)
      (ct := .seq (.push 4 true) sip_main) (b := b) (s := W') (show S 4 = b :: W' by simp [S, hb])
      (by cases b <;> exact h)
    refine ⟨_, (key _ _ q).mono ?_, ?_⟩
    · have hk : k ≤ x.length := by omega
      have hR : R.length ≤ x.length := by omega
      have : k * (9 * k + 10) ≤ x.length * (9 * x.length + 10) := Nat.mul_le_mul hk (by omega)
      nlinarith
    · simp only [st2_1]
      rw [← sip_out_eq w kr rows hcl]
      rfl

theorem sip_T_le (n : ℕ) : 100 * (n + 2) ^ 2 ≤ tb 9 n := by
  unfold tb
  have hm : 2 ^ 7 ≤ (n + 2) ^ 7 := Nat.pow_le_pow_left (by omega) 7
  have e : (n + 2) ^ 9 = (n + 2) ^ 7 * (n + 2) ^ 2 := by ring
  rw [e]
  have : 100 ≤ (n + 2) ^ 7 := le_trans (by norm_num) hm
  exact Nat.mul_le_mul_right _ this

/-- **`siT` is polynomial-time computable.** -/
theorem siT_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    siT) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    sip_redCmd 1 9 (fun x => siT (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := sip_exec_redCmd x
      exact ⟨σ', h1.mono (sip_T_le _), h2⟩)
    siT (fun t => (congrArg siT (FunBridge.dec2_flatMap_ic t)).symm)

/-- The CLIQUE graph `G` is polynomial-time computable. -/
theorem sip_G_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    G) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    redCmd 1 10 (fun x => G (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := exec_redCmd x
      exact ⟨σ', h1.mono (Tred_le _), h2⟩)
    G (fun t => (congrArg G (FunBridge.dec2_flatMap_ic t)).symm)

/-- **SAT ≤ₚ SUBGRAPH ISOMORPHISM** (official polynomial-time many-one reducibility), given the
correctness of the reduction instance `SII`. -/
theorem sat_le_si_of (h : ∀ w, SATLang w ↔ SILang (SII w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang SILang := by
  obtain ⟨hG⟩ := sip_G_computable
  obtain ⟨hS⟩ := siT_computable
  exact ⟨siT ∘ G, Pnp.TM2Comp.comp hG hS, h⟩

end Pnp.Karp.SubIso
