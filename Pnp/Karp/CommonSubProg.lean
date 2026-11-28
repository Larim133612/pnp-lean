import Pnp.Karp.CommonSub
import Pnp.Karp.SubIsoProg

/-!
# LARGEST COMMON SUBGRAPH: the reduction program and SAT ≤ₚ LARGEST COMMON SUBGRAPH

`csp_redCmd`, on the bit string `x` on stack `0`, prints `csT w` (`w = dec2 x`) on stack `1`, in
the layout `st2` of `Pnp/Karp/CliqueGen.lean`.  After the common prefix of `sip_redCmd`
(stack `4` holds the code of `trunc w = (kr :: rows).flatMap (· ++ [sep])`), `csp_main`:

1. `csp_nl` counts the separators (`n + 1`, `n = |rows|`) into register `8`, one is popped;
2. `copyVia 2 4 11` restores stack `4`, `sip_cnt` counts `k = |kr|` into register `5`;
3. `csp_tri` prints `zero^(k(k-1)/2) sep` (nested loop, `Σ_{m<k} m`);
4. `csp_line 8 zero` prints `zero^n sep`, `mapLoop` copies the rows;
5. `csp_g2L` prints the rows of `g2Rows k n` (`csp_g2o`): `n` lines, the first `min k n` of
   them `pos^k sep`, the others `sep`.

`csT_computable` follows from `FunBridge.computable_of_cmd_code`; `sat_le_cs_of` composes it with
the CLIQUE reduction `G` (`sip_G_computable`).
-/

namespace Pnp.Karp.CommonSub

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubIso

/-! ## Counting separators -/

def csp_nlB : SatSym → Cmd
  | sep => .push 8 true
  | _ => .skip

def csp_nl : Cmd := .loop (disp 4 csp_nlB)

theorem csp_ex_nl {W O : Str} (o : Str) :
    ∀ (l : List SatSym) (v : ℕ → ℕ), ExecLe csp_nl (st2 W O (l.flatMap ic) o v)
      (.norm (st2 W O [] o (update v 8 (v 8 + l.count sep)))) (4 * l.length + 2)
  | [], v => (ex_disp_nil rfl).cast (by simp) le_rfl
  | s :: l, v => by
    have hb : ExecLe (disp 4 csp_nlB) (st2 W O ((s :: l).flatMap ic) o v)
        (.norm (st2 W O (l.flatMap ic) o (update v 8 (v 8 + if s = sep then 1 else 0)))) 3 := by
      refine ex_disp (s := s) (Q' := l.flatMap ic) (T := 1) (by simp) ?_
      rw [upd2_4]
      cases s <;> simp only [csp_nlB]
      all_goals first
        | exact (ex_push_reg (r := 8) (by norm_num) o v).cast (by simp) le_rfl
        | exact (ExecLe.skip _).cast (by simp) le_rfl
    have ih := csp_ex_nl (W := W) (O := O) o l (update v 8 (v 8 + if s = sep then 1 else 0))
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    simp only [update_self, update_idem, List.count_cons]
    congr 3
    cases s <;> simp; omega

theorem csp_count (kr : List SatSym) (rows : List (List SatSym)) (hk : sep ∉ kr)
    (hr : ∀ r ∈ rows, sep ∉ r) :
    (kr ++ sep :: rows.flatMap (· ++ [sep])).count sep = rows.length + 1 := by
  have : ∀ rows : List (List SatSym), (∀ r ∈ rows, sep ∉ r) →
      (rows.flatMap (· ++ [sep])).count sep = rows.length := by
    intro rows hr
    induction rows with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.flatMap_cons, List.count_append, List.length_cons]
      rw [ih (fun r' h => hr r' (List.mem_cons_of_mem _ h)),
        List.count_eq_zero_of_not_mem (hr r (List.mem_cons_self ..))]
      simp; omega
  simp only [List.count_append, List.count_cons_self, this rows hr,
    List.count_eq_zero_of_not_mem hk]
  omega

/-! ## The triangle row `zero^(k(k-1)/2)` -/

def csp_triB : Cmd := .seq (copyVia 6 7 11) (sip_rep 7 (emL [zero]))

theorem csp_tri_succ (n : ℕ) : (n + 1) * (n + 1 - 1) / 2 = n + n * (n - 1) / 2 := by
  rcases n with _ | n
  · rfl
  · rw [show (n + 1 + 1) * (n + 1 + 1 - 1) = (n + 1) * (n + 1 - 1) + 2 * (n + 1) by
      simp only [Nat.add_sub_cancel]; ring, Nat.add_mul_div_left _ _ (by norm_num)]
    omega

theorem csp_ex_triL {W O Q : Str} (v : ℕ → ℕ) (h7 : v 7 = 0) (h11 : v 11 = 0) :
    ∀ (n : ℕ) (E : List SatSym), ExecLe (sip_rep 6 csp_triB) (st2 W O Q (rv E) (update v 6 n))
      (.norm (st2 W O Q (rv (E ++ List.replicate (n * (n - 1) / 2) zero)) (update v 6 0)))
      (n * (9 * n + 7) + 2)
  | 0, E => (ExecLe.loop_brk (ExecLe.pop_nil (by rw [st2_reg (by norm_num)]; simp)
      (ExecLe.brk _))).cast (by simp) (by omega)
  | n + 1, E => by
    have h1 : ExecLe (.pop 6 .brk csp_triB csp_triB) (st2 W O Q (rv E) (update v 6 (n + 1)))
        (.norm (st2 W O Q (rv (E ++ List.replicate n zero)) (update v 6 n))) (9 * n + 7) := by
      refine ExecLe.pop_cons (b := true) (s := List.replicate n true)
        (by rw [st2_reg (by norm_num)]; simp [List.replicate_succ]) ?_
      simp only [if_true]
      rw [upd2_reg (by norm_num), update_idem]
      have q1 := ex_copy_reg (W := W) (O := O) (Q := Q) (a := 6) (b := 7) (by norm_num)
        (by norm_num) (by decide) (by decide) (by decide) (rv E) (update v 6 n)
        (by simp [h11])
      have e1 : update (update v 6 n) 7 (update v 6 n 7 + update v 6 n 6) =
          update (update v 6 n) 7 n := by simp [h7]
      rw [e1] at q1
      have q2 := sip_ex_rep (W := W) (O := O) (Q := Q) (r := 7) (by norm_num) (emL [zero])
        [zero] (update v 6 n) 3 (fun E m => (ex_emL [zero] E _).cast rfl (by simp)) n E
      have e2 : update (update v 6 n) 7 0 = update v 6 n := by
        rw [← h7]; funext j; simp only [update_apply]; split_ifs <;> simp_all
      rw [e2, sip_flatten_single] at q2
      exact (q1.seq_norm q2).cast rfl (by simp; omega)
    have ih := csp_ex_triL (W := W) (O := O) (Q := Q) v h7 h11 n (E ++ List.replicate n zero)
    refine (ExecLe.loop_norm h1 ih).cast ?_ (by nlinarith)
    rw [List.append_assoc, ← List.replicate_add, csp_tri_succ]

def csp_tri : Cmd := .seq (copyVia 5 6 11) (.seq (sip_rep 6 csp_triB) (emL [sep]))

theorem csp_ex_tri {W O Q : Str} (v : ℕ → ℕ) (k : ℕ) (h5 : v 5 = k) (h6 : v 6 = 0)
    (h7 : v 7 = 0) (h11 : v 11 = 0) (E : List SatSym) :
    ExecLe csp_tri (st2 W O Q (rv E) v)
      (.norm (st2 W O Q (rv (E ++ List.replicate (k * (k - 1) / 2) zero ++ [sep])) v))
      (5 * k + 4 + (k * (9 * k + 7) + 2) + 3) := by
  have q1 := ex_copy_reg (W := W) (O := O) (Q := Q) (a := 5) (b := 6) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (rv E) v h11
  rw [h5, h6, Nat.zero_add] at q1
  have q2 := csp_ex_triL (W := W) (O := O) (Q := Q) v h7 h11 k E
  have hv : update v 6 0 = v := by rw [← h6]; exact update_eq_self _ _
  rw [hv] at q2
  have q3 := ex_emL (W := W) (O := O) (Q := Q) [sep] (E ++ List.replicate (k * (k - 1) / 2) zero) v
  exact (q1.seq_norm (q2.seq_norm q3)).cast rfl (by simp; omega)

/-! ## A line `s^(v a) sep` -/

def csp_line (a : ℕ) (s : SatSym) : Cmd :=
  .seq (copyVia a 6 11) (.seq (sip_rep 6 (emL [s])) (emL [sep]))

theorem csp_ex_line {W O Q : Str} {a : ℕ} (ha : 5 ≤ a) (ha6 : a ≠ 6) (ha11 : a ≠ 11)
    (s : SatSym) (v : ℕ → ℕ) (k : ℕ) (h5 : v a = k)
    (h6 : v 6 = 0) (h11 : v 11 = 0) (E : List SatSym) :
    ExecLe (csp_line a s) (st2 W O Q (rv E) v)
      (.norm (st2 W O Q (rv (E ++ List.replicate k s ++ [sep])) v))
      (9 * k + 9) := by
  have q1 := ex_copy_reg (W := W) (O := O) (Q := Q) (a := a) (b := 6) ha (by norm_num)
    ha6 ha11 (by decide) (rv E) v h11
  rw [h5, h6, Nat.zero_add] at q1
  have q2 := sip_ex_rep (W := W) (O := O) (Q := Q) (r := 6) (by norm_num) (emL [s]) [s] v 3
    (fun E m => (ex_emL [s] E _).cast rfl (by simp)) k E
  have hv : update v 6 0 = v := by rw [← h6]; exact update_eq_self _ _
  rw [hv, sip_flatten_single] at q2
  have q3 := ex_emL (W := W) (O := O) (Q := Q) [sep] (E ++ List.replicate k s) v
  refine (q1.seq_norm (q2.seq_norm q3)).cast rfl ?_
  simp only [List.length_cons, List.length_nil]; nlinarith

/-! ## The rows of the second graph -/

def csp_g2o (k : ℕ) : ℕ → ℕ → List SatSym
  | 0, _ => []
  | n + 1, 0 => sep :: csp_g2o k n 0
  | n + 1, c + 1 => List.replicate k pos ++ sep :: csp_g2o k n c

theorem csp_g2o_eq (k : ℕ) : ∀ n c : ℕ,
    (List.replicate (min c n) (List.replicate k pos) ++ List.replicate (n - min c n) []).flatMap
      (· ++ [sep]) = csp_g2o k n c
  | 0, c => by simp [csp_g2o]
  | n + 1, 0 => by
    rw [csp_g2o, ← csp_g2o_eq k n 0]
    simp [List.replicate_succ]
  | n + 1, c + 1 => by
    rw [csp_g2o, ← csp_g2o_eq k n c]
    simp [Nat.succ_min_succ, List.replicate_succ]

def csp_g2B : Cmd := .pop 10 (emL [sep]) (sip_line pos) (sip_line pos)

def csp_g2L : Cmd := .loop (.pop 9 .brk csp_g2B csp_g2B)

theorem csp_ex_g2L {W O Q : Str} (k : ℕ) : ∀ (n c : ℕ) (E : List SatSym) (v : ℕ → ℕ),
    v 5 = k → v 6 = 0 → v 11 = 0 → v 9 = n → v 10 = c →
    ∃ v', ExecLe csp_g2L (st2 W O Q (rv E) v) (.norm (st2 W O Q (rv (E ++ csp_g2o k n c)) v'))
      (n * (9 * k + 12) + 2)
  | 0, c, E, v, _, _, _, h9, _ => ⟨v, (ExecLe.loop_brk (ExecLe.pop_nil
      (by rw [st2_reg (by norm_num), h9]; rfl) (ExecLe.brk _))).cast (by simp [csp_g2o])
      (by omega)⟩
  | n + 1, c, E, v, h5, h6, h11, h9, h10 => by
    have hp9 : st2 W O Q (rv E) v 9 = true :: List.replicate n true := by
      rw [st2_reg (by norm_num), h9]; rfl
    have hu9 : update (st2 W O Q (rv E) v) 9 (List.replicate n true) =
        st2 W O Q (rv E) (update v 9 n) := upd2_reg (by norm_num) n
    rcases c with _ | c
    · have h1 : ExecLe (.pop 9 .brk csp_g2B csp_g2B) (st2 W O Q (rv E) v)
          (.norm (st2 W O Q (rv (E ++ [sep])) (update v 9 n))) (2 * 1 + 1 + 1 + 1) := by
        refine ExecLe.pop_same hp9 ?_
        rw [hu9]
        refine ExecLe.pop_nil (by rw [st2_reg (by norm_num)]; simp [h10]) ?_
        exact ex_emL [sep] E _
      obtain ⟨v', ih⟩ := csp_ex_g2L (W := W) (O := O) (Q := Q) k n 0 (E ++ [sep]) (update v 9 n) (by simp [h5])
        (by simp [h6]) (by simp [h11]) (by simp) (by simp [h10])
      refine ⟨v', (ExecLe.loop_norm h1 ih).cast (by simp [csp_g2o]) ?_⟩
      nlinarith
    · have h1 : ExecLe (.pop 9 .brk csp_g2B csp_g2B) (st2 W O Q (rv E) v)
          (.norm (st2 W O Q (rv (E ++ (List.replicate k pos ++ [sep])))
            (update (update v 9 n) 10 c))) (9 * k + 9 + 1 + 1) := by
        refine ExecLe.pop_same hp9 ?_
        rw [hu9]
        refine ExecLe.pop_cons (b := true) (s := List.replicate c true)
          (by rw [st2_reg (by norm_num)]; simp [h10, List.replicate_succ]) ?_
        simp only [if_true]
        rw [upd2_reg (by norm_num)]
        have := sip_ex_line (W := W) (O := O) (Q := Q) pos (update (update v 9 n) 10 c) k
          (by simp [h5]) (by simp [h6]) (by simp [h11]) E
        rw [sip_flatten_single] at this
        exact this.cast (by simp [List.append_assoc]) le_rfl
      obtain ⟨v', ih⟩ := csp_ex_g2L (W := W) (O := O) (Q := Q) k n c (E ++ (List.replicate k pos ++ [sep]))
        (update (update v 9 n) 10 c) (by simp [h5]) (by simp [h6]) (by simp [h11]) (by simp)
        (by simp)
      refine ⟨v', (ExecLe.loop_norm h1 ih).cast (by simp [csp_g2o]) ?_⟩
      nlinarith

/-! ## The whole program -/

theorem csp_len_rows : ∀ rows : List (List SatSym),
    rows.length ≤ (rows.flatMap (· ++ [sep])).length
  | [] => le_rfl
  | r :: rs => by
    have := csp_len_rows rs
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

def csp_main : Cmd :=
  .seq csp_nl (.seq (.pop 8 .skip .skip .skip) (.seq (copyVia 2 4 11) (.seq sip_cnt
    (.seq csp_tri (.seq (csp_line 8 zero) (.seq (mapLoop fun s => [s])
      (.seq (copyVia 8 9 11) (.seq (copyVia 5 10 11) csp_g2L))))))))

def csp_redCmd : Cmd :=
  .seq parseLoop (.seq (trimC 4) (.seq (move 4 2) (.seq (copyVia 2 4 11)
    (.pop 4 .skip (.seq (.push 4 false) csp_main) (.seq (.push 4 true) csp_main)))))

theorem csp_out_eq (w : List SatSym) (kr : List SatSym) (rows : List (List SatSym))
    (h : clauses w = kr :: rows) :
    [] ++ List.replicate (kr.length * (kr.length - 1) / 2) zero ++ [sep] ++
      List.replicate rows.length zero ++ [sep] ++
      (rows.flatMap (· ++ [sep])).flatMap (fun s => [s]) ++
      csp_g2o kr.length rows.length kr.length = csT w := by
  rw [← csp_g2o_eq]
  simp only [csT, h, g2Rows, List.flatMap_cons, List.flatMap_append, List.nil_append,
    List.append_assoc]
  simp

theorem csp_exec_redCmd (x : Str) : ∃ σ', ExecLe csp_redCmd (init [x]).stk (.norm σ')
    (200 * (x.length + 2) ^ 2) ∧ σ' 1 = ((csT (FunBridge.dec2 x)).flatMap ic).reverse := by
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
  have hT0 : 2 * x.length + 3 + (4 * w.length + 6 + (2 * (σ2 4).length + 2 +
      (5 * W.length + 4))) ≤ 30 * x.length + 15 := by
    simp only [σ2, update_self, List.length_reverse]
    rw [← show W = L.flatMap ic from rfl, hW]; omega
  set S := st2 W [] W (rv []) fun _ => 0
  have key : ∀ σ' T, ExecLe (.pop 4 .skip (.seq (.push 4 false) csp_main)
      (.seq (.push 4 true) csp_main)) S (.norm σ') T →
      ExecLe csp_redCmd (init [x]).stk (.norm σ') (30 * x.length + 15 + T) := fun σ' T q =>
    (p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm (p4.seq_norm q)))).mono (by omega)
  rcases hcl : clauses w with _ | ⟨kr, rows⟩
  · have hL : W = [] := by simp [W, L, trunc, hcl]
    refine ⟨S, (key S 2 (ExecLe.pop_nil (by simp [S, hL]) (ExecLe.skip _))).mono ?_, ?_⟩
    · nlinarith
    · simp [S, csT, hcl]
  · set R := rows.flatMap (· ++ [sep])
    set k := kr.length
    set n := rows.length
    have hWe : W = (kr ++ sep :: R).flatMap ic := by simp [W, L, trunc, hcl, R]
    have hLe : L = kr ++ sep :: R := by simp [L, trunc, hcl, R]
    have hLl : L.length = k + 1 + R.length := by rw [hLe]; simp [k]; omega
    have hnR : n ≤ R.length := csp_len_rows rows
    obtain ⟨b, W', hb⟩ : ∃ b W', W = b :: W' := by
      rcases hW' : W with _ | ⟨b, W'⟩
      · have h2 := hW; rw [hW'] at h2; simp only [List.length_nil] at h2; omega
      · exact ⟨b, W', rfl⟩
    have hsk : sep ∉ kr := sep_not_mem_clauses w kr (by simp [hcl])
    have hsr : ∀ r ∈ rows, sep ∉ r := fun r hr =>
      sep_not_mem_clauses w r (by rw [hcl]; exact List.mem_cons_of_mem _ hr)
    have hcnt : L.count sep = n + 1 := by rw [hLe]; exact csp_count kr rows hsk hsr
    -- the steps
    have m1 := csp_ex_nl (W := W) (O := []) (rv []) L (fun _ => 0)
    rw [hcnt] at m1
    set va := update (fun _ : ℕ => (0 : ℕ)) 8 n
    have m1' : ExecLe csp_nl S (.norm (st2 W [] [] (rv []) (update (fun _ => 0) 8 (n + 1))))
        (4 * L.length + 2) := m1.cast (by simp) le_rfl
    have m2 : ExecLe (.pop 8 .skip .skip .skip) (st2 W [] [] (rv [])
        (update (fun _ => 0) 8 (n + 1))) (.norm (st2 W [] [] (rv []) va)) 2 := by
      refine ExecLe.pop_same (b := true) (s := List.replicate n true)
        (by rw [st2_reg (by norm_num)]; simp [List.replicate_succ]) ?_
      rw [upd2_reg (by norm_num), update_idem]
      exact ExecLe.skip _
    have m3 := ex_copyW (W := W) (O := []) (rv []) va (by simp [va])
    have m4 := sip_ex_cnt (W := W) (O := []) (rv []) R kr va hsk
    rw [← hWe] at m4
    set vb := update va 5 k
    have m4' : ExecLe sip_cnt (st2 W [] W (rv []) va) (.norm (st2 W [] (R.flatMap ic) (rv []) vb))
        (3 * k + 3) := m4.cast (by simp [vb, va, k]) le_rfl
    have m5 := csp_ex_tri (W := W) (O := []) (Q := R.flatMap ic) vb k (by simp [vb])
      (by simp [vb, va]) (by simp [vb, va]) (by simp [vb, va]) []
    have m6 := csp_ex_line (W := W) (O := []) (Q := R.flatMap ic) (a := 8) (by norm_num)
      (by norm_num) (by norm_num) zero vb n (by simp [vb, va]) (by simp [vb, va])
      (by simp [vb, va]) ([] ++ List.replicate (k * (k - 1) / 2) zero ++ [sep])
    have m7 := ex_mapLoop W [] vb (fun s => [s]) (by simp) R
      ([] ++ List.replicate (k * (k - 1) / 2) zero ++ [sep] ++ List.replicate n zero ++ [sep])
    set E3 := [] ++ List.replicate (k * (k - 1) / 2) zero ++ [sep] ++ List.replicate n zero ++
      [sep] ++ R.flatMap (fun s => [s])
    have m8 := ex_copy_reg (W := W) (O := []) (Q := []) (a := 8) (b := 9) (by norm_num)
      (by norm_num) (by decide) (by decide) (by decide) (rv E3) vb (by simp [vb, va])
    set vc := update vb 9 n
    have m8' : ExecLe (copyVia 8 9 11) (st2 W [] [] (rv E3) vb) (.norm (st2 W [] [] (rv E3) vc))
        (5 * n + 4) := m8.cast (by simp [vc, vb, va]) (by simp [vb, va])
    have m9 := ex_copy_reg (W := W) (O := []) (Q := []) (a := 5) (b := 10) (by norm_num)
      (by norm_num) (by decide) (by decide) (by decide) (rv E3) vc (by simp [vc, vb, va])
    set vd := update vc 10 k
    have m9' : ExecLe (copyVia 5 10 11) (st2 W [] [] (rv E3) vc) (.norm (st2 W [] [] (rv E3) vd))
        (5 * k + 4) := m9.cast (by simp [vd, vc, vb, va]) (by simp [vc, vb, va])
    obtain ⟨v', m10⟩ := csp_ex_g2L (W := W) (O := []) (Q := []) k n k E3 vd
      (by simp [vd, vc, vb, va]) (by simp [vd, vc, vb, va]) (by simp [vd, vc, vb, va])
      (by simp [vd, vc, vb, va]) (by simp [vd])
    have mm := m1'.seq_norm (m2.seq_norm ((m3.seq_norm (m4'.seq_norm (m5.seq_norm
      (m6.seq_norm (m7.seq_norm (m8'.seq_norm (m9'.seq_norm m10)))))))))
    have q0 : ExecLe (.push 4 b) (update S 4 W') (.norm S) 1 :=
      (ExecLe.push 4 b _).cast (by rw [update_self, update_idem, ← hb]; simp [S, upd2_4]) le_rfl
    have h := q0.seq_norm (d := csp_main) mm
    have q := ExecLe.pop_cons (cn := .skip) (cf := .seq (.push 4 false) csp_main)
      (ct := .seq (.push 4 true) csp_main) (b := b) (s := W') (show S 4 = b :: W' by simp [S, hb])
      (by cases b <;> exact h)
    refine ⟨_, (key _ _ q).mono ?_, ?_⟩
    · have hk : k ≤ x.length := by omega
      have hn : n ≤ x.length := by omega
      have hR : R.length ≤ x.length := by omega
      have h1 : k * (9 * k + 7) ≤ x.length * (9 * x.length + 7) := Nat.mul_le_mul hk (by omega)
      have h2 : n * (9 * k + 12) ≤ x.length * (9 * x.length + 12) := Nat.mul_le_mul hn (by omega)
      rw [hW]
      nlinarith
    · simp only [st2_1]
      rw [← csp_out_eq w kr rows hcl]
      rfl

theorem csp_T_le (n : ℕ) : 200 * (n + 2) ^ 2 ≤ tb 10 n := by
  unfold tb
  have hm : 2 ^ 8 ≤ (n + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
  have e : (n + 2) ^ 10 = (n + 2) ^ 8 * (n + 2) ^ 2 := by ring
  rw [e]
  have : 200 ≤ (n + 2) ^ 8 := le_trans (by norm_num) hm
  exact Nat.mul_le_mul_right _ this

/-- **`csT` is polynomial-time computable.** -/
theorem csT_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    csT) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    csp_redCmd 1 10 (fun x => csT (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := csp_exec_redCmd x
      exact ⟨σ', h1.mono (csp_T_le _), h2⟩)
    csT (fun t => (congrArg csT (FunBridge.dec2_flatMap_ic t)).symm)

/-- **SAT ≤ₚ LARGEST COMMON SUBGRAPH** (official polynomial-time many-one reducibility), given
the correctness of the reduction instance `CSI`. -/
theorem sat_le_cs_of (h : ∀ w, SATLang w ↔ CSLang (CSI w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang CSLang := by
  obtain ⟨hG⟩ := sip_G_computable
  obtain ⟨hS⟩ := csT_computable
  exact ⟨csT ∘ G, Pnp.TM2Comp.comp hG hS, h⟩

end Pnp.Karp.CommonSub
