import Pnp.Karp.HitStr
import Pnp.Karp.DegConnProg

/-!
# HITTING STRING: the reduction program

With `T = trunc w` and `n = |T| + 1 = NV w`, the program prints `zero ^ n sep`, then every row
`c` of `T` padded with `zero` to length `n`, followed by `sep`; this is `HSI w` (`hsx_HSI_eq`).

`hsx_cmd`, on the bit string `x` on stack `0`, prints the output on stack `0`:

1. `parseLoop`, `trimC 4`, `move 4 3`: stack `3` holds the code of `T`;
2. `copyVia 3 2 11`, `hsx_cnt`, `push 6 true`: stack `6` holds `n` marks;
3. `copyVia 6 7 11` (stack `7`: the marks left in the current row), `hsx_sepA` (print the
   remaining marks as `zero`, then `sep`, and refill stack `7`);
4. `hsx_rows`: copy each symbol of `T`, popping a mark per non-`sep`, `hsx_sepA` at a `sep`.
-/

namespace Pnp.Karp.HitStr

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Partition Pnp.Karp.BinPackU Pnp.Karp.Ham

/-! ## The logical output -/

/-- The printed rows: `k` marks are left in the current row. -/
def hsx_out (n : ℕ) : List SatSym → ℕ → List SatSym
  | [], _ => []
  | sep :: l, k => List.replicate k zero ++ sep :: hsx_out n l n
  | zero :: l, k => zero :: hsx_out n l (k - 1)
  | pos :: l, k => pos :: hsx_out n l (k - 1)
  | neg :: l, k => neg :: hsx_out n l (k - 1)

theorem hsx_out_row (n : ℕ) (rest : List SatSym) : ∀ (c : List SatSym) (k : ℕ), sep ∉ c →
    hsx_out n (c ++ sep :: rest) k = c ++ List.replicate (k - c.length) zero ++ sep ::
      hsx_out n rest n
  | [], k, _ => by simp [hsx_out]
  | s :: c, k, h => by
    have hs : s ≠ sep := fun e => h (e ▸ List.mem_cons_self ..)
    have hc : sep ∉ c := fun e => h (List.mem_cons_of_mem _ e)
    have ih := hsx_out_row n rest c (k - 1) hc
    have e : k - 1 - c.length = k - (c.length + 1) := by omega
    cases s <;> simp_all [hsx_out]

theorem hsx_out_rows (n : ℕ) : ∀ L : List (List SatSym), (∀ c ∈ L, sep ∉ c) →
    hsx_out n (L.flatMap (· ++ [sep])) n =
      L.flatMap fun c => c ++ List.replicate (n - c.length) zero ++ [sep]
  | [], _ => rfl
  | c :: L, h => by
    have ih := hsx_out_rows n L fun c hc => h c (List.mem_cons_of_mem _ hc)
    simp only [List.flatMap_cons, List.append_assoc, List.singleton_append]
    rw [hsx_out_row n _ c n (h c (List.mem_cons_self ..)), ih]
    simp

theorem hsx_HSI_eq (w : List SatSym) :
    HSI w = List.replicate (NV w) zero ++ sep :: hsx_out (NV w) (trunc w) (NV w) := by
  rw [trunc, hsx_out_rows _ _ (sep_not_mem_clauses w), HSI]
  simp [List.flatMap_map, List.append_assoc]

/-! ## Counting the symbols -/

def hsx_cntB : Cmd :=
  .pop 2 .brk (.pop 2 .brk (.push 6 true) (.push 6 true)) (.pop 2 .brk (.push 6 true) (.push 6 true))

def hsx_cnt : Cmd := .loop hsx_cntB

theorem hsx_ex_cnt : ∀ (l : List SatSym) (σ : ℕ → Str), σ 2 = l.flatMap ic →
    ExecLe hsx_cnt σ (.norm (update (update σ 2 []) 6 (List.replicate l.length true ++ σ 6)))
      (3 * l.length + 2)
  | [], σ, h2 => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using h2) (ExecLe.brk _))).cast ?_
      (by simp)
    congr 1; funext j; simp only [update_apply]
    split_ifs <;> simp_all
  | s :: l, σ, h2 => by
    have hb : ExecLe hsx_cntB σ (.norm (update (update σ 2 (l.flatMap ic)) 6 (true :: σ 6))) 3 := by
      obtain ⟨a, b, hab⟩ : ∃ a b, ic s = [a, b] := by cases s <;> exact ⟨_, _, rfl⟩
      rw [List.flatMap_cons, hab] at h2
      refine ExecLe.pop_cons h2 ?_
      have h2' : update σ 2 (b :: l.flatMap ic) 2 = b :: l.flatMap ic := by simp
      have e : ∀ c : Cmd, c = .pop 2 .brk (.push 6 true) (.push 6 true) →
          ExecLe c (update σ 2 (b :: l.flatMap ic))
            (.norm (update (update σ 2 (l.flatMap ic)) 6 (true :: σ 6))) 2 := by
        rintro c rfl
        refine ExecLe.pop_same h2' ((ExecLe.push 6 true _).cast ?_ le_rfl)
        rw [update_idem]; simp
      cases a <;> exact e _ rfl
    have ih := hsx_ex_cnt l (update (update σ 2 (l.flatMap ic)) 6 (true :: σ 6)) (by simp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    congr 1; funext j; simp only [update_apply]
    split_ifs <;> simp_all [List.replicate_succ']

/-! ## Printing the rest of a row -/

def hsx_D : Cmd := .pop 7 .brk (pp_emL [zero]) (pp_emL [zero])
def hsx_dr : Cmd := .loop hsx_D

theorem hsx_ex_dr : ∀ (k : ℕ) (σ : ℕ → Str) (E : List SatSym),
    σ 7 = List.replicate k true → σ 0 = rv E →
    ExecLe hsx_dr σ (.norm (update (update σ 7 []) 0 (rv (E ++ List.replicate k zero))))
      (4 * k + 2)
  | 0, σ, E, h7, h0 => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using h7) (ExecLe.brk _))).cast ?_
      (by simp)
    congr 1; funext j; simp only [update_apply]
    split_ifs <;> simp_all
  | k + 1, σ, E, h7, h0 => by
    have hb : ExecLe hsx_D σ (.norm (update (update σ 7 (List.replicate k true)) 0
        (rv (E ++ [zero])))) 4 :=
      ExecLe.pop_same (by rw [h7, List.replicate_succ])
        (pp_ex_emL' [zero] E _ (by simp [h0]))
    have ih := hsx_ex_dr k (update (update σ 7 (List.replicate k true)) 0 (rv (E ++ [zero])))
      (E ++ [zero]) (by simp) (by simp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by omega)
    rw [List.append_assoc, List.singleton_append, ← List.replicate_succ]
    congr 1; funext j; simp only [update_apply]
    split_ifs <;> simp_all

/-- End of a row: print the remaining marks as `zero`, then `sep`; refill stack `7`. -/
def hsx_sepA : Cmd := .seq hsx_dr (.seq (pp_emL [sep]) (copyVia 6 7 11))

/-- The invariant of the row printer. -/
def hsx_Inv (n : ℕ) (σ : ℕ → Str) (l E : List SatSym) (k : ℕ) : Prop :=
  σ 3 = l.flatMap ic ∧ σ 0 = rv E ∧ σ 6 = List.replicate n true ∧
    σ 7 = List.replicate k true ∧ σ 11 = []

theorem hsx_ex_sepA (n : ℕ) (σ : ℕ → Str) (l E : List SatSym) (k : ℕ)
    (h : hsx_Inv n σ l E k) :
    ∃ σ', ExecLe hsx_sepA σ (.norm σ') (4 * k + 5 * n + 9) ∧
      hsx_Inv n σ' l (E ++ List.replicate k zero ++ [sep]) n := by
  obtain ⟨h3, h0, h6, h7, h11⟩ := h
  have p1 := hsx_ex_dr k σ E h7 h0
  set σ1 := update (update σ 7 []) 0 (rv (E ++ List.replicate k zero))
  have p2 := pp_ex_emL' [sep] (E ++ List.replicate k zero) σ1 (by simp [σ1])
  set σ2 := update σ1 0 (rv (E ++ List.replicate k zero ++ [sep]))
  have p3 := exec_copyVia (a := 6) (b := 7) (t := 11) (by decide) (by decide) (by decide) σ2
    (by simp [σ2, σ1, h11])
  refine ⟨_, (p1.seq_norm (p2.seq_norm (ExecLe.of p3))).mono ?_, ?_⟩
  · simp [σ2, σ1, h6]; omega
  · refine ⟨by simp [σ2, σ1, h3], by simp [σ2, σ1], by simp [σ2, σ1, h6],
      by simp [σ2, σ1, h6], by simp [σ2, σ1, h11]⟩

/-! ## Printing the rows -/

def hsx_sym (s : SatSym) : Cmd := .seq (pp_emL [s]) (.pop 7 .skip .skip .skip)

def hsx_B : Cmd :=
  .pop 3 .brk (.pop 3 .brk hsx_sepA (hsx_sym zero)) (.pop 3 .brk (hsx_sym pos) (hsx_sym neg))

def hsx_rows : Cmd := .loop hsx_B

theorem hsx_ex_sym (n : ℕ) (s : SatSym) (σ : ℕ → Str) (l E : List SatSym) (k : ℕ)
    (h : hsx_Inv n σ l E k) :
    ∃ σ', ExecLe (hsx_sym s) σ (.norm σ') 5 ∧ hsx_Inv n σ' l (E ++ [s]) (k - 1) := by
  obtain ⟨h3, h0, h6, h7, h11⟩ := h
  have p1 := pp_ex_emL' [s] E σ h0
  set σ1 := update σ 0 (rv (E ++ [s]))
  cases k with
  | zero =>
    have p2 : ExecLe (.pop 7 .skip .skip .skip) σ1 (.norm σ1) 2 :=
      ExecLe.pop_nil (by simp [σ1, h7]) (ExecLe.skip _)
    exact ⟨_, (p1.seq_norm p2).mono (by simp),
      by simp [σ1, h3], by simp [σ1], by simp [σ1, h6], by simp [σ1, h7], by simp [σ1, h11]⟩
  | succ k =>
    have p2 : ExecLe (.pop 7 .skip .skip .skip) σ1
        (.norm (update σ1 7 (List.replicate k true))) 2 :=
      ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [σ1, h7, List.replicate_succ]) (ExecLe.skip _)
    exact ⟨_, (p1.seq_norm p2).mono (by simp),
      by simp [σ1, h3], by simp [σ1], by simp [σ1, h6], by simp, by simp [σ1, h11]⟩

theorem hsx_ex_rows (n : ℕ) : ∀ (l : List SatSym) (σ : ℕ → Str) (E : List SatSym) (k : ℕ),
    k ≤ n → hsx_Inv n σ l E k →
    ∃ σ', ExecLe hsx_rows σ (.norm σ') (l.length * (9 * n + 20) + 2) ∧
      σ' 0 = rv (E ++ hsx_out n l k)
  | [], σ, E, k, _, h => ⟨_, ExecLe.loop_brk (ExecLe.pop_nil (by simpa using h.1)
      (ExecLe.brk _)) |>.mono (by simp), by simp [hsx_out, h.2.1]⟩
  | s :: l, σ, E, k, hk, h => by
    obtain ⟨h3, h0, h6, h7, h11⟩ := h
    have hl : ∀ σ'' : ℕ → Str, σ'' 3 = l.flatMap ic → ∀ E' k', σ'' 0 = rv E' → σ'' 6 = σ 6 →
        σ'' 7 = List.replicate k' true → σ'' 11 = σ 11 → hsx_Inv n σ'' l E' k' :=
      fun σ'' a E' k' b c d e => ⟨a, b, c.trans h6, d, e.trans h11⟩
    have h3' : σ 3 = ic s ++ l.flatMap ic := by rw [h3, List.flatMap_cons]
    set σ0 := update σ 3 (l.flatMap ic)
    have hI : hsx_Inv n σ0 l E k := hl σ0 (by simp [σ0]) E k (by simp [σ0, h0])
      (by simp [σ0]) (by simp [σ0, h7]) (by simp [σ0])
    -- the body
    have hb : ∃ σ1, ExecLe hsx_B σ (.norm σ1) (9 * n + 20) ∧
        hsx_Inv n σ1 l (if s = sep then E ++ List.replicate k zero ++ [sep] else E ++ [s])
          (if s = sep then n else k - 1) := by
      cases s
      case sep =>
        obtain ⟨σ1, e1, i1⟩ := hsx_ex_sepA n σ0 l E k hI
        refine ⟨σ1, ?_, by simpa using i1⟩
        simp only [ic, List.cons_append, List.nil_append] at h3'
        refine (ExecLe.pop_cons h3' (ExecLe.pop_cons (by rw [update_self]) ?_)).mono
          (by omega : 4 * k + 5 * n + 9 + 1 + 1 ≤ _)
        rw [update_idem]
        simpa using e1
      all_goals
        obtain ⟨σ1, e1, i1⟩ := hsx_ex_sym n _ σ0 l E k hI
        refine ⟨σ1, ?_, by simpa using i1⟩
        simp only [ic, List.cons_append, List.nil_append] at h3'
        refine (ExecLe.pop_cons h3' (ExecLe.pop_cons (by rw [update_self]) ?_)).mono
          (by omega : 5 + 1 + 1 ≤ _)
        rw [update_idem]
        simpa using e1
    obtain ⟨σ1, e1, i1⟩ := hb
    have ih := hsx_ex_rows n l σ1 _ _ (by split_ifs <;> omega) i1
    obtain ⟨σ2, e2, h02⟩ := ih
    refine ⟨σ2, (ExecLe.loop_norm e1 e2).mono (by simp; nlinarith), ?_⟩
    rw [h02]
    cases s <;> simp [hsx_out, List.append_assoc]

/-! ## The whole program -/

def hsx_cmd : Cmd :=
  .seq parseLoop (.seq (trimC 4) (.seq (move 4 3) (.seq (copyVia 3 2 11) (.seq hsx_cnt
    (.seq (.push 6 true) (.seq (copyVia 6 7 11) (.seq hsx_sepA hsx_rows)))))))

theorem hsx_exec_cmd (x : Str) : ∃ σ', ExecLe hsx_cmd (init [x]).stk (.norm σ')
    (100 * (x.length + 2) ^ 2) ∧ σ' 0 = ((HSI (FunBridge.dec2 x)).flatMap ic).reverse := by
  set w := FunBridge.dec2 x
  set L := trunc w
  set n := NV w
  have hn : n = L.length + 1 := rfl
  have hwx : w.length ≤ x.length := FunBridge.length_dec2_le x
  have hLw : L.length ≤ w.length := length_trunc_le w
  have h0 : (init [x]).stk 0 = x := rfl
  have he : ∀ j, j ≠ 0 → (init [x]).stk j = [] := by
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [init]
  have p1 := ex_parseLoop x _ h0
  set σ1 := update (update (init [x]).stk 0 []) 4 ((w.flatMap ic).reverse ++ (init [x]).stk 4)
  have p2 := exec_trimC_word 4 w σ1 (by simp [σ1, he 4 (by decide)])
  set σ2 := update σ1 4 ((L.flatMap ic).reverse)
  have hW : (σ2 4).length = 2 * L.length := by
    simp only [σ2, update_self, List.length_reverse, length_flatMap_ic]
  have p3 := exec_move (a := 4) (b := 3) (by decide) _ σ2 rfl
  set σ3 := update (update σ2 4 []) 3 ((σ2 4).reverse ++ σ2 3)
  have h33 : σ3 3 = L.flatMap ic := by simp [σ3, σ2, σ1, he 3 (by decide)]
  have p4 := exec_copyVia (a := 3) (b := 2) (t := 11) (by decide) (by decide) (by decide) σ3
    (by simp [σ3, σ2, σ1, he 11 (by decide)])
  set σ4 := update σ3 2 (σ3 3 ++ σ3 2)
  have p5 := hsx_ex_cnt L σ4 (by simp [σ4, σ3, σ2, σ1, he 2 (by decide), he 3 (by decide)])
  set σ5 := update (update σ4 2 []) 6 (List.replicate L.length true ++ σ4 6)
  have p6 := ExecLe.push 6 true σ5
  set σ6 := update σ5 6 (true :: σ5 6)
  have h66 : σ6 6 = List.replicate n true := by
    simp [σ6, σ5, σ4, σ3, σ2, σ1, he 6 (by decide), hn, List.replicate_succ]
  have p7 := exec_copyVia (a := 6) (b := 7) (t := 11) (by decide) (by decide) (by decide) σ6
    (by simp [σ6, σ5, σ4, σ3, σ2, σ1, he 11 (by decide)])
  set σ7 := update σ6 7 (σ6 6 ++ σ6 7)
  have hI : hsx_Inv n σ7 L [] n :=
    ⟨by simp [σ7, σ6, σ5, σ4, h33], by simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1],
      by rw [show σ7 6 = σ6 6 by simp [σ7], h66],
      by rw [show σ7 7 = σ6 6 ++ σ6 7 by simp [σ7], h66]
         simp [σ6, σ5, σ4, σ3, σ2, σ1, he 7 (by decide)],
      by simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, he 11 (by decide)]⟩
  obtain ⟨σ8, p8, hI8⟩ := hsx_ex_sepA n σ7 L [] n hI
  obtain ⟨σ9, p9, h9⟩ := hsx_ex_rows n L σ8 _ n le_rfl hI8
  have hall := p1.seq_norm (p2.seq_norm ((ExecLe.of p3).seq_norm ((ExecLe.of p4).seq_norm
    (p5.seq_norm (p6.seq_norm ((ExecLe.of p7).seq_norm (p8.seq_norm p9)))))))
  refine ⟨_, hall.mono ?_, ?_⟩
  · simp only [hW, h33, h66, List.length_replicate, length_flatMap_ic]
    nlinarith
  · rw [h9, hsx_HSI_eq]
    simp [rv, n, L]

/-- **SAT ≤ₚ HITTING STRING**, given the correctness of the instance `HSI`. -/
theorem sat_le_hs_of (h : ∀ w, SATLang w ↔ HSLang (HSI w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang HSLang := by
  obtain ⟨hc⟩ := FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    hsx_cmd 0 10 (fun x => HSI (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := hsx_exec_cmd x
      exact ⟨σ', h1.mono (Pnp.Karp.DegConn.dcp_T_le _), h2⟩)
    HSI (fun w => by
      show HSI w = HSI (FunBridge.dec2 (w.flatMap ic))
      rw [FunBridge.dec2_flatMap_ic])
  exact ⟨HSI, hc, fun w => h w⟩

end Pnp.Karp.HitStr
