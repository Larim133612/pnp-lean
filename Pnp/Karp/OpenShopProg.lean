import Pnp.Karp.OpenShopProgA
import Pnp.Karp.ShortWtProg

/-!
# OPEN-SHOP SCHEDULING: the reduction program, PARTITION ≤ₚ OPEN-SHOP SCHEDULING

`OSI = osp_G ∘ swp_H`: stage 1 is `swp_H` of M93 (`Pnp/Karp/ShortWtProgA.lean`), which prints
the row `half as` in front of the rows `as`.  Stage 2, `osp_redCmd`, on rows `h :: as`
(`osp_G`):

1. `parseLoop`, `trimC 4`, `move 4 3`, `jsp_frLoop` (M-JOB SEQUENCING): the first row `h` on
   stack `4` (reversed code), the code of `as` on stack `3` (no rows: print nothing);
2. rearrange: the code of `as ++ [h]` on stack `4`, the code of `[h, zero :: h]` on stack `3`;
3. `pp_loop` (M42) adds `h` and `zero :: h` on stack `5` (its copy of the two rows on the
   output stack is dropped), then print `zero zero zero sep`, the sum (`toRow`, `pp_pr 5`),
   `sep`: the header row and the deadline row `dRow`;
4. `osp_loop` (`Pnp/Karp/OpenShopProgA.lean`) prints every row of `as ++ [h]` three times.

`part_le_os_of` composes the two stages (`Pnp.TM2Comp.comp`).
-/

namespace Pnp.Karp.OpenShop

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.Partition Pnp.Karp.JobSeq Pnp.Karp.ShortWt

/-- Stage 2: the open-shop instance of the rows `h :: as`. -/
def osp_G (u : List SatSym) : List SatSym :=
  match clauses u with
  | [] => []
  | h :: as => [zero, zero, zero, sep] ++ toRow (accRows [] [h, zero :: h]) ++ [sep] ++
      osp_trip (as ++ [h])

theorem osp_ic_sep : ic sep = [false, false] := rfl

/-! ## The setup state -/

/-- Stacks `3`, `4`, `8`, `9` (the others empty). -/
def osp_st (Q T B N : Str) : ℕ → Str := fun j =>
  if j = 3 then Q else if j = 4 then T else if j = 8 then B else if j = 9 then N else []

local macro "osp_stx" : tactic =>
  `(tactic| (funext j; simp only [osp_st, sv_st, jsp_st, update_apply, CookLevin.fl]; split_ifs <;> simp_all))

theorem osp_ex_mv {a b : ℕ} (hab : a ≠ b) (σ σ' : ℕ → Str)
    (h : update (update σ a []) b ((σ a).reverse ++ σ b) = σ') :
    ExecLe (move a b) σ (.norm σ') (2 * (σ a).length + 2) :=
  (ExecLe.of (exec_move hab _ σ rfl)).cast (by rw [h]) le_rfl

theorem osp_ex_cp {a b t : ℕ} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (σ σ' : ℕ → Str)
    (ht : σ t = []) (h : update σ b (σ a ++ σ b) = σ') :
    ExecLe (copyVia a b t) σ (.norm σ') (5 * (σ a).length + 4) :=
  (ExecLe.of (exec_copyVia hab hat hbt σ ht)).cast (by rw [h]) le_rfl

theorem osp_ex_push (k : ℕ) (s : Str) (σ σ' : ℕ → Str) (h : update σ k (s ++ σ k) = σ') :
    ExecLe (pushList k s) σ (.norm σ') (s.length + 1) :=
  (ExecLe.of (exec_pushList k s σ)).cast (by rw [h]) le_rfl

theorem osp_ex_dr (k : ℕ) (σ σ' : ℕ → Str) (h : update σ k [] = σ') :
    ExecLe (drain k) σ (.norm σ') (2 * (σ k).length + 2) :=
  (ExecLe.of (exec_drain k _ σ rfl)).cast (by rw [h]) le_rfl

/-- The rearrangement (step 2). -/
def osp_setup : Cmd :=
  .seq (move 3 9) (.seq (copyVia 4 9 3) (.seq (pushList 9 [false, false]) (.seq (move 4 8)
    (.seq (move 9 4) (.seq (pushList 3 [false, false]) (.seq (copyVia 8 3 9)
    (.seq (pushList 3 ([false, false] ++ ic zero)) (.seq (copyVia 8 3 9) (drain 8)))))))))

theorem osp_ex_setup (h : List SatSym) (as : List (List SatSym)) :
    ExecLe osp_setup (jsp_st [] (enc as) (rv h) [])
      (.norm (sv_st [] (enc [h, zero :: h]) (enc (as ++ [h])) [] [] false))
      (6 * (enc as).length + 60 * h.length + 80) := by
  set C := h.flatMap ic
  have hC : (rv h).reverse = C := by simp [rv, C]
  have hCl : (rv h).length = C.length := by simp [rv, C]
  have s1 := osp_ex_mv (a := 3) (b := 9) (by decide) (jsp_st [] (enc as) (rv h) [])
    (osp_st [] (rv h) [] (enc as).reverse) (by osp_stx)
  have s2 := osp_ex_cp (a := 4) (b := 9) (t := 3) (by decide) (by decide) (by decide)
    (osp_st [] (rv h) [] (enc as).reverse) (osp_st [] (rv h) [] (rv h ++ (enc as).reverse))
    rfl (by osp_stx)
  have s3 := osp_ex_push 9 [false, false] (osp_st [] (rv h) [] (rv h ++ (enc as).reverse))
    (osp_st [] (rv h) [] ([false, false] ++ (rv h ++ (enc as).reverse))) (by osp_stx)
  have s4 := osp_ex_mv (a := 4) (b := 8) (by decide)
    (osp_st [] (rv h) [] ([false, false] ++ (rv h ++ (enc as).reverse)))
    (osp_st [] [] C ([false, false] ++ (rv h ++ (enc as).reverse))) (by osp_stx)
  have e5 : ([false, false] ++ (rv h ++ (enc as).reverse)).reverse = enc (as ++ [h]) := by
    simp [rv, enc, List.flatMap_append, osp_ic_sep]
  have s5 := osp_ex_mv (a := 9) (b := 4) (by decide)
    (osp_st [] [] C ([false, false] ++ (rv h ++ (enc as).reverse)))
    (osp_st [] (enc (as ++ [h])) C []) (by rw [← e5]; osp_stx)
  have s6 := osp_ex_push 3 [false, false] (osp_st [] (enc (as ++ [h])) C [])
    (osp_st [false, false] (enc (as ++ [h])) C []) (by osp_stx)
  have s7 := osp_ex_cp (a := 8) (b := 3) (t := 9) (by decide) (by decide) (by decide)
    (osp_st [false, false] (enc (as ++ [h])) C [])
    (osp_st (C ++ [false, false]) (enc (as ++ [h])) C []) rfl (by osp_stx)
  have s8 := osp_ex_push 3 ([false, false] ++ ic zero)
    (osp_st (C ++ [false, false]) (enc (as ++ [h])) C [])
    (osp_st ([false, false] ++ ic zero ++ (C ++ [false, false])) (enc (as ++ [h])) C [])
    (by osp_stx)
  have e9 : C ++ ([false, false] ++ ic zero ++ (C ++ [false, false])) = enc [h, zero :: h] := by
    simp [enc, C, osp_ic_sep]
  have s9 := osp_ex_cp (a := 8) (b := 3) (t := 9) (by decide) (by decide) (by decide)
    (osp_st ([false, false] ++ ic zero ++ (C ++ [false, false])) (enc (as ++ [h])) C [])
    (osp_st (enc [h, zero :: h]) (enc (as ++ [h])) C []) rfl (by rw [← e9]; osp_stx)
  have s10 := osp_ex_dr 8 (osp_st (enc [h, zero :: h]) (enc (as ++ [h])) C [])
    (sv_st [] (enc [h, zero :: h]) (enc (as ++ [h])) [] [] false) (by osp_stx)
  refine (s1.seq_norm (s2.seq_norm (s3.seq_norm (s4.seq_norm (s5.seq_norm (s6.seq_norm
    (s7.seq_norm (s8.seq_norm (s9.seq_norm s10))))))))).cast rfl ?_
  have hCh : C.length = 2 * h.length := by simp only [C, length_flatMap_ic]
  simp only [jsp_st_3, osp_st, List.length_append,
    List.length_cons, List.length_nil, if_true, ic]
  simp
  omega

/-! ## The whole program -/

def osp_main : Cmd :=
  .seq (move 4 3) (.seq jsp_frLoop (.seq osp_setup (.seq pp_loop (.seq (drain 0)
    (.seq (pp_emL [zero, zero, zero, sep]) (.seq (pp_pr 5) (.seq (pp_emL [sep])
    (.seq (move 4 9) (.seq (move 9 3) osp_loop)))))))))

/-- The stage-2 program. -/
def osp_redCmd : Cmd :=
  .seq parseLoop (.seq (trimC 4) (.pop 4 .skip
    (.seq (.push 4 false) osp_main) (.seq (.push 4 true) osp_main)))

set_option maxHeartbeats 1600000 in
theorem osp_exec_redCmd (x : Str) : ∃ σ', ExecLe osp_redCmd (init [x]).stk (.norm σ')
    (64 * (x.length + 2) ^ 2) ∧ σ' 0 = ((osp_G (FunBridge.dec2 x)).flatMap ic).reverse := by
  set w := FunBridge.dec2 x
  have hwx : w.length ≤ x.length := FunBridge.length_dec2_le x
  have hLw : (trunc w).length ≤ w.length := length_trunc_le w
  have h0 : (init [x]).stk 0 = x := rfl
  have he : ∀ j, j ≠ 0 → (init [x]).stk j = [] := by
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [init]
  have p1 := ex_parseLoop x _ h0
  set σ1 := update (update (init [x]).stk 0 []) 4 ((w.flatMap ic).reverse ++ (init [x]).stk 4)
  have p2 := exec_trimC_word 4 w σ1 (by simp [σ1, he 4 (by decide)])
  set σ2 := update σ1 4 (((trunc w).flatMap ic).reverse)
  have hpre : ∀ (c : Cmd) (σ' : ℕ → Str) (T : ℕ), ExecLe c σ2 (.norm σ') T →
      ExecLe (.seq parseLoop (.seq (trimC 4) c)) (init [x]).stk (.norm σ')
        (2 * x.length + 3 + (4 * w.length + 6 + T)) :=
    fun c σ' T h => p1.seq_norm (p2.seq_norm h)
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have hsep := sep_not_mem_clauses w
  rcases hcw : clauses w with _ | ⟨t, as⟩
  · -- no rows
    have h4 : σ2 4 = [] := by simp [σ2, trunc, hcw]
    refine ⟨_, ((hpre _ _ _ (ExecLe.pop_nil h4 (ExecLe.skip _))).mono ?_), ?_⟩
    · have : 2 * x.length + 3 + (4 * w.length + 6 + (1 + 1)) ≤ 64 * (x.length + 2) ^ 2 := by
        nlinarith
      exact this
    · simp [osp_G, hcw, σ2, σ1]
  · rw [hcw] at hsum hsep
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    have hW : (σ2 4).length = 2 * (trunc w).length := by
      simp only [σ2, update_self, List.length_reverse, length_flatMap_ic]
    obtain ⟨b, s, hbs⟩ : ∃ b s, σ2 4 = b :: s := by
      rcases h : σ2 4 with _ | ⟨b, s⟩
      · rw [h] at hW; simp only [List.length_nil] at hW; omega
      · exact ⟨b, s, rfl⟩
    have ht : sep ∉ t := hsep t (by simp)
    have has : ∀ r ∈ as, sep ∉ r := fun r hr => hsep r (by simp [hr])
    -- the first row
    have m1 := exec_move (a := 4) (b := 3) (by decide) _ σ2 rfl
    have hσ : update (update σ2 4 []) 3 ((σ2 4).reverse ++ σ2 3) =
        jsp_st [] (enc (t :: as)) (rv []) [] := by
      funext j
      simp only [σ2, σ1, jsp_st, update_apply, enc, trunc, hcw, rv_nil]
      split_ifs <;> simp_all
    rw [hσ, enc_cons] at m1
    have m2 := jsp_ex_fr [] (enc as) t [] ht
    simp only [List.nil_append] at m2
    have m3 := osp_ex_setup t as
    set R := as ++ [t]
    have m4 := pp_ex_rows (T := enc R) (2 * x.length + 3) [t, zero :: t] [] []
      (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> simp [ht])
      (by simp; omega)
    set S := accRows [] [t, zero :: t]
    set E1 := [] ++ [t, zero :: t].flatMap (· ++ [sep])
    have m5 := osp_ex_dr 0 (sv_st (rv E1) [] (enc R) S [] false) (sv_st (rv []) [] (enc R) S [] false)
      (by rw [sv_u0]; rfl)
    have m6 := pp_ex_emL (Q := []) (T := enc R) (A := S) (S := []) (c := false)
      [zero, zero, zero, sep] []
    have m7 := pp_ex_pr (k := 5) (by decide) S
      (sv_st (rv ([] ++ [zero, zero, zero, sep])) [] (enc R) S [] false)
      ([] ++ [zero, zero, zero, sep]) rfl rfl
    set E2 := [] ++ [zero, zero, zero, sep] ++ toRow S
    have e7 : update (update (sv_st (rv ([] ++ [zero, zero, zero, sep])) [] (enc R) S [] false)
        5 []) 0 (rv E2) = sv_st (rv E2) [] (enc R) [] [] false := by
      funext j; simp only [sv_st, update_apply, CookLevin.fl]
      split_ifs <;> simp_all
    rw [e7] at m7
    have m8 := pp_ex_emL (Q := []) (T := enc R) (A := []) (S := []) (c := false) [sep] E2
    set E3 := E2 ++ [sep]
    have m9 := osp_ex_mv (a := 4) (b := 9) (by decide) (sv_st (rv E3) [] (enc R) [] [] false)
      (update (jsp_st (rv E3) [] [] []) 9 (enc R).reverse) (by osp_stx)
    have m10 := osp_ex_mv (a := 9) (b := 3) (by decide)
      (update (jsp_st (rv E3) [] [] []) 9 (enc R).reverse) (jsp_st (rv E3) (enc R) [] [])
      (by osp_stx)
    have m11 := osp_ex_rows [] R E3 (by
      intro r hr; simp only [R, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact has r hr
      · exact ht)
    have hmain := (ExecLe.of m1).seq_norm (m2.seq_norm (m3.seq_norm (m4.seq_norm
      (m5.seq_norm (m6.seq_norm (m7.seq_norm (m8.seq_norm (m9.seq_norm (m10.seq_norm
      m11)))))))))
    have hp : ExecLe (.push 4 b) (update σ2 4 s) (.norm σ2) 1 :=
      (ExecLe.push 4 b _).cast (by rw [update_idem, update_self, ← hbs, update_eq_self]) le_rfl
    have hbr := (show ExecLe (if b then .seq (.push 4 true) osp_main
        else .seq (.push 4 false) osp_main) (update σ2 4 s) (.norm _) _ by
      have e : (if b then Cmd.seq (.push 4 true) osp_main else .seq (.push 4 false) osp_main) =
          .seq (.push 4 b) osp_main := by cases b <;> rfl
      rw [e]; exact hp.seq_norm hmain)
    refine ⟨_, (hpre _ _ _ (ExecLe.pop_cons hbs hbr)).mono ?_, ?_⟩
    · rw [pp_Trows_eq, osp_Trows_eq]
      have hS := pp_accRows_length [] [t, zero :: t]
      have hEas : (enc as).length = 2 * ((as.map List.length).sum + as.length) := by
        simp only [enc, length_flatMap_ic, ← sum_length_le]
      have hER : (enc R).length = 2 * ((as.map List.length).sum + as.length + t.length + 1) := by
        simp only [enc, length_flatMap_ic, ← sum_length_le, R, List.map_append, List.sum_append,
          List.length_append]
        simp; ring
      have hE1 : (rv E1).length = 2 * (2 * t.length + 3) := by
        simp only [E1, rv, List.length_reverse, length_flatMap_ic]; simp; ring
      have hE2 : (rv ([] ++ [zero, zero, zero, sep])).length = 8 := by
        simp only [rv, List.length_reverse, length_flatMap_ic]; rfl
      have hE3 : (update (jsp_st (rv E3) [] [] []) 9 (enc R).reverse 9).length = (enc R).length := by
        simp
      simp only [sv_st_0, sv_st_4, hE3, hW, hEas, hER, hE1] at hS ⊢
      simp only [R, List.length_nil, List.length_cons, List.map_append,
        List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.length_append] at hS ⊢
      have hx : (as.map List.length).sum + as.length + t.length + 1 ≤ x.length := by omega
      set q := (as.map List.length).sum
      set n := x.length
      nlinarith
    · simp only [jsp_st_0]
      congr 2
      simp [osp_G, hcw, E3, E2, S, R]

theorem osp_G_computable : Nonempty (Turing.TM2ComputableInPolyTime
    (Millennium.fin_encoding_string SatSym).encode (Millennium.fin_encoding_string SatSym).encode
    osp_G) :=
  FunBridge.computable_of_cmd_code (Millennium.fin_encoding_string SatSym) ic
    osp_redCmd 0 8 (fun x => osp_G (FunBridge.dec2 x))
    (fun x => by
      obtain ⟨σ', h1, h2⟩ := osp_exec_redCmd x
      exact ⟨σ', h1.mono (swp_T_le _), h2⟩)
    osp_G (fun t => (congrArg osp_G (FunBridge.dec2_flatMap_ic t)).symm)

theorem osp_OSI_eq (w : List SatSym) : OSI w = osp_G (swp_H w) := by
  simp only [osp_G, swp_clauses_H, osp_trip_eq]
  simp [OSI, dRow, List.flatMap_append]

/-- **PARTITION ≤ₚ OPEN-SHOP SCHEDULING** (official polynomial-time many-one reducibility),
given the correctness of the reduction instance `OSI`. -/
theorem part_le_os_of (h : ∀ w, PartLang w ↔ OSLang (OSI w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) PartLang OSLang := by
  obtain ⟨hH⟩ := swp_H_computable
  obtain ⟨hG⟩ := osp_G_computable
  have e : osp_G ∘ swp_H = OSI := funext fun w => (osp_OSI_eq w).symm
  exact ⟨osp_G ∘ swp_H, Pnp.TM2Comp.comp hH hG, fun w => by rw [e]; exact h w⟩

end Pnp.Karp.OpenShop
