import Pnp.Karp.PreSchedVerC

/-!
# PREEMPTIVE SCHEDULING ∈ NP: the verifier program, part D (the whole verifier)

`psv_ver`: `phaseA`, `trimC 2`, `move 2 3`, read `m` (stack `15`) and `D` (stack `17`), save
the code of the task rows on `10`, build the blocks of the lengths (`psv_iL`, then
`move 12 11`), the passes `psv_mL` and the final test `psv_fL`.
-/

namespace Pnp.Karp.PreSched

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.POKnap

def psv_ver : Cmd :=
  .seq phaseA (.seq (trimC 2) (.seq (move 2 3) (.seq (pkv_cnR 15) (.seq (pkv_cnR 17)
    (.seq (copyVia 3 10 8) (.seq psv_iL (.seq (move 12 11) (.seq psv_mL
      (.seq psv_fL (.halt true))))))))))

/-! ## Facts on pairs and passes -/

theorem psv_pairs_mem : ∀ (L : List (List SatSym)) (t : List SatSym × List SatSym),
    t ∈ psv_pairs L → t.1 ∈ L ∧ t.2 ∈ L
  | [], t, h => by simp [psv_pairs] at h
  | [_], t, h => by simp [psv_pairs] at h
  | a :: b :: l, t, h => by
    simp only [psv_pairs, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · have := psv_pairs_mem l t h; simp [this]

theorem psv_pairs_len : ∀ L : List (List SatSym), 2 * (psv_pairs L).length ≤ L.length
  | [] => by simp [psv_pairs]
  | [_] => by simp [psv_pairs]
  | a :: b :: l => by have := psv_pairs_len l; simp [psv_pairs]; omega

theorem psv_blks_pairs : ∀ L : List (List SatSym),
    (psv_blks ((psv_pairs L).map fun t => t.2.length)).length ≤ (L.map List.length).sum + L.length
  | [] => by simp [psv_pairs, psv_blks]
  | [_] => by simp [psv_pairs, psv_blks]
  | a :: b :: l => by
    have := psv_blks_pairs l
    simp only [psv_pairs, List.map_cons, psv_blks_cons, List.length_append,
      List.length_replicate, List.length_cons, List.sum_cons] at this ⊢
    omega

theorem psv_mainO_inv (M m : ℕ) (T : List (List SatSym × List SatSym)) :
    ∀ (d : ℕ) (R : Str) (cs ns : List ℕ) (R' : Str), psv_inv M T cs →
    psv_mainO m T d R cs = some (ns, R') → psv_inv M T ns
  | 0, R, cs, ns, R', hi, h => by
    simp only [psv_mainO, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h; exact hi
  | d + 1, R, cs, ns, R', hi, h => by
    simp only [psv_mainO] at h
    rcases hp : psv_pass (psv_dv cs) T cs R m with _ | ⟨ns', R'', k'⟩
    · rw [hp] at h; simp at h
    · rw [hp] at h
      exact psv_mainO_inv M m T d R'' ns' ns R' (psv_inv_pass M T _ cs R m ns' R'' k' hi hp) h

/-! ## The whole verifier -/

theorem psv_st_init (y Q : Str) : psv_st y Q [] [] [] [] [] 0 0 0 =
    fun j => if j = 0 then y else if j = 3 then Q else [] := by
  funext j; simp only [psv_st]; split_ifs <;> rfl

/-- Time bound of the verifier. -/
def psv_Tver (n : ℕ) : ℕ := 100 * (n + 2) ^ 3

theorem psv_exec_ver (z : Str) :
    ExecLe psv_ver (init [z]).stk (.halt (psv_vres (dec z).1 (dec z).2)) (psv_Tver z.length) := by
  have hl := dec_length z
  set w := (dec z).1
  set y := (dec z).2
  have he : ∀ j, j ≠ 0 → (init [z]).stk j = [] := by
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [init]
  have hA := exec_phaseA z (init [z]).stk rfl
  set σ₁ := update (update (init [z]).stk 0 y) 2 ((w.flatMap ic).reverse ++ (init [z]).stk 2)
  have hT := exec_trimC_word 2 w σ₁ (by simp [σ₁, he 2 (by decide)])
  set σ₂ := update σ₁ 2 (((trunc w).flatMap ic).reverse)
  have hM := exec_move (a := 2) (b := 3) (by decide) _ σ₂ rfl
  have hσ : update (update σ₂ 2 []) 3 ((σ₂ 2).reverse ++ σ₂ 3) =
      psv_st y (enc (clauses w)) [] [] [] [] [] 0 0 0 := by
    rw [psv_st_init]
    funext j
    simp only [σ₂, σ₁, update_apply, enc, trunc]
    by_cases h3 : j = 3
    · subst h3; simp [he 3 (by decide)]
    · by_cases h2 : j = 2
      · subst h2; simp
      · by_cases h0 : j = 0
        · subst h0; simp
        · simp [h0, h2, h3, he j h0]
  rw [hσ] at hM
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hcl := length_clauses_le w
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have hpre : ∀ (c : Cmd) (r : Res) (T : ℕ),
      ExecLe c (psv_st y (enc (clauses w)) [] [] [] [] [] 0 0 0) r T →
      ExecLe (.seq phaseA (.seq (trimC 2) (.seq (move 2 3) c))) (init [z]).stk r
        (3 * z.length + 4 + (4 * w.length + 6 + (2 * (σ₂ 2).length + 2 + T))) :=
    fun c r T h => hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm h))
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  have hsep := sep_not_mem_clauses w
  have hTv : psv_Tver z.length = 100 * (z.length + 2) ^ 3 := rfl
  have hrowM : ∀ r ∈ clauses w, r.length ≤ z.length := by
    intro r hr
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hr)
    omega
  have hz1 : z.length + 2 ≤ (z.length + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
  unfold psv_vres psv_ver
  rcases hcw : clauses w with _ | ⟨mv, _ | ⟨dv, rest⟩⟩
  · rw [hcw] at hpre
    have hf : ExecLe (.seq (pkv_cnR 15) (.seq (pkv_cnR 17) (.seq (copyVia 3 10 8) (.seq psv_iL
        (.seq (move 12 11) (.seq psv_mL (.seq psv_fL (.halt true))))))))
        (psv_st y (enc []) [] [] [] [] [] 0 0 0) (.halt false) 2 :=
      ExecLe.seq_halt (ExecLe.loop_halt ((ExecLe.pop_nil (by simp [psv_st, enc])
        (ExecLe.halt false _)).cast rfl le_rfl))
    refine (hpre _ _ _ hf).cast rfl ?_
    rw [htl, hTv]; nlinarith
  · rw [hcw] at hpre hsum hsep
    have hb := pkv_ex_cnR (k := 15) (by decide) mv (psv_st y (enc [mv]) [] [] [] [] [] 0 0 0)
      (enc []) (hsep mv (by simp)) psv_e3
    rw [psv_s15, psv_u3, List.replicate_zero, List.append_nil, psv_u15] at hb
    have hf : ExecLe (.seq (pkv_cnR 15) (.seq (pkv_cnR 17) (.seq (copyVia 3 10 8) (.seq psv_iL
        (.seq (move 12 11) (.seq psv_mL (.seq psv_fL (.halt true))))))))
        (psv_st y (enc [mv]) [] [] [] [] [] 0 0 0) (.halt false) (3 * mv.length + 3 + 2) :=
      hb.seq_norm (ExecLe.seq_halt (ExecLe.loop_halt ((ExecLe.pop_nil (by simp [psv_st, enc])
        (ExecLe.halt false _)).cast rfl le_rfl)))
    refine (hpre _ _ _ hf).cast rfl ?_
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_nil] at hsum
    rw [htl, hTv]; nlinarith
  · rw [hcw] at hpre hsum hsep hcl hrowM
    obtain ⟨M, hMdef⟩ : ∃ M, M = z.length := ⟨_, rfl⟩
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum hcl
    have hrs : ∀ r ∈ rest, sep ∉ r ∧ r.length ≤ M :=
      fun r hr => ⟨hsep r (by simp [hr]), by have := hrowM r (by simp [hr]); omega⟩
    have hb := pkv_ex_cnR (k := 15) (by decide) mv
      (psv_st y (enc (mv :: dv :: rest)) [] [] [] [] [] 0 0 0) (enc (dv :: rest))
      (hsep mv (by simp)) psv_e3
    rw [psv_s15, psv_u3, List.replicate_zero, List.append_nil, psv_u15] at hb
    have hd := pkv_ex_cnR (k := 17) (by decide) dv
      (psv_st y (enc (dv :: rest)) [] [] [] [] [] 0 mv.length 0) (enc rest)
      (hsep dv (by simp)) psv_e3
    rw [psv_s17, psv_u3, List.replicate_zero, List.append_nil, psv_u17] at hd
    have hc := exec_copyVia (a := 3) (b := 10) (t := 8) (by decide) (by decide) (by decide)
      (psv_st y (enc rest) [] [] [] [] [] 0 mv.length dv.length) rfl
    rw [psv_s3, psv_s10, List.append_nil, psv_u10] at hc
    have hi := psv_ex_iL M (R := y) (Qm := enc rest) (m := mv.length) (d := dv.length) rest []
      hrs
    rw [List.append_nil] at hi
    set cs0 := (psv_pairs rest).map fun t => t.2.length
    have hmv := exec_move (a := 12) (b := 11) (by decide) _
      (psv_st y [] [] (enc rest) [] (psv_blks cs0).reverse [] 0 mv.length dv.length) rfl
    rw [psv_s12, psv_s11, psv_u12, psv_u11, List.reverse_reverse, List.append_nil] at hmv
    set T := psv_pairs rest
    have hQe : enc rest = enc (psv_flat T ++ psv_odd rest) := by rw [psv_flat_odd]
    have hencl : (enc rest).length = 2 * ((rest.map List.length).sum + rest.length) := by
      rw [enc, length_flatMap_ic, ← sum_length_le]
    have hTr : ∀ t ∈ T, sep ∉ t.1 ∧ sep ∉ t.2 ∧ t.1.length ≤ M ∧ t.2.length ≤ M := by
      intro t ht
      obtain ⟨h1, h2⟩ := psv_pairs_mem rest t ht
      exact ⟨(hrs _ h1).1, (hrs _ h2).1, (hrs _ h1).2, (hrs _ h2).2⟩
    have hTl : 2 * T.length ≤ rest.length := psv_pairs_len rest
    have hbl : (psv_blks cs0).length ≤ (rest.map List.length).sum + rest.length :=
      psv_blks_pairs rest
    have hinv : psv_inv M T cs0 := by
      refine ⟨by simp [cs0, T], fun c hc => ?_, by omega⟩
      simp only [cs0, List.mem_map] at hc
      obtain ⟨t, ht, rfl⟩ := hc
      exact (hTr t ht).2.2.2
    have hmL := psv_ex_mL M T (psv_odd rest) mv.length hTr (by omega) (by rw [← hQe]; omega)
      (by omega) dv.length y cs0 hinv
    rw [← hQe] at hmL
    have hfin : ExecLe (.seq psv_mL (.seq psv_fL (.halt true)))
        (psv_st y [] [] (enc rest) (psv_blks cs0) [] [] 0 mv.length dv.length)
        (.halt (psv_fres (psv_mainO mv.length T dv.length y cs0)))
        (dv.length * (psv_Tp M + 1) + 2 + (2 * M + 3)) := by
      rcases ho : psv_mainO mv.length T dv.length y cs0 with _ | ⟨cs, R'⟩
      · rw [ho] at hmL
        exact (ExecLe.seq_halt hmL).cast rfl (by omega)
      · rw [ho] at hmL
        obtain ⟨-, -, hcsM⟩ := psv_mainO_inv M mv.length T dv.length y cs0 cs R' hinv ho
        have hf := psv_ex_fL cs (psv_st R' [] [] (enc rest) (psv_blks cs) [] [] 0 mv.length 0) rfl
        cases hall : cs.all (fun c => decide (c = 0))
        · rw [hall] at hf
          exact (hmL.seq_norm (ExecLe.seq_halt (hf.cast rfl le_rfl))).cast
            (by simp [psv_fres, hall]) (by omega)
        · rw [hall, if_pos rfl] at hf
          exact (hmL.seq_norm (hf.seq_norm (ExecLe.halt true _))).cast
            (by simp [psv_fres, hall]) (by omega)
    refine (hpre _ _ _ (hb.seq_norm (hd.seq_norm ((ExecLe.of hc).seq_norm (hi.seq_norm
      ((ExecLe.of hmv).seq_norm hfin)))))).cast rfl ?_
    rw [htl, hTv]
    have hTp : psv_Tp M = 30 * (M + 2) ^ 2 := rfl
    have hdM : dv.length * (psv_Tp M + 1) ≤ M * (30 * (M + 2) ^ 2 + 1) := by
      rw [hTp]; exact Nat.mul_le_mul_right _ (by omega)
    have hrM : rest.length * (3 * M + 6) ≤ M * (3 * M + 6) := Nat.mul_le_mul_right _ (by omega)
    have hM3 : M * (30 * (M + 2) ^ 2 + 1) ≤ 31 * (M + 2) ^ 3 := by
      have h1 := Nat.mul_le_mul_right ((M + 2) ^ 2) (show M ≤ M + 2 by omega)
      have h2 : (M + 2) ^ 3 = (M + 2) * (M + 2) ^ 2 := by ring
      nlinarith
    simp only [List.length_reverse] at *
    rw [← hMdef]
    have hM1 : M + 2 ≤ (M + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
    have hM2 : (M + 2) ^ 2 ≤ (M + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith

theorem psv_Tver_le (n : ℕ) : psv_Tver n ≤ tb 10 n := by
  unfold psv_Tver tb
  have hm : 2 ^ 7 ≤ (n + 2) ^ 7 := Nat.pow_le_pow_left (by omega) 7
  have e : (n + 2) ^ 10 = (n + 2) ^ 7 * (n + 2) ^ 3 := by ring
  rw [e]
  have : 100 ≤ (n + 2) ^ 7 := by norm_num at hm; omega
  exact Nat.mul_le_mul_right _ this

end Pnp.Karp.PreSched
