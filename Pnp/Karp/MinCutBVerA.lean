import Pnp.Karp.MinCutBVer

/-!
# MINIMUM CUT INTO BOUNDED SETS ∈ NP: the header and the whole verifier

* `mbv_rd act`: read one unary row, running `act` for every symbol (halt `false` if there is no
  row left);
* `mbv_hdr`: read `K`, `B`, `s + 1`, `t + 1`, start the first row and run the main loop;
* `mbv_exec_ver`: the whole verifier halts with `mbv_vres (dec z).1 (dec z).2` within
  `mbv_Tver |z| ≤ tb 8 |z|` steps.
-/

namespace Pnp.Karp.MinCutB

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.MaxCut Pnp.Karp.SubIso

/-! ## Reading a unary row -/

def mbv_rdB (act : Cmd) : Cmd :=
  .pop 3 (.halt false) (.pop 3 (.halt false) .brk act) (.pop 3 (.halt false) act act)

def mbv_rd (act : Cmd) : Cmd := .loop (mbv_rdB act)

section Rd

variable (act : Cmd) (a : ℕ) (P : ℕ → Str → ℕ → Str) (h3 : ∀ m Q, P m Q 3 = Q)
  (hu : ∀ m Q Q', update (P m Q) 3 Q' = P m Q')
  (hact : ∀ m Q, ExecLe act (P m Q) (.norm (P (m + 1) Q)) a)

include h3 hu hact in
theorem mbv_ex_rd (Q' : Str) : ∀ (kr : List SatSym) (m : ℕ), sep ∉ kr →
    ExecLe (mbv_rd act) (P m (kr.flatMap ic ++ false :: false :: Q'))
      (.norm (P (m + kr.length) Q')) ((a + 2) * kr.length + 3)
  | [], m, _ => by
    have hb : ExecLe (mbv_rdB act) (P m (false :: false :: Q')) (.brk (P m Q')) 3 := by
      refine ExecLe.pop_cons (b := false) (s := false :: Q') (h3 _ _) ?_
      rw [hu]
      exact ExecLe.pop_cons (b := false) (s := Q') (h3 _ _) (by rw [hu]; exact ExecLe.brk _)
    exact (ExecLe.loop_brk hb).cast (by simp) (by simp)
  | x :: kr, m, hr => by
    have hs : x ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    have ih := mbv_ex_rd Q' kr (m + 1) (fun e => hr (List.mem_cons_of_mem _ e))
    set Q := kr.flatMap ic ++ false :: false :: Q'
    have hb : ExecLe (mbv_rdB act) (P m (ic x ++ Q)) (.norm (P (m + 1) Q)) (a + 2) := by
      cases x with
      | sep => exact absurd rfl hs
      | zero =>
        refine ExecLe.pop_cons (b := false) (s := true :: Q) (by rw [h3]; rfl) ?_
        rw [hu]
        exact ExecLe.pop_cons (b := true) (s := Q) (h3 _ _) (by rw [hu]; exact hact m Q)
      | pos =>
        refine ExecLe.pop_cons (b := true) (s := false :: Q) (by rw [h3]; rfl) ?_
        rw [hu]
        exact ExecLe.pop_cons (b := false) (s := Q) (h3 _ _) (by rw [hu]; exact hact m Q)
      | neg =>
        refine ExecLe.pop_cons (b := true) (s := true :: Q) (by rw [h3]; rfl) ?_
        rw [hu]
        exact ExecLe.pop_cons (b := true) (s := Q) (h3 _ _) (by rw [hu]; exact hact m Q)
    simp only [List.flatMap_cons, List.append_assoc]
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp only [List.length_cons, Nat.mul_succ]; omega)
    rw [List.length_cons, Nat.add_comm kr.length 1, Nat.add_assoc]

include h3 in
theorem mbv_ex_rd_nil (m : ℕ) : ExecLe (mbv_rd act) (P m []) (.halt false) 2 :=
  ExecLe.loop_halt (ExecLe.pop_nil (h3 m []) (ExecLe.halt false _))

end Rd

section Push
variable {R Q Dn Y : Str} {K c : ℕ} {b : Bool} {s t p q : ℕ}

theorem mbv_push4 : ExecLe (.push 4 true) (mbv_st R Q Dn Y K c b s t p q)
    (.norm (mbv_st R Q Dn Y (K + 1) c b s t p q)) 1 :=
  (ExecLe.push 4 true _).cast (by
    rw [show (true :: mbv_st R Q Dn Y K c b s t p q 4) = List.replicate (K + 1) true from rfl,
      mbv_u4]) le_rfl
theorem mbv_push11 : ExecLe (.push 11 true) (mbv_st R Q Dn Y K c b s t p q)
    (.norm (mbv_st R Q Dn Y K c b (s + 1) t p q)) 1 :=
  (ExecLe.push 11 true _).cast (by
    rw [show (true :: mbv_st R Q Dn Y K c b s t p q 11) = List.replicate (s + 1) true from rfl,
      mbv_u11]) le_rfl
theorem mbv_push12 : ExecLe (.push 12 true) (mbv_st R Q Dn Y K c b s t p q)
    (.norm (mbv_st R Q Dn Y K c b s (t + 1) p q)) 1 :=
  (ExecLe.push 12 true _).cast (by
    rw [show (true :: mbv_st R Q Dn Y K c b s t p q 12) = List.replicate (t + 1) true from rfl,
      mbv_u12]) le_rfl
theorem mbv_push13 : ExecLe (.push 13 true) (mbv_st R Q Dn Y K c b s t p q)
    (.norm (mbv_st R Q Dn Y K c b s t (p + 1) q)) 1 :=
  (ExecLe.push 13 true _).cast (by
    rw [show (true :: mbv_st R Q Dn Y K c b s t p q 13) = List.replicate (p + 1) true from rfl,
      mbv_u13]) le_rfl
theorem mbv_push14 : ExecLe (.push 14 true) (mbv_st R Q Dn Y K c b s t p q)
    (.norm (mbv_st R Q Dn Y K c b s t p (q + 1))) 1 :=
  (ExecLe.push 14 true _).cast (by
    rw [show (true :: mbv_st R Q Dn Y K c b s t p q 14) = List.replicate (q + 1) true from rfl,
      mbv_u14]) le_rfl

end Push

theorem mbv_st_init (R Q Dn Y : Str) (K c : ℕ) (b : Bool) :
    st1 R Q Dn Y K c b = mbv_st R Q Dn Y K c b 0 0 0 0 := by
  funext j
  simp only [mbv_st, siv_gl, mbv_ex, st1, List.replicate_zero]
  split_ifs <;> first | rfl | omega

/-! ## The header and the main phase -/

def mbv_hdr : Cmd :=
  .seq (mbv_rd (.push 4 true)) (.seq (mbv_rd (.seq (.push 13 true) (.push 14 true)))
    (.seq (.push 11 true) (.seq (mbv_rd (.push 11 true)) (.seq (.push 12 true)
      (.seq (mbv_rd (.push 12 true)) (.seq mcv_srM mbv_mainLoop))))))

theorem mbv_Trows_eq (N : ℕ) : ∀ rows : List (List SatSym),
    mbv_Trows N rows = 6 * (rows.map List.length).sum + rows.length * (7 * N + 40) + 7 * N + 20
  | [] => by simp [mbv_Trows]
  | r :: rows => by simp only [mbv_Trows, mbv_Trows_eq N rows, List.map_cons, List.sum_cons,
      List.length_cons]; ring

/-- Cost of the header and the main phase. -/
def mbv_Thdr (N : ℕ) : ℕ := 4 * N + 22 + (6 * N + N * (7 * N + 40) + 7 * N + 20)

theorem mbv_ex_hdr (y : Str) (N : ℕ) (cl : List (List SatSym)) (hsep : ∀ r ∈ cl, sep ∉ r)
    (hN : (cl.map List.length).sum + cl.length ≤ N) :
    ExecLe mbv_hdr (mbv_st y (enc cl) [] [] 0 0 false 0 0 0 0) (.halt (mbv_vc cl y))
      (mbv_Thdr N) := by
  have hT : 2 ≤ mbv_Thdr N := by unfold mbv_Thdr; omega
  -- the four readers
  have R1 := mbv_ex_rd (.push 4 true) 1 (fun m Q => mbv_st y Q [] [] m 0 false 0 0 0 0)
    (fun _ _ => rfl) (fun _ _ _ => mbv_u3 _) (fun _ _ => mbv_push4)
  have N1 := mbv_ex_rd_nil (.push 4 true) (fun m Q => mbv_st y Q [] [] m 0 false 0 0 0 0)
    (fun _ _ => rfl)
  rcases cl with _ | ⟨kr, cl⟩
  · exact (ExecLe.seq_halt (N1 0)).cast rfl hT
  have hs1 := hsep kr (by simp)
  have h1 := R1 (enc cl) kr 0 hs1
  rw [← enc_cons] at h1
  set K := 0 + kr.length
  have R2 := mbv_ex_rd (.seq (.push 13 true) (.push 14 true)) 2
    (fun m Q => mbv_st y Q [] [] K 0 false 0 0 m m)
    (fun _ _ => rfl) (fun _ _ _ => mbv_u3 _) (fun _ _ => mbv_push13.seq_norm mbv_push14)
  have N2 := mbv_ex_rd_nil (.seq (.push 13 true) (.push 14 true))
    (fun m Q => mbv_st y Q [] [] K 0 false 0 0 m m) (fun _ _ => rfl)
  simp only [List.map_cons, List.sum_cons, List.length_cons] at hN
  rcases cl with _ | ⟨br, cl⟩
  · simp at hN
    exact (h1.seq_norm (ExecLe.seq_halt (N2 0))).cast rfl (by unfold mbv_Thdr; nlinarith)
  have h2 := R2 (enc cl) br 0 (hsep br (by simp))
  rw [← enc_cons] at h2
  set B := 0 + br.length
  have R3 := mbv_ex_rd (.push 11 true) 1 (fun m Q => mbv_st y Q [] [] K 0 false m 0 B B)
    (fun _ _ => rfl) (fun _ _ _ => mbv_u3 _) (fun _ _ => mbv_push11)
  have N3 := mbv_ex_rd_nil (.push 11 true) (fun m Q => mbv_st y Q [] [] K 0 false m 0 B B)
    (fun _ _ => rfl)
  have p3 : ExecLe (.push 11 true) (mbv_st y (enc cl) [] [] K 0 false 0 0 B B)
      (.norm (mbv_st y (enc cl) [] [] K 0 false 1 0 B B)) 1 := mbv_push11
  simp only [List.map_cons, List.sum_cons, List.length_cons] at hN
  rcases cl with _ | ⟨sr, cl⟩
  · simp at hN
    exact (h1.seq_norm (h2.seq_norm (p3.seq_norm (ExecLe.seq_halt (N3 1))))).cast rfl
      (by unfold mbv_Thdr; nlinarith)
  have h3 := R3 (enc cl) sr 1 (hsep sr (by simp))
  rw [← enc_cons] at h3
  set S := 1 + sr.length
  have R4 := mbv_ex_rd (.push 12 true) 1 (fun m Q => mbv_st y Q [] [] K 0 false S m B B)
    (fun _ _ => rfl) (fun _ _ _ => mbv_u3 _) (fun _ _ => mbv_push12)
  have N4 := mbv_ex_rd_nil (.push 12 true) (fun m Q => mbv_st y Q [] [] K 0 false S m B B)
    (fun _ _ => rfl)
  have p4 : ExecLe (.push 12 true) (mbv_st y (enc cl) [] [] K 0 false S 0 B B)
      (.norm (mbv_st y (enc cl) [] [] K 0 false S 1 B B)) 1 := mbv_push12
  simp only [List.map_cons, List.sum_cons, List.length_cons] at hN
  rcases cl with _ | ⟨tr, rows⟩
  · simp at hN
    exact (h1.seq_norm (h2.seq_norm (p3.seq_norm (h3.seq_norm (p4.seq_norm
      (ExecLe.seq_halt (N4 1))))))).cast rfl (by unfold mbv_Thdr; nlinarith)
  have h4 := R4 (enc rows) tr 1 (hsep tr (by simp))
  rw [← enc_cons] at h4
  set T := 1 + tr.length
  simp only [List.map_cons, List.sum_cons, List.length_cons] at hN
  have hS := mbv_liftN mbv_ok_srM (mbv_ex S T B B) (mcv_ex_srM y [] (enc rows) K 0)
  have hR := mbv_ex_rows (K := K) N (by omega) rows y [] 0 S T B B
    (fun r hr => hsep r (by simp [hr])) (by simp; omega) (by omega)
  refine (h1.seq_norm (h2.seq_norm (p3.seq_norm (h3.seq_norm (p4.seq_norm
    (h4.seq_norm (hS.seq_norm hR))))))).cast ?_ ?_
  · simp only [mbv_vc, K, B, S, T, Nat.zero_add]
    rw [Nat.add_comm 1, Nat.add_comm 1]
  · rw [mbv_Trows_eq]
    unfold mbv_Thdr
    have h1 : rows.length * (7 * N + 40) ≤ N * (7 * N + 40) :=
      Nat.mul_le_mul_right _ (by omega)
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add]
    nlinarith

/-! ## The whole verifier -/

def mbv_ver : Cmd := .seq phaseA (.seq (trimC 2) (.seq (move 2 3) mbv_hdr))

/-- Time bound of the verifier. -/
def mbv_Tver (n : ℕ) : ℕ := (3 * n + 4) + (4 * n + 6) + (4 * n + 2) + mbv_Thdr n

theorem mbv_exec_ver (z : Str) :
    ExecLe mbv_ver (init [z]).stk (.halt (mbv_vres (dec z).1 (dec z).2)) (mbv_Tver z.length) := by
  have hl := dec_length z
  set w := (dec z).1
  set y := (dec z).2
  have h0 : (init [z]).stk 0 = z := rfl
  have he : ∀ j, j ≠ 0 → (init [z]).stk j = [] := by
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [init]
  have hA := exec_phaseA z (init [z]).stk h0
  set σ₁ := update (update (init [z]).stk 0 y) 2 ((w.flatMap ic).reverse ++ (init [z]).stk 2)
  have hT := exec_trimC_word 2 w σ₁ (by simp [σ₁, he 2 (by decide)])
  set σ₂ := update σ₁ 2 (((trunc w).flatMap ic).reverse)
  have hM := exec_move (a := 2) (b := 3) (by decide) _ σ₂ rfl
  have hσ : update (update σ₂ 2 []) 3 ((σ₂ 2).reverse ++ σ₂ 3) =
      st1 y (enc (clauses w)) [] [] 0 0 false := by
    funext j
    simp only [σ₂, σ₁, st1, update_apply, enc, trunc, CookLevin.fl]
    split_ifs <;> simp_all
  rw [hσ, mbv_st_init] at hM
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  have hH := mbv_ex_hdr y z.length (clauses w) (sep_not_mem_clauses w) (by omega)
  refine (hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm hH))).cast rfl ?_
  simp only [htl, mbv_Tver]; omega

theorem mbv_Tver_le (n : ℕ) : mbv_Tver n ≤ tb 8 n := by
  unfold mbv_Tver mbv_Thdr tb
  have hm : 2 ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  norm_num at hm
  have e : (n + 2) ^ 8 = (n + 2) ^ 2 * (n + 2) ^ 2 * (n + 2) ^ 2 * (n + 2) ^ 2 := by ring
  have h16 : 16 ≤ (n + 2) ^ 2 * (n + 2) ^ 2 := by nlinarith
  have : 64 * (n + 2) ^ 2 ≤ (n + 2) ^ 2 * (n + 2) ^ 2 * (n + 2) ^ 2 * (n + 2) ^ 2 := by
    have : 64 ≤ (n + 2) ^ 2 * (n + 2) ^ 2 * (n + 2) ^ 2 := by nlinarith
    nlinarith
  nlinarith

end Pnp.Karp.MinCutB
