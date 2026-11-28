import Pnp.Karp.ThreePartUNP
import Pnp.Karp.NumDM

/-!
# Unary NUMERICAL 3DM ∈ NP: the verifier program, part A

Semantics (`ndv_go`, `ndv_vres`), the stack layout `ndv_st`, copying a row to any stack
(`ndv_cpL`) and the split of the items into the three classes (`ndv_sL`).

The certificate is read in passes, one per group; a pass consists of three sub-passes over the
still unassigned items of class `0`, `1`, `2` (`W`, `X`, `Y`), popping one certificate bit per
item (a set bit puts the item into the current group, as for BIN PACKING / 3-PARTITION); each
sub-pass may select at most one item, and the selected items must sum to `B`.
-/

namespace Pnp.Karp.NumDM

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.Knapsack Pnp.Karp.JobSeq Pnp.Karp.NAE Pnp.Karp.BinPacking
  Pnp.Karp.ThreePart Pnp.Karp.ThreePartU

/-! ## Semantics -/

/-- The number of rows selected by `R`. -/
def ndv_cnt : List (List SatSym) → Str → ℕ
  | [], _ => 0
  | _ :: rs, R => (if R.headD false then 1 else 0) + ndv_cnt rs R.tail

/-- Split a list into its entries at positions `0`, `1`, `2` mod `3`. -/
def ndv_spl {α : Type} : List α → List α × List α × List α
  | a :: b :: c :: rs => (a :: (ndv_spl rs).1, b :: (ndv_spl rs).2.1, c :: (ndv_spl rs).2.2)
  | [a, b] => ([a], [b], [])
  | [a] => ([a], [], [])
  | [] => ([], [], [])

/-- What the main loop computes (`c` the bound, `k` passes). -/
def ndv_go (c : ℕ) : ℕ → List (List SatSym) → List (List SatSym) → List (List SatSym) → Str →
    Bool
  | 0, W, X, Y, _ => W.isEmpty && (X.isEmpty && Y.isEmpty)
  | k + 1, W, X, Y, R =>
    decide (ndv_cnt W R ≤ 1) && (decide (ndv_cnt X (bpv_rest W R) ≤ 1) &&
      (decide (ndv_cnt Y (bpv_rest X (bpv_rest W R)) ≤ 1) &&
      (decide (tpuv_s Y (bpv_rest X (bpv_rest W R)) + (tpuv_s X (bpv_rest W R) + tpuv_s W R)
        = c) &&
      ndv_go c k (bpv_U W R) (bpv_U X (bpv_rest W R)) (bpv_U Y (bpv_rest X (bpv_rest W R)))
        (bpv_rest Y (bpv_rest X (bpv_rest W R))))))

/-- The answer of the verifier on `(w, y)`. -/
def ndv_vres (w : List SatSym) (y : Str) : Bool :=
  match (clauses w).reverse with
  | [] => false
  | Bv :: rr => decide (rr.reverse.length % 3 = 0) &&
      ndv_go Bv.length (rr.reverse.length / 3) (ndv_spl rr.reverse).1 (ndv_spl rr.reverse).2.1
        (ndv_spl rr.reverse).2.2 y

/-! ## Stack layout -/

/-- Stacks: as `bpv_st` (`0` certificate, `3` items, `4` bound, `5` accumulator, `10` marks,
`12` kept items), plus `6` the counter, `7`, `8`, `9`, `11` item lists. -/
def ndv_st (R Q C A K B N S7 S8 S9 S11 : Str) : ℕ → Str := fun j =>
  if j = 0 then R else if j = 3 then Q else if j = 4 then C else if j = 5 then A else
  if j = 10 then K else if j = 12 then B else if j = 6 then N else if j = 7 then S7 else
  if j = 8 then S8 else if j = 9 then S9 else if j = 11 then S11 else []

macro "ndv_stx" : tactic =>
  `(tactic| (funext j; rcases j with _|_|_|_|_|_|_|_|_|_|_|_|_|j <;>
    simp [ndv_st, update_apply]))

section St
variable {R Q C A K B N S7 S8 S9 S11 : Str}
theorem ndv_u0 (X : Str) : update (ndv_st R Q C A K B N S7 S8 S9 S11) 0 X =
    ndv_st X Q C A K B N S7 S8 S9 S11 := by ndv_stx
theorem ndv_u3 (X : Str) : update (ndv_st R Q C A K B N S7 S8 S9 S11) 3 X =
    ndv_st R X C A K B N S7 S8 S9 S11 := by ndv_stx
theorem ndv_u5 (X : Str) : update (ndv_st R Q C A K B N S7 S8 S9 S11) 5 X =
    ndv_st R Q C X K B N S7 S8 S9 S11 := by ndv_stx
theorem ndv_u6 (X : Str) : update (ndv_st R Q C A K B N S7 S8 S9 S11) 6 X =
    ndv_st R Q C A K B X S7 S8 S9 S11 := by ndv_stx
theorem ndv_u7 (X : Str) : update (ndv_st R Q C A K B N S7 S8 S9 S11) 7 X =
    ndv_st R Q C A K B N X S8 S9 S11 := by ndv_stx
theorem ndv_u8 (X : Str) : update (ndv_st R Q C A K B N S7 S8 S9 S11) 8 X =
    ndv_st R Q C A K B N S7 X S9 S11 := by ndv_stx
theorem ndv_u9 (X : Str) : update (ndv_st R Q C A K B N S7 S8 S9 S11) 9 X =
    ndv_st R Q C A K B N S7 S8 X S11 := by ndv_stx
theorem ndv_u10 (X : Str) : update (ndv_st R Q C A K B N S7 S8 S9 S11) 10 X =
    ndv_st R Q C A X B N S7 S8 S9 S11 := by ndv_stx
theorem ndv_u11 (X : Str) : update (ndv_st R Q C A K B N S7 S8 S9 S11) 11 X =
    ndv_st R Q C A K B N S7 S8 S9 X := by ndv_stx
theorem ndv_u12 (X : Str) : update (ndv_st R Q C A K B N S7 S8 S9 S11) 12 X =
    ndv_st R Q C A K X N S7 S8 S9 S11 := by ndv_stx
end St

/-- The stacks not touched by the `bpv_st`-programs we reuse. -/
def ndv_F : ℕ → Bool := fun j => decide (j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 11)

theorem ndv_mix (R Q C A K B R₂ Q₂ C₂ A₂ K₂ B₂ N S7 S8 S9 S11 : Str) :
    kv_mix ndv_F (bpv_st R Q C A K B) (ndv_st R₂ Q₂ C₂ A₂ K₂ B₂ N S7 S8 S9 S11) =
      ndv_st R Q C A K B N S7 S8 S9 S11 := by
  funext j; rcases j with _|_|_|_|_|_|_|_|_|_|_|_|_|j <;> simp [kv_mix, ndv_F, bpv_st, ndv_st]

/-! ## Copying a row to stack `t` -/

/-- Copy one symbol code from stack `3` to stack `t` (stop after a `sep`). -/
def ndv_cpB (t : ℕ) : Cmd :=
  .pop 3 .brk
    (.pop 3 .brk (.seq (.push t false) (.seq (.push t false) .brk))
      (.seq (.push t false) (.push t true)))
    (.pop 3 .brk (.seq (.push t true) (.push t false)) (.seq (.push t true) (.push t true)))

def ndv_cpL (t : ℕ) : Cmd := .loop (ndv_cpB t)

theorem ndv_ex_cpG {t : ℕ} (ht : t ≠ 3) : ∀ (r : List SatSym) (σ : ℕ → Str) (Q' B : Str),
    sep ∉ r → σ 3 = r.flatMap ic ++ false :: false :: Q' → σ t = B →
    ExecLe (ndv_cpL t) σ
      (.norm (update (update σ 3 Q') t ((r.flatMap ic ++ [false, false]).reverse ++ B)))
      (4 * r.length + 6)
  | [], σ, Q', B, _, h3, h12 => by
    have h3' : σ 3 = false :: false :: Q' := by simpa using h3
    refine (ExecLe.loop_brk (ExecLe.pop_cons (b := false) h3' (ExecLe.pop_cons (b := false)
      (s := Q') (by simp) ((ExecLe.push t false _).seq_norm ((ExecLe.push t false _).seq_norm
        (ExecLe.brk _)))))).cast ?_ (by simp)
    congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all
  | s :: r, σ, Q', B, hr, h3, h12 => by
    have hs' : s ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    have hr' : sep ∉ r := fun e => hr (List.mem_cons_of_mem _ e)
    set rest := r.flatMap ic ++ false :: false :: Q'
    have ih := ndv_ex_cpG ht r (update (update σ 3 rest) t ((ic s).reverse ++ B)) Q'
      ((ic s).reverse ++ B) hr' (by simp [rest, Ne.symm ht]) (by simp)
    have hb : ExecLe (ndv_cpB t) σ
        (.norm (update (update σ 3 rest) t ((ic s).reverse ++ B))) 4 := by
      cases s with
      | sep => exact absurd rfl hs'
      | zero =>
        have h' : σ 3 = false :: true :: rest := by simpa [ic, rest] using h3
        refine (ExecLe.pop_cons (b := false) h' (ExecLe.pop_cons (b := true) (s := rest)
          (by simp) ((ExecLe.push t false _).seq_norm (ExecLe.push t true _)))).cast ?_ le_rfl
        congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all [ic]
      | pos =>
        have h' : σ 3 = true :: false :: rest := by simpa [ic, rest] using h3
        refine (ExecLe.pop_cons (b := true) h' (ExecLe.pop_cons (b := false) (s := rest)
          (by simp) ((ExecLe.push t true _).seq_norm (ExecLe.push t false _)))).cast ?_ le_rfl
        congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all [ic]
      | neg =>
        have h' : σ 3 = true :: true :: rest := by simpa [ic, rest] using h3
        refine (ExecLe.pop_cons (b := true) h' (ExecLe.pop_cons (b := true) (s := rest)
          (by simp) ((ExecLe.push t true _).seq_norm (ExecLe.push t true _)))).cast ?_ le_rfl
        congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all [ic]
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all


section Cp
variable {R C A K B N S7 S8 S9 S11 : Str}

theorem ndv_ex_cp7 (Q' : Str) (r : List SatSym) (hr : sep ∉ r) :
    ExecLe (ndv_cpL 7) (ndv_st R (r.flatMap ic ++ false :: false :: Q') C A K B N S7 S8 S9 S11)
      (.norm (ndv_st R Q' C A K B N ((r.flatMap ic ++ [false, false]).reverse ++ S7) S8 S9 S11))
      (4 * r.length + 6) := by
  have h := ndv_ex_cpG (t := 7) (by decide) r
    (ndv_st R (r.flatMap ic ++ false :: false :: Q') C A K B N S7 S8 S9 S11) Q' S7 hr rfl rfl
  rwa [ndv_u3, ndv_u7] at h

theorem ndv_ex_cp8 (Q' : Str) (r : List SatSym) (hr : sep ∉ r) :
    ExecLe (ndv_cpL 8) (ndv_st R (r.flatMap ic ++ false :: false :: Q') C A K B N S7 S8 S9 S11)
      (.norm (ndv_st R Q' C A K B N S7 ((r.flatMap ic ++ [false, false]).reverse ++ S8) S9 S11))
      (4 * r.length + 6) := by
  have h := ndv_ex_cpG (t := 8) (by decide) r
    (ndv_st R (r.flatMap ic ++ false :: false :: Q') C A K B N S7 S8 S9 S11) Q' S8 hr rfl rfl
  rwa [ndv_u3, ndv_u8] at h

theorem ndv_ex_cp11 (Q' : Str) (r : List SatSym) (hr : sep ∉ r) :
    ExecLe (ndv_cpL 11) (ndv_st R (r.flatMap ic ++ false :: false :: Q') C A K B N S7 S8 S9 S11)
      (.norm (ndv_st R Q' C A K B N S7 S8 S9 ((r.flatMap ic ++ [false, false]).reverse ++ S11)))
      (4 * r.length + 6) := by
  have h := ndv_ex_cpG (t := 11) (by decide) r
    (ndv_st R (r.flatMap ic ++ false :: false :: Q') C A K B N S7 S8 S9 S11) Q' S11 hr rfl rfl
  rwa [ndv_u3, ndv_u11] at h

end Cp

/-! ## The split into the three classes -/

/-- Test whether stack `3` is empty (halt `false` then) and continue with `c` otherwise. -/
def ndv_pkH (c : Cmd) : Cmd := .pop 3 (.halt false) (.seq (.push 3 false) c) (.seq (.push 3 true) c)

theorem ndv_ex_pkH {c : Cmd} {σ : ℕ → Str} {r : Res} {T : ℕ} {x : Bool} {Q' : Str}
    (h3 : σ 3 = x :: Q') (h : ExecLe c σ r T) : ExecLe (ndv_pkH c) σ r (T + 2) := by
  have e : update (update σ 3 Q') 3 (x :: update σ 3 Q' 3) = σ := by
    rw [update_self, update_idem, ← h3, update_eq_self]
  have hp := ExecLe.push 3 x (update σ 3 Q')
  rw [e] at hp
  refine ExecLe.pop_cons (T := T + 1) h3 ?_
  cases x
  · exact (hp.seq_norm h).cast rfl (by omega)
  · exact (hp.seq_norm h).cast rfl (by omega)

def ndv_sB : Cmd :=
  bpv_peek (.seq (ndv_cpL 8) (.seq (.push 10 true) (ndv_pkH (.seq (ndv_cpL 7)
    (ndv_pkH (ndv_cpL 11))))))

def ndv_sL : Cmd := .loop ndv_sB

/-- The size of a list of rows. -/
def ndv_sz (rows : List (List SatSym)) : ℕ := (rows.map List.length).sum + rows.length

theorem ndv_enc_rev_cons (r : List SatSym) (L : List (List SatSym)) (S : Str) :
    (enc (r :: L)).reverse ++ S =
      (enc L).reverse ++ ((r.flatMap ic ++ [false, false]).reverse ++ S) := by
  rw [enc_cons]; simp

theorem ndv_push10 (R Q C A K B N S7 S8 S9 S11 : Str) :
    ExecLe (.push 10 true) (ndv_st R Q C A K B N S7 S8 S9 S11)
      (.norm (ndv_st R Q C A (true :: K) B N S7 S8 S9 S11)) 1 :=
  (ExecLe.push 10 true _).cast (by rw [ndv_u10]; rfl) le_rfl

theorem ndv_ex_sL {R C : Str} : ∀ (rows : List (List SatSym)) (K S7 S8 S11 : Str),
    (∀ r ∈ rows, sep ∉ r) →
    ExecLe ndv_sL (ndv_st R (enc rows) C [] K [] [] S7 S8 [] S11)
      (if rows.length % 3 = 0 then
        .norm (ndv_st R [] C [] (List.replicate (rows.length / 3) true ++ K) [] []
          ((enc (ndv_spl rows).2.1).reverse ++ S7) ((enc (ndv_spl rows).1).reverse ++ S8) []
          ((enc (ndv_spl rows).2.2).reverse ++ S11))
        else .halt false) (10 * ndv_sz rows + 3)
  | [], K, S7, S8, S11, _ =>
    (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast
      (by simp [ndv_spl, enc]) (by simp [ndv_sz])
  | [a], K, S7, S8, S11, hrows => by
    have ha : sep ∉ a := hrows a (by simp)
    obtain ⟨x, Q', hQ⟩ := kv_enc_ne a []
    have h1 := ndv_ex_cp8 (R := R) (C := C) (A := []) (K := K) (B := []) (N := []) (S7 := S7)
      (S8 := S8) (S9 := []) (S11 := S11) (enc []) a ha
    have h2 := ndv_push10 R (enc []) C [] K [] [] S7
      ((a.flatMap ic ++ [false, false]).reverse ++ S8) [] S11
    have h3 : ExecLe (ndv_pkH (.seq (ndv_cpL 7) (ndv_pkH (ndv_cpL 11))))
        (ndv_st R (enc []) C [] (true :: K) [] [] S7
          ((a.flatMap ic ++ [false, false]).reverse ++ S8) [] S11) (.halt false) 2 :=
      ExecLe.pop_nil rfl (ExecLe.halt false _)
    rw [← enc_cons] at h1
    have := bpv_ex_peek hQ (h1.seq_norm (h2.seq_norm h3))
    refine (ExecLe.loop_halt this).cast (by simp) ?_
    simp [ndv_sz]; omega
  | [a, b], K, S7, S8, S11, hrows => by
    have ha : sep ∉ a := hrows a (by simp)
    have hb : sep ∉ b := hrows b (by simp)
    obtain ⟨x, Q', hQ⟩ := kv_enc_ne a [b]
    obtain ⟨y, P', hP⟩ := kv_enc_ne b []
    have h1 := ndv_ex_cp8 (R := R) (C := C) (A := []) (K := K) (B := []) (N := []) (S7 := S7)
      (S8 := S8) (S9 := []) (S11 := S11) (enc [b]) a ha
    have h2 := ndv_push10 R (enc [b]) C [] K [] [] S7
      ((a.flatMap ic ++ [false, false]).reverse ++ S8) [] S11
    have h4 := ndv_ex_cp7 (R := R) (C := C) (A := []) (K := true :: K) (B := []) (N := [])
      (S7 := S7) (S8 := (a.flatMap ic ++ [false, false]).reverse ++ S8) (S9 := [])
      (S11 := S11) (enc []) b hb
    have h5 : ExecLe (ndv_pkH (ndv_cpL 11))
        (ndv_st R (enc []) C [] (true :: K) [] [] ((b.flatMap ic ++ [false, false]).reverse ++ S7)
          ((a.flatMap ic ++ [false, false]).reverse ++ S8) [] S11) (.halt false) 2 :=
      ExecLe.pop_nil rfl (ExecLe.halt false _)
    rw [← enc_cons] at h1 h4
    have h3 := ndv_ex_pkH hP (h4.seq_norm h5)
    have := bpv_ex_peek hQ (h1.seq_norm (h2.seq_norm h3))
    refine (ExecLe.loop_halt this).cast (by simp) ?_
    simp [ndv_sz]; omega
  | a :: b :: c :: rs, K, S7, S8, S11, hrows => by
    have ha : sep ∉ a := hrows a (by simp)
    have hb : sep ∉ b := hrows b (by simp)
    have hc : sep ∉ c := hrows c (by simp)
    have hrs : ∀ r ∈ rs, sep ∉ r := fun r h => hrows r (by simp [h])
    obtain ⟨x, Q', hQ⟩ := kv_enc_ne a (b :: c :: rs)
    obtain ⟨y, P', hP⟩ := kv_enc_ne b (c :: rs)
    obtain ⟨z, O', hO⟩ := kv_enc_ne c rs
    set ea := (a.flatMap ic ++ [false, false]).reverse
    set eb := (b.flatMap ic ++ [false, false]).reverse
    set ec' := (c.flatMap ic ++ [false, false]).reverse
    have h1 := ndv_ex_cp8 (R := R) (C := C) (A := []) (K := K) (B := []) (N := []) (S7 := S7)
      (S8 := S8) (S9 := []) (S11 := S11) (enc (b :: c :: rs)) a ha
    have h2 := ndv_push10 R (enc (b :: c :: rs)) C [] K [] [] S7 (ea ++ S8) [] S11
    have h4 := ndv_ex_cp7 (R := R) (C := C) (A := []) (K := true :: K) (B := []) (N := [])
      (S7 := S7) (S8 := ea ++ S8) (S9 := []) (S11 := S11) (enc (c :: rs)) b hb
    have h6 := ndv_ex_cp11 (R := R) (C := C) (A := []) (K := true :: K) (B := []) (N := [])
      (S7 := eb ++ S7) (S8 := ea ++ S8) (S9 := []) (S11 := S11) (enc rs) c hc
    rw [← enc_cons] at h1 h4 h6
    have h5 := ndv_ex_pkH hO h6
    have h3 := ndv_ex_pkH hP (h4.seq_norm h5)
    have hB := bpv_ex_peek hQ (h1.seq_norm (h2.seq_norm h3))
    have ih := ndv_ex_sL (R := R) (C := C) rs (true :: K) (eb ++ S7) (ea ++ S8) (ec' ++ S11) hrs
    have hl : (a :: b :: c :: rs).length = rs.length + 3 := by simp
    have hsz : ndv_sz (a :: b :: c :: rs) = a.length + b.length + c.length + 3 + ndv_sz rs := by
      simp [ndv_sz]; omega
    rw [hl, hsz]
    by_cases hm : rs.length % 3 = 0
    · rw [if_pos hm] at ih
      rw [if_pos (by omega)]
      refine (ExecLe.loop_norm hB ih).cast ?_ (by omega)
      have e3 : (rs.length + 3) / 3 = rs.length / 3 + 1 := by omega
      simp only [ndv_spl, ndv_enc_rev_cons, e3, List.replicate_succ', List.append_assoc,
        List.singleton_append, ea, eb, ec']
    · rw [if_neg hm] at ih
      rw [if_neg (by omega)]
      exact (ExecLe.loop_norm hB ih).cast rfl (by omega)

end Pnp.Karp.NumDM
