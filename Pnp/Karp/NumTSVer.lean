import Pnp.Karp.ThreePartUVer
import Pnp.Karp.NumTS

/-!
# Unary NUMERICAL MATCHING WITH TARGET SUMS ∈ NP: the verifier program

The verifier decides the bit code `w.flatMap ec ++ false :: false :: y` of an instance `w`
(rows `items`, values are row lengths, `Pnp/Karp/NumTS.lean`) and a certificate `y`.

## Semantics

The rows are split by their index mod `3` into the targets `T`, and the pools `X`, `Y`
(`ntv_spl`).  The targets are processed in order; for each target `t` one item `x` is picked
from the pool `X` and then one item `y` from the pool `Y` (`ntv_pk`: the certificate bits are
read one per remaining pool item, the first set bit picks the item; the pool must not run
out), and `|x| + |y| = |t|` is checked.  Picked items are removed from their pools.  When the
targets are exhausted both pools must be empty (`ntv_go`).

## Program (`ntv_ver`)

Stacks (`ntv_st`): `0` the certificate, `3` the working row code, `4` the target in unary,
`5` the accumulator, `6`, `7`, `8` the reversed codes of `T`, `X`, `Y`, `12` the reversed code
of the skipped pool items.

1. `phaseA`, `trimC 2`, `move 2 3`; the split loop `ntv_spL` (copy the rows in turn onto
   `6`, `7`, `8`);
2. the main loop `ntv_oL`: `move 6 3`; if there is no target accept iff `7` and `8` are empty;
   else add the target to `5` (`tpuv_aL`), `move 3 6`, `move 5 4`; pick from `X` (`move 7 3`,
   `ntv_pkL`, `move 12 3`, `move 3 7`) and from `Y` likewise; the equality loop `ntv_eqL`.
-/

namespace Pnp.Karp.NumTS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.Knapsack Pnp.Karp.JobSeq Pnp.Karp.NAE Pnp.Karp.BinPacking
  Pnp.Karp.ThreePart Pnp.Karp.ThreePartU

/-! ## Semantics -/

/-- Split a list by the index mod `3`. -/
def ntv_spl {α : Type} : List α → List α × List α × List α
  | [] => ([], [], [])
  | [a] => ([a], [], [])
  | [a, b] => ([a], [b], [])
  | a :: b :: c :: rs => (a :: (ntv_spl rs).1, b :: (ntv_spl rs).2.1, c :: (ntv_spl rs).2.2)

/-- Pick an item of a pool: `(item, skipped items, items after it, rest of certificate)`. -/
def ntv_pk : List (List SatSym) → Str →
    Option (List SatSym × List (List SatSym) × List (List SatSym) × Str)
  | [], _ => none
  | r :: rs, R => if R.headD false then some (r, [], rs, R.tail) else
      (ntv_pk rs R.tail).map fun p => (p.1, r :: p.2.1, p.2.2.1, p.2.2.2)

/-- What the main loop computes. -/
def ntv_go : List (List SatSym) → List (List SatSym) → List (List SatSym) → Str → Bool
  | [], X, Y, _ => X.isEmpty && Y.isEmpty
  | t :: T, X, Y, R => match ntv_pk X R with
    | none => false
    | some (x, S, U, R1) => match ntv_pk Y R1 with
      | none => false
      | some (y, S', U', R2) =>
        decide (x.length + y.length = t.length) && ntv_go T (S ++ U) (S' ++ U') R2

/-- The answer of the verifier on `(w, y)`. -/
def ntv_vres (w : List SatSym) (y : Str) : Bool :=
  ntv_go (ntv_spl (clauses w)).1 (ntv_spl (clauses w)).2.1 (ntv_spl (clauses w)).2.2 y

theorem ntv_pk_eq : ∀ (X : List (List SatSym)) (R : Str) x S U R',
    ntv_pk X R = some (x, S, U, R') → X = S ++ x :: U
  | [], R, x, S, U, R', h => by simp [ntv_pk] at h
  | r :: rs, R, x, S, U, R', h => by
    unfold ntv_pk at h
    split_ifs at h with hb
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rfl
    · cases hp : ntv_pk rs R.tail with
      | none => rw [hp] at h; simp at h
      | some p =>
        rw [hp] at h
        obtain ⟨x', S', U', R''⟩ := p
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        rw [ntv_pk_eq rs R.tail x' S' U' R'' hp]; rfl

/-! ## Stack layout -/

/-- The stacks of the verifier. -/
def ntv_st (R P6 P7 P8 Q C A B : Str) : ℕ → Str := fun j =>
  if j = 0 then R else if j = 3 then Q else if j = 4 then C else if j = 5 then A else
  if j = 6 then P6 else if j = 7 then P7 else if j = 8 then P8 else if j = 12 then B else []

local macro "ntv_stx" : tactic =>
  `(tactic| (funext j; rcases j with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|j <;>
    simp [ntv_st, update_apply]))

section St
variable {R P6 P7 P8 Q C A B : Str}
theorem ntv_u0 (X : Str) : update (ntv_st R P6 P7 P8 Q C A B) 0 X = ntv_st X P6 P7 P8 Q C A B := by
  ntv_stx
theorem ntv_u3 (X : Str) : update (ntv_st R P6 P7 P8 Q C A B) 3 X = ntv_st R P6 P7 P8 X C A B := by
  ntv_stx
theorem ntv_u4 (X : Str) : update (ntv_st R P6 P7 P8 Q C A B) 4 X = ntv_st R P6 P7 P8 Q X A B := by
  ntv_stx
theorem ntv_u5 (X : Str) : update (ntv_st R P6 P7 P8 Q C A B) 5 X = ntv_st R P6 P7 P8 Q C X B := by
  ntv_stx
theorem ntv_u6 (X : Str) : update (ntv_st R P6 P7 P8 Q C A B) 6 X = ntv_st R X P7 P8 Q C A B := by
  ntv_stx
theorem ntv_u7 (X : Str) : update (ntv_st R P6 P7 P8 Q C A B) 7 X = ntv_st R P6 X P8 Q C A B := by
  ntv_stx
theorem ntv_u8 (X : Str) : update (ntv_st R P6 P7 P8 Q C A B) 8 X = ntv_st R P6 P7 X Q C A B := by
  ntv_stx
theorem ntv_u12 (X : Str) : update (ntv_st R P6 P7 P8 Q C A B) 12 X =
    ntv_st R P6 P7 P8 Q C A X := by
  ntv_stx

/-- A move between two stacks of the layout. -/
theorem ntv_mv {a b : ℕ} (hab : a ≠ b) (σ' : ℕ → Str)
    (h : update (update (ntv_st R P6 P7 P8 Q C A B) a [])
      b ((ntv_st R P6 P7 P8 Q C A B a).reverse ++ ntv_st R P6 P7 P8 Q C A B b) = σ') :
    ExecLe (move a b) (ntv_st R P6 P7 P8 Q C A B) (.norm σ')
      (2 * (ntv_st R P6 P7 P8 Q C A B a).length + 2) :=
  (ExecLe.of (exec_move hab _ _ rfl)).cast (by rw [h]) le_rfl
end St

theorem ntv_enc_rev (r : List SatSym) (L : List (List SatSym)) :
    (enc (r :: L)).reverse = (enc L).reverse ++ (r.flatMap ic ++ [false, false]).reverse := by
  rw [enc_cons]; simp

theorem ntv_enc_append (L L' : List (List SatSym)) : enc (L ++ L') = enc L ++ enc L' := by
  simp [enc, List.flatMap_append]

theorem ntv_enc_len (r : List SatSym) (L : List (List SatSym)) :
    (enc (r :: L)).length = 2 * r.length + 2 + (enc L).length := by
  rw [enc_cons, List.length_append, length_flatMap_ic]; simp; omega

theorem ntv_rev_ne (L : List (List SatSym)) (h : L ≠ []) : ∃ x s, (enc L).reverse = x :: s := by
  obtain ⟨r, L', rfl⟩ := List.exists_cons_of_ne_nil h
  obtain ⟨x, Q', hQ⟩ := kv_enc_ne r L'
  have : (enc (r :: L')).reverse ≠ [] := by simp [hQ]
  exact List.exists_cons_of_ne_nil this

/-! ## Copying one row onto stack `d` -/

def ntv_cpB (d : ℕ) : Cmd :=
  .pop 3 .brk
    (.pop 3 .brk (.seq (.push d false) (.seq (.push d false) .brk))
      (.seq (.push d false) (.push d true)))
    (.pop 3 .brk (.seq (.push d true) (.push d false)) (.seq (.push d true) (.push d true)))

def ntv_cpL (d : ℕ) : Cmd := .loop (ntv_cpB d)

theorem ntv_ex_cpG {d : ℕ} (hd : d ≠ 3) : ∀ (r : List SatSym) (σ : ℕ → Str) (Q' B : Str),
    sep ∉ r → σ 3 = r.flatMap ic ++ false :: false :: Q' → σ d = B →
    ExecLe (ntv_cpL d) σ
      (.norm (update (update σ 3 Q') d ((r.flatMap ic ++ [false, false]).reverse ++ B)))
      (4 * r.length + 6)
  | [], σ, Q', B, _, h3, h12 => by
    have h3' : σ 3 = false :: false :: Q' := by simpa using h3
    refine (ExecLe.loop_brk (ExecLe.pop_cons (b := false) h3' (ExecLe.pop_cons (b := false)
      (s := Q') (by simp) ((ExecLe.push d false _).seq_norm ((ExecLe.push d false _).seq_norm
        (ExecLe.brk _)))))).cast ?_ (by simp)
    congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all
  | s :: r, σ, Q', B, hr, h3, h12 => by
    have hs' : s ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    have ht : sep ∉ r := fun e => hr (List.mem_cons_of_mem _ e)
    set rest := r.flatMap ic ++ false :: false :: Q'
    have ih := ntv_ex_cpG hd r (update (update σ 3 rest) d ((ic s).reverse ++ B)) Q'
      ((ic s).reverse ++ B) ht (by simp [rest, Ne.symm hd]) (by simp)
    have hb : ExecLe (ntv_cpB d) σ (.norm (update (update σ 3 rest) d ((ic s).reverse ++ B)))
        4 := by
      cases s with
      | sep => exact absurd rfl hs'
      | zero =>
        have h' : σ 3 = false :: true :: rest := by simpa [ic, rest] using h3
        refine (ExecLe.pop_cons (b := false) h' (ExecLe.pop_cons (b := true) (s := rest)
          (by simp) ((ExecLe.push d false _).seq_norm (ExecLe.push d true _)))).cast ?_ le_rfl
        congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all [ic]
      | pos =>
        have h' : σ 3 = true :: false :: rest := by simpa [ic, rest] using h3
        refine (ExecLe.pop_cons (b := true) h' (ExecLe.pop_cons (b := false) (s := rest)
          (by simp) ((ExecLe.push d true _).seq_norm (ExecLe.push d false _)))).cast ?_ le_rfl
        congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all [ic]
      | neg =>
        have h' : σ 3 = true :: true :: rest := by simpa [ic, rest] using h3
        refine (ExecLe.pop_cons (b := true) h' (ExecLe.pop_cons (b := true) (s := rest)
          (by simp) ((ExecLe.push d true _).seq_norm (ExecLe.push d true _)))).cast ?_ le_rfl
        congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all [ic]
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all

/-- Test whether stack `3` is empty (run `e` then) and continue with `c` otherwise. -/
def ntv_pe (e c : Cmd) : Cmd := .pop 3 e (.seq (.push 3 false) c) (.seq (.push 3 true) c)

theorem ntv_ex_pe {e c : Cmd} {σ : ℕ → Str} {r : Res} {T : ℕ} {x : Bool} {Q' : Str}
    (h3 : σ 3 = x :: Q') (h : ExecLe c σ r T) : ExecLe (ntv_pe e c) σ r (T + 2) := by
  have e' : update (update σ 3 Q') 3 (x :: update σ 3 Q' 3) = σ := by
    rw [update_self, update_idem, ← h3, update_eq_self]
  have hp := ExecLe.push 3 x (update σ 3 Q')
  rw [e'] at hp
  refine ExecLe.pop_cons (T := T + 1) h3 ?_
  cases x
  · exact (hp.seq_norm h).cast rfl (by omega)
  · exact (hp.seq_norm h).cast rfl (by omega)

theorem ntv_ex_pe0 {e c : Cmd} {σ : ℕ → Str} {r : Res} {T : ℕ}
    (h3 : σ 3 = []) (h : ExecLe e σ r T) : ExecLe (ntv_pe e c) σ r (T + 1) :=
  ExecLe.pop_nil h3 h


/-! ## Moves -/

section Mv
variable {R P6 P7 P8 Q C A B : Str}

theorem ntv_mv63 : ExecLe (move 6 3) (ntv_st R P6 P7 P8 [] C A B)
    (.norm (ntv_st R [] P7 P8 P6.reverse C A B)) (2 * P6.length + 2) :=
  (ntv_mv (by decide) _ (by ntv_stx)).cast rfl (by simp [ntv_st])
theorem ntv_mv36 : ExecLe (move 3 6) (ntv_st R [] P7 P8 Q C A B)
    (.norm (ntv_st R Q.reverse P7 P8 [] C A B)) (2 * Q.length + 2) :=
  (ntv_mv (by decide) _ (by ntv_stx)).cast rfl (by simp [ntv_st])
theorem ntv_mv54 : ExecLe (move 5 4) (ntv_st R P6 P7 P8 Q [] A B)
    (.norm (ntv_st R P6 P7 P8 Q A.reverse [] B)) (2 * A.length + 2) :=
  (ntv_mv (by decide) _ (by ntv_stx)).cast rfl (by simp [ntv_st])
theorem ntv_mv73 : ExecLe (move 7 3) (ntv_st R P6 P7 P8 [] C A B)
    (.norm (ntv_st R P6 [] P8 P7.reverse C A B)) (2 * P7.length + 2) :=
  (ntv_mv (by decide) _ (by ntv_stx)).cast rfl (by simp [ntv_st])
theorem ntv_mv123 : ExecLe (move 12 3) (ntv_st R P6 P7 P8 Q C A B)
    (.norm (ntv_st R P6 P7 P8 (B.reverse ++ Q) C A [])) (2 * B.length + 2) :=
  (ntv_mv (by decide) _ (by ntv_stx)).cast rfl (by simp [ntv_st])
theorem ntv_mv37 : ExecLe (move 3 7) (ntv_st R P6 [] P8 Q C A B)
    (.norm (ntv_st R P6 Q.reverse P8 [] C A B)) (2 * Q.length + 2) :=
  (ntv_mv (by decide) _ (by ntv_stx)).cast rfl (by simp [ntv_st])
theorem ntv_mv83 : ExecLe (move 8 3) (ntv_st R P6 P7 P8 [] C A B)
    (.norm (ntv_st R P6 P7 [] P8.reverse C A B)) (2 * P8.length + 2) :=
  (ntv_mv (by decide) _ (by ntv_stx)).cast rfl (by simp [ntv_st])
theorem ntv_mv38 : ExecLe (move 3 8) (ntv_st R P6 P7 [] Q C A B)
    (.norm (ntv_st R P6 P7 Q.reverse [] C A B)) (2 * Q.length + 2) :=
  (ntv_mv (by decide) _ (by ntv_stx)).cast rfl (by simp [ntv_st])

theorem ntv_ex_cp (d : ℕ) (hd : d ≠ 3) (σ' : ℕ → Str) (r : List SatSym) (L : List (List SatSym))
    (hr : sep ∉ r)
    (h : update (update (ntv_st R P6 P7 P8 (enc (r :: L)) C A B) 3 (enc L)) d
      ((r.flatMap ic ++ [false, false]).reverse ++ ntv_st R P6 P7 P8 (enc (r :: L)) C A B d) =
        σ') :
    ExecLe (ntv_cpL d) (ntv_st R P6 P7 P8 (enc (r :: L)) C A B) (.norm σ') (4 * r.length + 6) :=
  (ntv_ex_cpG hd r _ (enc L) _ hr (by rw [enc_cons]; rfl) rfl).cast (by rw [h]) le_rfl
end Mv

/-! ## The split loop -/

def ntv_spB : Cmd :=
  ntv_pe .brk (.seq (ntv_cpL 6) (ntv_pe .brk (.seq (ntv_cpL 7) (ntv_pe .brk (ntv_cpL 8)))))

def ntv_spL : Cmd := .loop ntv_spB

/-- Cost bound of the split and pick loops. -/
def ntv_Ts (rows : List (List SatSym)) : ℕ := 5 * (enc rows).length + 10

theorem ntv_ex_spL {R : Str} : ∀ (rows : List (List SatSym)) (P6 P7 P8 : Str),
    (∀ r ∈ rows, sep ∉ r) →
    ExecLe ntv_spL (ntv_st R P6 P7 P8 (enc rows) [] [] [])
      (.norm (ntv_st R ((enc (ntv_spl rows).1).reverse ++ P6)
        ((enc (ntv_spl rows).2.1).reverse ++ P7) ((enc (ntv_spl rows).2.2).reverse ++ P8)
        [] [] [] [])) (ntv_Ts rows)
  | [], P6, P7, P8, _ =>
    (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast (by simp [ntv_spl, enc])
      (by simp [ntv_Ts])
  | [a], P6, P7, P8, hs => by
    obtain ⟨x, Q', hQ⟩ := kv_enc_ne a []
    have c6 := ntv_ex_cp (R := R) (P6 := P6) (P7 := P7) (P8 := P8) (C := []) (A := []) (B := [])
      6 (by decide) (ntv_st R ((a.flatMap ic ++ [false, false]).reverse ++ P6) P7 P8 (enc [])
        [] [] []) a [] (hs a (by simp)) (by ntv_stx)
    have hb : ExecLe ntv_spB _ _ _ := ntv_ex_pe (e := .brk) hQ (c6.seq_norm (ntv_ex_pe0 rfl (ExecLe.brk _)))
    refine (ExecLe.loop_brk hb).cast ?_ ?_
    · simp [ntv_spl, enc, ic]
    · simp only [ntv_Ts, ntv_enc_len]; omega
  | [a, b], P6, P7, P8, hs => by
    obtain ⟨x, Q', hQ⟩ := kv_enc_ne a [b]
    obtain ⟨x', Q2, hQ'⟩ := kv_enc_ne b []
    have c6 := ntv_ex_cp (R := R) (P6 := P6) (P7 := P7) (P8 := P8) (C := []) (A := []) (B := [])
      6 (by decide) (ntv_st R ((a.flatMap ic ++ [false, false]).reverse ++ P6) P7 P8 (enc [b])
        [] [] []) a [b] (hs a (by simp)) (by ntv_stx)
    have c7 := ntv_ex_cp (R := R) (P6 := (a.flatMap ic ++ [false, false]).reverse ++ P6)
      (P7 := P7) (P8 := P8) (C := []) (A := []) (B := [])
      7 (by decide) (ntv_st R ((a.flatMap ic ++ [false, false]).reverse ++ P6)
        ((b.flatMap ic ++ [false, false]).reverse ++ P7) P8 (enc []) [] [] []) b []
        (hs b (by simp)) (by ntv_stx)
    have hb : ExecLe ntv_spB _ _ _ := ntv_ex_pe (e := .brk) hQ (c6.seq_norm (ntv_ex_pe (e := .brk) hQ'
      (c7.seq_norm (ntv_ex_pe0 rfl (ExecLe.brk _)))))
    refine (ExecLe.loop_brk hb).cast ?_ ?_
    · simp [ntv_spl, enc, ic]
    · simp only [ntv_Ts, ntv_enc_len]; omega
  | a :: b :: c :: rs, P6, P7, P8, hs => by
    obtain ⟨x, Q', hQ⟩ := kv_enc_ne a (b :: c :: rs)
    obtain ⟨x', Q2, hQ'⟩ := kv_enc_ne b (c :: rs)
    obtain ⟨x2, Q3, hQ2⟩ := kv_enc_ne c rs
    set P6' := (a.flatMap ic ++ [false, false]).reverse ++ P6
    set P7' := (b.flatMap ic ++ [false, false]).reverse ++ P7
    set P8' := (c.flatMap ic ++ [false, false]).reverse ++ P8
    have c6 := ntv_ex_cp (R := R) (P6 := P6) (P7 := P7) (P8 := P8) (C := []) (A := []) (B := [])
      6 (by decide) (ntv_st R P6' P7 P8 (enc (b :: c :: rs)) [] [] []) a (b :: c :: rs)
      (hs a (by simp)) (by simp only [P6']; ntv_stx)
    have c7 := ntv_ex_cp (R := R) (P6 := P6') (P7 := P7) (P8 := P8) (C := []) (A := []) (B := [])
      7 (by decide) (ntv_st R P6' P7' P8 (enc (c :: rs)) [] [] []) b (c :: rs)
      (hs b (by simp)) (by simp only [P7']; ntv_stx)
    have c8 := ntv_ex_cp (R := R) (P6 := P6') (P7 := P7') (P8 := P8) (C := []) (A := []) (B := [])
      8 (by decide) (ntv_st R P6' P7' P8' (enc rs) [] [] []) c rs
      (hs c (by simp)) (by simp only [P8']; ntv_stx)
    have hb : ExecLe ntv_spB _ _ _ := ntv_ex_pe (e := .brk) hQ (c6.seq_norm (ntv_ex_pe (e := .brk) hQ'
      (c7.seq_norm (ntv_ex_pe (e := .brk) hQ2 c8))))
    have ih := ntv_ex_spL (R := R) rs P6' P7' P8' (fun r hr => hs r (by simp [hr]))
    refine (ExecLe.loop_norm hb ih).cast ?_ ?_
    · simp [ntv_spl, ntv_enc_rev, P6', P7', P8']
    · simp only [ntv_Ts, ntv_enc_len]; omega

/-! ## The pick loop -/

def ntv_pkB : Cmd :=
  ntv_pe (.halt false) (.pop 0 (ntv_cpL 12) (ntv_cpL 12) (.seq tpuv_aL .brk))

def ntv_pkL : Cmd := .loop ntv_pkB

/-- The result of the pick loop. -/
def ntv_pkR (P6 P7 P8 C A B : Str) :
    Option (List SatSym × List (List SatSym) × List (List SatSym) × Str) → Res
  | none => .halt false
  | some (x, S, U, R') =>
    .norm (ntv_st R' P6 P7 P8 (enc U) C (tpuv_u x.length ++ A) ((enc S).reverse ++ B))

theorem ntv_ex_pkL {P6 P7 P8 C : Str} : ∀ (rows : List (List SatSym)) (R A B : Str),
    (∀ r ∈ rows, sep ∉ r) →
    ExecLe ntv_pkL (ntv_st R P6 P7 P8 (enc rows) C A B)
      (ntv_pkR P6 P7 P8 C A B (ntv_pk rows R)) (ntv_Ts rows)
  | [], R, A, B, _ =>
    (ExecLe.loop_halt (ntv_ex_pe0 rfl (ExecLe.halt false _))).cast (by simp [ntv_pk, ntv_pkR])
      (by simp [ntv_Ts])
  | r :: rows, R, A, B, hrows => by
    have hr : sep ∉ r := hrows r (by simp)
    have hrs : ∀ r ∈ rows, sep ∉ r := fun r' h => hrows r' (by simp [h])
    obtain ⟨x, Q', hQ⟩ := kv_enc_ne r rows
    have hT : ntv_Ts (r :: rows) = 10 * r.length + 10 + ntv_Ts rows := by
      simp only [ntv_Ts, ntv_enc_len]; ring
    rw [hT]
    have hsk : ∀ R', ExecLe (ntv_cpL 12) (ntv_st R' P6 P7 P8 (enc (r :: rows)) C A B)
        (.norm (ntv_st R' P6 P7 P8 (enc rows) C A ((r.flatMap ic ++ [false, false]).reverse ++ B)))
        (4 * r.length + 6) := fun R' => ntv_ex_cp 12 (by decide) _ r rows hr (by ntv_stx)
    have hsem : ∀ R', R.headD false = false → R.tail = R' →
        ntv_pkR P6 P7 P8 C A ((r.flatMap ic ++ [false, false]).reverse ++ B) (ntv_pk rows R') =
          ntv_pkR P6 P7 P8 C A B (ntv_pk (r :: rows) R) := by
      intro R' h1 h2
      subst h2
      have h1' : R.head?.getD false = false := by simpa using h1
      rcases hp : ntv_pk rows R.tail with _ | ⟨x, S, U, R''⟩
      · simp [ntv_pk, h1', hp, ntv_pkR]
      · simp [ntv_pk, h1', hp, ntv_pkR, ntv_enc_rev]
    rcases R with _ | ⟨_ | _, R'⟩
    · have ih := ntv_ex_pkL (P6 := P6) (P7 := P7) (P8 := P8) (C := C) rows [] A ((r.flatMap ic ++ [false, false]).reverse ++ B) hrs
      have hb : ExecLe ntv_pkB _ _ _ := ntv_ex_pe hQ (ExecLe.pop_nil rfl (hsk []))
      exact (ExecLe.loop_norm hb ih).cast (hsem [] rfl rfl) (by omega)
    · have ih := ntv_ex_pkL (P6 := P6) (P7 := P7) (P8 := P8) (C := C) rows R' A ((r.flatMap ic ++ [false, false]).reverse ++ B) hrs
      have hb : ExecLe ntv_pkB (ntv_st (false :: R') P6 P7 P8 (enc (r :: rows)) C A B) _ _ :=
        ntv_ex_pe hQ (ExecLe.pop_cons (b := false) (s := R') rfl
        (by rw [ntv_u0]; exact hsk R'))
      exact (ExecLe.loop_norm hb ih).cast (hsem R' rfl rfl) (by omega)
    · have ha := tpuv_ex_aG r (ntv_st R' P6 P7 P8 (enc (r :: rows)) C A B) (enc rows) A hr
        (by rw [enc_cons]; rfl) rfl
      rw [ntv_u3, ntv_u5] at ha
      have hb : ExecLe ntv_pkB (ntv_st (true :: R') P6 P7 P8 (enc (r :: rows)) C A B) _ _ :=
        ntv_ex_pe hQ (ExecLe.pop_cons (b := true) (s := R') rfl
        (by rw [ntv_u0]; exact ha.seq_norm (ExecLe.brk _)))
      refine (ExecLe.loop_brk hb).cast ?_ (by omega)
      simp [ntv_pk, ntv_pkR, enc]

/-! ## The equality loop -/

def ntv_eqB : Cmd :=
  .pop 5 (.pop 4 .brk (.halt false) (.halt false)) (.pop 4 (.halt false) .skip .skip)
    (.pop 4 (.halt false) .skip .skip)

def ntv_eqL : Cmd := .loop ntv_eqB

theorem ntv_ex_eq : ∀ (a c : ℕ) (σ : ℕ → Str), σ 5 = tpuv_u a → σ 4 = tpuv_u c →
    ExecLe ntv_eqL σ (if a = c then .norm (update (update σ 5 []) 4 []) else .halt false)
      (3 * a + 3)
  | 0, 0, σ, h5, h4 => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil h5 (ExecLe.pop_nil h4 (ExecLe.brk _)))).cast ?_
      (by omega)
    simp only [if_true]
    congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all [tpuv_u]
  | 0, c + 1, σ, h5, h4 => by
    refine (ExecLe.loop_halt (ExecLe.pop_nil h5 (ExecLe.pop_same (b := true) (s := tpuv_u c)
      (by rw [h4]; rfl) (ExecLe.halt false _)))).cast (by simp) (by omega)
  | a + 1, 0, σ, h5, h4 => by
    refine (ExecLe.loop_halt (ExecLe.pop_same (b := true) (s := tpuv_u a)
      (by rw [h5]; rfl) (ExecLe.pop_nil (by rw [update_of_ne (by decide), h4]; rfl)
        (ExecLe.halt false _)))).cast (by simp) (by omega)
  | a + 1, c + 1, σ, h5, h4 => by
    have hb : ExecLe ntv_eqB σ (.norm (update (update σ 5 (tpuv_u a)) 4 (tpuv_u c))) 3 :=
      ExecLe.pop_same (b := true) (s := tpuv_u a) (by rw [h5]; rfl)
        (ExecLe.pop_same (b := true) (s := tpuv_u c)
          (by rw [update_of_ne (by decide), h4]; rfl) (ExecLe.skip _))
    have ih := ntv_ex_eq a c (update (update σ 5 (tpuv_u a)) 4 (tpuv_u c)) (by simp) (by simp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by omega)
    by_cases h : a = c
    · simp only [h, if_true]
      congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all
    · have h' : ¬ a + 1 = c + 1 := by omega
      simp only [h, h', if_false]

/-! ## The main loop -/

def ntv_oE : Cmd :=
  .pop 7 (.pop 8 (.halt true) (.halt false) (.halt false)) (.halt false) (.halt false)

def ntv_oF : Cmd := .seq (move 12 3) (.seq (move 3 8) ntv_eqL)

def ntv_oD : Cmd := .seq (move 12 3) (.seq (move 3 7) (.seq (move 8 3) (.seq ntv_pkL ntv_oF)))

def ntv_oC : Cmd :=
  .seq tpuv_aL (.seq (move 3 6) (.seq (move 5 4) (.seq (move 7 3) (.seq ntv_pkL ntv_oD))))

def ntv_oB : Cmd := .seq (move 6 3) (ntv_pe ntv_oE ntv_oC)

def ntv_oL : Cmd := .loop ntv_oB

/-- Cost of the main loop. -/
def ntv_To (K n : ℕ) : ℕ := (n + 1) * (50 * K + 100)

theorem ntv_sep_sub {X S U : List (List SatSym)} {x : List SatSym} (hX : ∀ r ∈ X, sep ∉ r)
    (h : X = S ++ x :: U) : ∀ r ∈ S ++ U, sep ∉ r := by
  intro r hr; apply hX r; rw [h]; simp only [List.mem_append, List.mem_cons] at hr ⊢; tauto

theorem ntv_len_sub {X S U : List (List SatSym)} {x : List SatSym} (h : X = S ++ x :: U) :
    (enc X).length = (enc (S ++ U)).length + 2 * x.length + 2 := by
  rw [h, ntv_enc_append, ntv_enc_append, List.length_append, List.length_append, ntv_enc_len]
  omega

theorem ntv_ex_oL (K : ℕ) : ∀ (T X Y : List (List SatSym)) (R : Str),
    (∀ r ∈ T, sep ∉ r) → (∀ r ∈ X, sep ∉ r) → (∀ r ∈ Y, sep ∉ r) →
    (enc T).length + (enc X).length + (enc Y).length ≤ K →
    ExecLe ntv_oL (ntv_st R (enc T).reverse (enc X).reverse (enc Y).reverse [] [] [] [])
      (.halt (ntv_go T X Y R)) (ntv_To K T.length)
  | [], X, Y, R, _, _, _, hK => by
    have m := ntv_mv63 (R := R) (P6 := (enc ([] : List (List SatSym))).reverse)
      (P7 := (enc X).reverse) (P8 := (enc Y).reverse) (C := []) (A := []) (B := [])
    have hE : ExecLe ntv_oE (ntv_st R [] (enc X).reverse (enc Y).reverse
        (enc ([] : List (List SatSym))).reverse.reverse [] [] []) (.halt (ntv_go [] X Y R)) 3 := by
      rcases X with _ | ⟨a, X'⟩
      · rcases Y with _ | ⟨b, Y'⟩
        · exact (ExecLe.pop_nil rfl (ExecLe.pop_nil rfl (ExecLe.halt true _))).cast
            (by simp [ntv_go]) (by omega)
        · obtain ⟨z, s, hz⟩ := ntv_rev_ne (b :: Y') (by simp)
          exact (ExecLe.pop_nil rfl (ExecLe.pop_same (b := z) (s := s) hz
            (ExecLe.halt false _))).cast (by simp [ntv_go]) (by omega)
      · obtain ⟨z, s, hz⟩ := ntv_rev_ne (a :: X') (by simp)
        exact (ExecLe.pop_same (b := z) (s := s) hz (ExecLe.halt false _)).cast
          (by simp [ntv_go]) (by omega)
    refine (ExecLe.loop_halt (m.seq_norm (ntv_ex_pe0 rfl hE))).cast rfl ?_
    simp [ntv_To, enc]
  | t :: T, X, Y, R, hT, hX, hY, hK => by
    have ht : sep ∉ t := hT t (by simp)
    have hT' : ∀ r ∈ T, sep ∉ r := fun r h => hT r (by simp [h])
    have hlt := ntv_enc_len t T
    have hTo : ntv_To K (t :: T).length = 50 * K + 100 + ntv_To K T.length := by
      simp [ntv_To]; ring
    rw [hTo]
    obtain ⟨x0, Q0, hQ0⟩ := kv_enc_ne t T
    have m1 := ntv_mv63 (R := R) (P6 := (enc (t :: T)).reverse) (P7 := (enc X).reverse)
      (P8 := (enc Y).reverse) (C := []) (A := []) (B := [])
    rw [List.reverse_reverse] at m1
    have a1 := tpuv_ex_aG t (ntv_st R [] (enc X).reverse (enc Y).reverse (enc (t :: T)) [] [] [])
      (enc T) [] ht (by rw [enc_cons]; rfl) rfl
    rw [ntv_u3, ntv_u5, List.append_nil] at a1
    have m2 := ntv_mv36 (R := R) (P7 := (enc X).reverse) (P8 := (enc Y).reverse) (Q := enc T)
      (C := []) (A := tpuv_u t.length) (B := [])
    have m3 := ntv_mv54 (R := R) (P6 := (enc T).reverse) (P7 := (enc X).reverse)
      (P8 := (enc Y).reverse) (Q := []) (A := tpuv_u t.length) (B := [])
    rw [tpuv_u_rev] at m3
    have m4 := ntv_mv73 (R := R) (P6 := (enc T).reverse) (P7 := (enc X).reverse)
      (P8 := (enc Y).reverse) (C := tpuv_u t.length) (A := []) (B := [])
    rw [List.reverse_reverse] at m4
    have pre : ∀ (r : Res) (T0 : ℕ), ExecLe (.seq ntv_pkL ntv_oD)
        (ntv_st R (enc T).reverse [] (enc Y).reverse (enc X) (tpuv_u t.length) [] []) r T0 →
        ExecLe ntv_oB (ntv_st R (enc (t :: T)).reverse (enc X).reverse (enc Y).reverse
          [] [] [] []) r (T0 + (10 * K + 30)) := by
      intro r T0 h
      have hQ : (ntv_st R [] (enc X).reverse (enc Y).reverse (enc (t :: T)) [] [] []) 3 =
          x0 :: Q0 := hQ0
      refine (m1.seq_norm (ntv_ex_pe hQ (a1.seq_norm (m2.seq_norm (m3.seq_norm
        (m4.seq_norm h)))))).cast rfl ?_
      simp only [List.length_reverse, tpuv_u_length]; omega
    have p1 := ntv_ex_pkL (P6 := (enc T).reverse) (P7 := []) (P8 := (enc Y).reverse)
      (C := tpuv_u t.length) X R [] [] hX
    rcases hpx : ntv_pk X R with _ | ⟨x, S, U, R1⟩
    · rw [hpx] at p1
      exact (ExecLe.loop_halt (pre _ _ (ExecLe.seq_halt p1))).cast (by simp [ntv_go, hpx])
        (by simp only [ntv_Ts]; omega)
    have hXe := ntv_pk_eq X R x S U R1 hpx
    have hXl := ntv_len_sub hXe
    rw [hpx] at p1
    simp only [ntv_pkR, List.append_nil] at p1
    have m5 := ntv_mv123 (R := R1) (P6 := (enc T).reverse) (P7 := []) (P8 := (enc Y).reverse)
      (Q := enc U) (C := tpuv_u t.length) (A := tpuv_u x.length) (B := (enc S).reverse)
    rw [List.reverse_reverse, ← ntv_enc_append] at m5
    have m6 := ntv_mv37 (R := R1) (P6 := (enc T).reverse) (P8 := (enc Y).reverse)
      (Q := enc (S ++ U)) (C := tpuv_u t.length) (A := tpuv_u x.length) (B := [])
    have m7 := ntv_mv83 (R := R1) (P6 := (enc T).reverse) (P7 := (enc (S ++ U)).reverse)
      (P8 := (enc Y).reverse) (C := tpuv_u t.length) (A := tpuv_u x.length) (B := [])
    rw [List.reverse_reverse] at m7
    have mid : ∀ (r : Res) (T0 : ℕ), ExecLe (.seq ntv_pkL ntv_oF)
        (ntv_st R1 (enc T).reverse (enc (S ++ U)).reverse [] (enc Y) (tpuv_u t.length)
          (tpuv_u x.length) []) r T0 →
        ExecLe ntv_oD (ntv_st R1 (enc T).reverse [] (enc Y).reverse (enc U) (tpuv_u t.length)
          (tpuv_u x.length) (enc S).reverse) r (T0 + (10 * K + 30)) := by
      intro r T0 h
      refine (m5.seq_norm (m6.seq_norm (m7.seq_norm h))).cast rfl ?_
      have : (enc S).length ≤ (enc (S ++ U)).length := by
        rw [ntv_enc_append, List.length_append]; omega
      simp only [List.length_reverse]; omega
    have p2 := ntv_ex_pkL (P6 := (enc T).reverse) (P7 := (enc (S ++ U)).reverse) (P8 := [])
      (C := tpuv_u t.length) Y R1 (tpuv_u x.length) [] hY
    rcases hpy : ntv_pk Y R1 with _ | ⟨y, S', U', R2⟩
    · rw [hpy] at p2
      exact (ExecLe.loop_halt (pre _ _ (p1.seq_norm (mid _ _ (ExecLe.seq_halt p2))))).cast
        (by simp [ntv_go, hpx, hpy]) (by simp only [ntv_Ts]; omega)
    have hYe := ntv_pk_eq Y R1 y S' U' R2 hpy
    have hYl := ntv_len_sub hYe
    rw [hpy] at p2
    simp only [ntv_pkR, List.append_nil] at p2
    have m8 := ntv_mv123 (R := R2) (P6 := (enc T).reverse) (P7 := (enc (S ++ U)).reverse)
      (P8 := []) (Q := enc U') (C := tpuv_u t.length)
      (A := tpuv_u y.length ++ tpuv_u x.length) (B := (enc S').reverse)
    rw [List.reverse_reverse, ← ntv_enc_append] at m8
    have m9 := ntv_mv38 (R := R2) (P6 := (enc T).reverse) (P7 := (enc (S ++ U)).reverse)
      (Q := enc (S' ++ U')) (C := tpuv_u t.length)
      (A := tpuv_u y.length ++ tpuv_u x.length) (B := [])
    have e := ntv_ex_eq (y.length + x.length) t.length
      (ntv_st R2 (enc T).reverse (enc (S ++ U)).reverse (enc (S' ++ U')).reverse []
        (tpuv_u t.length) (tpuv_u y.length ++ tpuv_u x.length) [])
      (by simp [ntv_st, tpuv_u_add]) rfl
    have hS' : (enc S').length ≤ (enc (S' ++ U')).length := by
      rw [ntv_enc_append, List.length_append]; omega
    have hcost : ntv_Ts X + ntv_Ts Y + (2 * (enc S').reverse.length + 2) +
        (2 * (enc (S' ++ U')).length + 2) + (3 * (y.length + x.length) + 3) + (10 * K + 30) +
        (10 * K + 30) ≤ 50 * K + 100 := by
      simp only [ntv_Ts, List.length_reverse]; omega
    by_cases heq : y.length + x.length = t.length
    · rw [if_pos heq, ntv_u5, ntv_u4] at e
      have ih := ntv_ex_oL K T (S ++ U) (S' ++ U') R2 hT' (ntv_sep_sub hX hXe)
        (ntv_sep_sub hY hYe) (by omega)
      refine (ExecLe.loop_norm (pre _ _ (p1.seq_norm (mid _ _ (p2.seq_norm (m8.seq_norm
        (m9.seq_norm e)))))) ih).cast ?_ (by omega)
      have : x.length + y.length = t.length := by omega
      simp [ntv_go, hpx, hpy, this]
    · rw [if_neg heq] at e
      refine (ExecLe.loop_halt (pre _ _ (p1.seq_norm (mid _ _ (p2.seq_norm (m8.seq_norm
        (m9.seq_norm e))))))).cast ?_ (by omega)
      have : ¬ x.length + y.length = t.length := by omega
      simp [ntv_go, hpx, hpy, this]

/-! ## The whole verifier -/

theorem ntv_spl_mem {α : Type} : ∀ (L : List α),
    (∀ a ∈ (ntv_spl L).1, a ∈ L) ∧ (∀ a ∈ (ntv_spl L).2.1, a ∈ L) ∧
      (∀ a ∈ (ntv_spl L).2.2, a ∈ L)
  | [] => by simp [ntv_spl]
  | [a] => by simp [ntv_spl]
  | [a, b] => by simp [ntv_spl]
  | a :: b :: c :: rs => by
    obtain ⟨h1, h2, h3⟩ := ntv_spl_mem rs
    refine ⟨?_, ?_, ?_⟩ <;> intro z hz <;> simp only [ntv_spl, List.mem_cons] at hz ⊢
    · rcases hz with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (h1 z h)))
    · rcases hz with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (h2 z h)))
    · rcases hz with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (h3 z h)))

theorem ntv_spl_enc : ∀ (L : List (List SatSym)),
    (enc (ntv_spl L).1).length + (enc (ntv_spl L).2.1).length + (enc (ntv_spl L).2.2).length =
      (enc L).length
  | [] => by simp [ntv_spl, enc]
  | [a] => by simp only [ntv_spl, ntv_enc_len]; simp [enc]
  | [a, b] => by simp only [ntv_spl, ntv_enc_len]; simp [enc]
  | a :: b :: c :: rs => by
    have := ntv_spl_enc rs
    simp only [ntv_spl, ntv_enc_len]; omega

theorem ntv_spl_len {α : Type} : ∀ (L : List α), (ntv_spl L).1.length ≤ L.length
  | [] => by simp [ntv_spl]
  | [a] => by simp [ntv_spl]
  | [a, b] => by simp [ntv_spl]
  | a :: b :: c :: rs => by
    have := ntv_spl_len rs
    simp only [ntv_spl, List.length_cons]; omega

def ntv_ver : Cmd := .seq phaseA (.seq (trimC 2) (.seq (move 2 3) (.seq ntv_spL ntv_oL)))

/-- Time bound of the verifier. -/
def ntv_Tver (n : ℕ) : ℕ := 20 * n + 20 + (10 * n + 10) + ntv_To (2 * n) n

theorem ntv_exec_ver (z : Str) :
    ExecLe ntv_ver (init [z]).stk (.halt (ntv_vres (dec z).1 (dec z).2)) (ntv_Tver z.length) := by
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
      ntv_st y [] [] [] (enc (clauses w)) [] [] [] := by
    funext j
    simp only [σ₂, σ₁, ntv_st, update_apply, enc, trunc]
    split_ifs <;> simp_all
  rw [hσ] at hM
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hcl := length_clauses_le w
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  have hel : (enc (clauses w)).length = 2 * (trunc w).length := by
    rw [enc, length_flatMap_ic]; rfl
  have hS := ntv_ex_spL (R := y) (clauses w) [] [] [] (sep_not_mem_clauses w)
  simp only [List.append_nil] at hS
  obtain ⟨m1, m2, m3⟩ := ntv_spl_mem (clauses w)
  have hR := ntv_ex_oL (2 * z.length) _ _ _ y
    (fun r hr => sep_not_mem_clauses w r (m1 r hr))
    (fun r hr => sep_not_mem_clauses w r (m2 r hr))
    (fun r hr => sep_not_mem_clauses w r (m3 r hr))
    (by rw [ntv_spl_enc]; omega)
  refine (hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm (hS.seq_norm hR)))).cast rfl ?_
  have hk : ntv_To (2 * z.length) (ntv_spl (clauses w)).1.length ≤
      ntv_To (2 * z.length) z.length :=
    Nat.mul_le_mul_right _ (by have := ntv_spl_len (clauses w); omega)
  simp only [htl, ntv_Tver, ntv_Ts, hel]
  omega

theorem ntv_Tver_le (n : ℕ) : ntv_Tver n ≤ tb 9 n := by
  unfold ntv_Tver ntv_To tb
  have h7 : 2 ^ 7 ≤ (n + 2) ^ 7 := Nat.pow_le_pow_left (by omega) 7
  have e : (n + 2) ^ 9 = (n + 2) * (n + 2) * (n + 2) ^ 7 := by ring
  have h1 : 20 * n + 20 + (10 * n + 10) + (n + 1) * (50 * (2 * n) + 100) ≤
      (n + 2) * (n + 2) * 128 := by
    nlinarith
  rw [e]
  exact h1.trans (Nat.mul_le_mul_left _ (by simpa using h7))

end Pnp.Karp.NumTS
