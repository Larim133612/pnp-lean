import Pnp.Karp.DegConnNP
import Pnp.Karp.BiConn

/-!
# MINIMUM 2-CONNECTED SUBGRAPH ∈ NP: deleting a vertex from a matrix

`bcv_delL` reads the code of a matrix `B` (stack `3`) symbol by symbol and writes (reversed, on
stack `9`) the code of the matrix `bcv_del z B` with row `z` and column `z` removed.  The row
state (stack `6`) is `1^(z-u) 0` in row `u ≤ z` and empty after row `z`; the column state (stack
`7`) is reset to `1^z 0` (`bcv_czR z`, from the unary `z` on stack `11`) at every `sep`.

* `bcv_dF`: what the loop computes;
* `bcv_ex_delL`: the loop terminates as `bcv_dF` says;
* `bcv_dF_rows`: on the code of `B` the output is the code of `bcv_del z B`.
-/

namespace Pnp.Karp.BiConn

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest Pnp.Karp.SubIso Pnp.Karp.MinEqDi

/-- The matrix `B` without row `z` and column `z`. -/
def bcv_del (z : ℕ) (B : List (List SatSym)) : List (List SatSym) :=
  (B.eraseIdx z).map (·.eraseIdx z)

/-- The reset value of the column state. -/
def bcv_czR (z : ℕ) : Str := List.replicate z true ++ [false]

/-- What the deletion loop computes: output symbols, final row and column state. -/
def bcv_dF (z : ℕ) : List SatSym → Str → Str → List SatSym × Str × Str
  | [], rz, cz => ([], rz, cz)
  | x :: l, rz, cz =>
    if x = sep then
      (if rz.head? = some false then (bcv_dF z l rz.tail (bcv_czR z)).1
        else sep :: (bcv_dF z l rz.tail (bcv_czR z)).1, (bcv_dF z l rz.tail (bcv_czR z)).2)
    else if rz.head? = some false then bcv_dF z l rz cz
    else (if cz.head? = some false then (bcv_dF z l rz cz.tail).1
        else x :: (bcv_dF z l rz cz.tail).1, (bcv_dF z l rz cz.tail).2)

/-! ## The program -/

def bcv_emit (b1 b2 : Bool) : Cmd := .seq (.push 9 b1) (.push 9 b2)
def bcv_colC (b1 b2 : Bool) : Cmd := .pop 7 (bcv_emit b1 b2) .skip (bcv_emit b1 b2)
def bcv_symC (b1 b2 : Bool) : Cmd :=
  .pop 6 (bcv_colC b1 b2) (.push 6 false) (.seq (.push 6 true) (bcv_colC b1 b2))
def bcv_rst : Cmd := .seq (drain 7) (.seq (.push 7 false) (copyVia 11 7 10))
def bcv_sepC : Cmd := .seq (.pop 6 (bcv_emit false false) .skip (bcv_emit false false)) bcv_rst
def bcv_dB : Cmd :=
  .pop 3 .brk (.pop 3 (.halt false) bcv_sepC (bcv_symC false true))
    (.pop 3 (.halt false) (bcv_symC true false) (bcv_symC true true))
def bcv_delL : Cmd := .loop bcv_dB

/-! ## One symbol -/

theorem bcv_popT {k : ℕ} {cn cf ct : Cmd} {s s' : hv_HS} {Y : Str} {r : Res} {T : ℕ}
    (hk : s.st k = true :: Y) (he : update s.st k Y = s'.st) (h : ExecLe ct s'.st r T) :
    ExecLe (.pop k cn cf ct) s.st r (T + 1) :=
  ExecLe.pop_cons hk (by rw [he]; exact h)

theorem bcv_popF {k : ℕ} {cn cf ct : Cmd} {s s' : hv_HS} {Y : Str} {r : Res} {T : ℕ}
    (hk : s.st k = false :: Y) (he : update s.st k Y = s'.st) (h : ExecLe cf s'.st r T) :
    ExecLe (.pop k cn cf ct) s.st r (T + 1) :=
  ExecLe.pop_cons hk (by rw [he]; exact h)

theorem bcv_ex_emit (b1 b2 : Bool) (s : hv_HS) :
    ExecLe (bcv_emit b1 b2) s.st (.norm {s with S := b2 :: b1 :: s.S}.st) 2 :=
  ((ExecLe.push 9 b1 _).seq_norm (ExecLe.push 9 b2 _)).cast (by simp) le_rfl

theorem bcv_ex_colC (b1 b2 : Bool) (s : hv_HS) :
    ExecLe (bcv_colC b1 b2) s.st (.norm {s with Y := s.Y.tail, S := (if s.Y.head? = some false then [] else [b2, b1]) ++ s.S}.st) 3 := by
  obtain ⟨R, M, P, Q, N, I, X, Y, Z, S, T, K, XC, F, H, RF, CT, CC, G⟩ := s
  rcases Y with _ | ⟨b, Y⟩
  · exact (ExecLe.pop_nil rfl (bcv_ex_emit b1 b2 _)).cast (by simp) (by omega)
  · cases b
    · exact (ExecLe.pop_cons (b := false) (s := Y) rfl
        ((ExecLe.skip _).cast rfl le_rfl)).cast (by simp) (by omega)
    · exact (bcv_popT (Y := Y) rfl (by simp)
        (bcv_ex_emit b1 b2 ⟨R, M, P, Q, N, I, X, Y, Z, S, T, K, XC, F, H, RF, CT, CC, G⟩)).cast (by simp) (by omega)

/-- One non-`sep` symbol with code `[b1, b2]`. -/
theorem bcv_ex_symC (b1 b2 : Bool) (s : hv_HS) :
    ExecLe (bcv_symC b1 b2) s.st
      (.norm (if s.X.head? = some false then s else {s with Y := s.Y.tail, S := (if s.Y.head? = some false then [] else [b2, b1]) ++ s.S}).st) 5 := by
  obtain ⟨R, M, P, Q, N, I, X, Y, Z, S, T, K, XC, F, H, RF, CT, CC, G⟩ := s
  rcases X with _ | ⟨b, X⟩
  · exact (ExecLe.pop_nil rfl (bcv_ex_colC b1 b2 _)).cast (by simp) (by omega)
  · cases b
    · exact (ExecLe.pop_cons (b := false) (s := X) rfl
        ((ExecLe.push 6 false _).cast rfl le_rfl)).cast (by simp) (by omega)
    · have h1 : ExecLe (.push 6 true)
          (⟨R, M, P, Q, N, I, X, Y, Z, S, T, K, XC, F, H, RF, CT, CC, G⟩ : hv_HS).st
          (.norm (⟨R, M, P, Q, N, I, true :: X, Y, Z, S, T, K, XC, F, H, RF, CT, CC, G⟩ : hv_HS).st)
          1 := (ExecLe.push 6 true _).cast (by simp) le_rfl
      have h := h1.seq_norm
        (bcv_ex_colC b1 b2 ⟨R, M, P, Q, N, I, true :: X, Y, Z, S, T, K, XC, F, H, RF, CT, CC, G⟩)
      exact (bcv_popT (Y := X) rfl (by simp) h).cast (by simp) (by omega)

theorem bcv_ex_rst (z : ℕ) (s : hv_HS) (hT : s.T = []) (hK : s.K = List.replicate z true) :
    ExecLe bcv_rst s.st (.norm {s with Y := bcv_czR z}.st) (2 * s.Y.length + 5 * z + 7) := by
  have h1 := hv_ex_drain 7 s.st
  simp only [hv_st7, hv_u7] at h1
  have h2 := ExecLe.push 7 false {s with Y := []}.st
  simp only [hv_st7, hv_u7] at h2
  have h3 := hv_ex_copy (a := 11) (b := 7) (by decide) (by decide) (by decide)
    {s with Y := [false]}.st hT
  simp only [hv_st11, hv_st7, hv_u7] at h3
  refine (h1.seq_norm (h2.seq_norm h3)).cast (by simp [bcv_czR, hK]) (by simp [hK]; omega)

theorem bcv_ex_sepC (z : ℕ) (s : hv_HS) (hT : s.T = []) (hK : s.K = List.replicate z true) :
    ExecLe bcv_sepC s.st (.norm {s with X := s.X.tail, Y := bcv_czR z, S := (if s.X.head? = some false then [] else [false, false]) ++ s.S}.st)
      (2 * s.Y.length + 5 * z + 11) := by
  have hp : ExecLe (.pop 6 (bcv_emit false false) .skip (bcv_emit false false)) s.st
      (.norm {s with X := s.X.tail, S := (if s.X.head? = some false then [] else [false, false]) ++ s.S}.st) 3 := by
    obtain ⟨R, M, P, Q, N, I, X, Y, Z, S, T, K, XC, F, H, RF, CT, CC, G⟩ := s
    rcases X with _ | ⟨b, X⟩
    · exact (ExecLe.pop_nil rfl (bcv_ex_emit false false _)).cast (by simp) (by omega)
    · cases b
      · exact (ExecLe.pop_cons (b := false) (s := X) rfl
          ((ExecLe.skip _).cast rfl le_rfl)).cast (by simp) (by omega)
      · exact (bcv_popT (Y := X) rfl (by simp)
        (bcv_ex_emit false false ⟨R, M, P, Q, N, I, X, Y, Z, S, T, K, XC, F, H, RF, CT, CC, G⟩)).cast (by simp)
          (by omega)
  have h2 := bcv_ex_rst z {s with X := s.X.tail, S := (if s.X.head? = some false then [] else [false, false]) ++ s.S} hT hK
  exact (hp.seq_norm h2).cast rfl (by simp; omega)

/-- The state after one symbol `x` (rest of the code `L`). -/
def bcv_dSt (z : ℕ) (s : hv_HS) (L : Str) (x : SatSym) : hv_HS :=
  if x = sep then {s with Q := L, X := s.X.tail, Y := bcv_czR z, S := (if s.X.head? = some false then [] else [false, false]) ++ s.S}
  else if s.X.head? = some false then {s with Q := L}
  else {s with Q := L, Y := s.Y.tail, S := (if s.Y.head? = some false then [] else (ic x).reverse) ++ s.S}

theorem bcv_ex_dB (z : ℕ) (x : SatSym) (L : Str) (s : hv_HS) (hQ : s.Q = ic x ++ L)
    (hT : s.T = []) (hK : s.K = List.replicate z true) :
    ExecLe bcv_dB s.st (.norm (bcv_dSt z s L x).st) (2 * s.Y.length + 5 * z + 13) := by
  have e : ∀ b : Bool, update (update s.st 3 (b :: L)) 3 L = {s with Q := L}.st := by
    intro b; simp
  cases x with
  | sep =>
    have h1 := bcv_ex_sepC z {s with Q := L} hT hK
    exact (ExecLe.pop_cons (b := false) (s := false :: L) (by simp [hQ, ic])
      (ExecLe.pop_cons (b := false) (s := L) (by simp) (e false ▸ h1))).cast
      (by simp [bcv_dSt]) (by simp)
  | zero =>
    have h1 := bcv_ex_symC false true {s with Q := L}
    exact (ExecLe.pop_cons (b := false) (s := true :: L) (by simp [hQ, ic])
      (ExecLe.pop_cons (b := true) (s := L) (by simp) (e true ▸ h1))).cast
      (by simp only [bcv_dSt]; split_ifs <;> simp_all [ic]) (by omega)
  | pos =>
    have h1 := bcv_ex_symC true false {s with Q := L}
    exact (ExecLe.pop_cons (b := true) (s := false :: L) (by simp [hQ, ic])
      (ExecLe.pop_cons (b := false) (s := L) (by simp) (e false ▸ h1))).cast
      (by simp only [bcv_dSt]; split_ifs <;> simp_all [ic]) (by omega)
  | neg =>
    have h1 := bcv_ex_symC true true {s with Q := L}
    exact (ExecLe.pop_cons (b := true) (s := true :: L) (by simp [hQ, ic])
      (ExecLe.pop_cons (b := true) (s := L) (by simp) (e true ▸ h1))).cast
      (by simp only [bcv_dSt]; split_ifs <;> simp_all [ic]) (by omega)

/-! ## The loop -/

theorem bcv_ex_delL (z : ℕ) : ∀ (l : List SatSym) (s : hv_HS), s.Q = l.flatMap ic →
    s.T = [] → s.K = List.replicate z true → s.Y.length ≤ z + 1 →
    ExecLe bcv_delL s.st (.norm {s with Q := [], X := (bcv_dF z l s.X s.Y).2.1, Y := (bcv_dF z l s.X s.Y).2.2, S := ((bcv_dF z l s.X s.Y).1.flatMap ic).reverse ++ s.S}.st) ((l.length + 1) * (7 * z + 20))
  | [], s, hQ, _, _, _ => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using hQ) (ExecLe.brk _))).cast ?_ ?_
    · congr 1; cases s; simp_all [bcv_dF]
    · simp
  | x :: l, s, hQ, hT, hK, hY => by
    have h1 := bcv_ex_dB z x (l.flatMap ic) s (by simp [hQ]) hT hK
    set s1 := bcv_dSt z s (l.flatMap ic) x
    have hY1 : s1.Y.length ≤ z + 1 := by
      simp only [s1, bcv_dSt]; split_ifs <;> simp [bcv_czR] <;> omega
    have ih := bcv_ex_delL z l s1 (by simp only [s1, bcv_dSt]; split_ifs <;> rfl)
      (by simp only [s1, bcv_dSt]; split_ifs <;> simpa using hT)
      (by simp only [s1, bcv_dSt]; split_ifs <;> simpa using hK) hY1
    refine (ExecLe.loop_norm h1 ih).cast ?_ ?_
    · simp only [s1, bcv_dSt, bcv_dF]
      by_cases hx : x = sep
      · subst hx
        by_cases hr : s.X.head? = some false <;> simp [hr, ic]
      · by_cases hr : s.X.head? = some false
        · simp [hx, hr]
        · by_cases hc : s.Y.head? = some false <;> simp [hx, hr, hc]
    · simp only [List.length_cons]; nlinarith

/-! ## What the loop computes -/

theorem bcv_dF_len (z : ℕ) : ∀ (l : List SatSym) (rz cz : Str), cz.length ≤ z + 1 →
    (bcv_dF z l rz cz).2.1.length ≤ rz.length ∧ (bcv_dF z l rz cz).2.2.length ≤ z + 1
  | [], rz, cz, h => by simp [bcv_dF, h]
  | x :: l, rz, cz, h => by
    by_cases hx : x = sep
    · have ih := bcv_dF_len z l rz.tail (bcv_czR z) (by simp [bcv_czR])
      simp only [bcv_dF, hx, if_true]
      constructor
      · exact le_trans ih.1 (by simp)
      · exact ih.2
    · by_cases hr : rz.head? = some false
      · simp only [bcv_dF, hx, if_false, hr, if_true]
        exact bcv_dF_len z l rz cz h
      · have ih := bcv_dF_len z l rz cz.tail (by simp; omega)
        simp only [bcv_dF, hx, if_false, hr]
        exact ih

theorem bcv_dF_olen (z : ℕ) : ∀ (l : List SatSym) (rz cz : Str),
    (bcv_dF z l rz cz).1.length ≤ l.length
  | [], rz, cz => by simp [bcv_dF]
  | x :: l, rz, cz => by
    have h1 := bcv_dF_olen z l rz.tail (bcv_czR z)
    have h2 := bcv_dF_olen z l rz cz
    have h3 := bcv_dF_olen z l rz cz.tail
    simp only [bcv_dF]
    split_ifs <;> simp <;> omega

/-- The entries of a row that survive the column state `cz`. -/
def bcv_colF : List SatSym → Str → List SatSym
  | [], _ => []
  | x :: r, cz => (if cz.head? = some false then [] else [x]) ++ bcv_colF r cz.tail

theorem bcv_colF_nil : ∀ r : List SatSym, bcv_colF r [] = r
  | [] => rfl
  | x :: r => by simp [bcv_colF, bcv_colF_nil r]

theorem bcv_colF_rep : ∀ (r : List SatSym) (j : ℕ),
    bcv_colF r (List.replicate j true ++ [false]) = r.eraseIdx j
  | [], _ => by simp [bcv_colF]
  | x :: r, 0 => by simp [bcv_colF, bcv_colF_nil]
  | x :: r, j + 1 => by
    simp [bcv_colF, List.replicate_succ, bcv_colF_rep r j]

theorem bcv_colF_czR (r : List SatSym) (z : ℕ) : bcv_colF r (bcv_czR z) = r.eraseIdx z :=
  bcv_colF_rep r z

theorem bcv_dF_row (z : ℕ) (rz : Str) (hrz : rz.head? ≠ some false) (l : List SatSym) :
    ∀ (r : List SatSym) (cz : Str), sep ∉ r → bcv_dF z (r ++ l) rz cz =
      (bcv_colF r cz ++ (bcv_dF z l rz (cz.drop r.length)).1,
        (bcv_dF z l rz (cz.drop r.length)).2)
  | [], cz, _ => by simp [bcv_colF]
  | x :: r, cz, h => by
    have hx : x ≠ sep := fun e => h (by simp [e])
    have ih := bcv_dF_row z rz hrz l r cz.tail (fun e => h (by simp [e]))
    simp only [List.cons_append, bcv_dF, hx, if_false, hrz, ih, bcv_colF, List.length_cons,
      List.drop_tail]
    by_cases hc : cz.head? = some false
    · simp [hc]
    · simp [hc]

theorem bcv_dF_skip (z : ℕ) (rz : Str) (hrz : rz.head? = some false) (l : List SatSym) :
    ∀ (r : List SatSym) (cz : Str), sep ∉ r → bcv_dF z (r ++ l) rz cz = bcv_dF z l rz cz
  | [], cz, _ => rfl
  | x :: r, cz, h => by
    have hx : x ≠ sep := fun e => h (by simp [e])
    simp only [List.cons_append, bcv_dF, hx, if_false, hrz, if_true]
    exact bcv_dF_skip z rz hrz l r cz (fun e => h (by simp [e]))

theorem bcv_dF_after (z : ℕ) : ∀ B : List (List SatSym), (∀ r ∈ B, sep ∉ r) →
    (bcv_dF z (B.flatMap (· ++ [sep])) [] (bcv_czR z)).1 =
      (B.map (·.eraseIdx z)).flatMap (· ++ [sep])
  | [], _ => rfl
  | r :: B, h => by
    have ih := bcv_dF_after z B (fun r' hr' => h r' (by simp [hr']))
    rw [List.flatMap_cons, List.append_assoc, bcv_dF_row z [] (by simp) _ r _ (h r (by simp))]
    simp only [List.singleton_append, bcv_dF, if_true, List.tail_nil, List.head?_nil,
      reduceCtorEq, if_false, ih, bcv_colF_czR, List.map_cons, List.flatMap_cons,
      List.append_assoc, List.singleton_append]

theorem bcv_dF_before (z : ℕ) : ∀ (B : List (List SatSym)) (j : ℕ), (∀ r ∈ B, sep ∉ r) →
    (bcv_dF z (B.flatMap (· ++ [sep])) (List.replicate j true ++ [false]) (bcv_czR z)).1 =
      ((B.eraseIdx j).map (·.eraseIdx z)).flatMap (· ++ [sep])
  | [], _, _ => by simp [bcv_dF]
  | r :: B, 0, h => by
    rw [List.flatMap_cons, List.append_assoc, bcv_dF_skip z _ (by simp) _ r _ (h r (by simp))]
    simp only [List.replicate_zero, List.nil_append, List.singleton_append, bcv_dF, if_true,
      List.head?_cons, List.tail_cons, List.eraseIdx_cons_zero]
    exact bcv_dF_after z B (fun r' hr' => h r' (by simp [hr']))
  | r :: B, j + 1, h => by
    have ih := bcv_dF_before z B j (fun r' hr' => h r' (by simp [hr']))
    rw [List.flatMap_cons, List.append_assoc,
      bcv_dF_row z _ (by simp [List.replicate_succ]) _ r _ (h r (by simp))]
    simp only [List.singleton_append, bcv_dF, if_true, List.replicate_succ, List.cons_append,
      List.head?_cons, List.tail_cons, Option.some.injEq, Bool.true_eq_false, if_false,
      bcv_colF_czR, List.eraseIdx_cons_succ, List.map_cons, List.flatMap_cons,
      List.append_assoc, List.nil_append]
    rw [ih]

/-- On the code of `B` the loop writes the code of `bcv_del z B`. -/
theorem bcv_dF_rows (z : ℕ) (B : List (List SatSym)) (h : ∀ r ∈ B, sep ∉ r) :
    (bcv_dF z (B.flatMap (· ++ [sep])) (bcv_czR z) (bcv_czR z)).1 =
      (bcv_del z B).flatMap (· ++ [sep]) :=
  bcv_dF_before z B z h

end Pnp.Karp.BiConn
