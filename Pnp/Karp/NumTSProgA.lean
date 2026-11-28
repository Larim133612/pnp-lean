import Pnp.Karp.NumTS
import Pnp.Karp.SeqRDProgA

/-!
# Unary NUMERICAL MATCHING WITH TARGET SUMS reduction program, part A: the row loop

State `srp_st` (`Pnp/Karp/SeqRDProgA.lean`): `0` the output `rv E`; `1` the code of the input
rows; `2` the row buffer; `3` temporary; `4` junk (a row counter); `5` `rv (uRow S)`
(`S = B + N`); `6` `rv (uRow N)`; `7` temporary for the subtraction; `9` junk (a copy of the
input).

* `ntp_sub a t`: for each bit of stack `a`, pop one bit of stack `t` (if any);
* `ntp_prT`, `ntp_prX`, `ntp_prY`: print a target row `uRow (S - a)`, an `X` row
  `uRow (N + a)`, a `Y` row `uRow a` (row buffer `rv (uRow a)`);
* `ntp_rowL`: the row loop; its body reads up to three rows (cycling through the three
  printers, which serves as the mod-3 counter); every row followed by more input is printed,
  the last row stays in the buffer.
-/

set_option linter.unusedSimpArgs false

namespace Pnp.Karp.NumTS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.ThreePartU Pnp.Karp.ThreePart Pnp.Karp.FourPartU Pnp.Karp.SeqRD

/-! ## Dropping bits -/

def ntp_sub (a t : ℕ) : Cmd :=
  .loop (.pop a .brk (.pop t .skip .skip .skip) (.pop t .skip .skip .skip))

theorem ntp_ex_sub {a t : ℕ} (hat : a ≠ t) : ∀ (l : Str) (σ : ℕ → Str), σ a = l →
    ExecLe (ntp_sub a t) σ (.norm (update (update σ a []) t ((σ t).drop l.length)))
      (3 * l.length + 2)
  | [], σ, h => (ExecLe.loop_brk (ExecLe.pop_nil h (ExecLe.brk _))).cast
      (by congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all) (by simp)
  | x :: l, σ, h => by
    have h1 : ExecLe (.pop a .brk (.pop t .skip .skip .skip) (.pop t .skip .skip .skip)) σ
        (.norm (update (update σ a l) t ((σ t).drop 1))) 3 := by
      refine ExecLe.pop_same h ?_
      rcases ht : σ t with _ | ⟨y, s⟩
      · refine (ExecLe.pop_nil (by rw [update_of_ne hat.symm, ht]) (ExecLe.skip _)).cast ?_
          (by omega)
        congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all
      · exact (ExecLe.pop_same (b := y) (s := s) (by rw [update_of_ne hat.symm, ht]) (ExecLe.skip _)).cast
          rfl (by omega)
    have ih := ntp_ex_sub hat l (update (update σ a l) t ((σ t).drop 1))
      (by rw [update_of_ne hat, update_self])
    refine (ExecLe.loop_norm h1 ih).cast ?_ (by simp; omega)
    congr 1; funext j; simp only [update_apply]
    split_ifs <;> simp_all [List.drop_drop, Nat.add_comm]

theorem ntp_drop_rv : ∀ (a n : ℕ), (rv (uRow n)).drop (2 * a) = rv (uRow (n - a))
  | 0, n => by simp
  | a + 1, 0 => by simp [uRow]
  | a + 1, n + 1 => by
    rw [fpup_rv_uRow_succ, show 2 * (a + 1) = 2 + 2 * a by ring, ← List.drop_drop]
    rw [show rv [pos] ++ rv (uRow n) = false :: true :: rv (uRow n) from rfl]
    simp only [List.drop_succ_cons, List.drop_zero]
    rw [ntp_drop_rv a n]; congr 2; omega

/-! ## The three printers -/

section
variable (o i rb c p d ac k x : Str)

theorem ntp_ex_dr7 :
    ExecLe (drain 7) (srp_st o i rb c p d ac k x) (.norm (srp_st o i rb c p d [] k x))
      (2 * ac.length + 2) :=
  (ExecLe.of (exec_drain 7 ac _ rfl)).cast (by rw [srp_u7]) le_rfl

end

def ntp_prT : Cmd :=
  .seq (copyVia 5 7 3) (.seq (ntp_sub 2 7) (.seq (copyVia 7 0 3) (.seq (drain 7)
    (pushList 0 (rv [sep])))))

theorem ntp_ex_prT (S a : ℕ) (E : List SatSym) (i c d k x : Str) :
    ExecLe ntp_prT (srp_st (rv E) i (rv (uRow a)) c (rv (uRow S)) d [] k x)
      (.norm (srp_st (rv (E ++ (uRow (S - a) ++ [sep]))) i [] c (rv (uRow S)) d [] k x))
      (30 * S + 10 * a + 20) := by
  have h1 := srp_ex_cp (rv E) i (rv (uRow a)) c (rv (uRow S)) d [] k x (a := 5) (b := 7)
    (by decide) (by decide) (by decide)
  simp only [srp_u7, srp_st5, srp_st7, List.append_nil] at h1
  have h2 := ntp_ex_sub (a := 2) (t := 7) (by decide) _
    (srp_st (rv E) i (rv (uRow a)) c (rv (uRow S)) d (rv (uRow S)) k x) rfl
  simp only [srp_u2, srp_u7, srp_st2, srp_st7, fpup_len_rv_uRow, ntp_drop_rv] at h2
  have h3 := srp_ex_cp (rv E) i [] c (rv (uRow S)) d (rv (uRow (S - a))) k x (a := 7) (b := 0)
    (by decide) (by decide) (by decide)
  simp only [srp_u0, srp_st7, srp_st0, ← rv_append] at h3
  have h4 := ntp_ex_dr7 (rv (E ++ uRow (S - a))) i [] c (rv (uRow S)) d (rv (uRow (S - a))) k x
  have h5 := srp_ex_em i [] c (rv (uRow S)) d [] k x (E ++ uRow (S - a)) [sep]
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm h5)))).cast ?_ ?_
  · simp
  · simp only [fpup_len_rv_uRow, List.length_cons, List.length_nil]; omega

def ntp_prX : Cmd :=
  .seq (copyVia 6 0 3) (.seq (copyVia 2 0 3) (.seq (drain 2) (pushList 0 (rv [sep]))))

theorem ntp_ex_prX (N a : ℕ) (E : List SatSym) (i c p ac k x : Str) :
    ExecLe ntp_prX (srp_st (rv E) i (rv (uRow a)) c p (rv (uRow N)) ac k x)
      (.norm (srp_st (rv (E ++ (uRow (N + a) ++ [sep]))) i [] c p (rv (uRow N)) ac k x))
      (20 * N + 20 * a + 20) := by
  have h1 := srp_ex_cp (rv E) i (rv (uRow a)) c p (rv (uRow N)) ac k x (a := 6) (b := 0)
    (by decide) (by decide) (by decide)
  simp only [srp_u0, srp_st6, srp_st0, ← rv_append] at h1
  have h2 := srp_ex_cp (rv (E ++ uRow N)) i (rv (uRow a)) c p (rv (uRow N)) ac k x (a := 2)
    (b := 0) (by decide) (by decide) (by decide)
  simp only [srp_u0, srp_st2, srp_st0, ← rv_append] at h2
  have h3 := srp_ex_dr2 (rv (E ++ uRow N ++ uRow a)) i (rv (uRow a)) c p (rv (uRow N)) ac k x
  have h4 := srp_ex_em i [] c p (rv (uRow N)) ac k x (E ++ uRow N ++ uRow a) [sep]
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm h4))).cast ?_ ?_
  · congr 2; unfold uRow; rw [List.replicate_add]; simp
  · simp only [fpup_len_rv_uRow, List.length_cons, List.length_nil]; omega

def ntp_prY : Cmd := .seq (copyVia 2 0 3) (.seq (drain 2) (pushList 0 (rv [sep])))

theorem ntp_ex_prY (a : ℕ) (E : List SatSym) (i c p d ac k x : Str) :
    ExecLe ntp_prY (srp_st (rv E) i (rv (uRow a)) c p d ac k x)
      (.norm (srp_st (rv (E ++ (uRow a ++ [sep]))) i [] c p d ac k x)) (20 * a + 20) := by
  have h2 := srp_ex_cp (rv E) i (rv (uRow a)) c p d ac k x (a := 2)
    (b := 0) (by decide) (by decide) (by decide)
  simp only [srp_u0, srp_st2, srp_st0, ← rv_append] at h2
  have h3 := srp_ex_dr2 (rv (E ++ uRow a)) i (rv (uRow a)) c p d ac k x
  have h4 := srp_ex_em i [] c p d ac k x (E ++ uRow a) [sep]
  refine (h2.seq_norm (h3.seq_norm h4)).cast ?_ ?_
  · simp
  · simp only [fpup_len_rv_uRow, List.length_cons, List.length_nil]; omega

/-! ## Reading a row -/

theorem ntp_ex_rd (r : List SatSym) (rows : List (List SatSym)) (o c p d ac k x : Str)
    (hr : sep ∉ r) :
    ExecLe fpup_rdRow (srp_st o (fpup_code (r :: rows)) [] c p d ac k x)
      (.norm (srp_st o (fpup_code rows) (rv (uRow r.length)) c p d ac k x))
      (6 * r.length + 4) := by
  have h1 := fpup_ex_rdRow r (fpup_code rows) (srp_st o (fpup_code (r :: rows)) [] c p d ac k x)
    hr (by rw [fpup_code_cons]; rfl)
  rw [srp_u1, srp_u2] at h1
  simpa only [srp_st2, List.append_nil] using h1

theorem ntp_code_ne (r : List SatSym) (rows : List (List SatSym)) :
    ∃ b M', fpup_code (r :: rows) = b :: M' := by
  rw [fpup_code_cons]
  rcases r with _ | ⟨s, r⟩
  · exact ⟨_, _, rfl⟩
  · cases s <;> exact ⟨_, _, rfl⟩

theorem ntp_code_nil : fpup_code [] = [] := rfl

/-! ## The row loop -/

def ntp_body : Cmd :=
  .seq fpup_rdRow (tpp_pk 1 (.seq ntp_prT (.seq fpup_rdRow (tpp_pk 1 (.seq ntp_prX
    (.seq fpup_rdRow (tpp_pk 1 ntp_prY)))))))

def ntp_rowL : Cmd := .loop ntp_body

/-- The printed rows (all but the last one), in blocks of three. -/
def ntp_O (S N : ℕ) : List (List SatSym) → List SatSym
  | r1 :: r2 :: r3 :: r4 :: rs => (uRow (S - r1.length) ++ [sep]) ++
      ((uRow (N + r2.length) ++ [sep]) ++ ((uRow r3.length ++ [sep]) ++ ntp_O S N (r4 :: rs)))
  | [r1, r2, _] => (uRow (S - r1.length) ++ [sep]) ++ (uRow (N + r2.length) ++ [sep])
  | [r1, _] => uRow (S - r1.length) ++ [sep]
  | _ => []

theorem ntp_O_eq (B N : ℕ) : ∀ (rows : List (List SatSym)) (j : ℕ), j % 3 = 0 →
    ntp_O (B + N) N rows = ((rows.dropLast.zipIdx j).map fun p =>
      uRow (nmtR B N p.2 p.1.length)).flatMap (· ++ [sep])
  | [], _, _ => by simp [ntp_O]
  | [_], _, _ => by simp [ntp_O]
  | [r1, _], j, hj => by simp [ntp_O, nmtR, hj]
  | [r1, r2, _], j, hj => by
    simp [ntp_O, nmtR, hj, show (j + 1) % 3 = 1 by omega]
  | r1 :: r2 :: r3 :: r4 :: rs, j, hj => by
    rw [ntp_O, ntp_O_eq B N (r4 :: rs) (j + 3) (by omega)]
    simp [nmtR, hj, show (j + 1) % 3 = 1 by omega, show (j + 1 + 1) % 3 = 2 by omega,
      show j + 1 + 1 + 1 = j + 3 by omega]

theorem ntp_ex_rowL (S N Z : ℕ) (hS : S ≤ Z) (hN : N ≤ Z) (c k x : Str) :
    ∀ (rows : List (List SatSym)) (E : List SatSym), (∀ r ∈ rows, sep ∉ r ∧ r.length ≤ Z) →
    ExecLe ntp_rowL (srp_st (rv E) (fpup_code rows) [] c (rv (uRow S)) (rv (uRow N)) [] k x)
      (.norm (srp_st (rv (E ++ ntp_O S N rows)) [] (rv (uRow (rows.getLastD []).length)) c
        (rv (uRow S)) (rv (uRow N)) [] k x))
      ((rows.length + 1) * (100 * Z + 100))
  | [], E, _ => by
    have h2 : ExecLe (tpp_pk 1 (.seq ntp_prT (.seq fpup_rdRow (tpp_pk 1 (.seq ntp_prX
        (.seq fpup_rdRow (tpp_pk 1 ntp_prY)))))))
        (srp_st (rv E) (fpup_code []) [] c (rv (uRow S)) (rv (uRow N)) [] k x)
        (.brk (srp_st (rv E) (fpup_code []) [] c (rv (uRow S)) (rv (uRow N)) [] k x)) 2 :=
      ExecLe.pop_nil rfl (ExecLe.brk _)
    refine (ExecLe.loop_brk ((fpup_ex_rdRow_nil _ rfl).seq_norm h2)).cast ?_ (by simp)
    simp [ntp_O, fpup_code, uRow]
  | [r], E, hr => by
    have hr1 := hr r List.mem_cons_self
    have h1 := ntp_ex_rd r [] (rv E) c (rv (uRow S)) (rv (uRow N)) [] k x hr1.1
    have h2 : ExecLe (tpp_pk 1 (.seq ntp_prT (.seq fpup_rdRow (tpp_pk 1 (.seq ntp_prX
        (.seq fpup_rdRow (tpp_pk 1 ntp_prY)))))))
        (srp_st (rv E) (fpup_code []) (rv (uRow r.length)) c (rv (uRow S)) (rv (uRow N)) [] k x)
        (.brk (srp_st (rv E) (fpup_code []) (rv (uRow r.length)) c (rv (uRow S)) (rv (uRow N))
          [] k x)) 2 :=
      ExecLe.pop_nil rfl (ExecLe.brk _)
    refine (ExecLe.loop_brk (h1.seq_norm h2)).cast ?_ ?_
    · simp [ntp_O, ntp_code_nil]
    · have := hr1.2; simp only [List.length_cons, List.length_nil]; nlinarith
  | [r1, r2], E, hr => by
    have hr1 := hr r1 (by simp)
    have hr2 := hr r2 (by simp)
    obtain ⟨b1, M1, hb1⟩ := ntp_code_ne r2 []
    have h1 := ntp_ex_rd r1 [r2] (rv E) c (rv (uRow S)) (rv (uRow N)) [] k x hr1.1
    have hT := ntp_ex_prT S r1.length E (fpup_code [r2]) c (rv (uRow N)) k x
    have h2 := ntp_ex_rd r2 [] (rv (E ++ (uRow (S - r1.length) ++ [sep]))) c (rv (uRow S))
      (rv (uRow N)) [] k x hr2.1
    have h3 : ExecLe (tpp_pk 1 (.seq ntp_prX (.seq fpup_rdRow (tpp_pk 1 ntp_prY))))
        (srp_st (rv (E ++ (uRow (S - r1.length) ++ [sep]))) (fpup_code []) (rv (uRow r2.length))
          c (rv (uRow S)) (rv (uRow N)) [] k x)
        (.brk (srp_st (rv (E ++ (uRow (S - r1.length) ++ [sep]))) (fpup_code [])
          (rv (uRow r2.length)) c (rv (uRow S)) (rv (uRow N)) [] k x)) 2 :=
      ExecLe.pop_nil rfl (ExecLe.brk _)
    have hb := h1.seq_norm (tpp_ex_pk _ (k := 1) hb1 (hT.seq_norm (h2.seq_norm h3)))
    refine (ExecLe.loop_brk hb).cast ?_ ?_
    · simp [ntp_O, ntp_code_nil]
    · have := hr1.2; have := hr2.2; simp only [List.length_cons, List.length_nil]; nlinarith
  | [r1, r2, r3], E, hr => by
    have hr1 := hr r1 (by simp)
    have hr2 := hr r2 (by simp)
    have hr3 := hr r3 (by simp)
    obtain ⟨b1, M1, hb1⟩ := ntp_code_ne r2 [r3]
    obtain ⟨b2, M2, hb2⟩ := ntp_code_ne r3 []
    have h1 := ntp_ex_rd r1 [r2, r3] (rv E) c (rv (uRow S)) (rv (uRow N)) [] k x hr1.1
    have hT := ntp_ex_prT S r1.length E (fpup_code [r2, r3]) c (rv (uRow N)) k x
    set E1 := E ++ (uRow (S - r1.length) ++ [sep])
    have h2 := ntp_ex_rd r2 [r3] (rv E1) c (rv (uRow S)) (rv (uRow N)) [] k x hr2.1
    have hX := ntp_ex_prX N r2.length E1 (fpup_code [r3]) c (rv (uRow S)) [] k x
    set E2 := E1 ++ (uRow (N + r2.length) ++ [sep])
    have h3 := ntp_ex_rd r3 [] (rv E2) c (rv (uRow S)) (rv (uRow N)) [] k x hr3.1
    have h4 : ExecLe (tpp_pk 1 ntp_prY)
        (srp_st (rv E2) (fpup_code []) (rv (uRow r3.length)) c (rv (uRow S)) (rv (uRow N)) [] k x)
        (.brk (srp_st (rv E2) (fpup_code []) (rv (uRow r3.length)) c (rv (uRow S))
          (rv (uRow N)) [] k x)) 2 :=
      ExecLe.pop_nil rfl (ExecLe.brk _)
    have hb := h1.seq_norm (tpp_ex_pk _ (k := 1) hb1 (hT.seq_norm (h2.seq_norm
      (tpp_ex_pk _ (k := 1) hb2 (hX.seq_norm (h3.seq_norm h4))))))
    refine (ExecLe.loop_brk hb).cast ?_ ?_
    · simp [ntp_O, ntp_code_nil, E2, E1]
    · have := hr1.2; have := hr2.2; have := hr3.2
      simp only [List.length_cons, List.length_nil]; nlinarith
  | r1 :: r2 :: r3 :: r4 :: rs, E, hr => by
    have hr1 := hr r1 (by simp)
    have hr2 := hr r2 (by simp)
    have hr3 := hr r3 (by simp)
    obtain ⟨b1, M1, hb1⟩ := ntp_code_ne r2 (r3 :: r4 :: rs)
    obtain ⟨b2, M2, hb2⟩ := ntp_code_ne r3 (r4 :: rs)
    obtain ⟨b3, M3, hb3⟩ := ntp_code_ne r4 rs
    have h1 := ntp_ex_rd r1 (r2 :: r3 :: r4 :: rs) (rv E) c (rv (uRow S)) (rv (uRow N)) [] k x
      hr1.1
    have hT := ntp_ex_prT S r1.length E (fpup_code (r2 :: r3 :: r4 :: rs)) c (rv (uRow N)) k x
    set E1 := E ++ (uRow (S - r1.length) ++ [sep])
    have h2 := ntp_ex_rd r2 (r3 :: r4 :: rs) (rv E1) c (rv (uRow S)) (rv (uRow N)) [] k x hr2.1
    have hX := ntp_ex_prX N r2.length E1 (fpup_code (r3 :: r4 :: rs)) c (rv (uRow S)) [] k x
    set E2 := E1 ++ (uRow (N + r2.length) ++ [sep])
    have h3 := ntp_ex_rd r3 (r4 :: rs) (rv E2) c (rv (uRow S)) (rv (uRow N)) [] k x hr3.1
    have hY := ntp_ex_prY r3.length E2 (fpup_code (r4 :: rs)) c (rv (uRow S)) (rv (uRow N)) [] k x
    set E3 := E2 ++ (uRow r3.length ++ [sep])
    have hb := h1.seq_norm (tpp_ex_pk _ (k := 1) hb1 (hT.seq_norm (h2.seq_norm
      (tpp_ex_pk _ (k := 1) hb2 (hX.seq_norm (h3.seq_norm (tpp_ex_pk _ (k := 1) hb3 hY)))))))
    have ih := ntp_ex_rowL S N Z hS hN c k x (r4 :: rs) E3
      (fun y hy => hr y (by simp at hy ⊢; tauto))
    refine (ExecLe.loop_norm hb ih).cast ?_ ?_
    · congr 3
      simp [ntp_O, E3, E2, E1]
    · have := hr1.2; have := hr2.2; have := hr3.2
      simp only [List.length_cons] at this ⊢; nlinarith

end Pnp.Karp.NumTS
