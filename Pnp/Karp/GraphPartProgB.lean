import Pnp.Karp.GraphPartProgA

/-!
# The GRAPH PARTITIONING reduction program, part B: the pair loops

State `gst` (`Pnp/Karp/GraphPartProgA.lean`).

* `gpp_in`: the inner pair loop: with `rv (uRow o)` on stack `9`, `rv (uRow s)` on stack `12`
  and the counter `k` on stack `11`, print the edges `(o, s), …, (o, s + k - 1)`
  (`gpp_inO o s k`);
* `gpp_pe`: the outer pair loop: with `rv (uRow o)` on stack `9` and the counter `a` on stack
  `10`, print `pairsE o a` (`gpp_peO o a`), leaving `rv (uRow (o + a))` on stack `9`;
* `gpp_itL`: for every row but the last one, turn the row into a counter and run `gpp_pe`
  (this prints `grpE 0 I`, `gpp_grO`);
* `gpp_sumL`: for every row but the last one, add its length to the counter on stack `4`.
-/

set_option linter.unusedSimpArgs false

namespace Pnp.Karp.GraphPart

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.ThreePartU Pnp.Karp.ThreePart Pnp.Karp.FourPartU Pnp.Karp.Partition Pnp.Karp.SeqRD

/-! ## The printed outputs -/

/-- The edges `(o, s), …, (o, s + k - 1)`, each as three rows. -/
def gpp_inO (o : ℕ) : ℕ → ℕ → List SatSym
  | _, 0 => []
  | s, k + 1 => uRow o ++ [sep] ++ uRow s ++ [sep, pos, sep] ++ gpp_inO o (s + 1) k

/-- The output of the outer pair loop. -/
def gpp_peO : ℕ → ℕ → List SatSym
  | _, 0 => []
  | o, a + 1 => gpp_inO o (o + 1) a ++ gpp_peO (o + 1) a

/-- The output of the item loop. -/
def gpp_grO : ℕ → List (List SatSym) → List SatSym
  | _, [] => []
  | o, r :: rs => gpp_peO o r.length ++ gpp_grO (o + r.length) rs

theorem gpp_inO_eq (o : ℕ) : ∀ (k s : ℕ), gpp_inO o s k =
    ((List.range k).flatMap fun q => [uRow o, uRow (s + q), [pos]]).flatMap (· ++ [sep])
  | 0, s => rfl
  | k + 1, s => by
    rw [gpp_inO, gpp_inO_eq o k (s + 1), List.range_succ_eq_map]
    simp [List.flatMap_map, Nat.add_assoc, Nat.add_comm 1]

theorem gpp_pairsE_succ (o a : ℕ) : pairsE o (a + 1) =
    (List.range a).flatMap (fun q => [uRow o, uRow (o + 1 + q), [pos]]) ++ pairsE (o + 1) a := by
  unfold pairsE
  rw [List.range_succ_eq_map, List.flatMap_cons]
  congr 1
  · rw [List.filter_cons_of_neg (by simp), List.filter_map]
    have e : List.filter ((fun x => decide (0 < x)) ∘ Nat.succ) (List.range a) =
        List.range a := List.filter_eq_self.2 (by simp)
    rw [e, List.flatMap_map]
    simp [Nat.add_assoc, Nat.add_comm 1]
  · rw [List.flatMap_map]
    refine List.flatMap_congr (fun p _ => ?_)
    rw [List.filter_cons_of_neg (by simp), List.filter_map, List.flatMap_map]
    have e : ((fun x => decide (p.succ < x)) ∘ Nat.succ) = fun x => decide (p < x) := by
      funext x; simp
    rw [e]
    refine List.flatMap_congr (fun q _ => ?_)
    simp [Nat.add_assoc, Nat.add_comm 1]

theorem gpp_peO_eq : ∀ (a o : ℕ), gpp_peO o a = (pairsE o a).flatMap (· ++ [sep])
  | 0, o => by simp [gpp_peO, pairsE]
  | a + 1, o => by
    rw [gpp_peO, gpp_peO_eq a (o + 1), gpp_inO_eq, gpp_pairsE_succ, List.flatMap_append]

theorem gpp_grO_eq : ∀ (I : List (List SatSym)) (o : ℕ),
    gpp_grO o I = (grpE o I).flatMap (· ++ [sep])
  | [], o => rfl
  | r :: rs, o => by
    rw [gpp_grO, gpp_grO_eq rs, gpp_peO_eq, grpE, List.flatMap_append]

/-! ## Basic steps on the state -/

section
variable (i b n s1 s2 s3 x r1 c q r2 : Str)

theorem gpp_ex_cp {a d : ℕ} (had : a ≠ d) (ha : a ≠ 3) (hd : d ≠ 3) (o : Str) :
    ExecLe (copyVia a d 3) (gst o i b n s1 s2 s3 x r1 c q r2)
      (.norm (update (gst o i b n s1 s2 s3 x r1 c q r2) d
        (gst o i b n s1 s2 s3 x r1 c q r2 a ++ gst o i b n s1 s2 s3 x r1 c q r2 d)))
      (5 * (gst o i b n s1 s2 s3 x r1 c q r2 a).length + 4) :=
  ExecLe.of (exec_copyVia had ha hd _ rfl)

theorem gpp_ex_em (E L : List SatSym) :
    ExecLe (pushList 0 (rv L)) (gst (rv E) i b n s1 s2 s3 x r1 c q r2)
      (.norm (gst (rv (E ++ L)) i b n s1 s2 s3 x r1 c q r2)) (2 * L.length + 1) :=
  (ExecLe.of (exec_pushList 0 (rv L) _)).cast (by rw [gst_u0, gst0, rv_append])
    (by simp only [rv, List.length_reverse, length_flatMap_ic]; omega)

end

theorem gpp_ex_pos {k : ℕ} (σ : ℕ → Str) (m : ℕ) (h : σ k = rv (uRow m)) :
    ExecLe (pushList k (rv [pos])) σ (.norm (update σ k (rv (uRow (m + 1))))) 3 :=
  (ExecLe.of (exec_pushList k _ _)).cast (by rw [h, fpup_rv_uRow_succ]) (by simp [fpup_rv_pos])

/-! ## The inner pair loop -/

def gpp_Y : Cmd :=
  .seq (copyVia 9 0 3) (.seq (pushList 0 (rv [sep])) (.seq (copyVia 12 0 3)
    (.seq (pushList 0 (rv [sep, pos, sep])) (pushList 12 (rv [pos])))))

def gpp_in : Cmd := .loop (.pop 11 .brk gpp_Y gpp_Y)

section
variable (i b n s1 s2 s3 x c : Str)

theorem gpp_ex_Y (o s : ℕ) (E : List SatSym) (q : Str) :
    ExecLe gpp_Y (gst (rv E) i b n s1 s2 s3 x (rv (uRow o)) c q (rv (uRow s)))
      (.norm (gst (rv (E ++ (uRow o ++ [sep] ++ uRow s ++ [sep, pos, sep]))) i b n s1 s2 s3 x
        (rv (uRow o)) c q (rv (uRow (s + 1)))))
      (10 * o + 10 * s + 30) := by
  have h1 := gpp_ex_cp i b n s1 s2 s3 x (rv (uRow o)) c q (rv (uRow s)) (a := 9) (d := 0)
    (by decide) (by decide) (by decide) (rv E)
  simp only [gst_u0, gst9, gst0, ← rv_append] at h1
  have h2 := gpp_ex_em i b n s1 s2 s3 x (rv (uRow o)) c q (rv (uRow s)) (E ++ uRow o) [sep]
  have h3 := gpp_ex_cp i b n s1 s2 s3 x (rv (uRow o)) c q (rv (uRow s)) (a := 12) (d := 0)
    (by decide) (by decide) (by decide) (rv (E ++ uRow o ++ [sep]))
  simp only [gst_u0, gst12, gst0, ← rv_append] at h3
  have h4 := gpp_ex_em i b n s1 s2 s3 x (rv (uRow o)) c q (rv (uRow s))
    (E ++ uRow o ++ [sep] ++ uRow s) [sep, pos, sep]
  have h5 := gpp_ex_pos (k := 12) (gst (rv (E ++ uRow o ++ [sep] ++ uRow s ++ [sep, pos, sep]))
    i b n s1 s2 s3 x (rv (uRow o)) c q (rv (uRow s))) s rfl
  simp only [gst_u12] at h5
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm h5)))).cast ?_ ?_
  · simp [List.append_assoc]
  · simp only [fpup_len_rv_uRow, List.length_cons, List.length_nil]; omega

theorem gpp_ex_in (Z o : ℕ) (ho : o ≤ Z) : ∀ (k s : ℕ) (E : List SatSym), s + k ≤ Z + 1 →
    ExecLe gpp_in (gst (rv E) i b n s1 s2 s3 x (rv (uRow o)) c (List.replicate k false)
      (rv (uRow s)))
      (.norm (gst (rv (E ++ gpp_inO o s k)) i b n s1 s2 s3 x (rv (uRow o)) c []
        (rv (uRow (s + k)))))
      (k * (20 * Z + 50) + 2)
  | 0, s, E, _ => (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast
      (by simp [gpp_inO]) (by omega)
  | k + 1, s, E, hs => by
    have hb : ExecLe (.pop 11 .brk gpp_Y gpp_Y)
        (gst (rv E) i b n s1 s2 s3 x (rv (uRow o)) c (List.replicate (k + 1) false)
          (rv (uRow s)))
        (.norm (gst (rv (E ++ (uRow o ++ [sep] ++ uRow s ++ [sep, pos, sep]))) i b n s1 s2 s3 x
          (rv (uRow o)) c (List.replicate k false) (rv (uRow (s + 1)))))
        (10 * o + 10 * s + 31) := by
      refine ExecLe.pop_same (s := List.replicate k false) rfl ?_
      rw [gst_u11]
      exact gpp_ex_Y i b n s1 s2 s3 x c o s E _
    have ih := gpp_ex_in Z o ho k (s + 1) (E ++ (uRow o ++ [sep] ++ uRow s ++ [sep, pos, sep]))
      (by omega)
    refine (ExecLe.loop_norm hb ih).cast ?_ ?_
    · simp [gpp_inO, List.append_assoc, Nat.add_assoc, Nat.add_comm 1]
    · nlinarith

end

/-! ## The outer pair loop -/

def gpp_X : Cmd :=
  .seq (copyVia 10 11 3) (.seq (copyVia 9 12 3) (.seq (pushList 12 (rv [pos])) (.seq gpp_in
    (.seq (drain 12) (pushList 9 (rv [pos]))))))

def gpp_pe : Cmd := .loop (.pop 10 .brk gpp_X gpp_X)

/-- The time bound of the outer pair loop. -/
def gpp_Tpe (Z : ℕ) : ℕ := Z * ((Z + 1) * (20 * Z + 50) + 30 * Z + 40) + 2

section
variable (i b n s1 s2 s3 x : Str)

theorem gpp_ex_X (Z o a : ℕ) (E : List SatSym) (h : o + a + 1 ≤ Z) :
    ExecLe gpp_X (gst (rv E) i b n s1 s2 s3 x (rv (uRow o)) (List.replicate a false) [] [])
      (.norm (gst (rv (E ++ gpp_inO o (o + 1) a)) i b n s1 s2 s3 x (rv (uRow (o + 1)))
        (List.replicate a false) [] []))
      ((Z + 1) * (20 * Z + 50) + 30 * Z + 39) := by
  have h1 := gpp_ex_cp i b n s1 s2 s3 x (rv (uRow o)) (List.replicate a false) [] []
    (a := 10) (d := 11) (by decide) (by decide) (by decide) (rv E)
  simp only [gst_u11, gst10, gst11, List.append_nil] at h1
  have h2 := gpp_ex_cp i b n s1 s2 s3 x (rv (uRow o)) (List.replicate a false)
    (List.replicate a false) [] (a := 9) (d := 12) (by decide) (by decide) (by decide) (rv E)
  simp only [gst_u12, gst9, gst12, List.append_nil] at h2
  have h3 := gpp_ex_pos (k := 12) (gst (rv E) i b n s1 s2 s3 x (rv (uRow o))
    (List.replicate a false) (List.replicate a false) (rv (uRow o))) o rfl
  simp only [gst_u12] at h3
  have h4 := gpp_ex_in i b n s1 s2 s3 x (List.replicate a false) Z o (by omega) a (o + 1) E
    (by omega)
  have h5 := (ExecLe.of (exec_drain 12 _ (gst (rv (E ++ gpp_inO o (o + 1) a)) i b n s1 s2 s3 x
    (rv (uRow o)) (List.replicate a false) [] (rv (uRow (o + 1 + a)))) rfl))
  simp only [gst_u12] at h5
  have h6 := gpp_ex_pos (k := 9) (gst (rv (E ++ gpp_inO o (o + 1) a)) i b n s1 s2 s3 x
    (rv (uRow o)) (List.replicate a false) [] []) o rfl
  simp only [gst_u9] at h6
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm h6))))).cast rfl ?_
  simp only [gst12, fpup_len_rv_uRow, List.length_replicate]
  have e1 : a * (20 * Z + 50) ≤ Z * (20 * Z + 50) := Nat.mul_le_mul_right _ (by omega)
  nlinarith [e1]

theorem gpp_ex_pe (Z : ℕ) : ∀ (a o : ℕ) (E : List SatSym), o + a ≤ Z →
    ExecLe gpp_pe (gst (rv E) i b n s1 s2 s3 x (rv (uRow o)) (List.replicate a false) [] [])
      (.norm (gst (rv (E ++ gpp_peO o a)) i b n s1 s2 s3 x (rv (uRow (o + a))) [] [] []))
      (a * ((Z + 1) * (20 * Z + 50) + 30 * Z + 40) + 2)
  | 0, o, E, _ => (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast
      (by simp [gpp_peO]) (by omega)
  | a + 1, o, E, h => by
    have hb : ExecLe (.pop 10 .brk gpp_X gpp_X)
        (gst (rv E) i b n s1 s2 s3 x (rv (uRow o)) (List.replicate (a + 1) false) [] [])
        (.norm (gst (rv (E ++ gpp_inO o (o + 1) a)) i b n s1 s2 s3 x (rv (uRow (o + 1)))
          (List.replicate a false) [] []))
        ((Z + 1) * (20 * Z + 50) + 30 * Z + 40) := by
      refine ExecLe.pop_same (s := List.replicate a false) rfl ?_
      rw [gst_u10]
      exact gpp_ex_X i b n s1 s2 s3 x Z o a E (by omega)
    have ih := gpp_ex_pe Z a (o + 1) (E ++ gpp_inO o (o + 1) a) (by omega)
    refine (ExecLe.loop_norm hb ih).cast ?_ ?_
    · simp [gpp_peO, List.append_assoc, Nat.add_assoc, Nat.add_comm 1]
    · nlinarith

end

end Pnp.Karp.GraphPart
