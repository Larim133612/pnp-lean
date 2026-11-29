import Pnp.Karp.IndMatchVerB

/-!
# INDUCED MATCHING ∈ NP: the check phase

`imv_CHK` runs between the first row and the main loop of the INDEPENDENT SET verifier
(`Pnp/Karp/IndSetVer.lean`), from the state `st1 y (enc rows) [] [] K 0 false`.  With
`n = |rows|`, the certificate is `y = B ++ A`: `B = hv_tk n y` (the first `n` bits) and
`A = y.drop n`.  The phase checks

* `A ∩ B = ∅` (`imv_dsL`);
* every `a ∈ A` has a `pos` entry to some `b ∈ B` (`imv_sfC` over `A` with `hv_edgeC`);
* `imv_tripB rows A B B`, `imv_tripB rows B A A`, `imv_tripB rows B A B` (`imv_trip`);

and leaves `st1 A (enc rows) [] [] K 0 false`, so that the main loop checks that `A` is an
independent set of at least `K` vertices.

* `imv_ex_CHK`: halt `false` unless `imv_chkB rows y`, otherwise the state above.
-/

namespace Pnp.Karp.IndMatch

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.MTsp Pnp.Karp.TFIS

theorem imv_seqIf {c d : Cmd} {σ σ' : ℕ → Str} {r : Res} {b b' : Bool} {T T' : ℕ}
    (h1 : ExecLe c σ (if b then .norm σ' else .halt false) T)
    (h2 : ExecLe d σ' (if b' then r else .halt false) T') :
    ExecLe (.seq c d) σ (if b && b' then r else .halt false) (T + T') := by
  cases b
  · simp only [Bool.false_eq_true, if_false] at h1
    exact (ExecLe.seq_halt h1).cast (by simp) (by omega)
  · simp only [if_true] at h1
    exact (h1.seq_norm h2).cast (by simp) le_rfl

/-- The records of the check phase. -/
def imv_st (R M P Q N I X Y : Str) : hv_HS :=
  ⟨R, M, P, Q, N, I, X, Y, [], [], [], [], [], [], [], [], [], [], []⟩

/-! ## Setup -/

def imv_pre : Cmd :=
  .seq (move 4 2) (.seq (copyVia 3 1 10) (.seq hv_cntL (.seq hv_takeN
    (.seq (copyVia 0 5 10) (copyVia 7 6 10)))))

def imv_Tpre (K : ℕ) (rows : List (List SatSym)) (y : Str) : ℕ :=
  (2 * K + 2) + (5 * (enc rows).length + 4) + (3 * (rows.flatMap (· ++ [sep])).length + 2) +
    (10 * rows.length + 8) + (5 * (y.drop rows.length).length + 4) + (5 * rows.length + 4)

theorem imv_ex_pre (y : Str) (rows : List (List SatSym)) (K : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r) :
    ExecLe imv_pre (st1 y (enc rows) [] [] K 0 false)
      (.norm (imv_st (y.drop rows.length) (enc rows) (List.replicate K true) []
        (List.replicate rows.length true) (y.drop rows.length) (hv_tk rows.length y)
        (hv_tk rows.length y)).st) (imv_Tpre K rows y) := by
  set n := rows.length
  rw [tfv_st1_eq]
  have h1 : ExecLe (move 4 2) ({hv_s0 y [] with Q := enc rows, N := List.replicate K true} :
      hv_HS).st (.norm (imv_st y [] (List.replicate K true) (enc rows) [] [] [] []).st)
      (2 * K + 2) :=
    (ExecLe.of (exec_move (a := 4) (b := 2) (by decide) _ _ rfl)).cast
      (by rw [hv_u4, hv_u2]; simp [imv_st]) (by simp)
  have h2 : ExecLe (copyVia 3 1 10) (imv_st y [] (List.replicate K true) (enc rows) [] [] [] []).st
      (.norm (imv_st y (enc rows) (List.replicate K true) (enc rows) [] [] [] []).st)
      (5 * (enc rows).length + 4) :=
    (hv_ex_copy (a := 3) (b := 1) (by decide) (by decide) (by decide) _ rfl).cast
      (by rw [hv_u1]; simp [imv_st]) (by simp [imv_st])
  have h3 : ExecLe hv_cntL
      (imv_st y (enc rows) (List.replicate K true) (enc rows) [] [] [] []).st
      (.norm (imv_st y (enc rows) (List.replicate K true) [] (List.replicate n true) [] [] []).st)
      (3 * (rows.flatMap (· ++ [sep])).length + 2) :=
    (hv_ex_cntL (rows.flatMap (· ++ [sep])) _ (by simp [enc, imv_st])).cast
      (by rw [hv_count_sep rows hsep]; simp [n, imv_st]) le_rfl
  have h4 := hv_ex_takeN n (imv_st y (enc rows) (List.replicate K true) [] (List.replicate n true)
    [] [] []) rfl rfl rfl rfl
  have h5 := hv_ex_copy (a := 0) (b := 5) (by decide) (by decide) (by decide)
    ({imv_st y (enc rows) (List.replicate K true) [] (List.replicate n true) [] [] [] with
      R := y.drop n, Y := hv_tk n y} : hv_HS).st rfl
  rw [hv_u5] at h5
  have h6 := hv_ex_copy (a := 7) (b := 6) (by decide) (by decide) (by decide)
    ({({imv_st y (enc rows) (List.replicate K true) [] (List.replicate n true) [] [] [] with
      R := y.drop n, Y := hv_tk n y} : hv_HS) with I := y.drop n ++ []} : hv_HS).st rfl
  rw [hv_u6] at h6
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm h6))))).cast ?_ ?_
  · simp [imv_st]
  · simp [imv_Tpre, imv_st, hv_length_tk, n]; omega

/-! ## Disjointness, partners -/

def imv_ds : Cmd := .seq imv_dsL (drain 6)

theorem imv_ex_ds (A M P N B : Str) :
    ExecLe imv_ds (imv_st A M P [] N A B B).st
      (if imv_dsB A B then .norm (imv_st A M P [] N [] [] B).st else .halt false)
      (4 * A.length + 2 + (2 * B.length + 2)) := by
  have h1 := imv_ex_dsL A B (imv_st A M P [] N A B B).st rfl rfl
  cases hd : imv_dsB A B
  · rw [hd] at h1
    exact (ExecLe.seq_halt h1).cast (by simp) (by omega)
  · rw [hd, if_pos rfl] at h1
    have h2 := hv_ex_drain 6 (update (update (imv_st A M P [] N A B B).st 5 []) 6
      (B.drop A.length))
    refine (h1.seq_norm h2).cast ?_ ?_
    · rw [hv_u5, hv_u6, hv_u6]; rfl
    · simp [imv_st]

def imv_L1 : Cmd := imv_sfC 0 5 6 hv_edgeC

def imv_TL1 (Nb : ℕ) (rows : List (List SatSym)) : ℕ :=
  imv_Tl Nb (10 * (enc rows).length + 52 * Nb + 2 * hv_Tsc Nb rows + 50)

theorem imv_ex_L1 (rows : List (List SatSym)) (Nb : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (A P N B : Str) (hA : A.length ≤ Nb) (hB : B.length ≤ Nb) :
    ExecLe imv_L1 (imv_st A (enc rows) P [] N [] [] B).st
      (if imv_all (fun a => hv_edgeB rows (mtv_oh a) B) 0 A then
        .norm (imv_st A (enc rows) P [] N [] [] B).st else .halt false) (imv_TL1 Nb rows) := by
  refine (imv_ex_sfC 0 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) _ _ _ _ Nb rfl rfl rfl hA (fun a V ha => ?_)).cast rfl (imv_Tl_mono hA)
  rw [hv_u6, hv_u5]
  exact (hv_ex_edgeC rows Nb _ hsep rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp; omega) (by simpa [imv_st] using hB)).cast rfl (by simp [imv_st])

/-! ## The triple loops and cleanup -/

def imv_mv : Cmd := .seq (drain 4) (hv_mvo 7 4)

theorem imv_ex_mv (A M P N B : Str) :
    ExecLe imv_mv (imv_st A M P [] N [] [] B).st (.norm (imv_st A M P [] B [] [] []).st)
      (2 * N.length + 2 + (4 * B.length + 4)) := by
  have h1 := hv_ex_drain 4 (imv_st A M P [] N [] [] B).st
  rw [hv_u4] at h1
  have h2 := hv_ex_mvo (a := 7) (b := 4) (by decide) (by decide) (by decide)
    ({imv_st A M P [] N [] [] B with N := []} : hv_HS).st rfl
  rw [hv_u7, hv_u4] at h2
  exact (h1.seq_norm h2).cast (by simp [imv_st]) (by simp [imv_st])

def imv_post : Cmd := .seq (drain 4) (.seq (hv_mvo 1 3) (move 2 4))

theorem imv_ex_post (A : Str) (rows : List (List SatSym)) (K : ℕ) (B : Str) :
    ExecLe imv_post (imv_st A (enc rows) (List.replicate K true) [] B [] [] []).st
      (.norm (st1 A (enc rows) [] [] K 0 false))
      (2 * B.length + 2 + (4 * (enc rows).length + 4 + (2 * K + 2))) := by
  have h1 := hv_ex_drain 4 (imv_st A (enc rows) (List.replicate K true) [] B [] [] []).st
  rw [hv_u4] at h1
  have h2 := hv_ex_mvo (a := 1) (b := 3) (by decide) (by decide) (by decide)
    ({imv_st A (enc rows) (List.replicate K true) [] B [] [] [] with N := []} : hv_HS).st rfl
  rw [hv_u1, hv_u3] at h2
  have h3 := exec_move (a := 2) (b := 4) (by decide) (List.replicate K true)
    ({({imv_st A (enc rows) (List.replicate K true) [] B [] [] [] with N := []} : hv_HS) with
      M := [], Q := enc rows ++ []} : hv_HS).st rfl
  rw [hv_u2, hv_u4] at h3
  refine (h1.seq_norm (h2.seq_norm (ExecLe.of h3))).cast ?_ (by simp [imv_st])
  rw [tfv_st1_eq]
  simp [imv_st]

def imv_trips : Cmd := .seq (imv_trip 0 4 4) (.seq (imv_trip 4 0 0) (imv_trip 4 0 4))

def imv_TT3 (Nb : ℕ) (rows : List (List SatSym)) : ℕ :=
  imv_Tl Nb (imv_Tl Nb (imv_Tl Nb (imv_Tb Nb rows (enc rows).length)))

theorem imv_ex_trips (rows : List (List SatSym)) (Nb : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (A P B : Str) (hA : A.length ≤ Nb) (hB : B.length ≤ Nb) :
    ExecLe imv_trips (imv_st A (enc rows) P [] B [] [] []).st
      (if imv_tripB rows A B B && (imv_tripB rows B A A && imv_tripB rows B A B) then
        .norm (imv_st A (enc rows) P [] B [] [] []).st else .halt false)
      (imv_TT3 Nb rows + (imv_TT3 Nb rows + imv_TT3 Nb rows)) := by
  have he : tfv_Emp rows (imv_st A (enc rows) P [] B [] [] []) := by constructor <;> rfl
  have t1 := imv_ex_trip rows Nb hsep 0 4 4 (by omega) (by omega) (by omega) _ he rfl rfl rfl rfl
    rfl rfl hA hB hB
  have t2 := imv_ex_trip rows Nb hsep 4 0 0 (by omega) (by omega) (by omega) _ he rfl rfl rfl rfl
    rfl rfl hB hA hA
  have t3 := imv_ex_trip rows Nb hsep 4 0 4 (by omega) (by omega) (by omega) _ he rfl rfl rfl rfl
    rfl rfl hB hA hB
  exact imv_seqIf t1 (imv_seqIf t2 t3)

/-! ## The check phase -/

def imv_CHK : Cmd :=
  .seq imv_pre (.seq imv_ds (.seq imv_L1 (.seq imv_mv (.seq imv_trips imv_post))))

/-- What the check phase computes. -/
def imv_chkB (rows : List (List SatSym)) (y : Str) : Bool :=
  imv_dsB (y.drop rows.length) (hv_tk rows.length y) &&
    (imv_all (fun a => hv_edgeB rows (mtv_oh a) (hv_tk rows.length y)) 0 (y.drop rows.length) &&
      (imv_tripB rows (y.drop rows.length) (hv_tk rows.length y) (hv_tk rows.length y) &&
        (imv_tripB rows (hv_tk rows.length y) (y.drop rows.length) (y.drop rows.length) &&
          imv_tripB rows (hv_tk rows.length y) (y.drop rows.length) (hv_tk rows.length y))))

def imv_TC (K : ℕ) (rows : List (List SatSym)) (y : Str) : ℕ :=
  imv_Tpre K rows y + ((4 * y.length + 2 + (2 * rows.length + 2)) +
    (imv_TL1 (y.length + rows.length) rows + ((2 * rows.length + 2 + (4 * rows.length + 4)) +
      (3 * imv_TT3 (y.length + rows.length) rows +
        (2 * rows.length + 2 + (4 * (enc rows).length + 4 + (2 * K + 2)))))))

theorem imv_ex_CHK (y : Str) (rows : List (List SatSym)) (K : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r) :
    ExecLe imv_CHK (st1 y (enc rows) [] [] K 0 false)
      (if imv_chkB rows y then .norm (st1 (y.drop rows.length) (enc rows) [] [] K 0 false)
        else .halt false) (imv_TC K rows y) := by
  set n := rows.length
  set A := y.drop n
  set B := hv_tk n y
  set Nb := y.length + n
  have hA : A.length ≤ Nb := by simp only [A, Nb, List.length_drop]; omega
  have hB : B.length ≤ Nb := by simp [B, hv_length_tk, Nb]
  have hBn : B.length = n := hv_length_tk _ _
  have h0 := imv_ex_pre y rows K hsep
  have h1 := imv_ex_ds A (enc rows) (List.replicate K true) (List.replicate n true) B
  have h2 := imv_ex_L1 rows Nb hsep A (List.replicate K true) (List.replicate n true) B hA hB
  have h3 := imv_ex_mv A (enc rows) (List.replicate K true) (List.replicate n true) B
  have h4 := imv_ex_trips rows Nb hsep A (List.replicate K true) B hA hB
  have h5 := imv_ex_post A rows K B
  have h45 := imv_seqIf (r := .norm (st1 A (enc rows) [] [] K 0 false)) (b' := true) h4
    (by simpa using h5)
  have h345 := h3.seq_norm h45
  have h2345 := imv_seqIf h2 h345
  have h12345 := imv_seqIf h1 h2345
  refine (h0.seq_norm h12345).cast ?_ ?_
  · simp only [imv_chkB, Bool.and_true]; rfl
  · simp only [imv_TC, hBn, List.length_replicate]
    have : A.length ≤ y.length := by simp [A]
    have e1 : imv_TL1 Nb rows = imv_TL1 (y.length + rows.length) rows := rfl
    have e2 : imv_TT3 Nb rows = imv_TT3 (y.length + rows.length) rows := rfl
    have e3 : n = rows.length := rfl
    omega

end Pnp.Karp.IndMatch
