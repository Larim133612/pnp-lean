import Pnp.Karp.TFVCRed
import Pnp.Karp.UFVSProg
import Pnp.Karp.BipDSProg

/-!
# The triangle-free VERTEX COVER reduction program (part A): printed word and loops

The program prints `tvp_T x` instead of `TFVI x`: for `clauses x = kr :: rows` with `k ≤ n`
the header `zero ^ (n - k)` and the rows `u < n` normalized to length `n` (`UFVS.ufp_oRows`);
`[]` otherwise.  Every entry `(u, v)`, `u, v < n` is `pos` exactly when the one of `rows` is,
so `TFVCLang (tvp_T x) ↔ TFVCLang (TFVI x)` (`tvp_lang`).

* `tvp_kL` reads the header row `kr` from `Q` into the unary counter `P`;
* `tvp_subL` computes `Z := n - k` and `F := k - n` (in unary) from `P = k`, `Z = n`.
-/

namespace Pnp.Karp.TFVC

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.TFIS

/-! ## The printed word -/

/-- The printed word. -/
def tvp_T (x : List SatSym) : List SatSym :=
  match clauses x with
  | [] => []
  | kr :: rows => if rows.length < kr.length then [] else
      (List.replicate (rows.length - kr.length) zero ++ [sep]) ++
        UFVS.ufp_oRows rows 0 rows.length

/-- The normalized matrix. -/
def tvp_M (rows : List (List SatSym)) : List (List SatSym) :=
  (List.range rows.length).map (UFVS.ufp_oRow rows rows.length)

theorem tvp_oRows_eq (rows : List (List SatSym)) :
    UFVS.ufp_oRows rows 0 rows.length = (tvp_M rows).flatMap (· ++ [sep]) := by
  simp only [UFVS.ufp_oRows, tvp_M, List.flatMap_map, ← List.range_eq_range']

theorem tvp_ent_iff (rows : List (List SatSym)) (u v : ℕ) (hu : u < rows.length)
    (hv : v < rows.length) :
    ((tvp_M rows).getD u []).getD v zero = pos ↔ (rows.getD u []).getD v zero = pos := by
  rw [tvp_M, UFVS.ufp_map_rangeL, if_pos hu, UFVS.ufp_oRow_iff]
  simp [hv, UFVS.ent]

theorem tvp_congr {w₁ w₂ : List SatSym} {Z : List SatSym} {A B : List (List SatSym)}
    (h₁ : clauses w₁ = Z :: A) (h₂ : clauses w₂ = Z :: B) (hl : A.length = B.length)
    (he : ∀ u < B.length, ∀ v < B.length,
      ((A.getD u []).getD v zero = pos ↔ (B.getD u []).getD v zero = pos)) :
    TFVCLang w₁ ↔ TFVCLang w₂ := by
  unfold TFVCLang VertexCover.VCLang
  rw [h₁, h₂]
  simp only []
  rw [hl]
  have hT : ∀ a < B.length, ∀ b < B.length, (tAdj A a b ↔ tAdj B a b) := by
    intro a ha b hb
    unfold tAdj POKnap.ent
    rw [he a ha b hb, he b hb a ha]
  refine and_congr ⟨fun H a ha b hb c hc h1 h2 h3 => ?_, fun H a ha b hb c hc h1 h2 h3 => ?_⟩
    ⟨fun ⟨C, h1, h2, h3⟩ => ⟨C, h1, h2, fun i hi j hj hij hp => h3 i hi j hj hij
      ((he i hi j hj).2 hp)⟩,
     fun ⟨C, h1, h2, h3⟩ => ⟨C, h1, h2, fun i hi j hj hij hp => h3 i hi j hj hij
      ((he i hi j hj).1 hp)⟩⟩
  · exact H a ha b hb c hc ((hT a ha b hb).2 h1) ((hT b hb c hc).2 h2) ((hT a ha c hc).2 h3)
  · exact H a ha b hb c hc ((hT a ha b hb).1 h1) ((hT b hb c hc).1 h2) ((hT a ha c hc).1 h3)

/-- **The printed word is equivalent to the instance.** -/
theorem tvp_lang (x : List SatSym) : TFVCLang (tvp_T x) ↔ TFVCLang (TFVI x) := by
  rcases hx : clauses x with _ | ⟨kr, rows⟩
  · simp only [tvp_T, TFVI, hx]
  by_cases hk : rows.length < kr.length
  · simp only [tvp_T, TFVI, hx, hk, if_true]
  have hT : tvp_T x = (List.replicate (rows.length - kr.length) zero :: tvp_M rows).flatMap
      (· ++ [sep]) := by
    simp only [tvp_T, hx, hk, if_false, tvp_oRows_eq, List.flatMap_cons]
  have hsep : ∀ c ∈ List.replicate (rows.length - kr.length) zero :: tvp_M rows, sep ∉ c := by
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · simp [List.mem_replicate]
    · simp only [tvp_M, List.mem_map, List.mem_range] at hc
      obtain ⟨u, -, rfl⟩ := hc
      simp [UFVS.ufp_oRow, UFVS.ufp_sep_sym]
  have h₁ : clauses (tvp_T x) =
      List.replicate (rows.length - kr.length) zero :: tvp_M rows := by rw [hT]; exact clauses_flatMap _ hsep
  refine tvp_congr h₁ (tvr_clauses hx hk) (by simp [tvp_M]) fun u hu v hv => ?_
  exact tvp_ent_iff rows u v hu hv

/-! ## Reading the bound -/

theorem tvp_rep_cons {α : Type} (a : α) (l : List α) :
    ∀ k : ℕ, List.replicate k a ++ a :: l = a :: (List.replicate k a ++ l)
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, tvp_rep_cons a l k]

def tvp_kB : Cmd :=
  .pop 3 .brk (.pop 3 (.halt false) .brk (.push 2 true))
    (.pop 3 (.halt false) (.push 2 true) (.push 2 true))

/-- Read the first row `kr` of `Q` into the unary counter `P`. -/
def tvp_kL : Cmd := .loop tvp_kB

theorem tvp_ex_kL : ∀ (kr rest : List SatSym) (s : hv_HS), sep ∉ kr →
    s.Q = (kr ++ sep :: rest).flatMap ic →
    ExecLe tvp_kL s.st
      (.norm {s with Q := rest.flatMap ic, P := List.replicate kr.length true ++ s.P}.st)
      (4 * kr.length + 4)
  | [], rest, s, _, hQ => by
    have hb : ExecLe tvp_kB s.st (.brk {s with Q := rest.flatMap ic}.st) 3 := by
      refine ExecLe.pop_cons (b := false) (s := false :: rest.flatMap ic)
        (by simp [hQ, ic]) (ExecLe.pop_cons (b := false) (s := rest.flatMap ic) (by simp) ?_)
      simp only [Bool.false_eq_true, if_false, hv_u3]
      exact (ExecLe.brk _).cast (by simp) le_rfl
    exact (ExecLe.loop_brk hb).cast (by simp) (by simp)
  | x :: kr, rest, s, hk, hQ => by
    have hx : x ≠ sep := fun e => hk (e ▸ List.mem_cons_self ..)
    have hk' : sep ∉ kr := fun e => hk (List.mem_cons_of_mem _ e)
    have h1 := ExecLe.push 2 true {s with Q := (kr ++ sep :: rest).flatMap ic}.st
    rw [hv_u2, hv_st2] at h1
    have ih := tvp_ex_kL kr rest
      {s with Q := (kr ++ sep :: rest).flatMap ic, P := true :: s.P} hk' rfl
    have hb : ExecLe tvp_kB s.st
        (.norm {s with Q := (kr ++ sep :: rest).flatMap ic, P := true :: s.P}.st) 3 := by
      cases x with
      | sep => exact absurd rfl hx
      | zero =>
        refine ExecLe.pop_cons (b := false) (s := true :: (kr ++ sep :: rest).flatMap ic)
          (by simp [hQ, ic]) (ExecLe.pop_cons (b := true) (s := (kr ++ sep :: rest).flatMap ic)
            (by simp) ?_)
        simp only [Bool.false_eq_true, if_false, if_true, hv_u3]
        exact h1.cast (by simp) le_rfl
      | pos =>
        refine ExecLe.pop_cons (b := true) (s := false :: (kr ++ sep :: rest).flatMap ic)
          (by simp [hQ, ic]) (ExecLe.pop_cons (b := false) (s := (kr ++ sep :: rest).flatMap ic)
            (by simp) ?_)
        simp only [Bool.false_eq_true, if_false, if_true, hv_u3]
        exact h1.cast (by simp) le_rfl
      | neg =>
        refine ExecLe.pop_cons (b := true) (s := true :: (kr ++ sep :: rest).flatMap ic)
          (by simp [hQ, ic]) (ExecLe.pop_cons (b := true) (s := (kr ++ sep :: rest).flatMap ic)
            (by simp) ?_)
        simp only [Bool.false_eq_true, if_false, if_true, hv_u3]
        exact h1.cast (by simp) le_rfl
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    simp [List.replicate_succ, List.append_assoc, tvp_rep_cons]

/-! ## The subtraction -/

def tvp_subI : Cmd := .pop 8 (.push 13 true) .skip .skip

def tvp_subB : Cmd := .pop 2 .brk tvp_subI tvp_subI

/-- `Z := Z - P`, `F := (P - Z) ++ F` (unary), `P := []`. -/
def tvp_subL : Cmd := .loop tvp_subB

theorem tvp_ex_subL : ∀ (k m : ℕ) (s : hv_HS), s.P = List.replicate k true →
    s.Z = List.replicate m true →
    ExecLe tvp_subL s.st
      (.norm {s with P := [], Z := List.replicate (m - k) true,
                     F := List.replicate (k - m) true ++ s.F}.st) (4 * k + 2)
  | 0, m, s, hP, hZ =>
    (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using hP) (ExecLe.brk _))).cast
      (by congr 1; cases s; simp_all) (by omega)
  | k + 1, 0, s, hP, hZ => by
    have h1 := ExecLe.push 13 true {s with P := List.replicate k true}.st
    rw [hv_u13, hv_st13] at h1
    have hi : ExecLe tvp_subI {s with P := List.replicate k true}.st
        (.norm {s with P := List.replicate k true, F := true :: s.F}.st) 2 :=
      ExecLe.pop_nil (by simpa using hZ) (h1.cast (by simp) le_rfl)
    have hb : ExecLe tvp_subB s.st
        (.norm {s with P := List.replicate k true, F := true :: s.F}.st) 3 :=
      ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hP, List.replicate_succ]) (by simpa using hi)
    have ih := tvp_ex_subL k 0 {s with P := List.replicate k true, F := true :: s.F} rfl hZ
    refine (ExecLe.loop_norm hb ih).cast ?_ (by omega)
    congr 1; cases s
    simp [List.replicate_succ', List.append_assoc]
  | k + 1, m + 1, s, hP, hZ => by
    have hi : ExecLe tvp_subI {s with P := List.replicate k true}.st
        (.norm {s with P := List.replicate k true, Z := List.replicate m true}.st) 2 := by
      refine ExecLe.pop_cons (b := true) (s := List.replicate m true)
        (by simp [hZ, List.replicate_succ]) ?_
      simp only [if_true, hv_u8]
      exact (ExecLe.skip _).cast rfl (by omega)
    have hb : ExecLe tvp_subB s.st
        (.norm {s with P := List.replicate k true, Z := List.replicate m true}.st) 3 :=
      ExecLe.pop_same (b := true) (s := List.replicate k true)
        (by simp [hP, List.replicate_succ]) (by simpa using hi)
    have ih := tvp_ex_subL k m {s with P := List.replicate k true, Z := List.replicate m true}
      rfl rfl
    refine (ExecLe.loop_norm hb ih).cast ?_ (by omega)
    congr 1; cases s
    simp [show m + 1 - (k + 1) = m - k by omega, show k + 1 - (m + 1) = k - m by omega]

end Pnp.Karp.TFVC
