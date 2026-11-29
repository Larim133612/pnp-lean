import Pnp.Karp.Sat3Occ
import Pnp.Karp.Clique

/-!
# 3-SAT with ≤ 3 occurrences: the instance printed by the reduction program

The program of `Pnp/Karp/Sat3OccProg.lean` prints `s3p_T w`, a variant of `S3OI w` with a layout
that a single pass over the input can print.  With `n = |w|`, `N = n + 1`, `m` clauses and
`M = m·N`, the copy `j` of the variable `v` is the column `2(jN + v)` (`j ≤ m`, `v ≤ n`), and
`z_v` (`v < n`) is the column `2(M + v) + 1`.  The rows are

* `s3p_cr n j c_j`: the clause `c_j` on the copies `j` (`zero^(2jN)` then `c_j` with a `zero`
  after every symbol);
* for `v < n`: `¬y(v, m) ∨ z_v` (`s3p_b1`) and `¬z_v ∨ y(v, 0)` (`s3p_b2`); then `s3p_b1 M n`;
* for `t < M`: `¬col(2t) ∨ col(2t + 2N)` (`s3p_a`), i.e. `y(v, j) → y(v, j + 1)`.

The copies of `x_v` form the implication cycle `y(v, 0) → … → y(v, m) → z_v → y(v, 0)`.
`s3p_correct : SAT3Lang w ↔ S3OLang (s3p_T w)` is proved directly.
-/

namespace Pnp.Karp.Sat3Occ

open Pnp.CookLevin SatSym Pnp.Karp.ThreeSAT

/-! ## The instance -/

/-- Two literals `x`, `y` at the columns `p` and `p + 1 + q`. -/
def s3p_two (p : ℕ) (x : SatSym) (q : ℕ) (y : SatSym) : List SatSym := zs p ++ x :: (zs q ++ [y])

/-- A `zero` after every symbol. -/
def s3p_g (c : List SatSym) : List SatSym := c.flatMap fun s => [s, zero]

/-- The clause `c` on the copies `j`. -/
def s3p_cr (n j : ℕ) (c : List SatSym) : List SatSym := zs (2 * (j * (n + 1))) ++ s3p_g c

/-- The clause rows, numbered from `j`. -/
def s3p_crs (n : ℕ) : ℕ → List (List SatSym) → List (List SatSym)
  | _, [] => []
  | j, c :: cs => s3p_cr n j c :: s3p_crs n (j + 1) cs

def s3p_b1 (M v : ℕ) : List SatSym := s3p_two (2 * M + 2 * v) neg 0 pos
def s3p_b2 (M v : ℕ) : List SatSym := s3p_two (2 * v) pos (2 * M) neg
def s3p_a (n t : ℕ) : List SatSym := s3p_two (2 * t) neg (2 * n + 1) pos

/-- `M = m·N`. -/
def s3p_M (w : List SatSym) : ℕ := (clauses w).length * (w.length + 1)

/-- The rows of the printed instance. -/
def s3p_rows (w : List SatSym) : List (List SatSym) :=
  s3p_crs w.length 0 (clauses w) ++
  ((List.range w.length).flatMap fun v => [s3p_b1 (s3p_M w) v, s3p_b2 (s3p_M w) v]) ++
  [s3p_b1 (s3p_M w) w.length] ++ (List.range (s3p_M w)).map (s3p_a w.length)

/-- The instance printed by the reduction program. -/
def s3p_T (w : List SatSym) : List SatSym := (s3p_rows w).flatMap (· ++ [sep])

/-! ## Basic lemmas -/

theorem s3p_g_cons (s : SatSym) (c : List SatSym) : s3p_g (s :: c) = s :: zero :: s3p_g c := rfl

theorem s3p_sep_two (p q : ℕ) (x y : SatSym) (hx : x ≠ sep) (hy : y ≠ sep) :
    sep ∉ s3p_two p x q y := by
  simp [s3p_two, zs, List.mem_replicate, Ne.symm hx, Ne.symm hy]

theorem s3p_sep_g : ∀ c : List SatSym, sep ∉ c → sep ∉ s3p_g c
  | [], _ => by simp [s3p_g]
  | s :: c, h => by
    have hc : sep ∉ c := fun e => h (List.mem_cons_of_mem _ e)
    have hs : s ≠ sep := fun e => h (e ▸ List.mem_cons_self ..)
    rw [s3p_g_cons]
    simp only [List.mem_cons, not_or]
    exact ⟨Ne.symm hs, by decide, s3p_sep_g c hc⟩

theorem s3p_sep_cr (n j : ℕ) (c : List SatSym) (h : sep ∉ c) : sep ∉ s3p_cr n j c := by
  simp only [s3p_cr, List.mem_append, not_or]
  exact ⟨by simp [zs, List.mem_replicate], s3p_sep_g c h⟩

theorem s3p_mem_crs (n : ℕ) : ∀ (cs : List (List SatSym)) (j : ℕ) (r : List SatSym),
    r ∈ s3p_crs n j cs → ∃ c ∈ cs, ∃ i, i < j + cs.length ∧ r = s3p_cr n i c
  | [], _, _, h => by simp [s3p_crs] at h
  | c :: cs, j, r, h => by
    simp only [s3p_crs, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨c, List.mem_cons_self .., j, by simp, rfl⟩
    · obtain ⟨c', hc', i, hi, rfl⟩ := s3p_mem_crs n cs (j + 1) r h
      exact ⟨c', List.mem_cons_of_mem _ hc', i, by simp; omega, rfl⟩

theorem s3p_crs_mem (n : ℕ) : ∀ (cs : List (List SatSym)) (j : ℕ) (c : List SatSym),
    c ∈ cs → ∃ i, i < j + cs.length ∧ s3p_cr n i c ∈ s3p_crs n j cs
  | [], _, _, h => by simp at h
  | c' :: cs, j, c, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨j, by simp, by simp [s3p_crs]⟩
    · obtain ⟨i, hi, hm⟩ := s3p_crs_mem n cs (j + 1) c h
      exact ⟨i, by simp; omega, by simp [s3p_crs, hm]⟩

theorem s3p_sep_rows (w : List SatSym) : ∀ r ∈ s3p_rows w, sep ∉ r := by
  intro r hr
  simp only [s3p_rows, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.mem_map, List.not_mem_nil, or_false] at hr
  rcases hr with ((h | ⟨v, -, h | h⟩) | h) | ⟨t, -, rfl⟩
  · obtain ⟨c, hc, i, -, rfl⟩ := s3p_mem_crs _ _ _ _ h
    exact s3p_sep_cr _ _ _ (Clique.sep_not_mem_clauses w c hc)
  all_goals (try subst h)
  all_goals exact s3p_sep_two _ _ _ _ (by decide) (by decide)

theorem s3p_clauses_T (w : List SatSym) : clauses (s3p_T w) = s3p_rows w :=
  clauses_flatMap _ (s3p_sep_rows w)

/-! ## Column contents -/

theorem s3p_getD_zs (p k : ℕ) (L : List SatSym) :
    (zs p ++ L).getD k zero = if k < p then zero else L.getD (k - p) zero := by
  split_ifs with h
  · rw [List.getD_append _ _ _ _ (by simpa using h)]
    simp [zs, List.getD_eq_getElem?_getD, h]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega)]; simp

theorem s3p_getD_cons (x : SatSym) (L : List SatSym) (k : ℕ) :
    (x :: L).getD k zero = if k = 0 then x else L.getD (k - 1) zero := by
  cases k <;> simp

theorem s3p_getD_two (p q k : ℕ) (x y : SatSym) :
    (s3p_two p x q y).getD k zero =
      if k = p then x else if k = p + 1 + q then y else zero := by
  simp only [s3p_two, s3p_getD_zs, s3p_getD_cons]
  by_cases h1 : k < p
  · rw [if_pos h1, if_neg (by omega), if_neg (by omega)]
  · rw [if_neg h1]
    by_cases h2 : k = p
    · rw [if_pos (by omega), if_pos h2]
    · rw [if_neg (by omega), if_neg h2]
      by_cases h3 : k - p - 1 < q
      · rw [if_pos h3, if_neg (by omega)]
      · rw [if_neg h3]
        by_cases h4 : k = p + 1 + q
        · rw [if_pos h4, if_pos (by omega)]
        · rw [if_neg h4, if_neg (by omega)]
          simp only [List.getD_eq_getElem?_getD]
          rw [List.getElem?_eq_none (by simp; try omega)]; rfl

theorem s3p_nz_two (p q k : ℕ) (x y : SatSym) (hx : x ≠ zero) (hy : y ≠ zero) :
    (s3p_two p x q y).getD k zero ≠ zero ↔ k = p ∨ k = p + 1 + q := by
  rw [s3p_getD_two]
  split_ifs with h1 h2 <;> simp_all

theorem s3p_getD_g : ∀ (c : List SatSym) (k : ℕ),
    (s3p_g c).getD k zero = if k % 2 = 0 then c.getD (k / 2) zero else zero
  | [], k => by split_ifs <;> simp [s3p_g]
  | s :: c, 0 => by simp [s3p_g_cons]
  | s :: c, 1 => by simp [s3p_g_cons]
  | s :: c, k + 2 => by
    rw [s3p_g_cons, List.getD_cons_succ, List.getD_cons_succ, s3p_getD_g c k,
      show (k + 2) % 2 = k % 2 by omega, show (k + 2) / 2 = k / 2 + 1 by omega,
      List.getD_cons_succ]

theorem s3p_nz_cr (n j k : ℕ) (c : List SatSym) (h : (s3p_cr n j c).getD k zero ≠ zero) :
    k % 2 = 0 ∧ 2 * (j * (n + 1)) ≤ k ∧ k < 2 * (j * (n + 1)) + 2 * c.length := by
  rw [s3p_cr, s3p_getD_zs, s3p_getD_g] at h
  split_ifs at h with h1 h2
  · exact absurd rfl h
  · refine ⟨by omega, by omega, ?_⟩
    by_contra h3
    rw [List.getD_eq_default _ _ (by omega)] at h
    exact h rfl
  · exact absurd rfl h

/-! ## Literal counts -/

theorem s3p_filter_zs (p : ℕ) : (zs p).filter (· ≠ zero) = [] := by
  simp [zs]

theorem s3p_len_two (p q : ℕ) (x y : SatSym) (hx : x ≠ zero) (hy : y ≠ zero) :
    ((s3p_two p x q y).filter (· ≠ zero)).length = 2 := by
  simp [s3p_two, List.filter_append, hx, hy]

theorem s3p_filter_g : ∀ c : List SatSym, (s3p_g c).filter (· ≠ zero) = c.filter (· ≠ zero)
  | [] => rfl
  | s :: c => by
    rw [s3p_g_cons, List.filter_cons, List.filter_cons, List.filter_cons, s3p_filter_g c]
    simp

theorem s3p_len_cr (n j : ℕ) (c : List SatSym) :
    ((s3p_cr n j c).filter (· ≠ zero)).length = (c.filter (· ≠ zero)).length := by
  rw [s3p_cr, List.filter_append, s3p_filter_zs, s3p_filter_g, List.nil_append]

/-! ## Satisfaction -/

theorem s3p_litTrue0 (f g : ℕ → Bool) (s : SatSym) (h : f 0 = g 0) :
    litTrue f 0 s ↔ litTrue g 0 s := by
  cases s <;> simp [litTrue, h]

theorem s3p_cs_congr {f g : ℕ → Bool} (c : List SatSym) (h : ∀ i < c.length, f i = g i) :
    ClauseSat f c ↔ ClauseSat g c := by
  unfold ClauseSat
  refine exists_congr fun i => and_congr_right fun hi => ?_
  cases c.getD i zero <;> simp [litTrue, h i hi]

theorem s3p_cs_two (b : ℕ → Bool) (p q : ℕ) (x y : SatSym) :
    ClauseSat b (s3p_two p x q y) ↔ litTrue b p x ∨ litTrue b (p + 1 + q) y := by
  simp only [s3p_two, clauseSat_zs, clauseSat_cons, clauseSat_nil, or_false]
  rw [litTrue_zero_shift, s3p_litTrue0 _ (fun i => b (i + (p + 1 + q))) y
    (by simp only [Nat.zero_add]; congr 1; omega), litTrue_zero_shift]

theorem s3p_cs_g : ∀ (b : ℕ → Bool) (c : List SatSym),
    ClauseSat b (s3p_g c) ↔ ClauseSat (fun i => b (2 * i)) c
  | b, [] => by simp [s3p_g, clauseSat_nil]
  | b, s :: c => by
    rw [s3p_g_cons, clauseSat_cons, clauseSat_cons, clauseSat_cons, s3p_cs_g _ c,
      show litTrue (fun i => b (i + 1)) 0 zero ↔ False from Iff.rfl, false_or,
      s3p_litTrue0 _ (fun i => b (2 * i)) s (by simp)]
    have e : (fun i => b (2 * i + 1 + 1)) = fun i => b (2 * (i + 1)) := by
      funext i; congr 1
    rw [e]

theorem s3p_cs_cr (b : ℕ → Bool) (n j : ℕ) (c : List SatSym) :
    ClauseSat b (s3p_cr n j c) ↔ ClauseSat (fun i => b (2 * (j * (n + 1) + i))) c := by
  rw [s3p_cr, clauseSat_zs, s3p_cs_g]
  have e : (fun i => b (2 * i + 2 * (j * (n + 1)))) = fun i => b (2 * (j * (n + 1) + i)) := by
    funext i; congr 1; ring
  rw [e]

end Pnp.Karp.Sat3Occ
