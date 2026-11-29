import Pnp.Karp.MonoOIT
import Pnp.Karp.CliqueRed

/-!
# MONOTONE ONE-IN-THREE 3SAT: the instance computed by the reduction program

The program of `Pnp/Karp/MonoOITProg.lean` computes `mop_T x`, a variant of `MOI x` with an
interleaved variable layout that a symbol-by-symbol map can print: the variable block `j`
(columns `6j, …, 6j + 5`) holds `xⱼ, yⱼ, fⱼ, aⱼ, bⱼ, cⱼ`.

* a clause `c` becomes `c.flatMap mop_g` (`pos ↦ pos zero⁵`, `neg ↦ zero pos zero⁴`);
* for every `j < |x|` the four rows `R(xⱼ, yⱼ, fⱼ)`, `R(fⱼ, aⱼ, bⱼ)`, `R(fⱼ, aⱼ, cⱼ)`,
  `R(aⱼ, bⱼ, cⱼ)` (`mop_grp j`), forcing `fⱼ` false and `yⱼ = ¬xⱼ`.

`mop_correct : OILang x ↔ MOILang (mop_T x)` (proved directly, independently of `MOI`).
-/

namespace Pnp.Karp.MonoOIT

open Pnp.CookLevin SatSym Pnp.Karp.OneInThree

/-- The per-symbol substitution of the clause rows. -/
def mop_g : SatSym → List SatSym
  | sep => [sep]
  | pos => [pos, zero, zero, zero, zero, zero]
  | neg => [zero, pos, zero, zero, zero, zero]
  | zero => [zero, zero, zero, zero, zero, zero]

/-- The four constant patterns of a variable block. -/
def mop_pats : List (List SatSym) :=
  [[pos, pos, pos], [zero, zero, pos, pos, pos], [zero, zero, pos, pos, zero, pos],
   [zero, zero, zero, pos, pos, pos]]

/-- The rows of the variable block `j`. -/
def mop_grp (j : ℕ) : List (List SatSym) := mop_pats.map (List.replicate (6 * j) zero ++ ·)

/-- The instance computed by the reduction program. -/
def mop_T (x : List SatSym) : List SatSym :=
  (Clique.trunc x).flatMap mop_g ++ ((List.range' 0 x.length).flatMap mop_grp).flatMap (· ++ [sep])

theorem mop_row_eq : ∀ c : List SatSym, sep ∉ c →
    (c ++ [sep]).flatMap mop_g = c.flatMap mop_g ++ [sep]
  | [], _ => rfl
  | s :: c, h => by
    have hc : sep ∉ c := fun e => h (List.mem_cons_of_mem _ e)
    simp only [List.cons_append, List.flatMap_cons]
    rw [mop_row_eq c hc, List.append_assoc]

theorem mop_sep_row : ∀ c : List SatSym, sep ∉ c → sep ∉ c.flatMap mop_g
  | [], _ => by simp
  | s :: c, h => by
    have hc : sep ∉ c := fun e => h (List.mem_cons_of_mem _ e)
    have hs : s ≠ sep := fun e => h (e ▸ List.mem_cons_self ..)
    have := mop_sep_row c hc
    cases s <;> simp_all [mop_g]

theorem mop_T_eq (x : List SatSym) : mop_T x =
    ((clauses x).map (·.flatMap mop_g) ++ (List.range' 0 x.length).flatMap mop_grp).flatMap
      (· ++ [sep]) := by
  rw [mop_T, List.flatMap_append, Clique.trunc, List.flatMap_assoc]
  congr 1
  rw [List.flatMap_map]
  exact List.flatMap_congr fun c hc => mop_row_eq c (Clique.sep_not_mem_clauses x c hc)

theorem mop_sep_grp (j : ℕ) : ∀ r ∈ mop_grp j, sep ∉ r := by
  intro r hr
  simp only [mop_grp, mop_pats, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> simp

theorem mop_clauses_T (x : List SatSym) : clauses (mop_T x) =
    (clauses x).map (·.flatMap mop_g) ++ (List.range' 0 x.length).flatMap mop_grp := by
  rw [mop_T_eq]
  refine Clique.clauses_flatMap _ fun r hr => ?_
  rcases List.mem_append.1 hr with h | h
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
    exact mop_sep_row c (Clique.sep_not_mem_clauses x c hc)
  · obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 h
    exact mop_sep_grp j r hj

/-! ## Counting true literals -/

theorem mop_nT_append (a : ℕ → Bool) (l₁ l₂ : List SatSym) :
    nTrue a (l₁ ++ l₂) = nTrue a l₁ + nTrue (fun k => a (l₁.length + k)) l₂ := by
  simp only [nTrue, List.length_append, List.range_add, List.countP_append, List.countP_map]
  congr 1
  · refine List.countP_congr fun j hj => ?_
    rw [List.mem_range] at hj
    rw [List.getD_append _ _ _ _ hj]
  · refine List.countP_congr fun j _ => ?_
    simp only [Function.comp_apply]
    rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
    cases h : l₂.getD j zero <;> simp [litV]

theorem mop_nT_cons (a : ℕ → Bool) (s : SatSym) (l : List SatSym) :
    nTrue a (s :: l) = nTrue a [s] + nTrue (fun k => a (k + 1)) l := by
  have := mop_nT_append a [s] l
  simp only [List.singleton_append, List.length_singleton] at this
  rw [this]; simp only [Nat.add_comm 1]

theorem mop_nT_one (a : ℕ → Bool) (s : SatSym) : nTrue a [s] = if litV a 0 s then 1 else 0 := by
  simp [nTrue, List.countP_cons]

theorem mop_nT_zs (a : ℕ → Bool) : ∀ n, nTrue a (List.replicate n zero) = 0
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ, mop_nT_cons, mop_nT_zs _ n, mop_nT_one]; simp [litV]

theorem mop_nT_congr {a b : ℕ → Bool} : ∀ (l : List SatSym), (∀ k < l.length, a k = b k) →
    nTrue a l = nTrue b l
  | [], _ => rfl
  | s :: l, h => by
    rw [mop_nT_cons, mop_nT_cons b, mop_nT_one, mop_nT_one,
      mop_nT_congr l fun k hk => h (k + 1) (by simp; omega)]
    have h0 := h 0 (by simp)
    cases s <;> simp [litV, h0]

/-- The clause row computes the true-literal count of the clause. -/
theorem mop_nT_row : ∀ (c : List SatSym) (a b : ℕ → Bool), sep ∉ c →
    (∀ j < c.length, b (6 * j) = a j) → (∀ j < c.length, b (6 * j + 1) = !a j) →
    nTrue b (c.flatMap mop_g) = nTrue a c
  | [], _, _, _, _, _ => rfl
  | s :: c, a, b, h, h0, h1 => by
    have hc : sep ∉ c := fun e => h (List.mem_cons_of_mem _ e)
    have hs : s ≠ sep := fun e => h (e ▸ List.mem_cons_self ..)
    have ih := mop_nT_row c (fun k => a (k + 1)) (fun k => b ((mop_g s).length + k)) hc
    have hl : (mop_g s).length = 6 := by cases s <;> simp_all [mop_g]
    rw [hl] at ih
    rw [List.flatMap_cons, mop_nT_append, mop_nT_cons a, hl,
      ih (fun j hj => by rw [show 6 + 6 * j = 6 * (j + 1) by ring]; exact h0 _ (by simp; omega))
        (fun j hj => by rw [show 6 + (6 * j + 1) = 6 * (j + 1) + 1 by ring]
                        exact h1 _ (by simp; omega)),
      mop_nT_one]
    have e0 := h0 0 (by simp)
    have e1 := h1 0 (by simp)
    simp only [Nat.mul_zero, Nat.zero_add] at e0 e1
    cases s with
    | sep => exact absurd rfl hs
    | pos =>
      rw [show mop_g pos = pos :: List.replicate 5 zero from rfl, mop_nT_cons, mop_nT_one,
        mop_nT_zs]; simp [litV, e0]
    | neg =>
      rw [show mop_g neg = zero :: pos :: List.replicate 4 zero from rfl, mop_nT_cons, mop_nT_one,
        mop_nT_cons, mop_nT_one, mop_nT_zs]; simp [litV, e1]
    | zero =>
      rw [show mop_g zero = List.replicate 6 zero from rfl, mop_nT_zs]; simp [litV]

theorem mop_nT_grp (b : ℕ → Bool) (j : ℕ) (P : List SatSym) :
    nTrue b (List.replicate (6 * j) zero ++ P) = nTrue (fun k => b (6 * j + k)) P := by
  rw [mop_nT_append, mop_nT_zs, List.length_replicate, Nat.zero_add]

/-! ## Literal counts and monotonicity -/

theorem mop_cnt_row : ∀ c : List SatSym, sep ∉ c →
    ((c.flatMap mop_g).filter (· ≠ zero)).length = (c.filter (· ≠ zero)).length
  | [], _ => rfl
  | s :: c, h => by
    have hc : sep ∉ c := fun e => h (List.mem_cons_of_mem _ e)
    have hs : s ≠ sep := fun e => h (e ▸ List.mem_cons_self ..)
    have ih := mop_cnt_row c hc
    rw [List.flatMap_cons, List.filter_append, List.length_append, ih]
    cases s <;> simp_all [mop_g] <;> omega

theorem mop_neg_row (c : List SatSym) : neg ∉ c.flatMap mop_g := by
  simp only [List.mem_flatMap, not_exists, not_and]
  intro s _; cases s <;> simp [mop_g]

/-! ## Correctness -/

/-- The value pattern of a variable block. -/
def mop_bv (t : Bool) : ℕ → Bool
  | 0 => t
  | 1 => !t
  | 3 => true
  | _ => false

theorem mop_bv_pats (t : Bool) : ∀ P ∈ mop_pats, nTrue (mop_bv t) P = 1 := by
  cases t <;> decide

theorem mop_pats_force (f : ℕ → Bool) (h : ∀ P ∈ mop_pats, nTrue f P = 1) : f 1 = !f 0 := by
  have h1 := h [pos, pos, pos] (by simp [mop_pats])
  have h2 := h [zero, zero, pos, pos, pos] (by simp [mop_pats])
  have h3 := h [zero, zero, pos, pos, zero, pos] (by simp [mop_pats])
  have h4 := h [zero, zero, zero, pos, pos, pos] (by simp [mop_pats])
  repeat rw [mop_nT_cons, mop_nT_one] at h1
  repeat rw [mop_nT_cons, mop_nT_one] at h2
  repeat rw [mop_nT_cons, mop_nT_one] at h3
  repeat rw [mop_nT_cons, mop_nT_one] at h4
  clear h
  simp only [litV, nTrue, List.length_nil, List.range_zero, List.countP_nil, Nat.zero_add,
    Nat.reduceAdd, Nat.add_zero] at h1 h2 h3 h4
  cases e0 : f 0 <;> cases e1 : f 1 <;> cases e2 : f 2 <;> cases e3 : f 3 <;> cases e4 : f 4 <;>
    cases e5 : f 5 <;> simp [e0, e1, e2, e3, e4, e5] at h1 h2 h3 h4 ⊢

theorem mop_len_cl {x c : List SatSym} (hc : c ∈ clauses x) : c.length ≤ x.length := by
  have h1 := Clique.length_trunc_le x
  have h2 : c.length ≤ (Clique.trunc x).length := by
    rw [Clique.trunc]
    obtain ⟨l₁, l₂, e⟩ := List.append_of_mem hc
    rw [e]
    simp only [List.flatMap_append, List.flatMap_cons, List.length_append]
    omega
  omega

theorem mop_correct (x : List SatSym) : OILang x ↔ MOILang (mop_T x) := by
  simp only [MOILang, OILang, mop_clauses_T, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_range'_1]
  constructor
  · rintro ⟨hl, a, ha⟩
    refine ⟨⟨?_, fun k => mop_bv (a (k / 6)) (k % 6), ?_⟩, ?_⟩
    · rintro r (⟨c, hc, rfl⟩ | ⟨j, -, hj⟩)
      · rw [mop_cnt_row c (Clique.sep_not_mem_clauses x c hc)]; exact hl c hc
      · obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hj
        simp only [mop_pats, List.mem_cons, List.not_mem_nil, or_false] at hP
        rcases hP with rfl | rfl | rfl | rfl <;> simp [List.filter_append]
    · rintro r (⟨c, hc, rfl⟩ | ⟨j, -, hj⟩)
      · rw [mop_nT_row c a _ (Clique.sep_not_mem_clauses x c hc)
          (fun j _ => by simp [Nat.mul_mod_right, mop_bv])
          (fun j _ => by
            simp only [show (6 * j + 1) / 6 = j by omega, show (6 * j + 1) % 6 = 1 by omega,
              mop_bv])]
        exact ha c hc
      · obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hj
        rw [mop_nT_grp, ← mop_bv_pats (a j) P hP]
        refine mop_nT_congr P fun k hk => ?_
        have hk6 : k < 6 := by
          simp only [mop_pats, List.mem_cons, List.not_mem_nil, or_false] at hP
          rcases hP with rfl | rfl | rfl | rfl <;> simp at hk <;> omega
        simp only [show (6 * j + k) / 6 = j by omega, show (6 * j + k) % 6 = k by omega]
    · rintro r (⟨c, -, rfl⟩ | ⟨j, -, hj⟩)
      · exact mop_neg_row c
      · obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hj
        simp only [mop_pats, List.mem_cons, List.not_mem_nil, or_false] at hP
        rcases hP with rfl | rfl | rfl | rfl <;> simp
  · rintro ⟨⟨hl, b, hb⟩, -⟩
    refine ⟨fun c hc => ?_, fun j => b (6 * j), fun c hc => ?_⟩
    · rw [← mop_cnt_row c (Clique.sep_not_mem_clauses x c hc)]
      exact hl _ (Or.inl ⟨c, hc, rfl⟩)
    · have hlen := mop_len_cl hc
      rw [← hb _ (Or.inl ⟨c, hc, rfl⟩)]
      refine (mop_nT_row c _ b (Clique.sep_not_mem_clauses x c hc) (fun _ _ => rfl)
        (fun j hj => ?_)).symm
      have := mop_pats_force (fun k => b (6 * j + k)) fun P hP => by
        rw [← mop_nT_grp]
        exact hb _ (Or.inr ⟨j, ⟨Nat.zero_le _, by omega⟩, List.mem_map.2 ⟨P, hP, rfl⟩⟩)
      simpa using this

end Pnp.Karp.MonoOIT
