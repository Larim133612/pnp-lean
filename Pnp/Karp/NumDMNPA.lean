import Pnp.Karp.NumDMVer

/-!
# Unary NUMERICAL 3DM ∈ NP: lemmas on the split into classes

`ndv_spl L` lists the entries of `L` at positions `0`, `1`, `2` mod `3`.  For a labelled list `L`
(items with their groups), the labels are injective on each residue class (`ndv_P L`) iff the
labels of each of the three parts are pairwise distinct (`ndv_P_iff`).
-/

namespace Pnp.Karp.NumDM

open Pnp.CookLevin SatSym Pnp.Karp.ThreePartU Pnp.Karp.BinPacking

section Spl
variable {α : Type}

/-- The `k`-th part of a triple of lists. -/
def ndv_cp : ℕ → List α × List α × List α → List α
  | 0, t => t.1
  | 1, t => t.2.1
  | _, t => t.2.2

/-- The `k`-th of three entries. -/
def ndv_h : ℕ → α → α → α → α
  | 0, a, _, _ => a
  | 1, _, b, _ => b
  | _, _, _, c => c

theorem ndv_cp_cons3 (k : ℕ) (a b c : α) (rs : List α) :
    ndv_cp k (ndv_spl (a :: b :: c :: rs)) = ndv_h k a b c :: ndv_cp k (ndv_spl rs) := by
  rcases k with _ | _ | k <;> rfl

theorem ndv_getD3 (d a b c : α) (rs : List α) (k : ℕ) (hk : k < 3) :
    (a :: b :: c :: rs).getD k d = ndv_h k a b c := by
  rcases k with _ | _ | _ | k
  · rfl
  · rfl
  · rfl
  · omega

theorem ndv_getD3' (d a b c : α) (rs : List α) (i : ℕ) :
    (a :: b :: c :: rs).getD (i + 3) d = rs.getD i d := by
  simp

theorem ndv_mem_spl (d : α) : ∀ (L : List α) (k : ℕ) (x : α), k < 3 →
    (x ∈ ndv_cp k (ndv_spl L) ↔ ∃ i < L.length, i % 3 = k ∧ L.getD i d = x)
  | [], k, x, hk => by
    rcases k with _ | _ | _ | k <;> simp [ndv_spl, ndv_cp]
  | [a], k, x, hk => by
    constructor
    · intro h
      rcases k with _ | _ | _ | k <;> simp [ndv_spl, ndv_cp] at h
      · exact ⟨0, by simp, rfl, by simp [h]⟩
    · rintro ⟨i, hi, hm, rfl⟩
      simp at hi; subst hi; subst hm
      simp [ndv_spl, ndv_cp]
  | [a, b], k, x, hk => by
    constructor
    · intro h
      rcases k with _ | _ | _ | k <;> simp [ndv_spl, ndv_cp] at h
      · exact ⟨0, by simp, rfl, by simp [h]⟩
      · exact ⟨1, by simp, rfl, by simp [h]⟩
    · rintro ⟨i, hi, hm, rfl⟩
      simp at hi
      rcases i with _ | _ | i
      · subst hm; simp [ndv_spl, ndv_cp]
      · subst hm; simp [ndv_spl, ndv_cp]
      · omega
  | a :: b :: c :: rs, k, x, hk => by
    rw [ndv_cp_cons3, List.mem_cons, ndv_mem_spl d rs k x hk]
    constructor
    · rintro (h | ⟨i, hi, hm, rfl⟩)
      · exact ⟨k, by simp; omega, by omega, by rw [ndv_getD3 d a b c rs k hk, h]⟩
      · exact ⟨i + 3, by simp; omega, by omega, ndv_getD3' d a b c rs i⟩
    · rintro ⟨i, hi, hm, rfl⟩
      by_cases h3 : i < 3
      · left
        have : i = k := by omega
        subst this
        rw [ndv_getD3 d a b c rs i h3]
      · right
        obtain ⟨i', rfl⟩ : ∃ i', i = i' + 3 := ⟨i - 3, by omega⟩
        exact ⟨i', by simp at hi; omega, by omega, (ndv_getD3' d a b c rs i').symm⟩

theorem ndv_mem_of_spl {L : List α} {k : ℕ} {x : α} (hk : k < 3)
    (h : x ∈ ndv_cp k (ndv_spl L)) : x ∈ L := by
  rcases L with _ | ⟨d, L'⟩
  · rcases k with _ | _ | _ | k <;> simp [ndv_spl, ndv_cp] at h
  · obtain ⟨i, hi, -, rfl⟩ := (ndv_mem_spl d (d :: L') k x hk).1 h
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi

theorem ndv_spl_of_mem {L : List α} {x : α} (h : x ∈ L) :
    ∃ k < 3, x ∈ ndv_cp k (ndv_spl L) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  refine ⟨i % 3, Nat.mod_lt _ (by norm_num), (ndv_mem_spl L[i] L (i % 3) _
    (Nat.mod_lt _ (by norm_num))).2 ⟨i, hi, rfl, ?_⟩⟩
  rw [List.getD_eq_getElem _ _ hi]

theorem ndv_spl_map {β : Type} (g : α → β) : ∀ L : List α,
    ndv_spl (L.map g) = ((ndv_spl L).1.map g, (ndv_spl L).2.1.map g, (ndv_spl L).2.2.map g)
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: rs => by
    simp only [List.map_cons, ndv_spl, ndv_spl_map g rs]

/-- Rebuild a list from its three parts. -/
theorem ndv_join {β : Type} (g : α → β) : ∀ (items : List β) (A B C : List α),
    (ndv_spl items).1 = A.map g → (ndv_spl items).2.1 = B.map g →
    (ndv_spl items).2.2 = C.map g → ∃ L : List α, L.map g = items ∧ ndv_spl L = (A, B, C)
  | [], A, B, C, h1, h2, h3 => by
    simp only [ndv_spl] at h1 h2 h3
    rw [eq_comm, List.map_eq_nil_iff] at h1 h2 h3
    subst h1 h2 h3; exact ⟨[], rfl, rfl⟩
  | [x], A, B, C, h1, h2, h3 => by
    simp only [ndv_spl] at h1 h2 h3
    rw [eq_comm, List.map_eq_nil_iff] at h2 h3
    subst h2 h3
    rcases A with _ | ⟨a, A⟩
    · simp at h1
    · simp only [List.map_cons, List.cons.injEq] at h1
      obtain ⟨rfl, h1⟩ := h1
      rw [eq_comm, List.map_eq_nil_iff] at h1
      subst h1
      exact ⟨[a], rfl, rfl⟩
  | [x, y], A, B, C, h1, h2, h3 => by
    simp only [ndv_spl] at h1 h2 h3
    rw [eq_comm, List.map_eq_nil_iff] at h3
    subst h3
    rcases A with _ | ⟨a, A⟩
    · simp at h1
    rcases B with _ | ⟨b, B⟩
    · simp at h2
    simp only [List.map_cons, List.cons.injEq] at h1 h2
    obtain ⟨rfl, h1⟩ := h1
    obtain ⟨rfl, h2⟩ := h2
    rw [eq_comm, List.map_eq_nil_iff] at h1 h2
    subst h1 h2
    exact ⟨[a, b], rfl, rfl⟩
  | x :: y :: z :: rs, A, B, C, h1, h2, h3 => by
    simp only [ndv_spl] at h1 h2 h3
    rcases A with _ | ⟨a, A⟩
    · simp at h1
    rcases B with _ | ⟨b, B⟩
    · simp at h2
    rcases C with _ | ⟨c, C⟩
    · simp at h3
    simp only [List.map_cons, List.cons.injEq] at h1 h2 h3
    obtain ⟨rfl, h1⟩ := h1
    obtain ⟨rfl, h2⟩ := h2
    obtain ⟨rfl, h3⟩ := h3
    obtain ⟨L, hL, hs⟩ := ndv_join g rs A B C h1 h2 h3
    refine ⟨a :: b :: c :: L, by simp [hL], ?_⟩
    simp only [ndv_spl, hs]

end Spl

/-! ## Injectivity on the classes -/

/-- The labels of `L` are injective on each residue class mod `3`. -/
def ndv_P (L : List (List SatSym × ℕ)) : Prop :=
  ∀ i < L.length, ∀ j < L.length, i % 3 = j % 3 →
    (L.getD i ([], 0)).2 = (L.getD j ([], 0)).2 → i = j

theorem ndv_P_tail (a b c : List SatSym × ℕ) (rs : List (List SatSym × ℕ))
    (h : ndv_P (a :: b :: c :: rs)) : ndv_P rs := by
  intro i hi j hj hm he
  have := h (i + 3) (by simp; omega) (j + 3) (by simp; omega) (by omega)
    (by rw [ndv_getD3', ndv_getD3']; exact he)
  omega

theorem ndv_nodup_of_P : ∀ L : List (List SatSym × ℕ), ndv_P L → ∀ k < 3,
    ((ndv_cp k (ndv_spl L)).map Prod.snd).Nodup
  | [], _, k, _ => by rcases k with _ | _ | _ | k <;> simp [ndv_spl, ndv_cp]
  | [_], _, k, _ => by rcases k with _ | _ | _ | k <;> simp [ndv_spl, ndv_cp]
  | [_, _], _, k, _ => by rcases k with _ | _ | _ | k <;> simp [ndv_spl, ndv_cp]
  | a :: b :: c :: rs, h, k, hk => by
    rw [ndv_cp_cons3, List.map_cons, List.nodup_cons]
    refine ⟨?_, ndv_nodup_of_P rs (ndv_P_tail a b c rs h) k hk⟩
    intro hmem
    obtain ⟨y, hy, hye⟩ := List.mem_map.1 hmem
    obtain ⟨i, hi, hm, rfl⟩ := (ndv_mem_spl ([], 0) rs k y hk).1 hy
    have := h k (by simp; omega) (i + 3) (by simp; omega) (by omega)
      (by rw [ndv_getD3 _ a b c rs k hk, ndv_getD3']; exact hye.symm)
    omega

theorem ndv_P_of_nodup : ∀ L : List (List SatSym × ℕ),
    (∀ k < 3, ((ndv_cp k (ndv_spl L)).map Prod.snd).Nodup) → ndv_P L
  | [], _ => fun i hi j hj _ _ => by simp at hi
  | [_], _ => fun i hi j hj _ _ => by simp at hi hj; omega
  | [_, _], _ => fun i hi j hj hm _ => by simp at hi hj; omega
  | a :: b :: c :: rs, h => by
    have ht : ∀ k < 3, ((ndv_cp k (ndv_spl rs)).map Prod.snd).Nodup := by
      intro k hk
      have := h k hk
      rw [ndv_cp_cons3, List.map_cons, List.nodup_cons] at this
      exact this.2
    have ih := ndv_P_of_nodup rs ht
    -- a head entry of class `k` differs in label from every later entry of class `k`
    have key : ∀ k < 3, ∀ j < rs.length, j % 3 = k →
        (ndv_h k a b c).2 ≠ (rs.getD j ([], 0)).2 := by
      intro k hk j hj hm he
      have := h k hk
      rw [ndv_cp_cons3, List.map_cons, List.nodup_cons] at this
      apply this.1
      rw [he]
      exact List.mem_map_of_mem ((ndv_mem_spl ([], 0) rs k _ hk).2 ⟨j, hj, hm, rfl⟩)
    intro i hi j hj hm he
    simp only [List.length_cons] at hi hj
    by_cases hi3 : i < 3 <;> by_cases hj3 : j < 3
    · omega
    · exfalso
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 3 := ⟨j - 3, by omega⟩
      rw [ndv_getD3 _ a b c rs i hi3, ndv_getD3'] at he
      exact key i hi3 j' (by omega) (by omega) he
    · exfalso
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 3 := ⟨i - 3, by omega⟩
      rw [ndv_getD3 _ a b c rs j hj3, ndv_getD3'] at he
      exact key j hj3 i' (by omega) (by omega) he.symm
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 3 := ⟨i - 3, by omega⟩
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 3 := ⟨j - 3, by omega⟩
      rw [ndv_getD3', ndv_getD3'] at he
      have := ih i' (by omega) j' (by omega) (by omega) he
      omega

/-! ## Sums over the parts -/

theorem ndv_ls_spl : ∀ (L : List (List SatSym × ℕ)) (b : ℕ),
    tpuv_ls L b = tpuv_ls (ndv_spl L).2.2 b + (tpuv_ls (ndv_spl L).2.1 b + tpuv_ls (ndv_spl L).1 b)
  | [], b => by simp [ndv_spl, tpuv_ls]
  | [_], b => by simp [ndv_spl, tpuv_ls]
  | [_, _], b => by simp [ndv_spl, tpuv_ls]; omega
  | a :: b' :: c :: rs, b => by
    have := ndv_ls_spl rs b
    simp only [ndv_spl, tpuv_ls] at this ⊢
    omega

theorem ndv_labF_getD : ∀ (rows : List (List SatSym)) (f : ℕ → ℕ) (i : ℕ), i < rows.length →
    ((bpv_labF rows f).getD i ([], 0)).2 = f i
  | [], _, i, h => by simp at h
  | r :: rs, f, 0, _ => rfl
  | r :: rs, f, i + 1, h => by
    simp only [bpv_labF, List.getD_cons_succ]
    exact ndv_labF_getD rs _ i (by simpa using h)

end Pnp.Karp.NumDM
