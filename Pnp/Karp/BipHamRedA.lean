import Pnp.Karp.BipHam
import Pnp.Karp.HamBwd
import Pnp.Karp.HamFwd
import Pnp.Karp.HPathRed

/-!
# Bipartite HAMILTONIAN CYCLE: the generic 4-vertex split

For a relation `A` on `[0, V)`, the split graph `bhr_S V A` has the paths
`4x — 4x+1 — 4x+2 — 4x+3` and the edges `4x+3 — 4y` for `A x y`.

* `bhr_fwd`: a directed Hamiltonian cycle of `A` gives a Hamiltonian cycle of the split.
* `bhr_bwd`: a Hamiltonian cycle of the split gives a directed Hamiltonian cycle of `A`
  (the successor map `D` read off the cycle has a single orbit).
-/

namespace Pnp.Karp.BipHam

open Pnp.CookLevin SatSym Pnp.Karp.Ham

/-- The directed edges of the split (row `u`, column `v` of the matrix). -/
def bhr_E (V : ℕ) (A : ℕ → ℕ → Prop) (u v : ℕ) : Prop :=
  (u < 4 * V ∧ u % 4 ≠ 3 ∧ v = u + 1) ∨ (u % 4 = 3 ∧ v % 4 = 0 ∧ A (u / 4) (v / 4))

/-- The undirected split graph. -/
def bhr_S (V : ℕ) (A : ℕ → ℕ → Prop) (u v : ℕ) : Prop := bhr_E V A u v ∨ bhr_E V A v u

section Nb
variable {V : ℕ} {A : ℕ → ℕ → Prop}

theorem bhr_S_symm {u v : ℕ} (h : bhr_S V A u v) : bhr_S V A v u := h.symm

theorem bhr_nb_m1 {x v : ℕ} (h : bhr_S V A (4 * x + 1) v) : v = 4 * x ∨ v = 4 * x + 2 := by
  rcases h with (h | ⟨h, -⟩) | (h | ⟨-, h, -⟩) <;> omega

theorem bhr_nb_m2 {x v : ℕ} (h : bhr_S V A (4 * x + 2) v) : v = 4 * x + 1 ∨ v = 4 * x + 3 := by
  rcases h with (h | ⟨h, -⟩) | (h | ⟨-, h, -⟩) <;> omega

theorem bhr_nb_out {x v : ℕ} (h : bhr_S V A (4 * x + 3) v) :
    v = 4 * x + 2 ∨ ∃ y, A x y ∧ v = 4 * y := by
  rcases h with (h | ⟨-, h1, h2⟩) | (h | ⟨-, h, -⟩)
  · omega
  · right; refine ⟨v / 4, ?_, by omega⟩
    rwa [show (4 * x + 3) / 4 = x by omega] at h2
  · left; omega
  · omega

theorem bhr_nb_in {x v : ℕ} (h : bhr_S V A (4 * x) v) :
    v = 4 * x + 1 ∨ ∃ z, A z x ∧ v = 4 * z + 3 := by
  rcases h with (h | ⟨h, -⟩) | (h | ⟨h1, -, h2⟩)
  · left; omega
  · omega
  · omega
  · right; refine ⟨v / 4, ?_, by omega⟩
    rwa [show 4 * x / 4 = x by omega] at h2

theorem bhr_p0 {x : ℕ} (hx : x < V) : bhr_S V A (4 * x) (4 * x + 1) :=
  Or.inl (Or.inl ⟨by omega, by omega, rfl⟩)

theorem bhr_p1 {x : ℕ} (hx : x < V) : bhr_S V A (4 * x + 1) (4 * x + 2) :=
  Or.inl (Or.inl ⟨by omega, by omega, rfl⟩)

theorem bhr_p2 {x : ℕ} (hx : x < V) : bhr_S V A (4 * x + 2) (4 * x + 3) :=
  Or.inl (Or.inl ⟨by omega, by omega, rfl⟩)

theorem bhr_arc {x y : ℕ} (h : A x y) : bhr_S V A (4 * x + 3) (4 * y) :=
  Or.inl (Or.inr ⟨by omega, by omega, by
    rwa [show (4 * x + 3) / 4 = x by omega, show 4 * y / 4 = y by omega]⟩)

end Nb

/-! ## Forward -/

/-- The four split vertices of `x`. -/
def bhr_quad (x : ℕ) : List ℕ := [4 * x, 4 * x + 1, 4 * x + 2, 4 * x + 3]

theorem bhr_chain_aux {V : ℕ} {A : ℕ → ℕ → Prop} : ∀ (l : List ℕ) (x : ℕ), x < V →
    (∀ z ∈ l, z < V) → (x :: l).IsChain A → ((x :: l).flatMap bhr_quad).IsChain (bhr_S V A)
  | [], x, hx, _, _ => by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, bhr_quad]
    exact .cons_cons (bhr_p0 hx) (.cons_cons (bhr_p1 hx) (.cons_cons (bhr_p2 hx) (.singleton _)))
  | y :: l, x, hx, hl, hc => by
    rw [List.isChain_cons_cons] at hc
    have ih := bhr_chain_aux l y (hl y (by simp)) (fun z hz => hl z (by simp [hz])) hc.2
    simp only [List.flatMap_cons, bhr_quad, List.cons_append, List.nil_append] at ih ⊢
    exact .cons_cons (bhr_p0 hx) (.cons_cons (bhr_p1 hx) (.cons_cons (bhr_p2 hx)
      (.cons_cons (bhr_arc hc.1) ih)))

/-- **Splitting a directed Hamiltonian cycle** gives one of the 4-vertex split. -/
theorem bhr_fwd {V : ℕ} {A : ℕ → ℕ → Prop} {τ : List ℕ} (hp : τ.Perm (List.range V))
    (hc : (τ ++ τ.take 1).IsChain A) :
    IsHamCycle (4 * V) (bhr_S V A) (τ.flatMap bhr_quad) := by
  have hlt : ∀ z ∈ τ, z < V := fun z hz => List.mem_range.1 (hp.subset hz)
  refine hf_ham_of_chain (hf_perm_range (fun x hx => ?_) ?_) ?_
  · have : x / 4 ∈ τ := hp.symm.subset (List.mem_range.2 (by omega))
    exact List.mem_flatMap.2 ⟨x / 4, this, by simp [bhr_quad]; omega⟩
  · simp [List.length_flatMap, bhr_quad, hp.length_eq]; omega
  · cases τ with
    | nil => simp
    | cons x τ' =>
      have h := bhr_chain_aux (τ' ++ [x]) x (hlt x (by simp))
        (fun z hz => by
          rcases List.mem_append.1 hz with hz | hz
          · exact hlt z (by simp [hz])
          · exact hlt z (by simp at hz; simp [hz]))
        (by simpa using hc)
      refine h.prefix ⟨[4 * x + 1, 4 * x + 2, 4 * x + 3], ?_⟩
      simp [bhr_quad]

/-! ## Backward -/

open Classical in
/-- The successor of `x`: the other cycle-neighbour of `4x + 3` is `4 (D x)`. -/
noncomputable def bhr_D (A : ℕ → ℕ → Prop) (σ : List ℕ) (x : ℕ) : ℕ :=
  if h : ∃ y, A x y ∧ hb_CN σ (4 * x + 3) (4 * y) then h.choose else 0

open Classical in
/-- The predecessor of `x`: the other cycle-neighbour of `4x` is `4 (P x) + 3`. -/
noncomputable def bhr_P (A : ℕ → ℕ → Prop) (σ : List ℕ) (x : ℕ) : ℕ :=
  if h : ∃ z, A z x ∧ hb_CN σ (4 * x) (4 * z + 3) then h.choose else 0

/-- The orbit of `0` under the successor. -/
noncomputable def bhr_f (A : ℕ → ℕ → Prop) (σ : List ℕ) (k : ℕ) : ℕ := (bhr_D A σ)^[k] 0

section Cyc
variable {V : ℕ} {A : ℕ → ℕ → Prop} {σ : List ℕ}
variable (hσ : IsHamCycle (4 * V) (bhr_S V A) σ) (hV : 1 ≤ V)
include hσ hV

omit hV in
theorem bhr_adj {u v : ℕ} (h : hb_CN σ u v) : bhr_S V A u v :=
  hb_CN_adj hσ (fun _ _ => bhr_S_symm) h

theorem bhr_two_cases {u a b v : ℕ} (hu : u < 4 * V) (ha : hb_CN σ u a) (hb : hb_CN σ u b)
    (hab : a ≠ b) (hv : hb_CN σ u v) : v = a ∨ v = b := by
  obtain ⟨p, q, hpq, h⟩ := hb_two hσ (by omega) hu
  rw [h] at ha hb hv
  omega

theorem bhr_mid1 {x : ℕ} (hx : x < V) :
    hb_CN σ (4 * x + 1) (4 * x) ∧ hb_CN σ (4 * x + 1) (4 * x + 2) := by
  obtain ⟨p, q, hpq, h⟩ := hb_two hσ (by omega) (u := 4 * x + 1) (by omega)
  have hp := bhr_nb_m1 (bhr_adj hσ ((h p).2 (Or.inl rfl)))
  have hq := bhr_nb_m1 (bhr_adj hσ ((h q).2 (Or.inr rfl)))
  rw [h, h]; omega

theorem bhr_mid2 {x : ℕ} (hx : x < V) :
    hb_CN σ (4 * x + 2) (4 * x + 1) ∧ hb_CN σ (4 * x + 2) (4 * x + 3) := by
  obtain ⟨p, q, hpq, h⟩ := hb_two hσ (by omega) (u := 4 * x + 2) (by omega)
  have hp := bhr_nb_m2 (bhr_adj hσ ((h p).2 (Or.inl rfl)))
  have hq := bhr_nb_m2 (bhr_adj hσ ((h q).2 (Or.inr rfl)))
  rw [h, h]; omega

theorem bhr_out_ex {x : ℕ} (hx : x < V) : ∃ y, A x y ∧ hb_CN σ (4 * x + 3) (4 * y) := by
  obtain ⟨p, q, hpq, h⟩ := hb_two hσ (by omega) (u := 4 * x + 3) (by omega)
  by_cases hp : p = 4 * x + 2
  · rcases bhr_nb_out (bhr_adj hσ ((h q).2 (Or.inr rfl))) with h' | ⟨y, hy, rfl⟩
    · omega
    · exact ⟨y, hy, (h _).2 (Or.inr rfl)⟩
  · rcases bhr_nb_out (bhr_adj hσ ((h p).2 (Or.inl rfl))) with h' | ⟨y, hy, rfl⟩
    · omega
    · exact ⟨y, hy, (h _).2 (Or.inl rfl)⟩

theorem bhr_in_ex {x : ℕ} (hx : x < V) : ∃ z, A z x ∧ hb_CN σ (4 * x) (4 * z + 3) := by
  obtain ⟨p, q, hpq, h⟩ := hb_two hσ (by omega) (u := 4 * x) (by omega)
  by_cases hp : p = 4 * x + 1
  · rcases bhr_nb_in (bhr_adj hσ ((h q).2 (Or.inr rfl))) with h' | ⟨z, hz, rfl⟩
    · omega
    · exact ⟨z, hz, (h _).2 (Or.inr rfl)⟩
  · rcases bhr_nb_in (bhr_adj hσ ((h p).2 (Or.inl rfl))) with h' | ⟨z, hz, rfl⟩
    · omega
    · exact ⟨z, hz, (h _).2 (Or.inl rfl)⟩

theorem bhr_in_uniq {x z z' : ℕ} (hx : x < V) (h1 : hb_CN σ (4 * x) (4 * z + 3))
    (h2 : hb_CN σ (4 * x) (4 * z' + 3)) : z = z' := by
  have hm := hb_CN_symm (bhr_mid1 hσ hV hx).1
  have := bhr_two_cases hσ hV (by omega) hm h1 (by omega) h2
  omega

theorem bhr_D_spec {x : ℕ} (hx : x < V) :
    A x (bhr_D A σ x) ∧ hb_CN σ (4 * x + 3) (4 * bhr_D A σ x) := by
  have h := bhr_out_ex hσ hV hx
  rw [bhr_D, dif_pos h]; exact h.choose_spec

theorem bhr_P_spec {x : ℕ} (hx : x < V) :
    A (bhr_P A σ x) x ∧ hb_CN σ (4 * x) (4 * bhr_P A σ x + 3) := by
  have h := bhr_in_ex hσ hV hx
  rw [bhr_P, dif_pos h]; exact h.choose_spec

theorem bhr_Dlt {x : ℕ} (hx : x < V) : bhr_D A σ x < V := by
  have := (hb_CN_lt hσ (bhr_D_spec hσ hV hx).2).2; omega

theorem bhr_PD {x : ℕ} (hx : x < V) : bhr_P A σ (bhr_D A σ x) = x :=
  bhr_in_uniq hσ hV (bhr_Dlt hσ hV hx) (bhr_P_spec hσ hV (bhr_Dlt hσ hV hx)).2
    (hb_CN_symm (bhr_D_spec hσ hV hx).2)

omit hσ hV in
theorem bhr_f_succ (k : ℕ) : bhr_f A σ (k + 1) = bhr_D A σ (bhr_f A σ k) := by
  unfold bhr_f; rw [Function.iterate_succ_apply']

theorem bhr_f_lt (k : ℕ) : bhr_f A σ k < V := by
  induction k with
  | zero => show 0 < V; omega
  | succ k ih => rw [bhr_f_succ]; exact bhr_Dlt hσ hV ih

theorem bhr_cancel (m : ℕ) : ∀ a b, bhr_f A σ (a + m) = bhr_f A σ (b + m) →
    bhr_f A σ a = bhr_f A σ b := by
  induction m with
  | zero => intro a b h; simpa using h
  | succ m ih =>
    intro a b h
    apply ih
    rw [← Nat.add_assoc, ← Nat.add_assoc, bhr_f_succ, bhr_f_succ] at h
    have := congrArg (bhr_P A σ) h
    rwa [bhr_PD hσ hV (bhr_f_lt hσ hV _), bhr_PD hσ hV (bhr_f_lt hσ hV _)] at this

/-- The orbit of `0` has no period `p < V`. -/
theorem bhr_noper {p : ℕ} (hp0 : 0 < p) (hpV : p < V) : bhr_f A σ p ≠ bhr_f A σ 0 := by
  intro hper
  let S : ℕ → Prop := fun v => ∃ k < p, bhr_f A σ k = v / 4
  have hcl : ∀ u v, S u → hb_CN σ u v → S v := by
    intro u v ⟨k, hk, hfk⟩ huv
    obtain ⟨x, hx⟩ : ∃ x, x = u / 4 := ⟨_, rfl⟩
    have hxV : x < V := by rw [hx, ← hfk]; exact bhr_f_lt hσ hV k
    rw [← hx] at hfk
    rcases (by omega : u = 4 * x ∨ u = 4 * x + 1 ∨ u = 4 * x + 2 ∨ u = 4 * x + 3) with
      rfl | rfl | rfl | rfl
    · rcases bhr_two_cases hσ hV (by omega) (hb_CN_symm (bhr_mid1 hσ hV hxV).1)
        (bhr_P_spec hσ hV hxV).2 (by omega) huv with rfl | rfl
      · exact ⟨k, hk, by omega⟩
      · show ∃ k < p, bhr_f A σ k = (4 * bhr_P A σ x + 3) / 4
        rw [show (4 * bhr_P A σ x + 3) / 4 = bhr_P A σ x by omega]
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · refine ⟨p - 1, by omega, ?_⟩
          rw [← hfk, ← hper, show p = (p - 1) + 1 by omega, bhr_f_succ,
            bhr_PD hσ hV (bhr_f_lt hσ hV _), Nat.add_sub_cancel]
        · refine ⟨k - 1, by omega, ?_⟩
          rw [← hfk, show k = (k - 1) + 1 by omega, bhr_f_succ,
            bhr_PD hσ hV (bhr_f_lt hσ hV _), Nat.add_sub_cancel]
    · rcases bhr_two_cases hσ hV (by omega) (bhr_mid1 hσ hV hxV).1 (bhr_mid1 hσ hV hxV).2
        (by omega) huv with rfl | rfl <;> exact ⟨k, hk, by omega⟩
    · rcases bhr_two_cases hσ hV (by omega) (bhr_mid2 hσ hV hxV).1 (bhr_mid2 hσ hV hxV).2
        (by omega) huv with rfl | rfl <;> exact ⟨k, hk, by omega⟩
    · rcases bhr_two_cases hσ hV (by omega) (hb_CN_symm (bhr_mid2 hσ hV hxV).2)
        (bhr_D_spec hσ hV hxV).2 (by omega) huv with rfl | rfl
      · exact ⟨k, hk, by omega⟩
      · show ∃ k < p, bhr_f A σ k = 4 * bhr_D A σ x / 4
        rw [show 4 * bhr_D A σ x / 4 = bhr_D A σ x by omega, ← hfk, ← bhr_f_succ]
        rcases Nat.lt_or_ge (k + 1) p with h1 | h1
        · exact ⟨k + 1, h1, rfl⟩
        · exact ⟨0, hp0, by rw [show k + 1 = p by omega, hper]⟩
  have hall := hb_closed hσ S (u0 := 0) (by omega) ⟨0, hp0, rfl⟩ hcl
  have hsub : List.range V ⊆ (List.range p).map (bhr_f A σ) := by
    intro x hx
    have hx := List.mem_range.1 hx
    obtain ⟨k, hk, e⟩ := hall (4 * x) (by omega)
    exact List.mem_map.2 ⟨k, List.mem_range.2 hk, by rw [e]; omega⟩
  have := (List.nodup_range.subperm hsub).length_le
  simp at this; omega

theorem bhr_inj {i j : ℕ} (hi : i < V) (hj : j < V) (h : bhr_f A σ i = bhr_f A σ j) :
    i = j := by
  have key : ∀ i j, i < j → j < V → bhr_f A σ i = bhr_f A σ j → False := by
    intro i j hij hj h
    have h' : bhr_f A σ (0 + i) = bhr_f A σ ((j - i) + i) := by
      rw [Nat.zero_add, Nat.sub_add_cancel hij.le]; exact h
    exact bhr_noper hσ hV (p := j - i) (by omega) (by omega) (bhr_cancel hσ hV i _ _ h').symm
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact (key i j h1 hj h).elim
  · exact h1
  · exact (key j i h1 hi h.symm).elim

/-- **A Hamiltonian cycle of the 4-vertex split gives a directed Hamiltonian cycle.** -/
theorem bhr_bwd_aux : IsHamCycle V A ((List.range V).map (bhr_f A σ)) := by
  set τ := (List.range V).map (bhr_f A σ) with hτ
  have hnd : τ.Nodup := List.nodup_range.map_on fun i hi j hj h =>
    bhr_inj hσ hV (List.mem_range.1 hi) (List.mem_range.1 hj) h
  have hpm : τ.Perm (List.range V) :=
    (hnd.subperm fun y hy => by
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hy
      exact List.mem_range.2 (bhr_f_lt hσ hV k)).perm_of_length_le (by simp [τ])
  have hL : τ.length = V := by simp [τ]
  have hget : ∀ i < V, τ.getD i 0 = bhr_f A σ i := fun i hi => by
    simp [τ, List.getD_eq_getElem?_getD, hi]
  refine ⟨hpm, fun i hi => ?_⟩
  rw [hL] at hi ⊢
  rw [hget i hi, hget _ (Nat.mod_lt _ (by omega))]
  rcases Nat.lt_or_ge (i + 1) V with h1 | h1
  · rw [Nat.mod_eq_of_lt h1, bhr_f_succ]
    exact (bhr_D_spec hσ hV (bhr_f_lt hσ hV i)).1
  · have he : i + 1 = V := by omega
    rw [he, Nat.mod_self]
    have hmem : bhr_f A σ V ∈ τ := hpm.symm.subset (List.mem_range.2 (bhr_f_lt hσ hV V))
    obtain ⟨j, hj, hjV⟩ := List.mem_map.1 hmem
    have hj := List.mem_range.1 hj
    have h0 : j = 0 := by
      by_contra hj0
      have e : bhr_f A σ (i + 1) = bhr_f A σ ((j - 1) + 1) := by
        rw [he, Nat.sub_add_cancel (by omega)]; exact hjV.symm
      have := bhr_inj hσ hV (by omega) (by omega) (bhr_cancel hσ hV 1 _ _ e)
      omega
    have := (bhr_D_spec hσ hV (bhr_f_lt hσ hV i)).1
    rwa [← bhr_f_succ, he, ← hjV, h0] at this

end Cyc

theorem bhr_bwd {V : ℕ} {A : ℕ → ℕ → Prop} {σ : List ℕ} (hV : 1 ≤ V)
    (hσ : IsHamCycle (4 * V) (bhr_S V A) σ) : ∃ τ, IsHamCycle V A τ :=
  ⟨_, bhr_bwd_aux hσ hV⟩

end Pnp.Karp.BipHam
