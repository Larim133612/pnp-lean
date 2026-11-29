import Pnp.Karp.BiConnVerF

/-!
# MINIMUM 2-CONNECTED SUBGRAPH ∈ NP: connectivity without a vertex

The graph of `bcv_del z B` on `[0, n - 1)` is the graph of `B` on `[0, n) \ {z}`, renumbered by
`bcv_sh z` (inverse `bcv_unsh z`).

* `bcv_conn_sound`: paths in `bcv_del z B` give paths avoiding `z` along an edge set `E`
  containing every edge of `B`;
* `bcv_conn_comp`: conversely, paths avoiding `z` along `E ⊆ B` give paths in `bcv_del z B`;
* `bcv_zF_cat`: certificates for the runs of the core, concatenated, pass the vertex loop.
-/

namespace Pnp.Karp.BiConn

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest Pnp.Karp.SubIso Pnp.Karp.MinEqDi Pnp.Karp.DegTree
  Pnp.Karp.DegConn

/-- The index of `bcv_del z B` of the index `x ≠ z` of `B`. -/
def bcv_unsh (z x : ℕ) : ℕ := if x < z then x else x - 1

theorem bcv_sh_unsh (z x : ℕ) (h : x ≠ z) : bcv_sh z (bcv_unsh z x) = x := by
  unfold bcv_sh bcv_unsh; split_ifs <;> omega

theorem bcv_unsh_sh (z a : ℕ) : bcv_unsh z (bcv_sh z a) = a := by
  unfold bcv_sh bcv_unsh; split_ifs <;> omega

theorem bcv_sh_ne (z a : ℕ) : bcv_sh z a ≠ z := by
  unfold bcv_sh; split_ifs <;> omega

theorem bcv_adjR_del (z : ℕ) (B : List (List SatSym)) (a b : ℕ) :
    adjR (bcv_del z B) a b ↔ adjR B (bcv_sh z a) (bcv_sh z b) := by
  unfold adjR; rw [bcv_entR_del, bcv_entR_del]

theorem bcv_conn_sound (B : List (List SatSym)) (E : Finset (ℕ × ℕ)) (n z : ℕ) (hz : z < n)
    (hlk : ∀ x y, x < n → y < n → x ≠ y → adjR B x y → link E x y)
    (h : ∀ a < n - 1, ∀ b < n - 1, Relation.ReflTransGen
      (fun a b => a < n - 1 ∧ b < n - 1 ∧ adjR (bcv_del z B) a b) a b) :
    ∀ u < n, ∀ v < n, u ≠ z → v ≠ z → Relation.ReflTransGen (linkAv E z) u v := by
  intro u hu v hv huz hvz
  have hm : ∀ a b, Relation.ReflTransGen
      (fun a b => a < n - 1 ∧ b < n - 1 ∧ adjR (bcv_del z B) a b) a b →
      Relation.ReflTransGen (linkAv E z) (bcv_sh z a) (bcv_sh z b) := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih =>
      rename_i c d _
      obtain ⟨hc, hd, hadj⟩ := hst
      by_cases hcd : c = d
      · subst hcd; exact ih
      refine ih.tail ⟨hlk _ _ ?_ ?_ ?_ ((bcv_adjR_del z B c d).1 hadj), bcv_sh_ne z c,
        bcv_sh_ne z d⟩
      · unfold bcv_sh; split_ifs <;> omega
      · unfold bcv_sh; split_ifs <;> omega
      · intro e; apply hcd; rw [← bcv_unsh_sh z c, e, bcv_unsh_sh]
  have := hm _ _ (h (bcv_unsh z u) (by unfold bcv_unsh; split_ifs <;> omega) (bcv_unsh z v)
    (by unfold bcv_unsh; split_ifs <;> omega))
  rwa [bcv_sh_unsh z u huz, bcv_sh_unsh z v hvz] at this

theorem bcv_conn_comp (B : List (List SatSym)) (E : Finset (ℕ × ℕ)) (n z : ℕ) (hz : z < n)
    (hlk : ∀ x y, link E x y → x < n ∧ y < n ∧ adjR B x y)
    (h : ∀ u < n, ∀ v < n, u ≠ z → v ≠ z → Relation.ReflTransGen (linkAv E z) u v) :
    ∀ a < n - 1, ∀ b < n - 1, Relation.ReflTransGen
      (fun a b => a < n - 1 ∧ b < n - 1 ∧ adjR (bcv_del z B) a b) a b := by
  intro a ha b hb
  have hm : ∀ x y, Relation.ReflTransGen (linkAv E z) x y →
      Relation.ReflTransGen (fun a b => a < n - 1 ∧ b < n - 1 ∧ adjR (bcv_del z B) a b)
        (bcv_unsh z x) (bcv_unsh z y) := by
    intro x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih =>
      rename_i c d _
      obtain ⟨hl, hcz, hdz⟩ := hst
      obtain ⟨hc, hd, hadj⟩ := hlk c d hl
      refine ih.tail ⟨?_, ?_, ?_⟩
      · unfold bcv_unsh; split_ifs <;> omega
      · unfold bcv_unsh; split_ifs <;> omega
      · rw [bcv_adjR_del, bcv_sh_unsh z c hcz, bcv_sh_unsh z d hdz]; exact hadj
  have := hm _ _ (h (bcv_sh z a) (by unfold bcv_sh; split_ifs <;> omega) (bcv_sh z b)
    (by unfold bcv_sh; split_ifs <;> omega) (bcv_sh_ne z a) (bcv_sh_ne z b))
  rwa [bcv_unsh_sh, bcv_unsh_sh] at this

/-! ## Concatenated certificates -/

/-- The certificates `f z, f (z + 1), …, f (z + k - 1)`, concatenated. -/
def bcv_cat (f : ℕ → Str) : ℕ → ℕ → Str
  | _, 0 => []
  | z, k + 1 => f z ++ bcv_cat f (z + 1) k

theorem bcv_length_cat (f : ℕ → Str) (c : ℕ) (hf : ∀ i, (f i).length = c) :
    ∀ z k, (bcv_cat f z k).length = k * c
  | _, 0 => by simp [bcv_cat]
  | z, k + 1 => by simp [bcv_cat, bcv_length_cat f c hf (z + 1) k, hf, Nat.succ_mul]; omega

theorem bcv_zF_cat (B : List (List SatSym)) (n : ℕ) (f : ℕ → Str)
    (hf : ∀ i, (f i).length = bcv_cl (n - 1) (n - 1))
    (hB : B.length = n) (h2 : 2 ≤ n)
    (hc : ∀ i < n, bcv_coreF (bcv_del i B) (n - 1) (f i) = true) :
    ∀ z k, z + k ≤ n → bcv_zF B n z k (bcv_cat f z k) = true
  | _, 0, _ => rfl
  | z, k + 1, hzk => by
    have hl : (bcv_del z B).length = n - 1 := by rw [bcv_del_len z B (by omega), hB]
    rw [bcv_cat, bcv_zF, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · have := hc z (by omega)
      rw [← hl] at this ⊢
      rw [bcv_coreF_append _ _ _ _ (by rw [hf, hl])]
      exact this
    · rw [List.drop_left' (hf z)]
      exact bcv_zF_cat B n f hf hB h2 hc (z + 1) k (by omega)

end Pnp.Karp.BiConn
