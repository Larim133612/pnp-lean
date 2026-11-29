import Pnp.Karp.BetweenRedA

/-!
# SAT ≤ BETWEENNESS: correctness of the instance

`btr_generic`: for an `Is3` word `x`, `x` is NAE-satisfiable iff `btT x ∈ BTLang`.

(⇒) With `L = NV x`, `C = 2(L + 1)`: coarse positions `p ↦ C`, a true literal of `x_j` at
`C - 2(j + 1)`, a false one at `C + 2(j + 1)`; the clause element of a 3-literal clause
`(u, v, e)` sits at `min(u, v) + 1` if `u, v` are on one side, else next to `p` on the side away
from `e`.  The position `f i = base i · n + i` breaks ties and makes `f` injective.

(⇐) `a j := f(x_j) < f(p)`; a literal element is true iff it lies left of `p`.
-/

namespace Pnp.Karp.Between

open Pnp.CookLevin SatSym Pnp.Karp.Ham

/-- Coarse position of a literal element. -/
def btr_lb (a : ℕ → Bool) (L e : ℕ) : ℕ :=
  if btr_tv a e then 2 * (L + 1) - 2 * ((e - 1) / 2 + 1) else 2 * (L + 1) + 2 * ((e - 1) / 2 + 1)

/-- Coarse position of the clause element of clause `c`. -/
def btr_db (a : ℕ → Bool) (L : ℕ) (c : List SatSym) : ℕ :=
  match lits c with
  | [u, v, e] => if btr_tv a u = btr_tv a v then min (btr_lb a L u) (btr_lb a L v) + 1
      else if btr_tv a e then 2 * (L + 1) + 1 else 2 * (L + 1) - 1
  | _ => 0

/-- Coarse position of element `i`. -/
def btr_base (x : List SatSym) (a : ℕ → Bool) (i : ℕ) : ℕ :=
  if i = 0 then 2 * (NV x + 1) else if i ≤ 2 * NV x then btr_lb a (NV x) i
  else btr_db a (NV x) ((clauses x).getD (i - 1 - 2 * NV x) [])

/-- The position of element `i`. -/
def btr_f (x : List SatSym) (a : ℕ → Bool) (i : ℕ) : ℕ := btr_base x a i * nB x + i

theorem btr_f_lt (x : List SatSym) (a : ℕ → Bool) {i i' : ℕ} (hi : i < nB x)
    (h : btr_base x a i < btr_base x a i') : btr_f x a i < btr_f x a i' := by
  unfold btr_f
  have : (btr_base x a i + 1) * nB x ≤ btr_base x a i' * nB x := Nat.mul_le_mul_right _ h
  rw [add_mul, one_mul] at this
  omega

theorem btr_f_inj (x : List SatSym) (a : ℕ → Bool) : Set.InjOn (btr_f x a) (Set.Iio (nB x)) := by
  intro i hi i' hi' h
  have := congrArg (· % nB x) h
  simp only [btr_f, mul_comm _ (nB x), Nat.mul_add_mod] at this
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at this

theorem btr_btw (x : List SatSym) (a : ℕ → Bool) {u v e : ℕ} (hu : u < nB x) (hv : v < nB x)
    (he : e < nB x)
    (h : (btr_base x a u < btr_base x a v ∧ btr_base x a v < btr_base x a e) ∨
      (btr_base x a e < btr_base x a v ∧ btr_base x a v < btr_base x a u)) :
    Btw (btr_f x a) u v e := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨btr_f_lt x a hu h1, btr_f_lt x a hv h2⟩
  · exact Or.inr ⟨btr_f_lt x a he h1, btr_f_lt x a hv h2⟩

theorem btr_base_zero (x : List SatSym) (a : ℕ → Bool) : btr_base x a 0 = 2 * (NV x + 1) := by
  simp [btr_base]

theorem btr_base_lit (x : List SatSym) (a : ℕ → Bool) {e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ 2 * NV x) :
    btr_base x a e = btr_lb a (NV x) e := by
  unfold btr_base; rw [if_neg (by omega), if_pos h2]

theorem btr_base_d (x : List SatSym) (a : ℕ → Bool) (k : ℕ) :
    btr_base x a (1 + 2 * NV x + k) = btr_db a (NV x) ((clauses x).getD k []) := by
  unfold btr_base; rw [if_neg (by omega), if_neg (by omega)]; congr 2; omega

theorem btr_clause_mem (x : List SatSym) {k : ℕ} (hk : k < mC x) :
    (clauses x).getD k [] ∈ clauses x := by
  rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _

theorem btr_trips_mem (x : List SatSym) {t : ℕ × ℕ × ℕ} :
    t ∈ trips x ↔ (∃ j < NV x, (1 + 2 * j, 0, 2 + 2 * j) = t) ∨
      ∃ k < mC x, t ∈ clT ((clauses x).getD k []) (1 + 2 * NV x + k) := by
  simp only [trips, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap]

/-! ## (⇒) -/

theorem btr_fwd (x : List SatSym) (h3 : ThreeSAT.Is3 x) (a : ℕ → Bool)
    (ha : ∀ c ∈ clauses x, NAE.NAESat a c) : BTLang (btT x) := by
  rw [btr_lang]
  refine ⟨btr_f x a, btr_f_inj x a, fun t ht => ?_⟩
  obtain ⟨hb1, hb2, hb3⟩ := btr_bounds x t ht
  refine btr_btw x a hb1 hb2 hb3 ?_
  rcases (btr_trips_mem x).1 ht with ⟨j, hj, rfl⟩ | ⟨k, hk, ht⟩
  · dsimp only
    rw [btr_base_zero, btr_base_lit x a (by omega) (by omega),
      btr_base_lit x a (by omega) (by omega)]
    unfold btr_lb
    rw [btr_tv_odd, btr_tv_even]
    cases a j <;> simp
  · have hc := btr_clause_mem x hk
    have hd := btr_base_d x a k
    generalize (clauses x).getD k [] = c at hc ht hd
    have hcl := btr_clause_lt x hc
    have hn := (btr_nae a (Pnp.Karp.Clique.sep_not_mem_clauses x c hc)).1 (ha c hc)
    have hlen := btr_lits_len c
    have h3c := h3 c hc
    have hpw := btr_lits_pw c
    have hbd : ∀ e ∈ lits c, 1 ≤ e ∧ e ≤ 2 * NV x := fun e he => by
      have := btr_lits_bound he; omega
    unfold clT at ht
    unfold btr_db at hd
    rcases hl : lits c with _ | ⟨u, _ | ⟨v, _ | ⟨e, _ | ⟨g, r⟩⟩⟩⟩ <;>
      rw [hl] at hn hlen hpw hbd ht hd
    · simp at hn
    · obtain ⟨⟨_, h1, h1'⟩, ⟨_, h2, h2'⟩⟩ := hn
      simp at h1 h2; subst h1 h2; rw [h1'] at h2'; exact absurd h2' (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      subst ht
      have hu := hbd u (by simp); have hv := hbd v (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
        at hn
      dsimp only
      rw [btr_base_zero, btr_base_lit x a hu.1 hu.2, btr_base_lit x a hv.1 hv.2]
      unfold btr_lb
      cases hu' : btr_tv a u <;> cases hv' : btr_tv a v <;> simp [hu', hv'] at hn ⊢
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      have hu := hbd u (by simp); have hv := hbd v (by simp); have he := hbd e (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
        at hn
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hpw
      dsimp only at hd
      rcases ht with rfl | rfl <;> dsimp only <;>
        simp only [hd, btr_base_zero, btr_base_lit x a hu.1 hu.2, btr_base_lit x a hv.1 hv.2,
          btr_base_lit x a he.1 he.2] <;>
        unfold btr_lb <;>
        cases hu' : btr_tv a u <;> cases hv' : btr_tv a v <;> cases he' : btr_tv a e <;>
        simp [hu', hv', he'] at hn ⊢ <;> omega
    · simp only [List.length_cons] at hlen; omega

/-! ## (⇐) -/

theorem btr_side (x : List SatSym) (f : ℕ → ℕ) (hf : ∀ t ∈ trips x, Btw f t.1 t.2.1 t.2.2)
    {e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ 2 * NV x) :
    btr_tv (fun j => decide (f (1 + 2 * j) < f 0)) e = decide (f e < f 0) := by
  have hj : (e - 1) / 2 < NV x := by omega
  have ht := hf _ ((btr_trips_mem x).2 (Or.inl ⟨_, hj, rfl⟩))
  unfold Btw at ht
  dsimp only at ht
  rcases Nat.mod_two_eq_zero_or_one e with h | h
  · have he : e = 2 + 2 * ((e - 1) / 2) := by omega
    rw [he, btr_tv_even]
    rw [← he]
    by_cases hc : f (1 + 2 * ((e - 1) / 2)) < f 0 <;> simp [hc] <;>
      rw [he] <;> omega
  · have he : e = 1 + 2 * ((e - 1) / 2) := by omega
    rw [he, btr_tv_odd]

theorem btr_bwd (x : List SatSym) (h : BTLang (btT x)) :
    ∃ a : ℕ → Bool, ∀ c ∈ clauses x, NAE.NAESat a c := by
  rw [btr_lang] at h
  obtain ⟨f, -, hf⟩ := h
  refine ⟨fun j => decide (f (1 + 2 * j) < f 0), fun c hc => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
  rw [← List.getD_eq_getElem _ [] hk] at hc ⊢
  rw [btr_nae _ (Pnp.Karp.Clique.sep_not_mem_clauses x _ hc)]
  have hcl := btr_clause_lt x hc
  have hT : ∀ t ∈ clT ((clauses x).getD k []) (1 + 2 * NV x + k), Btw f t.1 t.2.1 t.2.2 :=
    fun t ht => hf t ((btr_trips_mem x).2 (Or.inr ⟨k, hk, ht⟩))
  have hs : ∀ e ∈ lits ((clauses x).getD k []),
      btr_tv (fun j => decide (f (1 + 2 * j) < f 0)) e = decide (f e < f 0) := fun e he => by
    have := btr_lits_bound he
    exact btr_side x f hf this.1 (by omega)
  have key : (∃ e ∈ lits ((clauses x).getD k []), f e < f 0) ∧
      (∃ e ∈ lits ((clauses x).getD k []), ¬ f e < f 0) := by
    unfold clT at hT
    rcases hl : lits ((clauses x).getD k []) with _ | ⟨u, _ | ⟨v, _ | ⟨e, _ | ⟨g, r⟩⟩⟩⟩ <;>
      rw [hl] at hT <;> simp only [List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Btw, exists_eq_or_imp, exists_eq_left] at hT ⊢ <;> omega
  obtain ⟨⟨e, he, h1⟩, ⟨e', he', h2⟩⟩ := key
  exact ⟨⟨e, he, by rw [hs e he]; simpa using h1⟩, ⟨e', he', by rw [hs e' he']; simpa using h2⟩⟩

theorem btr_generic (x : List SatSym) (h3 : ThreeSAT.Is3 x) :
    (∃ a, ∀ c ∈ clauses x, NAE.NAESat a c) ↔ BTLang (btT x) :=
  ⟨fun ⟨a, ha⟩ => btr_fwd x h3 a ha, btr_bwd x⟩

/-- **SAT ≤ BETWEENNESS** (correctness of the instance `BTI w = btT (naeI w)`). -/
theorem sat_iff_bt (w : List SatSym) : SATLang w ↔ BTLang (BTI w) :=
  (NAE.sat_iff_nae w).trans
    ⟨fun h => (btr_generic _ h.1).1 h.2,
      fun h => ⟨NAE.is3_naeI w, (btr_generic _ (NAE.is3_naeI w)).2 h⟩⟩

end Pnp.Karp.Between
