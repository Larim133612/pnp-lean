import Pnp.Karp.TFISRedA
import Pnp.Karp.POKnapRed

/-!
# INDEPENDENT SET ↔ triangle-free INDEPENDENT SET on `TFI x`

`is_iff_tfis`: the graph `tfr_R rows` is triangle-free (`tfr_triangle_free`: its edges are
`a_p — b_p`, `i — a_p`, `b_p — j` for the edges `i < j`, `(i, j) = (p / n, p % n)`); an
independent set `S` extends by one vertex of every gadget (`tfr_forward`), and an independent
set `T` of `tfr_R rows` gives the independent set `T ∩ [0, n)` minus the smaller ends of the
"bad" edges with both ends in `T`, each of which costs its gadget (`tfr_backward`).
-/

namespace Pnp.Karp.TFIS

open Pnp.CookLevin SatSym Pnp.Karp.IndSet Pnp.Karp.POKnap

theorem tfr_adj_cases (rows : List (List SatSym)) (u v : ℕ) (h : tAdj (tfr_R rows) u v) :
    ∃ p < rows.length * rows.length,
      (u = rows.length + 2 * p ∧ v = rows.length + 2 * p + 1) ∨
      (v = rows.length + 2 * p ∧ u = rows.length + 2 * p + 1) ∨
      (p / rows.length < p % rows.length ∧
        ((u = rows.length + 2 * p ∧ v = p / rows.length) ∨
         (v = rows.length + 2 * p ∧ u = p / rows.length) ∨
         (u = rows.length + 2 * p + 1 ∧ v = p % rows.length) ∨
         (v = rows.length + 2 * p + 1 ∧ u = p % rows.length))) := by
  obtain ⟨_, h | h⟩ := h
  · obtain ⟨p, hp, ⟨h1, h2 | ⟨h3, h4⟩⟩ | ⟨h1, h3, h4⟩⟩ := (tfr_ent_pos rows u v).1 h
    · exact ⟨p, hp, Or.inl ⟨h1, h2⟩⟩
    · exact ⟨p, hp, Or.inr (Or.inr ⟨h3.1, Or.inl ⟨h1, h4⟩⟩)⟩
    · exact ⟨p, hp, Or.inr (Or.inr ⟨h3.1, Or.inr (Or.inr (Or.inl ⟨h1, h4⟩))⟩)⟩
  · obtain ⟨p, hp, ⟨h1, h2 | ⟨h3, h4⟩⟩ | ⟨h1, h3, h4⟩⟩ := (tfr_ent_pos rows v u).1 h
    · exact ⟨p, hp, Or.inr (Or.inl ⟨h1, h2⟩)⟩
    · exact ⟨p, hp, Or.inr (Or.inr ⟨h3.1, Or.inr (Or.inl ⟨h1, h4⟩)⟩)⟩
    · exact ⟨p, hp, Or.inr (Or.inr ⟨h3.1, Or.inr (Or.inr (Or.inr ⟨h1, h4⟩))⟩)⟩

/-- `tfr_R rows` has no triangle. -/
theorem tfr_triangle_free (rows : List (List SatSym)) (a b c : ℕ)
    (hab : tAdj (tfr_R rows) a b) (hbc : tAdj (tfr_R rows) b c) (hac : tAdj (tfr_R rows) a c) :
    False := by
  obtain ⟨p, hp0, hp⟩ := tfr_adj_cases rows a b hab
  obtain ⟨q, hq0, hq⟩ := tfr_adj_cases rows b c hbc
  obtain ⟨r, hr0, hr⟩ := tfr_adj_cases rows a c hac
  have l1 := tfr_tE_lt rows p hp0
  have l2 := tfr_tE_lt rows q hq0
  have l3 := tfr_tE_lt rows r hr0
  have n1 := hab.1
  have n2 := hbc.1
  have n3 := hac.1
  have e1 : p ≠ q ∨ (p / rows.length = q / rows.length ∧ p % rows.length = q % rows.length) := by
    by_cases h : p = q
    · subst h; exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl h
  have e2 : p ≠ r ∨ (p / rows.length = r / rows.length ∧ p % rows.length = r % rows.length) := by
    by_cases h : p = r
    · subst h; exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl h
  have e3 : q ≠ r ∨ (q / rows.length = r / rows.length ∧ q % rows.length = r % rows.length) := by
    by_cases h : q = r
    · subst h; exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl h
  clear hab hbc hac hp0 hq0 hr0
  omega

/-- **Forward**: an independent set `S` with one vertex of every gadget. -/
theorem tfr_forward (rows : List (List SatSym)) (S : Finset ℕ)
    (hS : ∀ i ∈ S, i < rows.length)
    (hI : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ent rows i j ≠ pos) :
    ∃ T : Finset ℕ, S.card + rows.length * rows.length ≤ T.card ∧
      (∀ u ∈ T, u < (tfr_R rows).length) ∧
      ∀ u ∈ T, ∀ v ∈ T, u ≠ v → ent (tfr_R rows) u v ≠ pos := by
  rw [tfr_R_length]
  obtain ⟨n, hn⟩ : ∃ n, rows.length = n := ⟨_, rfl⟩
  have hpos := tfr_ent_pos rows
  have hlt := tfr_tE_lt rows
  rw [hn] at hS hpos hlt ⊢
  let g : ℕ → ℕ := fun p => if tE rows p ∧ p / n ∈ S then n + 2 * p + 1 else n + 2 * p
  have hg : ∀ q, (g q = n + 2 * q + 1 ∧ tE rows q ∧ q / n ∈ S) ∨
      (g q = n + 2 * q ∧ ¬ (tE rows q ∧ q / n ∈ S)) := by
    intro q; by_cases h : tE rows q ∧ q / n ∈ S
    · exact Or.inl ⟨if_pos h, h⟩
    · exact Or.inr ⟨if_neg h, h⟩
  refine ⟨S ∪ (Finset.range (n * n)).image g, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injOn, Finset.card_range]
      intro p _ q _ hpq
      rcases hg p with h1 | h1 <;> rcases hg q with h2 | h2 <;> omega
    · rw [Finset.disjoint_left]
      intro u hu hu'
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hu'
      have := hS _ hu
      rcases hg q with h | h <;> omega
  · intro u hu
    rcases Finset.mem_union.mp hu with hu | hu
    · have := hS u hu; omega
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu
      have hq := Finset.mem_range.mp hq
      have : q + 1 ≤ n * n := hq
      rcases hg q with h | h <;> omega
  · intro u hu v hv huv he
    obtain ⟨p, hp, ⟨rfl, h | ⟨hE, rfl⟩⟩ | ⟨rfl, hE, rfl⟩⟩ := (hpos u v).1 he
    · -- `a_p` and `b_p`
      have hu' : n + 2 * p ∉ S := fun h' => by have := hS _ h'; omega
      have hv' : v ∉ S := fun h' => by have := hS _ h'; omega
      obtain ⟨q, -, hq⟩ := Finset.mem_image.mp ((Finset.mem_union.mp hu).resolve_left hu')
      obtain ⟨q', -, hq'⟩ := Finset.mem_image.mp ((Finset.mem_union.mp hv).resolve_left hv')
      have e1 : q = p := by rcases hg q with h1 | h1 <;> omega
      have e2 : q' = p := by rcases hg q' with h1 | h1 <;> omega
      rw [e1] at hq; rw [e2] at hq'
      rcases hg p with h1 | h1 <;> omega
    · -- `a_p` and `p / n`
      have hu' : n + 2 * p ∉ S := fun h' => by have := hS _ h'; omega
      obtain ⟨q, -, hq⟩ := Finset.mem_image.mp ((Finset.mem_union.mp hu).resolve_left hu')
      have hv' : p / n ∈ S := by
        rcases Finset.mem_union.mp hv with h' | h'
        · exact h'
        · obtain ⟨q', -, hq'⟩ := Finset.mem_image.mp h'
          have := (hlt p hp).1
          rcases hg q' with h1 | h1 <;> omega
      have e1 : q = p := by rcases hg q with h1 | h1 <;> omega
      subst e1
      rcases hg q with h1 | h1
      · omega
      · exact h1.2 ⟨hE, hv'⟩
    · -- `b_p` and `p % n`
      have hu' : n + 2 * p + 1 ∉ S := fun h' => by have := hS _ h'; omega
      obtain ⟨q, -, hq⟩ := Finset.mem_image.mp ((Finset.mem_union.mp hu).resolve_left hu')
      have hv' : p % n ∈ S := by
        rcases Finset.mem_union.mp hv with h' | h'
        · exact h'
        · obtain ⟨q', -, hq'⟩ := Finset.mem_image.mp h'
          have := (hlt p hp).2
          rcases hg q' with h1 | h1 <;> omega
      have e1 : q = p := by rcases hg q with h1 | h1 <;> omega
      subst e1
      rcases hg q with h1 | h1
      · obtain ⟨-, hE', hi⟩ := h1
        have hE2 : tE rows q := hE
        unfold tE tAdj at hE2
        rw [hn] at hE2
        obtain ⟨hlt', hne, h3 | h3⟩ := hE2
        · exact hI _ hi _ hv' hne h3
        · exact hI _ hv' _ hi (Ne.symm hne) h3
      · omega

/-- **Backward**: an independent set of `tfr_R rows` of size `k + n²` gives one of size `k`. -/
theorem tfr_backward (rows : List (List SatSym)) (k : ℕ) (T : Finset ℕ)
    (hk : k + rows.length * rows.length ≤ T.card)
    (hT : ∀ u ∈ T, u < (tfr_R rows).length)
    (hI : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → ent (tfr_R rows) u v ≠ pos) :
    ∃ S : Finset ℕ, k ≤ S.card ∧ (∀ i ∈ S, i < rows.length) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ent rows i j ≠ pos := by
  rw [tfr_R_length] at hT
  have hE : ∀ p, tE rows p ↔ p / rows.length < p % rows.length ∧
      tAdj rows (p / rows.length) (p % rows.length) := fun p => Iff.rfl
  obtain ⟨n, hn⟩ : ∃ n, rows.length = n := ⟨_, rfl⟩
  have hea := tfr_ent_a rows
  have heb := tfr_ent_b rows
  have hlt := tfr_tE_lt rows
  rw [hn] at hk hT hea heb hlt hE ⊢
  let V := T.filter (· < n)
  let G := T.filter (fun u => ¬ u < n)
  let bad := (Finset.range (n * n)).filter (fun p => tE rows p ∧ p / n ∈ T ∧ p % n ∈ T)
  let S := V \ bad.image (· / n)
  have hVG : V.card + G.card = T.card := Finset.card_filter_add_card_filter_not _
  have hbad : bad.card ≤ n * n := by
    have := Finset.card_filter_le (Finset.range (n * n))
      (fun p => tE rows p ∧ p / n ∈ T ∧ p % n ∈ T)
    rwa [Finset.card_range] at this
  have hG : G.card ≤ n * n - bad.card := by
    have h := Finset.card_le_card_of_injOn (fun u => (u - n) / 2)
      (s := G) (t := Finset.range (n * n) \ bad) ?_ ?_
    · rwa [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_range] at h
    · intro u hu
      obtain ⟨huT, hun⟩ := Finset.mem_filter.mp hu
      have hu2 := hT u huT
      have hp : (u - n) / 2 < n * n := by omega
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hp, fun hb => ?_⟩
      obtain ⟨-, htE, h1, h2⟩ := Finset.mem_filter.mp hb
      have l := hlt _ hp
      simp only at htE h1 h2
      generalize hq : (u - n) / 2 = q at hp htE h1 h2 l
      rcases Nat.mod_two_eq_zero_or_one (u - n) with h3 | h3
      · have hu : u = n + 2 * q := by omega
        refine hI u huT _ h1 (by omega) ?_
        rw [hu]; exact (hea _ _ hp).2 (Or.inr ⟨htE, rfl⟩)
      · have hu : u = n + 2 * q + 1 := by omega
        refine hI u huT _ h2 (by omega) ?_
        rw [hu]; exact (heb _ _ hp).2 ⟨htE, rfl⟩
    · intro u hu v hv huv
      obtain ⟨huT, hun⟩ := Finset.mem_filter.mp hu
      obtain ⟨hvT, hvn⟩ := Finset.mem_filter.mp hv
      have hu2 := hT u huT
      have hv2 := hT v hvT
      simp only at huv
      by_contra hne
      have hp : (u - n) / 2 < n * n := by omega
      generalize hq : (u - n) / 2 = q at hp huv
      rcases Nat.mod_two_eq_zero_or_one (u - n) with h3 | h3
      · refine hI u huT v hvT hne ?_
        have hu : u = n + 2 * q := by omega
        rw [hu]; exact (hea _ _ hp).2 (Or.inl (by omega))
      · refine hI v hvT u huT (Ne.symm hne) ?_
        have hv' : v = n + 2 * q := by omega
        rw [hv']; exact (hea _ _ hp).2 (Or.inl (by omega))
  have hS : V.card - bad.card ≤ S.card := by
    have h1 : V.card - (bad.image (· / n)).card ≤ S.card := Finset.le_card_sdiff _ _
    have h2 := Finset.card_image_le (s := bad) (f := (· / n))
    omega
  refine ⟨S, by omega, ?_, ?_⟩
  · intro i hi
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
  · have key : ∀ a ∈ S, ∀ b ∈ S, a < b → tAdj rows a b → False := by
      intro a ha b hb hab hadj
      obtain ⟨haV, ha'⟩ := Finset.mem_sdiff.mp ha
      obtain ⟨hbV, -⟩ := Finset.mem_sdiff.mp hb
      obtain ⟨haT, han⟩ := Finset.mem_filter.mp haV
      obtain ⟨hbT, hbn⟩ := Finset.mem_filter.mp hbV
      refine ha' (Finset.mem_image.mpr ⟨a * n + b, ?_, pkr_div n a b hbn⟩)
      rw [Finset.mem_filter, Finset.mem_range, hE, pkr_div n a b hbn, pkr_mod n a b hbn]
      exact ⟨pkr_code_lt n a b han hbn, ⟨hab, hadj⟩, haT, hbT⟩
    intro i hi j hj hij he
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact key i hi j hj h ⟨hij, Or.inl he⟩
    · exact key j hj i hi h ⟨Ne.symm hij, Or.inr he⟩

/-- **Correctness of the reduction INDEPENDENT SET ≤ triangle-free INDEPENDENT SET.** -/
theorem is_iff_tfis (x : List SatSym) : ISLang x ↔ TFISLang (TFI x) := by
  unfold TFISLang ISLang
  rcases hx : clauses x with _ | ⟨kr, rows⟩
  · have : TFI x = [] := by unfold TFI; rw [hx]
    rw [this]
    simp [clauses, clausesAux]
  · rw [tfr_clauses x kr rows hx]
    simp only [List.length_replicate]
    constructor
    · rintro ⟨S, hk, hS, hI⟩
      obtain ⟨T, h1, h2, h3⟩ := tfr_forward rows S hS hI
      exact ⟨fun a _ b _ c _ => tfr_triangle_free rows a b c,
        T, by omega, h2, h3⟩
    · rintro ⟨-, T, hk, hT, hI⟩
      exact tfr_backward rows kr.length T hk hT hI

end Pnp.Karp.TFIS
