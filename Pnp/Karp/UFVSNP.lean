import Pnp.Karp.UFVSVerC
import Pnp.Karp.CliqueNP
import Pnp.Karp.FeedbackVSNP

/-!
# UNDIRECTED FEEDBACK VERTEX SET ∈ NP (official definition)

The checking relation is `ufv_vres w y = true` (`Pnp/Karp/UFVSVerC.lean`): the certificate
`y` is a sequence of blocks `f :: true^ρ ++ false :: true^π ++ [false]`, one per vertex
(`ufv_cert`).

* `ufv_rowOk_iff`, `ufv_go_iff`: the verifier accepts iff at most `|kr|` vertices `v < n` are
  unchecked and for every `pos` entry `(a, t)`, `a ≠ t`, between checked vertices:
  if `t = π a` then `ρ t < ρ a`, else `ρ a < ρ t` and `π t = a`;
* `ufv_lang_iff`: `UFLang w ↔ ∃ y, |y| ≤ |w|³ ∧ ufv_vres w y = true`.  Soundness: every
  neighbour of smaller rank of `v` is `π v`; the ranks `n ρ v + v` are injective.
  Completeness: `ρ v` = the number of vertices outside `F` of smaller rank, `π v` the neighbour
  of smaller rank (or `v`);
* `uf_in_np`: `UFLang ∈ NP`.
-/

namespace Pnp.Karp.UFVS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.FeedbackVS Pnp.Karp.HamComp

/-! ## Semantics of the verifier -/

/-- The condition at a non-diagonal `pos` entry between checked vertices. -/
def ufv_good (a i : ℕ) (Y P : Str) : Prop :=
  if P.head? = some false then fvv_rk Y < a else a < fvv_rk Y ∧ ufv_pa Y = i

theorem ufv_bad_iff (a i : ℕ) (s : SatSym) (Y D P : Str) :
    ufv_bad a i s Y D P = true ↔
      s = pos ∧ D.head? ≠ some false ∧ Y.head? = some false ∧ ¬ ufv_good a i Y P := by
  unfold ufv_bad ufv_good
  split_ifs <;> simp only [decide_eq_true_eq, not_and_or, not_lt, ne_eq]

theorem ufv_rowOk_iff (a i : ℕ) (y : Str) : ∀ (r : List SatSym) (j : ℕ) (D P : Str),
    ufv_rowOk a i r (ufv_nx^[j] y) D P = true ↔ ∀ t < r.length, r.getD t zero = pos →
      (D.drop t).head? ≠ some false → (ufv_nx^[j + t] y).head? = some false →
        ufv_good a i (ufv_nx^[j + t] y) (P.drop t)
  | [], j, D, P => by simp [ufv_rowOk]
  | s :: r, j, D, P => by
    have ih := ufv_rowOk_iff a i y r (j + 1) D.tail P.tail
    rw [iterate_succ_apply'] at ih
    simp only [ufv_rowOk, Bool.and_eq_true, Bool.not_eq_true', ih, List.length_cons]
    rw [Bool.eq_false_iff, Ne, ufv_bad_iff]
    constructor
    · rintro ⟨h0, h1⟩ t ht
      rcases t with _ | t
      · simp only [List.getD_cons_zero, List.drop_zero, Nat.add_zero]
        intro hp hd hf
        by_contra hc
        exact h0 ⟨hp, hd, hf, hc⟩
      · simp only [List.getD_cons_succ]
        intro hp hd hf
        have := h1 t (by omega) hp (by simpa [List.drop_tail] using hd)
          (by rw [show j + (t + 1) = j + 1 + t by omega] at hf; exact hf)
        rw [show j + 1 + t = j + (t + 1) by omega, List.drop_tail] at this
        exact this
    · intro h
      refine ⟨fun ⟨hp, hd, hf, hc⟩ => hc (by
        have := h 0 (by omega) (by simpa using hp) (by simpa using hd) (by simpa using hf)
        simpa using this), fun t ht hp hd hf => ?_⟩
      have := h (t + 1) (by omega) (by simpa using hp) (by simpa [List.drop_tail] using hd)
        (by rw [show j + (t + 1) = j + 1 + t by omega]; exact hf)
      rw [show j + (t + 1) = j + 1 + t by omega, ← List.drop_tail] at this
      exact this

theorem ufv_go_iff (y : Str) : ∀ (rows : List (List SatSym)) (c i : ℕ),
    ufv_go y rows (ufv_nx^[i] y) c i = true ↔
      (∑ v ∈ Finset.range rows.length,
          if (ufv_nx^[i + v] y).head? = some false then 0 else 1) ≤ c ∧
        ∀ v < rows.length, (ufv_nx^[i + v] y).head? = some false →
          ufv_rowOk (fvv_rk (ufv_nx^[i + v] y)) (i + v) (rows.getD v []) y
            (List.replicate (i + v) true ++ [false])
            (List.replicate (ufv_pa (ufv_nx^[i + v] y)) true ++ [false]) = true
  | [], c, i => by simp [ufv_go]
  | r :: rows, c, i => by
    have ih := ufv_go_iff y rows
    have e' : ∀ v, i + 1 + v = i + (v + 1) := fun v => by omega
    simp only [List.length_cons, Finset.sum_range_succ', Nat.add_zero]
    unfold ufv_go
    rw [← iterate_succ_apply' ufv_nx i y]
    by_cases hF : (ufv_nx^[i] y).head? = some false
    · simp only [hF, ↓reduceIte, Bool.and_eq_true]
      rw [ih]
      simp only [e']
      constructor
      · rintro ⟨h0, h1, h2⟩
        refine ⟨by omega, fun v hv => ?_⟩
        rcases v with _ | v
        · intro _; simpa using h0
        · intro h; simpa using h2 v (by omega) h
      · rintro ⟨h1, h2⟩
        refine ⟨by simpa [hF] using h2 0 (by omega), by omega, fun v hv h => ?_⟩
        simpa using h2 (v + 1) (by omega) h
    · simp only [hF, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      rw [ih]
      simp only [e']
      constructor
      · rintro ⟨h0, h1, h2⟩
        refine ⟨by omega, fun v hv => ?_⟩
        rcases v with _ | v
        · intro h; exact absurd (by simpa using h) hF
        · intro h; simpa using h2 v (by omega) h
      · rintro ⟨h1, h2⟩
        refine ⟨by omega, by omega, fun v hv h => ?_⟩
        simpa using h2 (v + 1) (by omega) h

/-! ## Certificates -/

theorem ufv_units_rep (rest : Str) : ∀ k : ℕ,
    fvv_units (List.replicate k true ++ false :: rest) = (k, rest)
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, fvv_units, ufv_units_rep rest k]

/-- The certificate of the blocks `(f, ρ, π)`. -/
def ufv_cert (L : List (Bool × ℕ × ℕ)) : Str :=
  L.flatMap fun p => p.1 :: (List.replicate p.2.1 true ++ false ::
    (List.replicate p.2.2 true ++ [false]))

theorem ufv_nx_cert (p : Bool × ℕ × ℕ) (L : List (Bool × ℕ × ℕ)) :
    ufv_nx (ufv_cert (p :: L)) = ufv_cert L := by
  simp [ufv_cert, ufv_nx, ufv_units_rep]

theorem ufv_rk_cert (p : Bool × ℕ × ℕ) (L : List (Bool × ℕ × ℕ)) :
    fvv_rk (ufv_cert (p :: L)) = p.2.1 := by
  simp [ufv_cert, fvv_rk, ufv_units_rep]

theorem ufv_pa_cert (p : Bool × ℕ × ℕ) (L : List (Bool × ℕ × ℕ)) :
    ufv_pa (ufv_cert (p :: L)) = p.2.2 := by
  simp [ufv_cert, ufv_pa, ufv_units_rep]

theorem ufv_nx_nil : ∀ k : ℕ, ufv_nx^[k] [] = []
  | 0 => rfl
  | k + 1 => by rw [iterate_succ_apply]; exact ufv_nx_nil k

theorem ufv_iter_cert : ∀ (k : ℕ) (L : List (Bool × ℕ × ℕ)),
    ufv_nx^[k] (ufv_cert L) = ufv_cert (L.drop k)
  | 0, L => rfl
  | k + 1, [] => by simp [ufv_cert, ufv_nx_nil]
  | k + 1, p :: L => by rw [iterate_succ_apply, ufv_nx_cert, ufv_iter_cert k L]; rfl

theorem ufv_cert_length (m : ℕ) : ∀ L : List (Bool × ℕ × ℕ), (∀ p ∈ L, p.2.1 ≤ m ∧ p.2.2 ≤ m) →
    (ufv_cert L).length ≤ L.length * (2 * m + 3)
  | [], _ => by simp [ufv_cert]
  | p :: L, h => by
    have ih := ufv_cert_length m L (fun q hq => h q (by simp [hq]))
    have hp := h p (by simp)
    have e : ufv_cert (p :: L) = p.1 :: (List.replicate p.2.1 true ++ false ::
        (List.replicate p.2.2 true ++ [false])) ++ ufv_cert L := by
      simp [ufv_cert]
    rw [e]
    simp only [List.length_append, List.length_cons, List.length_replicate, List.length_nil]
    nlinarith

theorem ufv_len_le_one {l : List ℕ} (hl : l.Nodup) {c : ℕ} (h : ∀ x ∈ l, x = c) :
    l.length ≤ 1 := by
  have e : l = List.replicate l.length c := List.eq_replicate_iff.2 ⟨rfl, h⟩
  rw [e] at hl
  exact List.nodup_replicate.1 hl

theorem ufv_eq_of_le_one {l : List ℕ} (hl : l.length ≤ 1) {a b : ℕ} (ha : a ∈ l)
    (hb : b ∈ l) : a = b := by
  match l, hl, ha, hb with
  | [x], _, ha, hb => simp at ha hb; rw [ha, hb]
  | _ :: _ :: _, hl, _, _ => simp at hl

/-! ## Correctness -/

theorem ufv_lang_iff (w : List SatSym) :
    UFLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 3 ∧ ufv_vres w y = true := by
  classical
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have htr := length_trunc_le w
  unfold UFLang ufv_vres
  rcases hc : clauses w with _ | ⟨kr, rows⟩
  · simp
  · rw [hc] at hsum
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    set n := rows.length
    have hgo := ufv_go_iff
    constructor
    · rintro ⟨F, hcard, hF, r, hinj, hcnt⟩
      let pr : ℕ → ℕ → Prop := fun v u => u < n ∧ u ∉ F ∧ u ≠ v ∧ adjM rows u v ∧ r u < r v
      have huniq : ∀ v < n, v ∉ F → ∀ u₁ u₂, pr v u₁ → pr v u₂ → u₁ = u₂ := by
        intro v hv hvF u₁ u₂ h₁ h₂
        refine ufv_eq_of_le_one (hcnt v hv hvF) ?_ ?_
        · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨h₁.1, h₁.2⟩
        · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨h₂.1, h₂.2⟩
      let par : ℕ → ℕ := fun v => if h : ∃ u, pr v u then Nat.find h else v
      have hpar1 : ∀ v, par v ≠ v → pr v (par v) := by
        intro v hp
        by_cases h : ∃ u, pr v u
        · have := Nat.find_spec h
          simp only [par, dif_pos h]; exact this
        · simp only [par, dif_neg h] at hp; exact absurd rfl hp
      have hpar2 : ∀ v < n, v ∉ F → ∀ u, pr v u → par v = u := by
        intro v hv hvF u hu
        have h : ∃ u, pr v u := ⟨u, hu⟩
        simp only [par, dif_pos h]
        exact huniq v hv hvF _ _ (Nat.find_spec h) hu
      have hparle : ∀ v < n, par v ≤ n := by
        intro v hv
        by_cases h : par v = v
        · omega
        · exact (hpar1 v h).1.le
      let rank : ℕ → ℕ := fun v => ((Finset.range n).filter fun u => u ∉ F ∧ r u < r v).card
      have hrank : ∀ v, rank v ≤ n := fun v =>
        (Finset.card_filter_le _ _).trans (by simp)
      have hmono : ∀ u v, u < n → u ∉ F → r u < r v → rank u < rank v := by
        intro u v hu huF h
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨u, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨hu, huF, h⟩
          · simp
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
          exact ⟨hx.1, hx.2.1, hx.2.2.trans h⟩
      let L : List (Bool × ℕ × ℕ) := (List.range n).map fun v => (decide (v ∈ F), rank v, par v)
      have hB : ∀ v, ufv_nx^[v] (ufv_cert L) =
          if h : v < n then ufv_cert ((decide (v ∈ F), rank v, par v) :: L.drop (v + 1))
          else [] := by
        intro v
        rw [ufv_iter_cert]
        split_ifs with h
        · rw [List.drop_eq_getElem_cons (by simpa [L] using h)]
          simp [L]
        · rw [List.drop_eq_nil_of_le (by simp [L]; omega)]; rfl
      have hhead : ∀ v, (ufv_nx^[v] (ufv_cert L)).head? = some false ↔ v < n ∧ v ∉ F := by
        intro v
        rw [hB]
        split_ifs with h
        · simp [ufv_cert, h]
        · simp [h]
      have hrk : ∀ v < n, fvv_rk (ufv_nx^[v] (ufv_cert L)) = rank v := by
        intro v hv
        rw [hB, dif_pos hv, ufv_rk_cert]
      have hpa : ∀ v < n, ufv_pa (ufv_nx^[v] (ufv_cert L)) = par v := by
        intro v hv
        rw [hB, dif_pos hv, ufv_pa_cert]
      refine ⟨ufv_cert L, ?_, ?_⟩
      · have := ufv_cert_length n L (by
          intro p hp
          simp only [L, List.mem_map, List.mem_range] at hp
          obtain ⟨v, hv, rfl⟩ := hp
          exact ⟨hrank v, hparle v hv⟩)
        simp only [L, List.length_map, List.length_range] at this
        calc (ufv_cert L).length ≤ n * (2 * n + 3) := this
          _ ≤ n * (2 * n + 3) + (n ^ 3 + n ^ 2 + 1) := Nat.le_add_right _ _
          _ = (n + 1) ^ 3 := by ring
          _ ≤ w.length ^ 3 := Nat.pow_le_pow_left (by omega) 3
      · have h0 := (hgo (ufv_cert L) rows kr.length 0).2
        simp only [Nat.zero_add, Function.iterate_zero, id] at h0
        apply h0
        refine ⟨?_, fun v hv hvF => ?_⟩
        · have e : (∑ v ∈ Finset.range n,
              if (ufv_nx^[v] (ufv_cert L)).head? = some false then 0 else 1) = F.card := by
            rw [show F = (Finset.range n).filter (· ∈ F) by
              ext x; simp only [Finset.mem_filter, Finset.mem_range]
              exact ⟨fun h => ⟨hF x h, h⟩, fun h => h.2⟩]
            rw [Finset.card_filter]
            refine Finset.sum_congr rfl fun x hx => ?_
            have hx' : x < n := Finset.mem_range.1 hx
            by_cases hxF : x ∈ F
            · rw [if_neg (by rw [hhead]; tauto), if_pos (by simpa using hxF)]
            · rw [if_pos (by rw [hhead]; exact ⟨hx', hxF⟩), if_neg (by simpa using hxF)]
          rw [e]; exact hcard
        · obtain ⟨-, hvF'⟩ := (hhead v).1 hvF
          have h1 := (ufv_rowOk_iff (fvv_rk (ufv_nx^[v] (ufv_cert L))) v (ufv_cert L)
            (rows.getD v []) 0 (List.replicate v true ++ [false])
            (List.replicate (ufv_pa (ufv_nx^[v] (ufv_cert L))) true ++ [false])).2
          simp only [Function.iterate_zero, id, Nat.zero_add] at h1
          apply h1
          intro t ht hp hd ht'
          rw [Ne, fvv_diag] at hd
          obtain ⟨htn, htF⟩ := (hhead t).1 ht'
          unfold ufv_good
          simp only [fvv_diag, hrk v hv, hrk t htn, hpa v hv, hpa t htn]
          have hadj1 : adjM rows t v := Or.inr hp
          have hadj2 : adjM rows v t := Or.inl hp
          split_ifs with hpt
          · have hpv := hpar1 v (by omega)
            rw [← hpt] at hpv
            exact hmono t v htn htF hpv.2.2.2.2
          · have hne := hinj t htn v hv htF hvF' hd
            rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
            · exact absurd (hpar2 v hv hvF' t ⟨htn, htF, hd, hadj1, hlt⟩).symm hpt
            · exact ⟨hmono v t hv hvF' hlt,
                hpar2 t htn htF v ⟨hv, hvF', Ne.symm hd, hadj2, hlt⟩⟩
    · rintro ⟨y, -, hy⟩
      have h0 := (hgo y rows kr.length 0).1
      simp only [Nat.zero_add, Function.iterate_zero, id] at h0
      obtain ⟨hcnt, hrow⟩ := h0 hy
      let B : ℕ → Str := fun v => ufv_nx^[v] y
      let F : Finset ℕ := (Finset.range n).filter fun v => (B v).head? ≠ some false
      let ρ : ℕ → ℕ := fun v => fvv_rk (B v)
      let π : ℕ → ℕ := fun v => ufv_pa (B v)
      have hmem : ∀ v < n, v ∉ F → (B v).head? = some false := by
        intro v hv hvF
        by_contra h; exact hvF (Finset.mem_filter.2 ⟨Finset.mem_range.2 hv, h⟩)
      -- the condition at an entry
      have hent : ∀ a < n, a ∉ F → ∀ t < n, t ∉ F → t ≠ a →
          (rows.getD a []).getD t zero = pos →
          if t = π a then ρ t < ρ a else ρ a < ρ t ∧ π t = a := by
        intro a ha haF t htn htF hta hp
        have hr := (ufv_rowOk_iff _ _ y (rows.getD a []) 0 _ _).1 (by
          simpa using hrow a ha (hmem a ha haF))
        have htl : t < (rows.getD a []).length := by
          by_contra h
          rw [List.getD_eq_default _ _ (by omega)] at hp
          exact absurd hp (by decide)
        have := hr t htl hp (by rw [Ne, fvv_diag]; exact hta) (by simpa using hmem t htn htF)
        unfold ufv_good at this
        simp only [fvv_diag] at this
        simpa using this
      have hsmall : ∀ u < n, u ∉ F → ∀ v < n, v ∉ F → u ≠ v → adjM rows u v →
          ρ u ≠ ρ v ∧ (ρ u < ρ v → u = π v) := by
        intro u hu huF v hv hvF huv hadj
        rcases hadj with h | h
        · have := hent u hu huF v hv hvF (Ne.symm huv) h
          split_ifs at this with hp
          · exact ⟨by omega, fun h' => by omega⟩
          · exact ⟨by omega, fun _ => this.2.symm⟩
        · have := hent v hv hvF u hu huF huv h
          split_ifs at this with hp
          · exact ⟨by omega, fun _ => hp⟩
          · exact ⟨by omega, fun h' => by omega⟩
      let r' : ℕ → ℕ := fun v => n * ρ v + v
      have hord : ∀ u < n, ∀ v < n, ρ u < ρ v → r' u < r' v := by
        intro u hu v hv h
        have : n * (ρ u + 1) ≤ n * ρ v := Nat.mul_le_mul_left _ h
        rw [Nat.mul_add, Nat.mul_one] at this
        show n * ρ u + u < n * ρ v + v
        generalize n * ρ u = A at *
        generalize n * ρ v = A' at *
        omega
      refine ⟨F, ?_, ?_, r', ?_, ?_⟩
      · rw [Finset.card_filter]
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) hcnt
        by_cases h : (B x).head? = some false
        · rw [if_neg (by simpa using h), if_pos h]
        · rw [if_pos h, if_neg h]
      · intro v hv; exact Finset.mem_range.1 (Finset.mem_filter.1 hv).1
      · intro u hu v hv _ _ huv he
        rcases lt_trichotomy (ρ u) (ρ v) with h | h | h
        · exact absurd he (hord u hu v hv h).ne
        · simp only [r'] at he; rw [h] at he; omega
        · exact absurd he (hord v hv u hu h).ne'
      · intro v hv hvF
        refine ufv_len_le_one (List.nodup_range.filter _) (c := π v) ?_
        intro u hmu
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hmu
        obtain ⟨hu, huF, huv, hadj, hlt⟩ := hmu
        obtain ⟨hne, himp⟩ := hsmall u hu huF v hv hvF huv hadj
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · exact himp h
        · exact absurd hlt (not_lt.2 (hord v hv u hu h).le)

/-! ## Transfer to the official class -/

/-- **UNDIRECTED FEEDBACK VERTEX SET ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem uf_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      UFLang := by
  classical
  have hrun := fun z => ((ufv_exec_ver z).mono (ufv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg ufv_ver) (tb 9 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg ufv_ver, 9, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => ufv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => ufv_vres w y = true, 3, hR, fun w => ?_⟩
  rw [ufv_lang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.UFVS
