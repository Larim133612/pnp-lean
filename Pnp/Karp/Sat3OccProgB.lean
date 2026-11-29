import Pnp.Karp.Sat3OccProgA

/-!
# 3-SAT with ≤ 3 occurrences: correctness of the printed instance

`s3p_occ`: every column of `s3p_T w` is nonzero in at most three rows;
`s3p_correct : SAT3Lang w ↔ S3OLang (s3p_T w)` (`Pnp/Karp/Sat3OccProgA.lean`).
-/

namespace Pnp.Karp.Sat3Occ

open Pnp.CookLevin SatSym Pnp.Karp.ThreeSAT

/-! ## Counting rows -/

theorem s3p_cntL (n : ℕ) (p : ℕ → Bool) (L : List ℕ) (h : ∀ v < n, p v = true → v ∈ L) :
    (List.range n).countP p ≤ L.length := by
  rw [List.countP_eq_length_filter]
  refine ((List.nodup_range.filter p).subperm fun v hv => ?_).length_le
  rw [List.mem_filter, List.mem_range] at hv
  exact h v hv.1 hv.2

theorem s3p_cnt2 (n : ℕ) (p : ℕ → Bool) (c1 c2 : Prop) [Decidable c1] [Decidable c2]
    (v0 v1 : ℕ) (h : ∀ v < n, p v = true → (c1 ∧ v = v0) ∨ (c2 ∧ v = v1)) :
    (List.range n).countP p ≤ (if c1 then 1 else 0) + (if c2 then 1 else 0) := by
  refine (s3p_cntL n p ((if c1 then [v0] else []) ++ (if c2 then [v1] else [])) ?_).trans ?_
  · intro v hv hp
    rcases h v hv hp with ⟨h1, rfl⟩ | ⟨h2, rfl⟩ <;> simp [*]
  · split_ifs <;> simp

theorem s3p_cp_pair (p : List SatSym → Bool) (f g : ℕ → List SatSym) : ∀ l : List ℕ,
    (l.flatMap fun v => [f v, g v]).countP p =
      l.countP (fun v => p (f v)) + l.countP (fun v => p (g v))
  | [] => rfl
  | v :: l => by
    simp only [List.flatMap_cons, List.countP_append, s3p_cp_pair p f g l, List.countP_cons,
      List.countP_nil]
    omega

theorem s3p_len_cl {w c : List SatSym} (hc : c ∈ clauses w) : c.length ≤ w.length := by
  have h1 := Clique.length_trunc_le w
  have h2 : c.length ≤ (Clique.trunc w).length := by
    rw [Clique.trunc]
    obtain ⟨l₁, l₂, e⟩ := List.append_of_mem hc
    rw [e]
    simp only [List.flatMap_append, List.flatMap_cons, List.length_append]
    omega
  omega

/-- The nonzero test of the column `k`. -/
abbrev s3p_P (k : ℕ) (r : List SatSym) : Bool := decide (r.getD k zero ≠ zero)

theorem s3p_crs_cnt (n k : ℕ) : ∀ (cs : List (List SatSym)) (j : ℕ), (∀ c ∈ cs, c.length ≤ n) →
    (s3p_crs n j cs).countP (s3p_P k) ≤
      if k % 2 = 0 ∧ 2 * (j * (n + 1)) ≤ k ∧ k < 2 * ((j + cs.length) * (n + 1)) then 1 else 0
  | [], _, _ => by simp [s3p_crs]
  | c :: cs, j, h => by
    have ih := s3p_crs_cnt n k cs (j + 1) (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    have hc := h c (List.mem_cons_self ..)
    have e1 : (j + 1) * (n + 1) = j * (n + 1) + (n + 1) := by ring
    have e2 : (j + 1 + cs.length) * (n + 1) = (j + (c :: cs).length) * (n + 1) := by
      simp only [List.length_cons]; ring
    have e3 : j * (n + 1) + (n + 1) ≤ (j + (c :: cs).length) * (n + 1) := by
      simp only [List.length_cons]; nlinarith
    rw [e1, e2] at ih
    simp only [s3p_crs, List.countP_cons]
    by_cases hP : s3p_P k (s3p_cr n j c) = true
    · have := s3p_nz_cr n j k c (by simpa using hP)
      rw [if_pos hP]
      rw [if_neg (by omega)] at ih
      rw [if_pos (by omega)]; omega
    · rw [if_neg hP, Nat.add_zero]
      refine ih.trans ?_
      split_ifs <;> omega

/-- **At most three occurrences** of every column. -/
theorem s3p_occ (w : List SatSym) (k : ℕ) :
    ((s3p_rows w).filter (fun c => c.getD k zero ≠ zero)).length ≤ 3 := by
  rw [← List.countP_eq_length_filter]
  change (s3p_rows w).countP (s3p_P k) ≤ 3
  simp only [s3p_rows, List.countP_append, s3p_cp_pair, List.countP_map, List.countP_cons,
    List.countP_nil]
  have hC := s3p_crs_cnt w.length k (clauses w) 0 (fun c hc => s3p_len_cl hc)
  rw [Nat.zero_mul, Nat.zero_add, show (clauses w).length * (w.length + 1) = s3p_M w from rfl]
    at hC
  set n := w.length
  set M := s3p_M w
  clear_value M n
  have hpos : pos ≠ zero := by decide
  have hneg : neg ≠ zero := by decide
  have h1 := s3p_cnt2 n (fun v => s3p_P k (s3p_b1 M v)) (2 * M ≤ k ∧ k < 2 * M + 2 * n) (k < 0)
    (k / 2 - M) 0 (fun v hv hp => by
      simp only [s3p_P, decide_eq_true_eq, s3p_b1, s3p_nz_two _ _ _ _ _ hneg hpos] at hp
      left; omega)
  have h2 := s3p_cnt2 n (fun v => s3p_P k (s3p_b2 M v)) (k % 2 = 0 ∧ k < 2 * n)
    (k % 2 = 1 ∧ 2 * M + 1 ≤ k) (k / 2) (k / 2 - M) (fun v hv hp => by
      simp only [s3p_P, decide_eq_true_eq, s3p_b2, s3p_nz_two _ _ _ _ _ hpos hneg] at hp
      omega)
  have h3 := s3p_cnt2 M (fun t => s3p_P k (s3p_a n t)) (k % 2 = 0 ∧ k < 2 * M)
    (k % 2 = 0 ∧ 2 * n + 2 ≤ k) (k / 2) (k / 2 - (n + 1)) (fun v hv hp => by
      simp only [s3p_P, decide_eq_true_eq, s3p_a, s3p_nz_two _ _ _ _ _ hneg hpos] at hp
      omega)
  have h4 : s3p_P k (s3p_b1 M n) = true → k = 2 * M + 2 * n ∨ k = 2 * M + 2 * n + 1 := by
    intro hp
    simp only [s3p_P, decide_eq_true_eq, s3p_b1, s3p_nz_two _ _ _ _ _ hneg hpos] at hp
    omega
  simp only [Function.comp_def] at h3 ⊢
  by_cases hP4 : s3p_P k (s3p_b1 M n) = true
  · have h5 := h4 hP4
    rw [if_pos hP4]
    split_ifs at h1 h2 h3 hC <;> omega
  · rw [if_neg hP4]
    split_ifs at h1 h2 h3 hC <;> omega

/-! ## Satisfiability -/

theorem s3p_sat_iff (x : List SatSym) :
    SATLang x ↔ ∃ a : ℕ → Bool, ∀ c ∈ clauses x, ClauseSat a c := by
  unfold SATLang
  refine exists_congr fun a => ?_
  have := evalF_eq_clauses a x [] false (by simp [ClauseSat])
  simpa [clauses] using this

theorem s3p_two_eq (b : ℕ → Bool) (p q : ℕ) (h : b p = b (p + 1 + q)) :
    ClauseSat b (s3p_two p neg q pos) ∧ ClauseSat b (s3p_two p pos q neg) := by
  rw [s3p_cs_two, s3p_cs_two]
  simp only [litTrue, h]
  cases b (p + 1 + q) <;> simp

theorem s3p_mem_rows (w r : List SatSym) (h : r ∈ s3p_rows w) :
    (∃ c ∈ clauses w, ∃ j < (clauses w).length, r = s3p_cr w.length j c) ∨
    (∃ v, r = s3p_b1 (s3p_M w) v) ∨ (∃ v, r = s3p_b2 (s3p_M w) v) ∨
    (∃ t, r = s3p_a w.length t) := by
  simp only [s3p_rows, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.mem_map, List.not_mem_nil, or_false] at h
  rcases h with ((h | ⟨v, -, h | h⟩) | h) | ⟨t, -, rfl⟩
  · obtain ⟨c, hc, i, hi, rfl⟩ := s3p_mem_crs _ _ _ _ h
    exact Or.inl ⟨c, hc, i, by simpa using hi, rfl⟩
  · exact Or.inr (Or.inl ⟨v, h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨v, h⟩))
  · exact Or.inr (Or.inl ⟨_, h⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨t, rfl⟩))

theorem s3p_cr_mem (w c : List SatSym) (i : ℕ) (h : s3p_cr w.length i c ∈ s3p_crs w.length 0 (clauses w)) :
    s3p_cr w.length i c ∈ s3p_rows w := by
  simp [s3p_rows, h]

theorem s3p_a_mem (w : List SatSym) (t : ℕ) (h : t < s3p_M w) : s3p_a w.length t ∈ s3p_rows w := by
  simp only [s3p_rows, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inr ⟨t, h, rfl⟩

theorem s3p_b_mem (w : List SatSym) (v : ℕ) (h : v < w.length) :
    s3p_b1 (s3p_M w) v ∈ s3p_rows w ∧ s3p_b2 (s3p_M w) v ∈ s3p_rows w := by
  simp only [s3p_rows, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false]
  exact ⟨Or.inl (Or.inl (Or.inr ⟨v, h, Or.inl rfl⟩)), Or.inl (Or.inl (Or.inr ⟨v, h, Or.inr rfl⟩))⟩

theorem s3p_is3 (w : List SatSym) : Is3 (s3p_T w) ↔ Is3 w := by
  unfold Is3
  rw [s3p_clauses_T]
  constructor
  · intro h c hc
    obtain ⟨i, -, hm⟩ := s3p_crs_mem w.length (clauses w) 0 c hc
    rw [← s3p_len_cr w.length i c]
    exact h _ (s3p_cr_mem w c i hm)
  · intro h r hr
    have hp : pos ≠ zero := by decide
    have hn : neg ≠ zero := by decide
    rcases s3p_mem_rows w r hr with ⟨c, hc, j, -, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨t, rfl⟩
    · rw [s3p_len_cr]; exact h c hc
    · rw [s3p_b1, s3p_len_two _ _ _ _ hn hp]; omega
    · rw [s3p_b2, s3p_len_two _ _ _ _ hp hn]; omega
    · rw [s3p_a, s3p_len_two _ _ _ _ hn hp]; omega

theorem s3p_sat_fwd (w : List SatSym) (a : ℕ → Bool) (ha : ∀ c ∈ clauses w, ClauseSat a c) :
    ∀ r ∈ s3p_rows w, ClauseSat (fun k => a (k / 2 % (w.length + 1))) r := by
  intro r hr
  set N := w.length + 1
  have hM : s3p_M w = (clauses w).length * N := rfl
  rcases s3p_mem_rows w r hr with ⟨c, hc, j, -, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨t, rfl⟩
  · rw [s3p_cs_cr]
    refine (s3p_cs_congr c fun i hi => ?_).2 (ha c hc)
    have hl := s3p_len_cl hc
    show a (2 * (j * N + i) / 2 % N) = a i
    rw [show 2 * (j * N + i) / 2 = i + j * N by omega, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega)]
  · refine (s3p_two_eq _ _ _ ?_).1
    show a ((2 * s3p_M w + 2 * v) / 2 % N) = a ((2 * s3p_M w + 2 * v + 1 + 0) / 2 % N)
    rw [show (2 * s3p_M w + 2 * v + 1 + 0) / 2 = (2 * s3p_M w + 2 * v) / 2 by omega]
  · refine (s3p_two_eq _ _ _ ?_).2
    show a (2 * v / 2 % N) = a ((2 * v + 1 + 2 * s3p_M w) / 2 % N)
    rw [show (2 * v + 1 + 2 * s3p_M w) / 2 = v + (clauses w).length * N by omega,
      Nat.add_mul_mod_self_right, show 2 * v / 2 = v by omega]
  · refine (s3p_two_eq _ _ _ ?_).1
    show a (2 * t / 2 % N) = a ((2 * t + 1 + (2 * w.length + 1)) / 2 % N)
    rw [show (2 * t + 1 + (2 * w.length + 1)) / 2 = t + N by omega, Nat.add_mod_right,
      show 2 * t / 2 = t by omega]

theorem s3p_sat_bwd (w : List SatSym) (b : ℕ → Bool) (hb : ∀ r ∈ s3p_rows w, ClauseSat b r) :
    ∀ c ∈ clauses w, ClauseSat (fun v => b (2 * v)) c := by
  set n := w.length
  set m := (clauses w).length
  have hM : s3p_M w = m * (n + 1) := rfl
  have hA : ∀ t < s3p_M w, b (2 * t) = true → b (2 * t + 1 + (2 * n + 1)) = true := by
    intro t ht h
    have := hb (s3p_a n t) (s3p_a_mem w t ht)
    rw [s3p_a, s3p_cs_two] at this
    simp only [litTrue, h] at this
    simpa using this
  have hB1 : ∀ v < n, b (2 * s3p_M w + 2 * v) = true → b (2 * s3p_M w + 2 * v + 1 + 0) = true := by
    intro v hv h
    have := hb (s3p_b1 (s3p_M w) v) (s3p_b_mem w v hv).1
    rw [s3p_b1, s3p_cs_two] at this
    simp only [litTrue, h] at this
    simpa using this
  have hB2 : ∀ v < n, b (2 * v + 1 + 2 * s3p_M w) = true → b (2 * v) = true := by
    intro v hv h
    have := hb (s3p_b2 (s3p_M w) v) (s3p_b_mem w v hv).2
    rw [s3p_b2, s3p_cs_two] at this
    simp only [litTrue, h] at this
    simpa using this
  have hstep : ∀ v < n, ∀ j < m, b (2 * (j * (n + 1) + v)) = true →
      b (2 * ((j + 1) * (n + 1) + v)) = true := by
    intro v hv j hj h
    have ht : j * (n + 1) + v < s3p_M w := by rw [hM]; nlinarith
    have := hA _ ht h
    rwa [show 2 * (j * (n + 1) + v) + 1 + (2 * n + 1) = 2 * ((j + 1) * (n + 1) + v) by ring]
      at this
  have hchain : ∀ v < n, ∀ i j, j + i = m → b (2 * (j * (n + 1) + v)) = true →
      b (2 * (m * (n + 1) + v)) = true := by
    intro v hv i
    induction i with
    | zero => intro j hj h; rw [← hj]; simpa using h
    | succ i ih => intro j hj h; exact ih (j + 1) (by omega) (hstep v hv j (by omega) h)
  have hfwd : ∀ v < n, ∀ j ≤ m, b (2 * v) = true → b (2 * (j * (n + 1) + v)) = true := by
    intro v hv j
    induction j with
    | zero => intro _ h; simpa using h
    | succ j ih => intro hj h; exact hstep v hv j (by omega) (ih (by omega) h)
  have heq : ∀ v < n, ∀ j ≤ m, b (2 * (j * (n + 1) + v)) = b (2 * v) := by
    intro v hv j hj
    cases h0 : b (2 * v)
    · by_contra h1
      have h2 := hchain v hv (m - j) j (by omega) (by simpa using h1)
      rw [show 2 * (m * (n + 1) + v) = 2 * s3p_M w + 2 * v by rw [hM]; ring] at h2
      have h3 := hB1 v hv h2
      rw [show 2 * s3p_M w + 2 * v + 1 + 0 = 2 * v + 1 + 2 * s3p_M w by ring] at h3
      rw [hB2 v hv h3] at h0
      exact absurd h0 (by decide)
    · exact hfwd v hv j hj h0
  intro c hc
  obtain ⟨i, hi, hm⟩ := s3p_crs_mem n (clauses w) 0 c hc
  have := hb _ (s3p_cr_mem w c i hm)
  rw [s3p_cs_cr] at this
  have hl := s3p_len_cl hc
  exact (s3p_cs_congr c fun x hx => heq x (by omega) i (by omega)).1 this

/-- **Correctness of the printed instance.** -/
theorem s3p_correct (w : List SatSym) : SAT3Lang w ↔ S3OLang (s3p_T w) := by
  unfold S3OLang SAT3Lang
  rw [s3p_is3, s3p_sat_iff, s3p_sat_iff, s3p_clauses_T]
  constructor
  · rintro ⟨h3, a, ha⟩
    exact ⟨⟨h3, _, s3p_sat_fwd w a ha⟩, s3p_occ w⟩
  · rintro ⟨⟨h3, b, hb⟩, -⟩
    exact ⟨h3, _, s3p_sat_bwd w b hb⟩

end Pnp.Karp.Sat3Occ
