import Pnp.Karp.Sat3OccRedA

/-!
# 3-SAT ≤ 3-SAT with ≤ 3 occurrences: correctness of the instance

`sat3_iff_s3o : SAT3Lang w ↔ S3OLang (S3OI w)`.

* occurrences (`s3r_occ`): column `a = v·P + j` is nonzero only in the original row `j` and the
  chain rows `(v, j)` and `(v, j - 1 mod P)`;
* (⇒) `b (v·P + j) := a v`;
* (⇐) the chain cycle forces all copies of `x_v` to be equal; `a v := b (v·P)`.
-/

namespace Pnp.Karp.Sat3Occ

open Pnp.CookLevin SatSym Pnp.Karp.ThreeSAT

/-! ## Occurrences -/

theorem s3r_chainRows_eq (L : ℕ) :
    chainRows L = ((List.range L) ×ˢ (List.range (L + 1))).map (fun x => chainRow L x.1 x.2) := by
  unfold chainRows
  simp only [SProd.sprod, List.product, List.map_flatMap, List.map_map]; rfl

theorem s3r_occ_orig (w : List SatSym) (a : ℕ) :
    (((clauses w).zipIdx.map (fun cj => origRow w.length cj.2 cj.1)).filter
      (fun r => decide (r.getD a zero ≠ zero))).length ≤ 1 := by
  refine s3r_len_filter_le _ _ _ Prod.snd ?_ [a % (w.length + 1)] ?_
  · rw [List.zipIdx_map_snd]; exact List.nodup_range' _
  · intro x _ hne
    simp only [decide_eq_true_eq, s3r_origRow_getD] at hne
    simp only [List.mem_singleton]
    split_ifs at hne with h1 h2
    · exact h2.symm
    · exact absurd rfl hne
    · exact absurd rfl hne

theorem s3r_occ_chain (L a : ℕ) :
    ((chainRows L).filter (fun r => decide (r.getD a zero ≠ zero))).length ≤ 2 := by
  rw [s3r_chainRows_eq]
  refine s3r_len_filter_le _ _ _ id ?_
    [(a / (L + 1), a % (L + 1)), (a / (L + 1), if a % (L + 1) = 0 then L else a % (L + 1) - 1)] ?_
  · simpa using List.nodup_range.product List.nodup_range
  · rintro ⟨v, j⟩ hx hne
    simp only [List.mem_product, List.mem_range] at hx
    simp only [decide_eq_true_eq, s3r_chainRow_getD] at hne
    simp only [id, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    split_ifs at hne with h0 h1 h2
    · obtain ⟨e1, e2⟩ := s3r_mod_div (L + 1) v j hx.2
      rw [h1, e1, e2]; exact Or.inl ⟨rfl, rfl⟩
    · rw [s3r_succ_mod L j (by omega)] at h2
      split_ifs at h2 with hjL
      · obtain ⟨e1, e2⟩ := s3r_mod_div (L + 1) v 0 (by omega)
        rw [h2, e1, e2]; exact Or.inr ⟨rfl, by simp [hjL]⟩
      · obtain ⟨e1, e2⟩ := s3r_mod_div (L + 1) v (j + 1) (by omega)
        rw [h2, e1, e2]; exact Or.inr ⟨rfl, by simp⟩
    · exact absurd rfl hne
    · exact absurd rfl hne

theorem s3r_occ (w : List SatSym) (a : ℕ) :
    ((s3oRows w).filter (fun r => decide (r.getD a zero ≠ zero))).length ≤ 3 := by
  unfold s3oRows
  rw [List.filter_append, List.length_append]
  have := s3r_occ_orig w a
  have := s3r_occ_chain w.length a
  omega

/-! ## Satisfiability -/

theorem s3r_litTrue_congr {a b : ℕ → Bool} {i k : ℕ} (h : a i = b k) (s : SatSym) :
    litTrue a i s ↔ litTrue b k s := by
  cases s <;> simp [litTrue, h]

theorem s3r_fwd (w : List SatSym) (a : ℕ → Bool) (ha : ∀ c ∈ clauses w, ClauseSat a c) :
    ∀ r ∈ s3oRows w, ClauseSat (fun y => a (y / (w.length + 1))) r := by
  intro r hr
  rcases (s3r_mem_rows w r).1 hr with ⟨x, hx, rfl⟩ | ⟨v, hv, j, hj, rfl⟩
  · obtain ⟨hc, hjm⟩ := s3r_mem_zipIdx hx
    have hcl := s3r_len_le w _ hc
    have hm := Pnp.Karp.Clique.length_clauses_le w
    obtain ⟨v, hv, hlit⟩ := ha _ hc
    have hlt := s3r_lt_LP w.length v x.2 (by omega) (by omega)
    obtain ⟨e1, e2⟩ := s3r_mod_div (w.length + 1) v x.2 (by omega)
    refine ⟨v * (w.length + 1) + x.2, by simpa [origRow] using hlt, ?_⟩
    rw [s3r_origRow_getD, if_pos hlt, if_pos e1, e2]
    exact (s3r_litTrue_congr (by simp only [e2]) _).1 hlit
  · have hP := s3r_succ_mod w.length j hj
    have hlt := s3r_lt_LP w.length v j hv hj
    have hlt' : v * (w.length + 1) + (j + 1) % (w.length + 1) < w.length * (w.length + 1) :=
      s3r_lt_LP w.length v _ hv (by split_ifs at hP <;> omega)
    have hne : v * (w.length + 1) + (j + 1) % (w.length + 1) ≠ v * (w.length + 1) + j := by
      split_ifs at hP <;> omega
    have hlen : (chainRow w.length v j).length = w.length * (w.length + 1) := by simp [chainRow]
    have d1 := (s3r_mod_div (w.length + 1) v j (by omega)).2
    have d2 := (s3r_mod_div (w.length + 1) v ((j + 1) % (w.length + 1))
      (Nat.mod_lt _ (by omega))).2
    cases hav : a v
    · refine ⟨v * (w.length + 1) + j, by omega, ?_⟩
      rw [s3r_chainRow_getD, if_pos hlt, if_pos rfl]
      show a _ = false; rw [d1, hav]
    · refine ⟨v * (w.length + 1) + (j + 1) % (w.length + 1), by omega, ?_⟩
      rw [s3r_chainRow_getD, if_pos hlt', if_neg hne, if_pos rfl]
      show a _ = true; rw [d2, hav]

theorem s3r_chain_step (L v j : ℕ) (b : ℕ → Bool) (h : ClauseSat b (chainRow L v j))
    (hb : b (v * (L + 1) + j) = true) : b (v * (L + 1) + (j + 1) % (L + 1)) = true := by
  obtain ⟨k, -, hk⟩ := h
  rw [s3r_chainRow_getD] at hk
  split_ifs at hk with h0 h1 h2
  · subst h1; simp [litTrue, hb] at hk
  · subst h2; exact hk
  · exact hk.elim
  · exact hk.elim

theorem s3r_chain_all (L v : ℕ) (b : ℕ → Bool) (h : ∀ j ≤ L, ClauseSat b (chainRow L v j)) :
    ∀ j ≤ L, b (v * (L + 1) + j) = b (v * (L + 1)) := by
  have fw : ∀ i j, j + i ≤ L → b (v * (L + 1) + j) = true → b (v * (L + 1) + (j + i)) = true := by
    intro i
    induction i with
    | zero => intro j _ hb; simpa using hb
    | succ i ih =>
      intro j hji hb
      have := s3r_chain_step L v (j + i) b (h _ (by omega)) (ih j (by omega) hb)
      rw [s3r_succ_mod L _ (by omega), if_neg (by omega)] at this
      rwa [show j + (i + 1) = j + i + 1 by omega]
  intro j hj
  cases h0 : b (v * (L + 1))
  · by_contra hc
    have hj' : b (v * (L + 1) + j) = true := by simpa using hc
    have hL := fw (L - j) j (by omega) hj'
    rw [show j + (L - j) = L by omega] at hL
    have := s3r_chain_step L v L b (h L le_rfl) hL
    rw [Nat.mod_self, Nat.add_zero, h0] at this
    exact Bool.false_ne_true this
  · have := fw j 0 (by omega) (by simpa using h0)
    simpa using this

theorem s3r_bwd (w : List SatSym) (b : ℕ → Bool) (hb : ∀ r ∈ s3oRows w, ClauseSat b r) :
    ∀ c ∈ clauses w, ClauseSat (fun v => b (v * (w.length + 1))) c := by
  intro c hc
  obtain ⟨j, hj⟩ := s3r_zipIdx_of_mem hc
  have hjm := (s3r_mem_zipIdx hj).2
  have hm := Pnp.Karp.Clique.length_clauses_le w
  have hcl := s3r_len_le w c hc
  obtain ⟨k, -, hk⟩ := hb _ ((s3r_mem_rows w _).2 (Or.inl ⟨_, hj, rfl⟩))
  simp only at hk
  rw [s3r_origRow_getD] at hk
  split_ifs at hk with hlt hmod
  · have hdec := s3r_decomp (w.length + 1) k (by omega)
    rw [hmod] at hdec
    have hv : k / (w.length + 1) < c.length := by
      by_contra hv
      rw [s3r_getD_ge c _ (by omega)] at hk
      exact hk
    refine ⟨k / (w.length + 1), hv, ?_⟩
    have hall := s3r_chain_all w.length (k / (w.length + 1)) b (fun j' hj' =>
      hb _ ((s3r_mem_rows w _).2 (Or.inr ⟨_, by omega, j', hj', rfl⟩))) j (by omega)
    refine (s3r_litTrue_congr ?_ _).1 hk
    rw [← hall, ← hdec]
  · exact hk.elim
  · exact hk.elim

/-! ## The reduction is correct -/

theorem sat3_iff_s3o (w : List SatSym) : SAT3Lang w ↔ S3OLang (S3OI w) := by
  unfold S3OLang SAT3Lang
  rw [s3r_is3_iff, clauses_sat_iff, clauses_sat_iff, s3r_clauses]
  constructor
  · rintro ⟨h3, a, ha⟩
    exact ⟨⟨h3, _, s3r_fwd w a ha⟩, s3r_occ w⟩
  · rintro ⟨⟨h3, b, hb⟩, -⟩
    exact ⟨h3, _, s3r_bwd w b hb⟩

end Pnp.Karp.Sat3Occ
