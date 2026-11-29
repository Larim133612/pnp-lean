import Pnp.Karp.TwoFlowVerE

/-!
# DIRECTED TWO-COMMODITY INTEGRAL FLOW ∈ NP: short certificates

`tcv_lang_iff`: `TCLang w ↔ ∃ y, |y| ≤ |w|^3 ∧ tcv_vres w y`.

* `→`: the flows are `0/1` valued (capacity `1`); the certificate has the bits
  `y_{2 (n u + x)} = [f u x = 1]`, `y_{2 (n u + x) + 1} = [g u x = 1]` (`2 n²` bits);
* `←`: the flows are the indicator functions of the set bits (`tcv_F`).
-/

namespace Pnp.Karp.TwoFlow

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.GraphPart Pnp.Karp.Longest Pnp.Karp.MinEqDi Classical

/-- The flow of commodity `c + 1` read from the certificate. -/
def tcv_F (y : Str) (n c : ℕ) (u x : ℕ) : ℕ := if u < n ∧ x < n ∧ tcv_fb y n u x c = true then 1 else 0

theorem tcv_inF_F (y : Str) (n c v : ℕ) (hv : v < n) :
    inF n (tcv_F y n c) v = tcv_inC y (tcv_E v) n c := by
  rw [tcv_inC_eq y n v c hv]
  unfold inF
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' := Finset.mem_range.1 hu
  simp [tcv_F, hu', hv]

theorem tcv_outF_F (y : Str) (n c v : ℕ) (hv : v < n) :
    outF n (tcv_F y n c) v = tcv_outC y (tcv_E v) n c := by
  rw [tcv_outC_eq y n v c hv]
  unfold outF
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' := Finset.mem_range.1 hu
  simp [tcv_F, hu', hv]

theorem tcv_outF_F_ge (y : Str) (n c v : ℕ) (hv : n ≤ v) : outF n (tcv_F y n c) v = 0 := by
  unfold outF
  refine Finset.sum_eq_zero fun u _ => ?_
  simp [tcv_F]; omega

theorem tcv_flow_sound (y : Str) (n c s t r : ℕ)
    (hv : ∀ v < n, tcv_chkP (!(tcv_mk t v).headD true) (!(tcv_mk s v).headD true)
      (tcv_inC y (tcv_E v) n c) (tcv_outC y (tcv_E v) n c) r)
    (hf : tcv_mk t n = [] ∨ r = 0) : FlowOK n (tcv_F y n c) s t r := by
  constructor
  · intro v hv' hs ht
    have := hv v hv'
    rw [tcv_mk_headD, tcv_mk_headD] at this
    simp only [tcv_chkP, decide_eq_true_eq, hs, ht, if_false] at this
    rw [tcv_inF_F y n c v hv', tcv_outF_F y n c v hv']; exact this.symm
  · by_cases ht : t < n
    · have := hv t ht
      rw [tcv_mk_headD, tcv_mk_headD] at this
      simp only [tcv_chkP, decide_true, if_true] at this
      rw [tcv_inF_F y n c t ht, tcv_outF_F y n c t ht]; omega
    · rw [tcv_mk_nil] at hf
      rcases hf with hf | hf
      · exact absurd hf ht
      · rw [hf, tcv_outF_F_ge y n c t (by omega)]; simp

/-- From an accepted certificate to the flows. -/
theorem tcv_sound (s1 t1 s2 t2 r1 r2 : List SatSym) (M : List (List SatSym)) (y : Str)
    (h : tcv_ok (tcv_p s1 t1 s2 t2 r1 r2 M y)) :
    ∃ f g : ℕ → ℕ → ℕ, capOK M f g ∧ FlowOK M.length f s1.length t1.length r1.length ∧
      FlowOK M.length g s2.length t2.length r2.length := by
  obtain ⟨⟨hrb, hv⟩, hf1, hf2⟩ := h
  simp only [tcv_p] at hrb hv hf1 hf2
  set n := M.length with hn
  have hgood : ∀ u < n, ∀ x < n, tcv_bad (tcv_fb y n u x 0) (tcv_fb y n u x 1)
      (decide (entR M u x = pos)) = false := by
    intro u hu x hx
    rcases hrb with h0 | h0
    · omega
    · rw [tcv_rbad_iff] at h0
      have := fun h => h0 ⟨u, hu, x, hx, h⟩
      rw [hn, tcv_Am_getD M u x hu hx] at this
      simpa using this
  refine ⟨tcv_F y n 0, tcv_F y n 1, ?_, tcv_flow_sound y n 0 _ _ _ (fun v hv' => (hv v hv').1) hf1,
    tcv_flow_sound y n 1 _ _ _ (fun v hv' => (hv v hv').2) hf2⟩
  intro u x
  by_cases hu : u < n
  · by_cases hx : x < n
    · have hb := hgood u hu x hx
      simp only [tcv_F, arcV, ← hn, hu, hx, true_and]
      cases h0 : tcv_fb y n u x 0 <;> cases h1 : tcv_fb y n u x 1 <;>
        by_cases he : entR M u x = pos <;> simp_all [tcv_bad]
    · simp [tcv_F, hx]
  · simp [tcv_F, hu]

/-! ## Completeness -/

/-- The certificate of the flows `f`, `g` on `n` vertices. -/
def tcv_cert (f g : ℕ → ℕ → ℕ) (n : ℕ) : Str :=
  (List.range (2 * n * n)).map fun j => decide ((if j % 2 = 0 then f else g) (j / 2 / n) (j / 2 % n) = 1)

theorem tcv_cert_fb (f g : ℕ → ℕ → ℕ) (n u x : ℕ) (hu : u < n) (hx : x < n) :
    tcv_fb (tcv_cert f g n) n u x 0 = decide (f u x = 1) ∧
      tcv_fb (tcv_cert f g n) n u x 1 = decide (g u x = 1) := by
  have hm : n * u + x < n * n := by nlinarith
  have j0 : 2 * (n * u + x) + 0 < 2 * n * n := by nlinarith
  have j1 : 2 * (n * u + x) + 1 < 2 * n * n := by nlinarith
  have d1 : (n * u + x) / n = u := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hx, Nat.zero_add]
  have d2 : (n * u + x) % n = x := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have a0 : (2 * (n * u + x) + 0) % 2 = 0 := by omega
  have b0 : (2 * (n * u + x) + 0) / 2 = n * u + x := by omega
  have a1 : (2 * (n * u + x) + 1) % 2 = 1 := by omega
  have b1 : (2 * (n * u + x) + 1) / 2 = n * u + x := by omega
  unfold tcv_fb tcv_cert
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j0,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j1]
  simp only [Option.map_some, Option.getD_some, a0, a1, b0, b1, d1, d2, if_true]
  simp

theorem tcv_cert_length (f g : ℕ → ℕ → ℕ) (n : ℕ) : (tcv_cert f g n).length = 2 * n * n := by
  simp [tcv_cert]

theorem tcv_flow_complete (f : ℕ → ℕ → ℕ) (y : Str) (n c s t r : ℕ)
    (hbit : ∀ u < n, ∀ x < n, tcv_fb y n u x c = decide (f u x = 1))
    (h01 : ∀ u x, f u x ≤ 1) (hz : ∀ u x, n ≤ x → f u x = 0)
    (hF : FlowOK n f s t r) :
    (∀ v < n, tcv_chkP (!(tcv_mk t v).headD true) (!(tcv_mk s v).headD true)
      (tcv_inC y (tcv_E v) n c) (tcv_outC y (tcv_E v) n c) r) ∧
    (tcv_mk t n = [] ∨ r = 0) := by
  have hb : ∀ u x, (if decide (f u x = 1) = true then 1 else 0) = f u x := by
    intro u x; have := h01 u x
    by_cases h : f u x = 1 <;> simp [h] <;> omega
  have hin : ∀ v < n, tcv_inC y (tcv_E v) n c = inF n f v := by
    intro v hv
    rw [tcv_inC_eq y n v c hv]; unfold inF
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [hbit u (Finset.mem_range.1 hu) v hv, hb]
  have hout : ∀ v < n, tcv_outC y (tcv_E v) n c = outF n f v := by
    intro v hv
    rw [tcv_outC_eq y n v c hv]; unfold outF
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hbit v hv x (Finset.mem_range.1 hx), hb]
  refine ⟨fun v hv => ?_, ?_⟩
  · rw [tcv_mk_headD, tcv_mk_headD, hin v hv, hout v hv]
    unfold tcv_chkP
    by_cases ht : v = t
    · subst ht; simp only [decide_true, if_true]; have := hF.2; omega
    · by_cases hs : v = s
      · rw [if_neg (by simpa using ht), if_pos (by simpa using hs)]; trivial
      · simp only [ht, hs, decide_false, Bool.false_eq_true, if_false]
        exact (hF.1 v hv hs ht).symm
  · rw [tcv_mk_nil]
    by_cases ht : t < n
    · exact Or.inl ht
    · right
      have h0 : inF n f t = 0 := Finset.sum_eq_zero fun u _ => hz u t (by omega)
      have := hF.2; omega

theorem tcv_complete (s1 t1 s2 t2 r1 r2 : List SatSym) (M : List (List SatSym)) (B : ℕ)
    (hB : M.length + 6 ≤ B) (f g : ℕ → ℕ → ℕ) (hc : capOK M f g)
    (hf : FlowOK M.length f s1.length t1.length r1.length)
    (hg : FlowOK M.length g s2.length t2.length r2.length) :
    ∃ y : Str, y.length ≤ B ^ 3 ∧ tcv_ok (tcv_p s1 t1 s2 t2 r1 r2 M y) := by
  set n := M.length with hn
  set y := tcv_cert f g n
  have hbits := fun u hu x hx => tcv_cert_fb f g n u x hu hx
  have hf01 : ∀ u x, f u x ≤ 1 := fun u x => by have := hc u x; split_ifs at this <;> omega
  have hg01 : ∀ u x, g u x ≤ 1 := fun u x => by have := hc u x; split_ifs at this <;> omega
  have hnarc : ∀ u x, ¬ arcV M u x → f u x = 0 ∧ g u x = 0 := fun u x h => by
    have := hc u x; rw [if_neg h] at this; omega
  have hfz : ∀ u x, n ≤ x → f u x = 0 := fun u x hx =>
    (hnarc u x fun h => by have := h.2.1; omega).1
  have hgz : ∀ u x, n ≤ x → g u x = 0 := fun u x hx =>
    (hnarc u x fun h => by have := h.2.1; omega).2
  obtain ⟨c1, e1⟩ := tcv_flow_complete f y n 0 _ _ _ (fun u hu x hx => (hbits u hu x hx).1) hf01
    hfz hf
  obtain ⟨c2, e2⟩ := tcv_flow_complete g y n 1 _ _ _ (fun u hu x hx => (hbits u hu x hx).2) hg01
    hgz hg
  refine ⟨y, ?_, ⟨⟨Or.inr ?_, fun v hv => ⟨c1 v hv, c2 v hv⟩⟩, e1, e2⟩⟩
  · rw [tcv_cert_length]
    have h2 : 2 ≤ B := by omega
    have : n * n ≤ B * B := Nat.mul_le_mul (by omega) (by omega)
    calc 2 * n * n = 2 * (n * n) := by ring
      _ ≤ B * (B * B) := Nat.mul_le_mul h2 this
      _ = B ^ 3 := by ring
  · show ¬ tcv_rbad y (tcv_Am M) n n
    rw [tcv_rbad_iff]
    rintro ⟨u, hu, x, hx, hb⟩
    rw [hn, tcv_Am_getD M u x hu hx, (hbits u hu x hx).1, (hbits u hu x hx).2] at hb
    have := hc u x
    by_cases ha : arcV M u x
    · rw [if_pos ha] at this
      have he : entR M u x = pos := ha.2.2
      simp only [he, decide_true, tcv_bad, Bool.not_true, Bool.and_false, Bool.or_false,
        Bool.and_eq_true, decide_eq_true_eq] at hb
      omega
    · have he : entR M u x ≠ pos := fun he => ha ⟨hu, hx, he⟩
      obtain ⟨h1, h2⟩ := hnarc u x ha
      simp [tcv_bad, he, h1, h2] at hb

/-! ## The language -/

theorem tcv_lang_iff (w : List SatSym) :
    TCLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 3 ∧ tcv_vres w y = true := by
  have hlen := length_clauses_le w
  unfold TCLang tcv_vres
  rcases hcw : clauses w with _ | ⟨s1, _ | ⟨t1, _ | ⟨s2, _ | ⟨t2, _ | ⟨r1, _ | ⟨r2, M⟩⟩⟩⟩⟩⟩
  all_goals try simp [tcv_vc]
  rw [hcw] at hlen
  simp only [List.length_cons] at hlen
  constructor
  · rintro ⟨f, g, hc, hf, hg⟩
    exact tcv_complete s1 t1 s2 t2 r1 r2 M w.length (by omega) f g hc hf hg
  · rintro ⟨y, -, hy⟩
    exact tcv_sound s1 t1 s2 t2 r1 r2 M y hy

end Pnp.Karp.TwoFlow
