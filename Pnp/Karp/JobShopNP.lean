import Pnp.Karp.JobShopVerA
import Pnp.Karp.FlowShopNP

/-!
# Unary two-processor JOB-SHOP SCHEDULING ∈ NP (official definition)

The checking relation is `jsv_vres w y = true` (`Pnp/Karp/JobShopVer.lean`,
`Pnp/Karp/JobShopVerA.lean`); the certificate lists the start time of every task in unary:

* `jsv_go_sound`: an accepted certificate gives start times satisfying `JSLang`;
* `jsv_go_cert`: the code `jsv_cert s k` of a schedule is accepted;
* `jsv_lang_iff`: `JSLang w ↔ ∃ y, |y| ≤ |w|² ∧ jsv_vres w y` (all start times are `≤ D`);
* `js_in_np`: `JSLang ∈ NP`, via `jsv_exec_ver` and `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.JobShop

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.Knapsack Pnp.Karp.BinPacking Pnp.Karp.ThreePart
  Pnp.Karp.ThreePartU Pnp.Karp.SeqRD Pnp.Karp.BinPackU Pnp.Karp.WCT Pnp.Karp.FlowShop

/-! ## The processor lists -/

theorem jsv_mem_jP {q x : ℕ × ℕ} {P₁ P₂ : List (ℕ × ℕ)} {b f : ℕ} :
    q ∈ jP (jP (x :: P₁) P₁ b) (jP P₂ (x :: P₂) b) f ↔
      ((f = 0 ↔ b = 0) ∧ q = x) ∨ q ∈ jP P₁ P₂ f := by
  unfold jP
  by_cases hf : f = 0 <;> by_cases hb : b = 0 <;> simp [hf, hb]

theorem jsv_pos_iff {x y : ℕ} : (0 < x ↔ 0 < y) ↔ (x = 0 ↔ y = 0) := by
  simp only [Nat.pos_iff_ne_zero, ne_eq, not_iff_not]

/-- The schedule conditions of `JSLang` for `k` tasks with lengths `t`, processor flags `f`,
continuation flags `c` and start times `s`, given the end `e` of the task before and the
intervals `P₁`, `P₂` already on the processors. -/
def jsv_Sch (D e k : ℕ) (P₁ P₂ : List (ℕ × ℕ)) (t f c s : ℕ → ℕ) : Prop :=
  (∀ i < k, s i + t i ≤ D) ∧ (0 < k → 0 < c 0 → e ≤ s 0) ∧
  (∀ i < k, 0 < i → 0 < c i → s (i - 1) + t (i - 1) ≤ s i) ∧
  (∀ i < k, ∀ j < k, i ≠ j → (0 < f i ↔ 0 < f j) → s i + t i ≤ s j ∨ s j + t j ≤ s i) ∧
  (∀ i < k, ∀ q ∈ jP P₁ P₂ (f i), q.2 ≤ s i ∨ s i + t i ≤ q.1)

theorem jsv_Sch_cons {D e k : ℕ} {P₁ P₂ : List (ℕ × ℕ)} {t f c s : ℕ → ℕ} :
    jsv_Sch D e (k + 1) P₁ P₂ t f c s ↔
      (s 0 + t 0 ≤ D ∧ (0 < c 0 → e ≤ s 0) ∧
        (∀ q ∈ jP P₁ P₂ (f 0), q.2 ≤ s 0 ∨ s 0 + t 0 ≤ q.1)) ∧
      jsv_Sch D (s 0 + t 0) k (jP ((s 0, s 0 + t 0) :: P₁) P₁ (f 0))
        (jP P₂ ((s 0, s 0 + t 0) :: P₂) (f 0))
        (fun i => t (i + 1)) (fun i => f (i + 1)) (fun i => c (i + 1)) (fun i => s (i + 1)) := by
  constructor
  · rintro ⟨hd, h0, hc, hn, hj⟩
    refine ⟨⟨hd 0 (by omega), h0 (by omega), hj 0 (by omega)⟩, fun i hi => hd (i + 1) (by omega),
      fun _ hc0 => hc 1 (by omega) (by omega) hc0, fun i hi hi0 hci => ?_,
      fun i hi j hj hij hf => hn (i + 1) (by omega) (j + 1) (by omega) (by omega) hf, ?_⟩
    · have := hc (i + 1) (by omega) (by omega) hci
      rw [show i + 1 - 1 = i - 1 + 1 by omega] at this
      exact this
    · intro i hi q hq
      rcases jsv_mem_jP.1 hq with ⟨hf, rfl⟩ | hq
      · have := hn 0 (by omega) (i + 1) (by omega) (by omega) (jsv_pos_iff.2 hf.symm)
        simp only
        omega
      · exact hj (i + 1) (by omega) q hq
  · rintro ⟨⟨hd0, h00, hj0⟩, hd, h0, hc, hn, hj⟩
    refine ⟨fun i hi => ?_, fun _ => h00, fun i hi hi0 hci => ?_, fun i hi j hj' hij hf => ?_,
      fun i hi q hq => ?_⟩
    · rcases i with _ | i
      · exact hd0
      · exact hd i (by omega)
    · rcases i with _ | i
      · omega
      rcases i with _ | i
      · exact h0 (by omega) hci
      · have := hc (i + 1) (by omega) (by omega) hci
        simpa using this
    · rcases i with _ | i <;> rcases j with _ | j
      · exact absurd rfl hij
      · have := hj j (by omega) (s 0, s 0 + t 0)
          (jsv_mem_jP.2 (Or.inl ⟨(jsv_pos_iff.1 hf).symm, rfl⟩))
        simp only at this
        omega
      · have := hj i (by omega) (s 0, s 0 + t 0) (jsv_mem_jP.2 (Or.inl ⟨jsv_pos_iff.1 hf, rfl⟩))
        simp only at this
        omega
      · exact hn i (by omega) j (by omega) (by omega) hf
    · rcases i with _ | i
      · exact hj0 q hq
      · exact hj i (by omega) q (jsv_mem_jP.2 (Or.inr hq))

/-! ## Certificate → schedule -/

theorem jsv_go_sound (D : ℕ) : ∀ (e : ℕ) (P₁ P₂ : List (ℕ × ℕ)) (rs : List (List SatSym))
    (Y : Str), jsv_go D e P₁ P₂ rs Y = true → rs.length % 3 = 0 ∧ ∃ s : ℕ → ℕ,
      jsv_Sch D e (rs.length / 3) P₁ P₂ (fT1 rs) (fT2 rs) (fT3 rs) s
  | e, P₁, P₂, [], _, _ => ⟨rfl, fun _ => 0, by simp [jsv_Sch]⟩
  | _, _, _, [_], _, h => by simp [jsv_go] at h
  | _, _, _, [_, _], _, h => by simp [jsv_go] at h
  | e, P₁, P₂, a :: b :: c :: rs, Y, h => by
    simp only [jsv_go, fsv_ok1, Bool.and_eq_true, decide_eq_true_eq, fsv_ok_iff,
      Bool.or_eq_true] at h
    obtain ⟨⟨hc, hd, hok⟩, hg⟩ := h
    obtain ⟨hev, s, hs⟩ := jsv_go_sound D _ _ _ rs _ hg
    have hk : (a :: b :: c :: rs).length / 3 = rs.length / 3 + 1 := by simp; omega
    refine ⟨by simp; omega, fsv_cons (srv_rdU Y).1 s, ?_⟩
    rw [hk, jsv_Sch_cons]
    have e1 : (fun j => fT1 (a :: b :: c :: rs) (j + 1)) = fT1 rs := funext (fsv_fT1S a b c rs)
    have e2 : (fun j => fT2 (a :: b :: c :: rs) (j + 1)) = fT2 rs := funext (fsv_fT2S a b c rs)
    have e3 : (fun j => fT3 (a :: b :: c :: rs) (j + 1)) = fT3 rs := funext (fsv_fT3S a b c rs)
    have z1 : fT1 (a :: b :: c :: rs) 0 = a.length := by simp [fT1]
    have z2 : fT2 (a :: b :: c :: rs) 0 = b.length := by simp [fT2]
    have z3 : fT3 (a :: b :: c :: rs) 0 = c.length := by simp [fT3]
    rw [e1, e2, e3, z1, z2, z3]
    refine ⟨⟨hd, fun h3 => by simp only [fsv_cons]; omega, hok⟩, ?_⟩
    exact hs

/-! ## Schedule → certificate -/

/-- The unary code of the start times of the first `k` tasks. -/
def jsv_cert (s : ℕ → ℕ) : ℕ → Str
  | 0 => []
  | k + 1 => tpuv_u (s 0) ++ false :: jsv_cert (fun i => s (i + 1)) k

theorem jsv_cert_length (M : ℕ) : ∀ (k : ℕ) (s : ℕ → ℕ), (∀ i < k, s i ≤ M) →
    (jsv_cert s k).length ≤ k * (M + 1)
  | 0, _, _ => by simp [jsv_cert]
  | k + 1, s, h => by
    have ih := jsv_cert_length M k (fun i => s (i + 1)) (fun i hi => h (i + 1) (by omega))
    have := h 0 (by omega)
    simp only [jsv_cert, List.length_append, List.length_cons, tpuv_u_length]
    rw [Nat.succ_mul]; omega

theorem jsv_go_cert (D : ℕ) : ∀ (rs : List (List SatSym)) (e : ℕ) (P₁ P₂ : List (ℕ × ℕ))
    (s : ℕ → ℕ), rs.length % 3 = 0 →
    jsv_Sch D e (rs.length / 3) P₁ P₂ (fT1 rs) (fT2 rs) (fT3 rs) s →
    jsv_go D e P₁ P₂ rs (jsv_cert s (rs.length / 3)) = true
  | [], _, _, _, _, _, _ => by simp [jsv_go]
  | [_], _, _, _, _, h, _ => by simp at h
  | [_, _], _, _, _, _, h, _ => by simp at h
  | a :: b :: c :: rs, e, P₁, P₂, s, hm, hs => by
    have hk : (a :: b :: c :: rs).length / 3 = rs.length / 3 + 1 := by simp; omega
    rw [hk] at hs ⊢
    rw [jsv_Sch_cons] at hs
    have e1 : (fun j => fT1 (a :: b :: c :: rs) (j + 1)) = fT1 rs := funext (fsv_fT1S a b c rs)
    have e2 : (fun j => fT2 (a :: b :: c :: rs) (j + 1)) = fT2 rs := funext (fsv_fT2S a b c rs)
    have e3 : (fun j => fT3 (a :: b :: c :: rs) (j + 1)) = fT3 rs := funext (fsv_fT3S a b c rs)
    have z1 : fT1 (a :: b :: c :: rs) 0 = a.length := by simp [fT1]
    have z2 : fT2 (a :: b :: c :: rs) 0 = b.length := by simp [fT2]
    have z3 : fT3 (a :: b :: c :: rs) 0 = c.length := by simp [fT3]
    rw [e1, e2, e3, z1, z2, z3] at hs
    obtain ⟨⟨hd, hc, hok⟩, hs⟩ := hs
    have ih := jsv_go_cert D rs _ _ _ (fun i => s (i + 1)) (by simp at hm; omega) hs
    simp only [jsv_cert, jsv_go, srv_rdU_u, fsv_ok1, Bool.and_eq_true, decide_eq_true_eq,
      fsv_ok_iff, Bool.or_eq_true]
    exact ⟨⟨by omega, hd, hok⟩, ih⟩

/-! ## The language -/

theorem jsv_lang_iff (w : List SatSym) :
    JSLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 2 ∧ jsv_vres w y = true := by
  constructor
  · rintro ⟨items, Dv, hcl, hev, s, hd, hc, hn⟩
    set k := items.length / 3
    have hS : jsv_Sch Dv.length 0 k [] [] (fT1 items) (fT2 items) (fT3 items) s :=
      ⟨hd, fun _ _ => Nat.zero_le _, hc, hn, by simp [jP]⟩
    refine ⟨jsv_cert s k, ?_, ?_⟩
    · have hsum := sum_length_le (clauses w)
      have htr := length_trunc_le w
      unfold trunc at htr
      rw [hcl] at hsum htr
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, List.length_append, List.length_cons, List.length_nil] at hsum
      have hL := jsv_cert_length Dv.length k s (fun i hi => by
        have := hd i hi; omega)
      have hk3 : 3 * k ≤ items.length := by omega
      have h1 : k ≤ w.length := by omega
      have h2 : Dv.length + 1 ≤ w.length := by omega
      have := Nat.mul_le_mul h1 h2
      rw [pow_two]
      nlinarith
    · have hrev : (clauses w).reverse = Dv :: items.reverse := by rw [hcl]; simp
      unfold jsv_vres
      rw [hrev]
      simp only [List.reverse_reverse]
      exact jsv_go_cert Dv.length items 0 [] [] s hev hS
  · rintro ⟨y, -, hy⟩
    unfold jsv_vres at hy
    rcases hcw : (clauses w).reverse with _ | ⟨Dv, rr⟩ <;> rw [hcw] at hy
    · exact absurd hy (by simp)
    · obtain ⟨hev, s, hd, -, hc, hn, -⟩ := jsv_go_sound _ 0 [] [] rr.reverse _ hy
      have hcl : clauses w = rr.reverse ++ [Dv] := by
        rw [← List.reverse_reverse (clauses w), hcw]; simp
      exact ⟨rr.reverse, Dv, hcl, hev, s, hd, hc, hn⟩

/-! ## Transfer to the official class -/

/-- **Unary two-processor JOB-SHOP SCHEDULING ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem js_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      JSLang := by
  classical
  have hrun := fun z => ((jsv_exec_ver z).mono (fsv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg jsv_ver) (tb 12 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg jsv_ver, 12, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => jsv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => jsv_vres w y = true, 2, hR, fun w => ?_⟩
  rw [jsv_lang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.JobShop
