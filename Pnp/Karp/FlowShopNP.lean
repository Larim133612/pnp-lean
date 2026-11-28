import Pnp.Karp.FlowShopVerA

/-!
# Unary three-machine FLOW-SHOP SCHEDULING ∈ NP (official definition)

The checking relation is `fsv_vres w y = true` (`Pnp/Karp/FlowShopVer.lean`,
`Pnp/Karp/FlowShopVerA.lean`); the certificate lists the three start times of every job in
unary:

* `fsv_go_sound`: an accepted certificate gives start times satisfying `FSLang`;
* `fsv_go_cert`: the code `fsv_cert s₁ s₂ s₃ k` of a schedule is accepted;
* `fsv_lang_iff`: `FSLang w ↔ ∃ y, |y| ≤ |w|² ∧ fsv_vres w y` (all start times are `≤ D`);
* `fs_in_np`: `FSLang ∈ NP`, via `fsv_exec_ver` and `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.FlowShop

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.Knapsack Pnp.Karp.BinPacking Pnp.Karp.ThreePart
  Pnp.Karp.ThreePartU Pnp.Karp.SeqRD Pnp.Karp.BinPackU Pnp.Karp.WCT

/-! ## Shifting the jobs -/

section Shift
variable (a b c : List SatSym) (rs : List (List SatSym)) (j : ℕ)

theorem fsv_fT1S : fT1 (a :: b :: c :: rs) (j + 1) = fT1 rs j := by
  simp [fT1, show 3 * (j + 1) = 3 * j + 1 + 1 + 1 by ring]
theorem fsv_fT2S : fT2 (a :: b :: c :: rs) (j + 1) = fT2 rs j := by
  simp [fT2, show 3 * (j + 1) + 1 = 3 * j + 1 + 1 + 1 + 1 by ring]
theorem fsv_fT3S : fT3 (a :: b :: c :: rs) (j + 1) = fT3 rs j := by
  simp [fT3, show 3 * (j + 1) + 2 = 3 * j + 2 + 1 + 1 + 1 by ring]

end Shift

/-! ## One machine -/

theorem fsv_ok_iff (s e : ℕ) : ∀ P : List (ℕ × ℕ),
    srv_ok s e P = true ↔ ∀ p ∈ P, p.2 ≤ s ∨ e ≤ p.1
  | [] => by simp [srv_ok]
  | p :: P => by
    simp only [srv_ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, fsv_ok_iff s e P,
      List.mem_cons, forall_eq_or_imp]

/-- The first `k` tasks are disjoint from the intervals `P`. -/
def fsv_Dj (P : List (ℕ × ℕ)) (k : ℕ) (t s : ℕ → ℕ) : Prop :=
  ∀ j < k, ∀ q ∈ P, q.2 ≤ s j ∨ s j + t j ≤ q.1

/-- Prepend a start time. -/
def fsv_cons (x : ℕ) (s : ℕ → ℕ) : ℕ → ℕ := fun i => match i with
  | 0 => x
  | i + 1 => s i

theorem fsv_mach_sound {k : ℕ} {t : ℕ → ℕ} {x : ℕ} {s : ℕ → ℕ} {P : List (ℕ × ℕ)}
    (hok : ∀ q ∈ P, q.2 ≤ x ∨ x + t 0 ≤ q.1) (hno : NoOv k (fun j => t (j + 1)) s)
    (hd : fsv_Dj ((x, x + t 0) :: P) k (fun j => t (j + 1)) s) :
    NoOv (k + 1) t (fsv_cons x s) ∧ fsv_Dj P (k + 1) t (fsv_cons x s) := by
  refine ⟨?_, ?_⟩
  · intro i hi j hj hij
    rcases i with _ | i <;> rcases j with _ | j
    · exact absurd rfl hij
    · have := hd j (by omega) _ (List.mem_cons_self ..)
      simp only [fsv_cons] at this ⊢
      omega
    · have := hd i (by omega) _ (List.mem_cons_self ..)
      simp only [fsv_cons] at this ⊢
      omega
    · exact hno i (by omega) j (by omega) (by omega)
  · intro i hi q hq
    rcases i with _ | i
    · exact hok q hq
    · exact hd i (by omega) q (List.mem_cons_of_mem _ hq)

theorem fsv_mach_cert {k : ℕ} {t s : ℕ → ℕ} {P : List (ℕ × ℕ)}
    (hno : NoOv (k + 1) t s) (hd : fsv_Dj P (k + 1) t s) :
    (∀ q ∈ P, q.2 ≤ s 0 ∨ s 0 + t 0 ≤ q.1) ∧ NoOv k (fun j => t (j + 1)) (fun j => s (j + 1)) ∧
      fsv_Dj ((s 0, s 0 + t 0) :: P) k (fun j => t (j + 1)) (fun j => s (j + 1)) := by
  refine ⟨hd 0 (by omega), fun i hi j hj hij => hno (i + 1) (by omega) (j + 1) (by omega)
    (by omega), ?_⟩
  intro i hi q hq
  rcases List.mem_cons.1 hq with rfl | hq
  · have := hno 0 (by omega) (i + 1) (by omega) (by omega)
    simp only
    omega
  · exact hd (i + 1) (by omega) q hq

/-! ## Certificate → schedule -/

theorem fsv_go_sound (D : ℕ) : ∀ (P₁ P₂ P₃ : List (ℕ × ℕ)) (rs : List (List SatSym)) (Y : Str),
    fsv_go D P₁ P₂ P₃ rs Y = true → rs.length % 3 = 0 ∧ ∃ s₁ s₂ s₃ : ℕ → ℕ,
      (∀ j < rs.length / 3, s₁ j + fT1 rs j ≤ s₂ j ∧ s₂ j + fT2 rs j ≤ s₃ j ∧
        s₃ j + fT3 rs j ≤ D) ∧
      NoOv (rs.length / 3) (fT1 rs) s₁ ∧ NoOv (rs.length / 3) (fT2 rs) s₂ ∧
      NoOv (rs.length / 3) (fT3 rs) s₃ ∧
      fsv_Dj P₁ (rs.length / 3) (fT1 rs) s₁ ∧ fsv_Dj P₂ (rs.length / 3) (fT2 rs) s₂ ∧
      fsv_Dj P₃ (rs.length / 3) (fT3 rs) s₃
  | P₁, P₂, P₃, [], _, _ => ⟨rfl, fun _ => 0, fun _ => 0, fun _ => 0, by
      simp [NoOv, fsv_Dj]⟩
  | _, _, _, [_], _, h => by simp [fsv_go] at h
  | _, _, _, [_, _], _, h => by simp [fsv_go] at h
  | P₁, P₂, P₃, a :: b :: c :: rs, Y, h => by
    simp only [fsv_go, fsv_ok1, Bool.and_eq_true, decide_eq_true_eq, fsv_ok_iff] at h
    obtain ⟨⟨⟨⟨p1, ok1⟩, p2, ok2⟩, p3, ok3⟩, hg⟩ := h
    obtain ⟨hev, s₁, s₂, s₃, hp, n1, n2, n3, d1, d2, d3⟩ := fsv_go_sound D _ _ _ rs _ hg
    have hk : (a :: b :: c :: rs).length / 3 = rs.length / 3 + 1 := by simp; omega
    have e1 : (fun j => fT1 (a :: b :: c :: rs) (j + 1)) = fT1 rs := funext (fsv_fT1S a b c rs)
    have e2 : (fun j => fT2 (a :: b :: c :: rs) (j + 1)) = fT2 rs := funext (fsv_fT2S a b c rs)
    have e3 : (fun j => fT3 (a :: b :: c :: rs) (j + 1)) = fT3 rs := funext (fsv_fT3S a b c rs)
    have m1 := fsv_mach_sound (t := fT1 (a :: b :: c :: rs)) (k := rs.length / 3) ok1
      (by rw [e1]; exact n1) (by rw [e1]; exact d1)
    have m2 := fsv_mach_sound (t := fT2 (a :: b :: c :: rs)) (k := rs.length / 3) ok2
      (by rw [e2]; exact n2) (by rw [e2]; exact d2)
    have m3 := fsv_mach_sound (t := fT3 (a :: b :: c :: rs)) (k := rs.length / 3) ok3
      (by rw [e3]; exact n3) (by rw [e3]; exact d3)
    rw [hk]
    refine ⟨by simp; omega, _, _, _, ?_, m1.1, m2.1, m3.1, m1.2, m2.2, m3.2⟩
    intro j hj
    rcases j with _ | j
    · exact ⟨p1, p2, p3⟩
    · simp only [fsv_cons, fsv_fT1S, fsv_fT2S, fsv_fT3S]
      exact hp j (by omega)

/-! ## Schedule → certificate -/

/-- The unary code of the start times of the first `k` jobs. -/
def fsv_cert (s₁ s₂ s₃ : ℕ → ℕ) : ℕ → Str
  | 0 => []
  | k + 1 => tpuv_u (s₁ 0) ++ false :: (tpuv_u (s₂ 0) ++ false :: (tpuv_u (s₃ 0) ++ false ::
      fsv_cert (fun i => s₁ (i + 1)) (fun i => s₂ (i + 1)) (fun i => s₃ (i + 1)) k))

theorem fsv_cert_length (M : ℕ) : ∀ (k : ℕ) (s₁ s₂ s₃ : ℕ → ℕ),
    (∀ i < k, s₁ i ≤ M ∧ s₂ i ≤ M ∧ s₃ i ≤ M) →
    (fsv_cert s₁ s₂ s₃ k).length ≤ k * (3 * (M + 1))
  | 0, _, _, _, _ => by simp [fsv_cert]
  | k + 1, s₁, s₂, s₃, h => by
    have ih := fsv_cert_length M k (fun i => s₁ (i + 1)) (fun i => s₂ (i + 1))
      (fun i => s₃ (i + 1)) (fun i hi => h (i + 1) (by omega))
    have := h 0 (by omega)
    simp only [fsv_cert, List.length_append, List.length_cons, tpuv_u_length]
    rw [Nat.succ_mul]; omega

theorem fsv_go_cert (D : ℕ) : ∀ (rs : List (List SatSym)) (P₁ P₂ P₃ : List (ℕ × ℕ))
    (s₁ s₂ s₃ : ℕ → ℕ), rs.length % 3 = 0 →
    (∀ j < rs.length / 3, s₁ j + fT1 rs j ≤ s₂ j ∧ s₂ j + fT2 rs j ≤ s₃ j ∧
        s₃ j + fT3 rs j ≤ D) →
    NoOv (rs.length / 3) (fT1 rs) s₁ → NoOv (rs.length / 3) (fT2 rs) s₂ →
    NoOv (rs.length / 3) (fT3 rs) s₃ →
    fsv_Dj P₁ (rs.length / 3) (fT1 rs) s₁ → fsv_Dj P₂ (rs.length / 3) (fT2 rs) s₂ →
    fsv_Dj P₃ (rs.length / 3) (fT3 rs) s₃ →
    fsv_go D P₁ P₂ P₃ rs (fsv_cert s₁ s₂ s₃ (rs.length / 3)) = true
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [fsv_go]
  | [_], _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp at h
  | [_, _], _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp at h
  | a :: b :: c :: rs, P₁, P₂, P₃, s₁, s₂, s₃, hm, hp, n1, n2, n3, d1, d2, d3 => by
    have hk : (a :: b :: c :: rs).length / 3 = rs.length / 3 + 1 := by simp; omega
    rw [hk] at hp n1 n2 n3 d1 d2 d3 ⊢
    have e1 : (fun j => fT1 (a :: b :: c :: rs) (j + 1)) = fT1 rs := funext (fsv_fT1S a b c rs)
    have e2 : (fun j => fT2 (a :: b :: c :: rs) (j + 1)) = fT2 rs := funext (fsv_fT2S a b c rs)
    have e3 : (fun j => fT3 (a :: b :: c :: rs) (j + 1)) = fT3 rs := funext (fsv_fT3S a b c rs)
    obtain ⟨ok1, m1, c1⟩ := fsv_mach_cert n1 d1
    obtain ⟨ok2, m2, c2⟩ := fsv_mach_cert n2 d2
    obtain ⟨ok3, m3, c3⟩ := fsv_mach_cert n3 d3
    rw [e1] at m1 c1
    rw [e2] at m2 c2
    rw [e3] at m3 c3
    have h0 := hp 0 (by omega)
    have ih := fsv_go_cert D rs _ _ _ (fun i => s₁ (i + 1)) (fun i => s₂ (i + 1))
      (fun i => s₃ (i + 1)) (by simp at hm; omega) (fun j hj => by
        have := hp (j + 1) (by omega)
        rwa [fsv_fT1S, fsv_fT2S, fsv_fT3S] at this) m1 m2 m3 c1 c2 c3
    simp only [fsv_cert, fsv_go, srv_rdU_u, fsv_ok1, Bool.and_eq_true, decide_eq_true_eq,
      fsv_ok_iff]
    exact ⟨⟨⟨⟨h0.1, ok1⟩, h0.2.1, ok2⟩, h0.2.2, ok3⟩, ih⟩

/-! ## The language -/

theorem fsv_lang_iff (w : List SatSym) :
    FSLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 2 ∧ fsv_vres w y = true := by
  constructor
  · rintro ⟨items, Dv, hcl, hev, s₁, s₂, s₃, hp, n1, n2, n3⟩
    set k := items.length / 3
    refine ⟨fsv_cert s₁ s₂ s₃ k, ?_, ?_⟩
    · have hsum := sum_length_le (clauses w)
      have htr := length_trunc_le w
      unfold trunc at htr
      rw [hcl] at hsum htr
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, List.length_append, List.length_cons, List.length_nil] at hsum
      have hL := fsv_cert_length Dv.length k s₁ s₂ s₃ (fun i hi => by
        have := hp i hi; omega)
      have hk3 : 3 * k ≤ items.length := by omega
      have h1 : 3 * k ≤ w.length := by omega
      have h2 : Dv.length + 1 ≤ w.length := by omega
      have := Nat.mul_le_mul h1 h2
      rw [pow_two]
      nlinarith
    · have hrev : (clauses w).reverse = Dv :: items.reverse := by rw [hcl]; simp
      unfold fsv_vres
      rw [hrev]
      simp only [List.reverse_reverse]
      exact fsv_go_cert Dv.length items [] [] [] s₁ s₂ s₃ hev hp n1 n2 n3
        (by simp [fsv_Dj]) (by simp [fsv_Dj]) (by simp [fsv_Dj])
  · rintro ⟨y, -, hy⟩
    unfold fsv_vres at hy
    rcases hcw : (clauses w).reverse with _ | ⟨Dv, rr⟩ <;> rw [hcw] at hy
    · exact absurd hy (by simp)
    · obtain ⟨hev, s₁, s₂, s₃, hp, n1, n2, n3, -⟩ := fsv_go_sound _ [] [] [] rr.reverse _ hy
      have hcl : clauses w = rr.reverse ++ [Dv] := by
        rw [← List.reverse_reverse (clauses w), hcw]; simp
      exact ⟨rr.reverse, Dv, hcl, hev, s₁, s₂, s₃, hp, n1, n2, n3⟩

/-! ## Transfer to the official class -/

/-- **Unary three-machine FLOW-SHOP SCHEDULING ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem fs_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      FSLang := by
  classical
  have hrun := fun z => ((fsv_exec_ver z).mono (fsv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg fsv_ver) (tb 12 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg fsv_ver, 12, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => fsv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => fsv_vres w y = true, 2, hR, fun w => ?_⟩
  rw [fsv_lang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.FlowShop
