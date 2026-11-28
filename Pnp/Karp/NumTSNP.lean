import Pnp.Karp.NumTSVer
import Pnp.Karp.ThreePartUNP

/-!
# Unary NUMERICAL MATCHING WITH TARGET SUMS ∈ NP (official definition)

The checking relation is `ntv_vres w y = true` (`Pnp/Karp/NumTSVer.lean`).  Groupings are
handled as labelled pools (labels = groups) with the unary sums `tpuv_ls` of M64:

* `ntv_fwd`: labelled targets/pools with pairwise distinct labels, each target label present
  in both pools and matching sums give an accepted certificate;
* `ntv_bwd`: an accepted certificate labels both pools injectively by the target positions,
  with matching sums;
* `ntv_unSum_spl`: `unSum` over all rows splits into the three classes;
* `ntv_lang_iff`: `NMTLang w ↔ ∃ y, |y| ≤ |w|² ∧ ntv_vres w y`;
* `nmt_in_np`: `NMTLang ∈ NP`, via `ntv_exec_ver` and `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.NumTS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.Knapsack Pnp.Karp.BinPacking Pnp.Karp.ThreePart
  Pnp.Karp.ThreePartU

/-! ## Labelled sums -/

theorem ntv_ls_zero : ∀ (L : List (List SatSym × ℕ)) (g : ℕ), g ∉ L.map Prod.snd →
    tpuv_ls L g = 0
  | [], _, _ => rfl
  | p :: L, g, h => by
    rw [List.map_cons, List.mem_cons, not_or] at h
    simp only [tpuv_ls, ntv_ls_zero L g h.2]
    rw [if_neg (Ne.symm h.1)]

theorem ntv_ls_mem : ∀ (L : List (List SatSym × ℕ)) (x : List SatSym) (g : ℕ),
    (L.map Prod.snd).Nodup → (x, g) ∈ L → tpuv_ls L g = x.length
  | [], _, _, _, h => by simp at h
  | p :: L, x, g, hnd, hm => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hm with h | h
    · subst h
      simp [tpuv_ls, ntv_ls_zero L g hnd.1]
    · have hg : g ∈ L.map Prod.snd := List.mem_map.2 ⟨_, h, rfl⟩
      have hne : p.2 ≠ g := fun e => hnd.1 (e ▸ hg)
      simp [tpuv_ls, hne, ntv_ls_mem L x g hnd.2 h]

theorem ntv_ls_append (A B : List (List SatSym × ℕ)) (g : ℕ) :
    tpuv_ls (A ++ B) g = tpuv_ls A g + tpuv_ls B g := by
  induction A with
  | nil => simp [tpuv_ls]
  | cons p A ih => simp only [List.cons_append, tpuv_ls, ih]; omega

/-- Shift all labels by one. -/
def ntv_sh (p : List SatSym × ℕ) : List SatSym × ℕ := (p.1, p.2 + 1)

theorem ntv_ls_sh0 (L : List (List SatSym × ℕ)) : tpuv_ls (L.map ntv_sh) 0 = 0 := by
  induction L with
  | nil => rfl
  | cons p L ih => simp [tpuv_ls, ntv_sh, ih]

theorem ntv_ls_shS (L : List (List SatSym × ℕ)) (k : ℕ) :
    tpuv_ls (L.map ntv_sh) (k + 1) = tpuv_ls L k := by
  induction L with
  | nil => rfl
  | cons p L ih => simp [tpuv_ls, ntv_sh, ih]

/-! ## Picking a labelled item -/

theorem ntv_pk_lab (g : ℕ) : ∀ (L : List (List SatSym × ℕ)), g ∈ L.map Prod.snd →
    ∃ (c : Str) (SL UL : List (List SatSym × ℕ)) (x : List SatSym),
      L = SL ++ (x, g) :: UL ∧ c.length ≤ L.length ∧
      ∀ R', ntv_pk (L.map Prod.fst) (c ++ R') =
        some (x, SL.map Prod.fst, UL.map Prod.fst, R')
  | [], h => by simp at h
  | p :: L, h => by
    by_cases hp : p.2 = g
    · refine ⟨[true], [], L, p.1, ?_, by simp, fun R' => ?_⟩
      · rw [← hp]; rfl
      · simp [ntv_pk]
    · have h' : g ∈ L.map Prod.snd := by
        rw [List.map_cons, List.mem_cons] at h
        rcases h with h | h
        · exact absurd h.symm hp
        · exact h
      obtain ⟨c, SL, UL, x, h1, h2, h3⟩ := ntv_pk_lab g L h'
      refine ⟨false :: c, p :: SL, UL, x, by rw [h1]; rfl, by simp; omega, fun R' => ?_⟩
      simp [ntv_pk, h3]

/-! ## Grouping → certificate -/

theorem ntv_fwd : ∀ (TL XL YL : List (List SatSym × ℕ)),
    (TL.map Prod.snd).Nodup → (XL.map Prod.snd).Nodup → (YL.map Prod.snd).Nodup →
    (∀ g ∈ TL.map Prod.snd, g ∈ XL.map Prod.snd) → (∀ g ∈ TL.map Prod.snd, g ∈ YL.map Prod.snd) →
    XL.length = TL.length → YL.length = TL.length →
    (∀ t x y g, (t, g) ∈ TL → (x, g) ∈ XL → (y, g) ∈ YL → x.length + y.length = t.length) →
    ∃ R : Str, R.length ≤ TL.length * (XL.length + YL.length) ∧
      ntv_go (TL.map Prod.fst) (XL.map Prod.fst) (YL.map Prod.fst) R = true
  | [], XL, YL, _, _, _, _, _, hx, hy, _ => by
    have h1 : XL = [] := List.length_eq_zero_iff.1 (by simpa using hx)
    have h2 : YL = [] := List.length_eq_zero_iff.1 (by simpa using hy)
    subst h1; subst h2
    exact ⟨[], by simp, by simp [ntv_go]⟩
  | (t, g) :: TL, XL, YL, hT, hX, hY, hcx, hcy, hlx, hly, hs => by
    have hgT : g ∈ ((t, g) :: TL).map Prod.snd := by simp
    obtain ⟨cx, SX, UX, x, hX1, hX2, hX3⟩ := ntv_pk_lab g XL (hcx g hgT)
    obtain ⟨cy, SY, UY, y, hY1, hY2, hY3⟩ := ntv_pk_lab g YL (hcy g hgT)
    rw [List.map_cons, List.nodup_cons] at hT
    have hsubX : ((SX ++ UX).map Prod.snd).Sublist (XL.map Prod.snd) := by
      rw [hX1]; simp only [List.map_append, List.map_cons]
      exact List.Sublist.append_left (List.sublist_cons_self _ _) _
    have hsubY : ((SY ++ UY).map Prod.snd).Sublist (YL.map Prod.snd) := by
      rw [hY1]; simp only [List.map_append, List.map_cons]
      exact List.Sublist.append_left (List.sublist_cons_self _ _) _
    have hmX : ∀ q ∈ SX ++ UX, q ∈ XL := by
      intro q hq; rw [hX1]; simp only [List.mem_append, List.mem_cons] at hq ⊢; tauto
    have hmY : ∀ q ∈ SY ++ UY, q ∈ YL := by
      intro q hq; rw [hY1]; simp only [List.mem_append, List.mem_cons] at hq ⊢; tauto
    have hcov : ∀ (L S U : List (List SatSym × ℕ)) (z : List SatSym), L = S ++ (z, g) :: U →
        (∀ g' ∈ ((t, g) :: TL).map Prod.snd, g' ∈ L.map Prod.snd) →
        ∀ g' ∈ TL.map Prod.snd, g' ∈ (S ++ U).map Prod.snd := by
      intro L S U z hL hc g' hg'
      have h1 := hc g' (by simp only [List.map_cons, List.mem_cons]; exact Or.inr hg')
      have hne : g' ≠ g := fun e => hT.1 (e ▸ hg')
      rw [hL] at h1
      simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at h1 ⊢
      rcases h1 with h | h | h
      · exact Or.inl h
      · exact absurd h hne
      · exact Or.inr h
    have hlX : (SX ++ UX).length + 1 = XL.length := by rw [hX1]; simp; omega
    have hlY : (SY ++ UY).length + 1 = YL.length := by rw [hY1]; simp; omega
    obtain ⟨R', hR'l, hR'⟩ := ntv_fwd TL (SX ++ UX) (SY ++ UY) hT.2 (hX.sublist hsubX)
      (hY.sublist hsubY) (hcov XL SX UX x hX1 hcx) (hcov YL SY UY y hY1 hcy)
      (by simp at hlx; omega) (by simp at hly; omega)
      (fun t' x' y' g' h1 h2 h3 => hs t' x' y' g' (by simp [h1]) (hmX _ h2) (hmY _ h3))
    have hxy : x.length + y.length = t.length :=
      hs t x y g (by simp) (by rw [hX1]; simp) (by rw [hY1]; simp)
    refine ⟨cx ++ (cy ++ R'), ?_, ?_⟩
    · have hm : TL.length * ((SX ++ UX).length + (SY ++ UY).length) ≤
          TL.length * (XL.length + YL.length) := Nat.mul_le_mul_left _ (by omega)
      have e : ((t, g) :: TL).length * (XL.length + YL.length) =
          TL.length * (XL.length + YL.length) + (XL.length + YL.length) := by
        simp only [List.length_cons]; ring
      rw [e]; simp only [List.length_append]; omega
    · simp only [List.map_cons, ntv_go, hX3, hY3, hxy, decide_true, Bool.true_and]
      simpa [List.map_append] using hR'

/-! ## Certificate → grouping -/

theorem ntv_bwd : ∀ (T X Y : List (List SatSym)) (R : Str), ntv_go T X Y R = true →
    X.length = T.length ∧ Y.length = T.length ∧
    ∃ XL YL : List (List SatSym × ℕ), XL.map Prod.fst = X ∧ YL.map Prod.fst = Y ∧
      (XL.map Prod.snd).Nodup ∧ (YL.map Prod.snd).Nodup ∧
      (∀ p ∈ XL, p.2 < T.length) ∧ (∀ p ∈ YL, p.2 < T.length) ∧
      ∀ k < T.length, tpuv_ls XL k + tpuv_ls YL k = (T.getD k []).length
  | [], X, Y, R, h => by
    simp only [ntv_go, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, [], [], rfl, rfl, by simp, by simp, by simp, by simp, fun k hk => by simp at hk⟩
  | t :: T, X, Y, R, h => by
    rcases hpx : ntv_pk X R with _ | ⟨x, S, U, R1⟩
    · simp [ntv_go, hpx] at h
    rcases hpy : ntv_pk Y R1 with _ | ⟨y, S', U', R2⟩
    · simp [ntv_go, hpx, hpy] at h
    simp only [ntv_go, hpx, hpy, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hxy, hg⟩ := h
    have hXe := ntv_pk_eq X R x S U R1 hpx
    have hYe := ntv_pk_eq Y R1 y S' U' R2 hpy
    obtain ⟨hl1, hl2, XL', YL', h1, h2, h3, h4, h5, h6, h7⟩ := ntv_bwd T _ _ R2 hg
    obtain ⟨SL, UL, hXL', hSL, hUL⟩ := List.map_eq_append_iff.1 h1
    obtain ⟨SL', UL', hYL', hSL', hUL'⟩ := List.map_eq_append_iff.1 h2
    have key : ∀ (L' SL UL : List (List SatSym × ℕ)) (z : List SatSym),
        L' = SL ++ UL → (L'.map Prod.snd).Nodup → (∀ p ∈ L', p.2 < T.length) →
        let L := SL.map ntv_sh ++ (z, 0) :: UL.map ntv_sh
        L.map Prod.fst = SL.map Prod.fst ++ z :: UL.map Prod.fst ∧ (L.map Prod.snd).Nodup ∧
          (∀ p ∈ L, p.2 < (t :: T).length) ∧ tpuv_ls L 0 = z.length ∧
          ∀ k, tpuv_ls L (k + 1) = tpuv_ls L' k := by
      intro L' SL UL z hL hnd hlt
      subst hL
      refine ⟨by simp [List.map_map, Function.comp_def, ntv_sh], ?_, ?_, ?_, ?_⟩
      · have hp : ((SL.map ntv_sh ++ (z, 0) :: UL.map ntv_sh).map Prod.snd).Perm
            (0 :: ((SL ++ UL).map Prod.snd).map Nat.succ) := by
          have : ((SL ++ UL).map Prod.snd).map Nat.succ =
              (SL.map ntv_sh).map Prod.snd ++ (UL.map ntv_sh).map Prod.snd := by
            simp [List.map_map, Function.comp_def, ntv_sh]
          rw [this, List.map_append, List.map_cons]
          exact List.perm_middle
        rw [hp.nodup_iff, List.nodup_cons]
        exact ⟨by simp, hnd.map Nat.succ_injective⟩
      · intro p hp
        simp only [List.mem_append, List.mem_cons, List.mem_map, ntv_sh] at hp
        simp only [List.length_cons]
        rcases hp with ⟨q, hq, rfl⟩ | rfl | ⟨q, hq, rfl⟩
        · have := hlt q (by simp [hq]); simp; omega
        · simp
        · have := hlt q (by simp [hq]); simp; omega
      · simp [ntv_ls_append, tpuv_ls, ntv_ls_sh0]
      · intro k
        simp [ntv_ls_append, tpuv_ls, ntv_ls_shS]
    obtain ⟨k1, k2, k3, k4, k5⟩ := key XL' SL UL x hXL' h3 h5
    obtain ⟨k1', k2', k3', k4', k5'⟩ := key YL' SL' UL' y hYL' h4 h6
    refine ⟨?_, ?_, _, _, ?_, ?_, k2, k2', k3, k3', ?_⟩
    · rw [hXe]; simp only [List.length_append, List.length_cons] at hl1 ⊢; omega
    · rw [hYe]; simp only [List.length_append, List.length_cons] at hl2 ⊢; omega
    · rw [k1, hSL, hUL, hXe]
    · rw [k1', hSL', hUL', hYe]
    · intro k hk
      rcases k with _ | k
      · rw [k4, k4']; simpa using hxy
      · rw [k5, k5']; simpa using h7 k (by simpa using hk)

/-! ## `unSum` lemmas -/

theorem ntv_unSum_ext (L : List (List SatSym)) {f f' : ℕ → ℕ} (g : ℕ) (h : ∀ i, f i = f' i) :
    unSum L f g = unSum L f' g := by
  rw [show f = f' from funext h]

theorem ntv_unSum_const : ∀ (L : List (List SatSym)) (f : ℕ → ℕ) (g : ℕ), (∀ i, f i ≠ g) →
    unSum L f g = 0
  | [], _, _, _ => rfl
  | r :: L, f, g, h => by
    simp only [unSum, if_neg (h 0), ntv_unSum_const L _ g (fun i => h (i + 1))]

theorem ntv_unSum_id : ∀ (L : List (List SatSym)) (b g : ℕ),
    unSum L (fun i => i + b) (g + b) = (L.getD g []).length
  | [], _, _ => by simp [unSum]
  | r :: L, b, 0 => by
    simp only [unSum, zero_add, if_true, List.getD_cons_zero]
    rw [ntv_unSum_const L _ b (fun i => by omega)]; rfl
  | r :: L, b, g + 1 => by
    simp only [unSum, List.getD_cons_succ]
    rw [if_neg (by omega), ntv_unSum_ext L (f' := fun i => i + (b + 1)) _ (fun i => by omega),
      show g + 1 + b = g + (b + 1) by omega, ntv_unSum_id L (b + 1) g]
    simp

theorem ntv_unSum_spl : ∀ (L : List (List SatSym)) (F : ℕ → ℕ) (g : ℕ),
    unSum L F g = unSum (ntv_spl L).1 (fun k => F (3 * k)) g +
      unSum (ntv_spl L).2.1 (fun k => F (3 * k + 1)) g +
      unSum (ntv_spl L).2.2 (fun k => F (3 * k + 2)) g
  | [], F, g => rfl
  | [a], F, g => by simp [ntv_spl, unSum]
  | [a, b], F, g => by simp [ntv_spl, unSum]
  | a :: b :: c :: rs, F, g => by
    have ih := ntv_unSum_spl rs (fun i => F (i + 3)) g
    simp only [ntv_spl, unSum]
    rw [ntv_unSum_ext rs (f' := fun i => F (i + 3)) _ (fun i => rfl), ih,
      ntv_unSum_ext (ntv_spl rs).1 (f := fun i => F (3 * (i + 1)))
        (f' := fun k => F (3 * k + 3)) _ (fun i => by ring_nf),
      ntv_unSum_ext (ntv_spl rs).2.1 (f := fun i => F (3 * (i + 1) + 1))
        (f' := fun k => F (3 * k + 1 + 3)) _ (fun i => by ring_nf),
      ntv_unSum_ext (ntv_spl rs).2.2 (f := fun i => F (3 * (i + 1) + 2))
        (f' := fun k => F (3 * k + 2 + 3)) _ (fun i => by ring_nf)]
    simp only [mul_zero, zero_add, Nat.reduceAdd]
    omega

theorem ntv_unSum_cls1 (L : List (List SatSym)) (f : ℕ → ℕ) (n g : ℕ) (hg : g < n) :
    unSum L (fun i => if i % 3 = 0 then n else f i) g =
      unSum (ntv_spl L).2.1 (fun k => f (3 * k + 1)) g +
        unSum (ntv_spl L).2.2 (fun k => f (3 * k + 2)) g := by
  rw [ntv_unSum_spl]
  rw [ntv_unSum_const (ntv_spl L).1 _ g (fun i => by simp; omega),
    ntv_unSum_ext (ntv_spl L).2.1 (f' := fun k => f (3 * k + 1)) g
      (fun i => by rw [if_neg (by omega)]),
    ntv_unSum_ext (ntv_spl L).2.2 (f' := fun k => f (3 * k + 2)) g
      (fun i => by rw [if_neg (by omega)])]
  omega

theorem ntv_unSum_cls0 (L : List (List SatSym)) (f : ℕ → ℕ) (n g : ℕ) (hg : g < n) :
    unSum L (fun i => if i % 3 = 0 then f i else n) g =
      unSum (ntv_spl L).1 (fun k => f (3 * k + 0)) g := by
  rw [ntv_unSum_spl]
  rw [ntv_unSum_const (ntv_spl L).2.1 _ g (fun i => by rw [if_neg (by omega)]; omega),
    ntv_unSum_const (ntv_spl L).2.2 _ g (fun i => by rw [if_neg (by omega)]; omega),
    ntv_unSum_ext (ntv_spl L).1 (f' := fun k => f (3 * k + 0)) g
      (fun i => by rw [if_pos (by omega)]; rfl)]
  omega

/-! ## Lists -/

theorem ntv_spl_len3 {α : Type} : ∀ (L : List α),
    (ntv_spl L).1.length = (L.length + 2) / 3 ∧ (ntv_spl L).2.1.length = (L.length + 1) / 3 ∧
      (ntv_spl L).2.2.length = L.length / 3
  | [] => by simp [ntv_spl]
  | [a] => by simp [ntv_spl]
  | [a, b] => by simp [ntv_spl]
  | a :: b :: c :: rs => by
    obtain ⟨h1, h2, h3⟩ := ntv_spl_len3 rs
    simp only [ntv_spl, List.length_cons, h1, h2, h3]; omega

theorem ntv_labF_snd : ∀ (L : List (List SatSym)) (h : ℕ → ℕ),
    (bpv_labF L h).map Prod.snd = (List.range L.length).map h
  | [], h => rfl
  | r :: L, h => by
    rw [List.length_cons, List.range_succ_eq_map]
    simp [bpv_labF, ntv_labF_snd L, List.map_map, Function.comp_def]

theorem ntv_labF_len (L : List (List SatSym)) (h : ℕ → ℕ) : (bpv_labF L h).length = L.length := by
  rw [← List.length_map (f := Prod.fst), bpv_labF_fst]

theorem ntv_cover (l : List ℕ) (m : ℕ) (hnd : l.Nodup) (hl : l.length = m)
    (hlt : ∀ a ∈ l, a < m) : ∀ g < m, g ∈ l := by
  classical
  intro g hg
  have h1 : l.toFinset ⊆ Finset.range m := by
    intro a ha; simp only [List.mem_toFinset] at ha; simpa using hlt a ha
  have h2 : l.toFinset.card = m := by rw [List.toFinset_card_of_nodup hnd, hl]
  have h3 : l.toFinset = Finset.range m := Finset.eq_of_subset_of_card_le h1 (by simp [h2])
  have : g ∈ l.toFinset := by rw [h3]; simpa using hg
  simpa using this

theorem ntv_lab_inj (L : List (List SatSym × ℕ)) (hnd : (L.map Prod.snd).Nodup) (a b : ℕ)
    (ha : a < L.length) (hb : b < L.length)
    (h : (L.getD a ([], 0)).2 = (L.getD b ([], 0)).2) : a = b := by
  rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at h
  have := (hnd.getElem_inj_iff (i := a) (j := b) (hi := by simpa using ha)
    (hj := by simpa using hb)).1 (by simpa using h)
  exact this

theorem ntv_lab_lt (L : List (List SatSym × ℕ)) (m : ℕ) (hL : ∀ p ∈ L, p.2 < m) (a : ℕ)
    (ha : a < L.length) : (L.getD a ([], 0)).2 < m := by
  rw [List.getD_eq_getElem _ _ ha]; exact hL _ (List.getElem_mem ha)

theorem ntv_unSum_lab (L : List (List SatSym × ℕ)) (g : ℕ) :
    unSum (L.map Prod.fst) (fun k => (L.getD k ([], 0)).2) g = tpuv_ls L g := by
  rw [tpuv_unSum_labF, bpv_labF_getD]

/-! ## The language -/

theorem ntv_lang_iff (w : List SatSym) :
    NMTLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 2 ∧ ntv_vres w y = true := by
  have hn := length_clauses_le w
  obtain ⟨l1, l2, l3⟩ := ntv_spl_len3 (clauses w)
  unfold NMTLang ntv_vres
  constructor
  · rintro ⟨hm, f, hf, hinj, hs⟩
    set n := (clauses w).length
    set m := n / 3
    set T := (ntv_spl (clauses w)).1
    set X := (ntv_spl (clauses w)).2.1
    set Y := (ntv_spl (clauses w)).2.2
    have hnd : ∀ (L : List (List SatSym)) (c : ℕ), c < 3 → L.length = m →
        ((bpv_labF L (fun k => f (3 * k + c))).map Prod.snd).Nodup := by
      intro L c hc hL
      rw [ntv_labF_snd]
      refine List.Nodup.map_on ?_ List.nodup_range
      intro a ha b hb hab
      simp only [List.mem_range] at ha hb
      have := hinj (3 * a + c) (by omega) (3 * b + c) (by omega) (by omega) hab
      omega
    have hlt : ∀ (L : List (List SatSym)) (c : ℕ), c < 3 → L.length = m →
        ∀ p ∈ bpv_labF L (fun k => f (3 * k + c)), p.2 < m :=
      fun L c hc hL => bpv_labF_lt m L _ (fun i hi => hf _ (by omega))
    have hT : T.length = m := by omega
    have hX : X.length = m := by omega
    have hY : Y.length = m := by omega
    set TL := bpv_labF T (fun k => f (3 * k + 0))
    set XL := bpv_labF X (fun k => f (3 * k + 1))
    set YL := bpv_labF Y (fun k => f (3 * k + 2))
    have hcov : ∀ (L : List (List SatSym)) (c : ℕ), c < 3 → L.length = m →
        ∀ g ∈ TL.map Prod.snd, g ∈ (bpv_labF L (fun k => f (3 * k + c))).map Prod.snd := by
      intro L c hc hL g hg
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hg
      refine ntv_cover _ m (hnd L c hc hL) (by rw [List.length_map, ntv_labF_len, hL])
        (fun a ha => ?_) _ (hlt T 0 (by omega) hT p hp)
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
      exact hlt L c hc hL q hq
    have hsum : ∀ t x y g, (t, g) ∈ TL → (x, g) ∈ XL → (y, g) ∈ YL →
        x.length + y.length = t.length := by
      intro t x y g ht hx hy
      have hg : g < m := hlt T 0 (by omega) hT _ ht
      have key := hs g hg
      rw [ntv_unSum_cls1 _ f n g (by omega), ntv_unSum_cls0 _ f n g (by omega),
        tpuv_unSum_labF, tpuv_unSum_labF, tpuv_unSum_labF] at key
      rw [ntv_ls_mem XL x g (hnd X 1 (by omega) hX) hx, ntv_ls_mem YL y g (hnd Y 2 (by omega) hY) hy,
        ntv_ls_mem TL t g (hnd T 0 (by omega) hT) ht] at key
      exact key
    obtain ⟨R, hRl, hR⟩ := ntv_fwd TL XL YL (hnd T 0 (by omega) hT) (hnd X 1 (by omega) hX)
      (hnd Y 2 (by omega) hY) (hcov X 1 (by omega) hX) (hcov Y 2 (by omega) hY)
      (by simp only [XL, TL, ntv_labF_len]; omega) (by simp only [YL, TL, ntv_labF_len]; omega)
      hsum
    simp only [TL, XL, YL, bpv_labF_fst, ntv_labF_len] at hR hRl
    refine ⟨R, ?_, hR⟩
    have h3 : 3 * m ≤ w.length := by omega
    rw [hT, hX, hY] at hRl
    nlinarith
  · rintro ⟨y, -, hy⟩
    obtain ⟨hl1, hl2, XL, YL, h1, h2, h3, h4, h5, h6, h7⟩ := ntv_bwd _ _ _ y hy
    set n := (clauses w).length
    have hm : n % 3 = 0 := by omega
    set T := (ntv_spl (clauses w)).1
    have hT : T.length = n / 3 := by omega
    have hXL : XL.length = n / 3 := by rw [← List.length_map (f := Prod.fst), h1]; omega
    have hYL : YL.length = n / 3 := by rw [← List.length_map (f := Prod.fst), h2]; omega
    refine ⟨hm, fun i => if i % 3 = 0 then i / 3 else if i % 3 = 1 then
      (XL.getD (i / 3) ([], 0)).2 else (YL.getD (i / 3) ([], 0)).2, ?_, ?_, ?_⟩
    · intro i hi
      simp only
      split_ifs
      · omega
      · rw [← hT]; exact ntv_lab_lt XL _ h5 _ (by omega)
      · rw [← hT]; exact ntv_lab_lt YL _ h6 _ (by omega)
    · intro i hi j hj hij hf
      simp only at hf
      split_ifs at hf with a1 a2 a3 a4 a5 a6 <;> try omega
      · have := ntv_lab_inj XL h3 _ _ (by omega) (by omega) hf; omega
      · have := ntv_lab_inj YL h4 _ _ (by omega) (by omega) hf; omega
    · intro g hg
      rw [ntv_unSum_cls1 _ _ n g (by omega), ntv_unSum_cls0 _ _ n g (by omega)]
      rw [ntv_unSum_ext (ntv_spl (clauses w)).2.1 (f' := fun k => (XL.getD k ([], 0)).2) g
          (fun k => by rw [if_neg (by omega), if_pos (by omega), show (3 * k + 1) / 3 = k by omega]),
        ntv_unSum_ext (ntv_spl (clauses w)).2.2 (f' := fun k => (YL.getD k ([], 0)).2) g
          (fun k => by rw [if_neg (by omega), if_neg (by omega), show (3 * k + 2) / 3 = k by omega]),
        ntv_unSum_ext T (f' := fun k => k + 0) g
          (fun k => by rw [if_pos (by omega)]; omega)]
      rw [← h1, ← h2, ntv_unSum_lab, ntv_unSum_lab, show g = g + 0 from rfl, ntv_unSum_id]
      exact h7 g (by omega)

/-! ## Transfer to the official class -/

/-- **Unary NUMERICAL MATCHING WITH TARGET SUMS ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem nmt_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      NMTLang := by
  classical
  have hrun := fun z => ((ntv_exec_ver z).mono (ntv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg ntv_ver) (tb 9 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg ntv_ver, 9, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => ntv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => ntv_vres w y = true, 2, hR, fun w => ?_⟩
  rw [ntv_lang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.NumTS
