import Pnp.Karp.ConnVCVerC
import Pnp.Karp.SteinerNP
import Pnp.Karp.VertexCover

/-!
# CONNECTED VERTEX COVER ∈ NP: what the verifier checks

* `cvv_split`, `cvv_clauses_w2`: for `clauses w = kr :: rows` the STEINER TREE instance
  `cvv_w2 w y` has the rows `kr.tail :: cvv_tr w y :: rows` (budget `|kr| - 1`, terminal row
  `cvv_tr w y`, the graph of `w`);
* `cvv_vc_iff`: what `vresI true w Q` means (the set `C` of the vertices `v < n` with
  `Q_v = false` has at most `|kr|` vertices and every edge has an end in `C`);
* `cvv_rest_sound`, `cvv_rest_complete`: the STEINER TREE verifier on the rows `rows`, with
  terminal flags `P` and budget `c`, accepts some `L` iff (no terminal, or) some set `A ⊇ P` of
  at most `c + 1` vertices is connected inside itself (each listed vertex is attached to an
  earlier one, and `c + 1` vertices containing a connected set `C` of `c + 1` terminals are `C`).
-/

namespace Pnp.Karp.ConnVC

open Function Pnp.Relativize Pnp.CookLevin SatSym Pnp.Karp.Clique Pnp.Karp.TFIS

/-! ## Rows -/

theorem cvv_cA_app : ∀ (b rest cur : List SatSym), sep ∉ b →
    clausesAux (b ++ sep :: rest) cur = (cur.reverse ++ b) :: clausesAux rest []
  | [], rest, cur, _ => by simp [clausesAux]
  | s :: b, rest, cur, h => by
    have hb : sep ∉ b := fun e => h (List.mem_cons_of_mem _ e)
    have ih := cvv_cA_app b rest (s :: cur) hb
    cases s
    · simpa [clausesAux] using ih
    · simpa [clausesAux] using ih
    · simpa [clausesAux] using ih
    · simp at h

theorem cvv_split : ∀ (w cur kr : List SatSym) (rows : List (List SatSym)),
    clausesAux w cur = kr :: rows → ∃ a rest, w = a ++ sep :: rest ∧ sep ∉ a ∧
      kr = cur.reverse ++ a ∧ clausesAux rest [] = rows
  | [], _, _, _, h => by simp [clausesAux] at h
  | s :: w, cur, kr, rows, h => by
    cases s
    case sep =>
      simp only [clausesAux, List.cons.injEq] at h
      exact ⟨[], w, by simp, by simp, by simp [h.1], h.2⟩
    case pos =>
      obtain ⟨a, rest, h1, h2, h3, h4⟩ := cvv_split w _ kr rows (by simpa [clausesAux] using h)
      exact ⟨pos :: a, rest, by simp [h1], by simp [h2], by simp [h3], h4⟩
    case neg =>
      obtain ⟨a, rest, h1, h2, h3, h4⟩ := cvv_split w _ kr rows (by simpa [clausesAux] using h)
      exact ⟨neg :: a, rest, by simp [h1], by simp [h2], by simp [h3], h4⟩
    case zero =>
      obtain ⟨a, rest, h1, h2, h3, h4⟩ := cvv_split w _ kr rows (by simpa [clausesAux] using h)
      exact ⟨zero :: a, rest, by simp [h1], by simp [h2], by simp [h3], h4⟩

theorem cvv_hd_app : ∀ (b rest : List SatSym), sep ∉ b → cvv_hd (b ++ sep :: rest) = b ++ [sep]
  | [], _, _ => rfl
  | s :: b, rest, h => by
    have ih := cvv_hd_app b rest (fun e => h (List.mem_cons_of_mem _ e))
    cases s
    · simp [cvv_hd, ih]
    · simp [cvv_hd, ih]
    · simp [cvv_hd, ih]
    · simp at h

theorem cvv_tl_app : ∀ (b rest : List SatSym), sep ∉ b → cvv_tl (b ++ sep :: rest) = rest
  | [], _, _ => rfl
  | s :: b, rest, h => by
    have ih := cvv_tl_app b rest (fun e => h (List.mem_cons_of_mem _ e))
    cases s
    · simp [cvv_tl, ih]
    · simp [cvv_tl, ih]
    · simp [cvv_tl, ih]
    · simp at h

theorem cvv_d1_app (a rest : List SatSym) (h : sep ∉ a) :
    cvv_d1 (a ++ sep :: rest) = a.tail ++ sep :: rest := by
  rcases a with _ | ⟨s, a⟩
  · rfl
  · cases s
    · rfl
    · rfl
    · rfl
    · simp at h

/-- The terminal row. -/
def cvv_tr (w : List SatSym) (y : Str) : List SatSym :=
  (cvv_ev y).map cvv_f ++ List.replicate (w.flatMap ec).length pos

theorem cvv_sep_tr (w : List SatSym) (y : Str) : sep ∉ cvv_tr w y := by
  intro h
  simp only [cvv_tr, List.mem_append, List.mem_map, List.mem_replicate] at h
  rcases h with ⟨b, -, hb⟩ | ⟨-, hb⟩
  · cases b <;> simp [cvv_f] at hb
  · exact absurd hb (by decide)

theorem cvv_w2_eq {w a rest : List SatSym} (hw : w = a ++ sep :: rest) (ha : sep ∉ a)
    (y : Str) : cvv_w2 w y = a.tail ++ sep :: (cvv_tr w y ++ sep :: rest) := by
  have hat : sep ∉ a.tail := fun e => ha (List.mem_of_mem_tail e)
  unfold cvv_w2 cvv_tr
  conv_lhs => rw [hw]
  rw [cvv_d1_app a rest ha, cvv_hd_app _ _ hat, cvv_tl_app _ _ hat, ← hw]
  simp

theorem cvv_clauses_w2 {w a rest : List SatSym} (hw : w = a ++ sep :: rest) (ha : sep ∉ a)
    (y : Str) : clauses (cvv_w2 w y) = a.tail :: cvv_tr w y :: clausesAux rest [] := by
  have hat : sep ∉ a.tail := fun e => ha (List.mem_of_mem_tail e)
  rw [cvv_w2_eq hw ha, clauses, cvv_cA_app _ _ _ hat, cvv_cA_app _ _ _ (cvv_sep_tr w y)]
  simp

theorem cvv_length_ec_ge : ∀ w : List SatSym, w.length ≤ (w.flatMap ec).length
  | [] => le_rfl
  | s :: w => by
    have := cvv_length_ec_ge w
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    cases s <;> simp only [ec, List.length_cons, List.length_nil] <;> omega

theorem cvv_getD_tr (Q : Str) (M t : ℕ) (ht : t < Q.length + M) :
    (Q.map cvv_f ++ List.replicate M pos).getD t zero = pos ↔ Q.getD t false = false := by
  by_cases h : t < Q.length
  · rw [List.getD_append _ _ _ _ (by simpa using h), List.getD_eq_getElem _ _ (by simpa using h),
      List.getD_eq_getElem _ _ h]
    simp only [List.getElem_map]
    cases Q[t] <;> simp [cvv_f]
  · have h' : (Q.map cvv_f).length ≤ t := by simpa using not_lt.1 h
    rw [List.getD_append_right _ _ _ _ h', List.getD_eq_getElem _ _ (by simp; omega),
      List.getD_eq_default Q _ (by omega)]
    simp

/-! ## The VERTEX COVER verifier -/

theorem cvv_vc_iff {w kr : List SatSym} {rows : List (List SatSym)}
    (hc : clauses w = kr :: rows) (Q : Str) :
    Pnp.Karp.IndSet.vresI true w Q = true ↔ (∀ j, Q.getD j false = true → j < rows.length) ∧
      ((Finset.range rows.length).filter fun i => Q.getD i false = false).card ≤ kr.length ∧
      ∀ i < rows.length, Q.getD i false = true → ∀ j, j ≠ i → Q.getD j false = true →
        (rows.getD i []).getD j zero ≠ pos := by
  rw [Pnp.Karp.IndSet.vresI_iff, hc]
  have hf : ((Finset.range rows.length).filter fun i => (Q.getD i false != true) = true) =
      (Finset.range rows.length).filter fun i => Q.getD i false = false := by
    congr 1; funext i; cases Q.getD i false <;> simp
  simp only [Pnp.Karp.IndSet.Good, Nat.zero_add, Nat.sub_zero, Nat.zero_le, true_implies,
    Pnp.Karp.IndSet.finB, if_true, decide_eq_true_eq, ← Pnp.Karp.IndSet.card_filter_eq_cntB, hf]

/-! ## The STEINER TREE verifier: soundness -/

/-- Adjacency inside the set `A`. -/
def cvv_G (rows : List (List SatSym)) (A : Finset ℕ) (a b : ℕ) : Prop :=
  tAdj rows a b ∧ a ∈ A ∧ b ∈ A

theorem cvv_G_symm {rows : List (List SatSym)} {A : Finset ℕ} {a b : ℕ}
    (h : cvv_G rows A a b) : cvv_G rows A b a :=
  ⟨⟨fun e => h.1.1 e.symm, h.1.2.symm⟩, h.2.2, h.2.1⟩

theorem cvv_rtg_symm {rows : List (List SatSym)} {A : Finset ℕ} {a b : ℕ}
    (h : Relation.ReflTransGen (cvv_G rows A) a b) : Relation.ReflTransGen (cvv_G rows A) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (cvv_G_symm hbc) ih

theorem cvv_G_mono {rows : List (List SatSym)} {A B : Finset ℕ} (hAB : A ⊆ B) {a b : ℕ}
    (h : Relation.ReflTransGen (cvv_G rows A) a b) : Relation.ReflTransGen (cvv_G rows B) a b :=
  h.mono fun _ _ h => ⟨h.1, hAB h.2.1, hAB h.2.2⟩

theorem cvv_main_sound (rows : List (List SatSym)) (P : Str) : ∀ (c : ℕ) (R S : Str)
    (A : Finset ℕ) (r : ℕ), S.length = rows.length →
    (∀ v, S.getD v false = true ↔ v ∈ A) → (∀ v ∈ A, v < rows.length) →
    (∀ v ∈ A, Relation.ReflTransGen (cvv_G rows A) r v) →
    Pnp.Karp.Steiner.stv_mainF rows rows.length P c R S = true →
    ∃ A' : Finset ℕ, A ⊆ A' ∧ A'.card ≤ A.card + c ∧ (∀ v ∈ A', v < rows.length) ∧
      (∀ t < rows.length, P.getD t false = true → t ∈ A') ∧
      ∀ v ∈ A', Relation.ReflTransGen (cvv_G rows A') r v := by
  intro c
  induction c with
  | zero =>
    intro R S A r hS hA hlt hr h
    rcases R with _ | ⟨_ | _, R⟩
    · simp only [Pnp.Karp.Steiner.stv_mainF, Pnp.Karp.Steiner.stv_tc_iff] at h
      exact ⟨A, subset_rfl, by omega, hlt, fun t ht hP => (hA t).1 (h t (by omega) hP), hr⟩
    · simp only [Pnp.Karp.Steiner.stv_mainF, Pnp.Karp.Steiner.stv_tc_iff] at h
      exact ⟨A, subset_rfl, by omega, hlt, fun t ht hP => (hA t).1 (h t (by omega) hP), hr⟩
    · simp [Pnp.Karp.Steiner.stv_mainF] at h
  | succ c ih =>
    intro R S A r hS hA hlt hr h
    rcases R with _ | ⟨_ | _, R⟩
    · simp only [Pnp.Karp.Steiner.stv_mainF, Pnp.Karp.Steiner.stv_tc_iff] at h
      exact ⟨A, subset_rfl, by omega, hlt, fun t ht hP => (hA t).1 (h t (by omega) hP), hr⟩
    · simp only [Pnp.Karp.Steiner.stv_mainF, Pnp.Karp.Steiner.stv_tc_iff] at h
      exact ⟨A, subset_rfl, by omega, hlt, fun t ht hP => (hA t).1 (h t (by omega) hP), hr⟩
    · simp only [Pnp.Karp.Steiner.stv_mainF, Bool.and_eq_true] at h
      obtain ⟨⟨he, hp⟩, hm⟩ := h
      set n := rows.length
      set Y := Pnp.Karp.Ham.hv_tk n R
      obtain ⟨x, hx1, hx2⟩ := (Pnp.Karp.Ham.hv_permOk_iff _ _).1 hp
      have hYl : Y.length = n := Pnp.Karp.Ham.hv_length_tk _ _
      have hxn : x < n := by
        have := Pnp.Karp.Steiner.stv_lt_of_getD (show Y.getD x false = true by rw [hx1]; simp)
        omega
      have hY : ∀ v, Y.getD v false = true → v = x := fun v hv => by
        rw [hx1] at hv; simpa using hv
      have hxA : x ∉ A := fun h => by rw [(hA x).2 h] at hx2; exact absurd hx2 (by decide)
      obtain ⟨u, v, hent, hcase⟩ := (Pnp.Karp.Ham.hv_edgeB_iff _ _ _).1 he
      obtain ⟨z, hzA, hzx⟩ : ∃ z ∈ A, tAdj rows z x := by
        rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hv := hY v h2
          subst hv
          have huA := (hA u).1 h1
          exact ⟨u, huA, fun e => hxA (e ▸ huA), Or.inl hent⟩
        · have hu := hY u h1
          subst hu
          have hvA := (hA v).1 h2
          exact ⟨v, hvA, fun e => hxA (e ▸ hvA), Or.inr hent⟩
      have hsub : A ⊆ insert x A := Finset.subset_insert _ _
      obtain ⟨A', h1, h2, h3, h4, h5⟩ := ih (R.drop n) (Pnp.Karp.Ham.hv_orV Y S) (insert x A) r
        (by rw [Pnp.Karp.Ham.hv_length_orV, hYl])
        (by
          intro w
          rw [Pnp.Karp.Ham.hv_getD_orV, Bool.and_eq_true, Bool.or_eq_true, Finset.mem_insert,
            decide_eq_true_eq, hYl, hA w]
          constructor
          · rintro ⟨-, h | h⟩
            · exact Or.inl (hY w h)
            · exact Or.inr h
          · rintro (rfl | h)
            · exact ⟨hxn, Or.inl (by rw [hx1]; simp)⟩
            · exact ⟨hlt w h, Or.inr h⟩)
        (by
          intro w hw
          rcases Finset.mem_insert.1 hw with rfl | h
          · exact hxn
          · exact hlt w h)
        (by
          intro w hw
          rcases Finset.mem_insert.1 hw with rfl | h
          · exact (cvv_G_mono hsub (hr z hzA)).tail
              ⟨hzx, hsub hzA, Finset.mem_insert_self _ _⟩
          · exact cvv_G_mono hsub (hr w h))
        hm
      refine ⟨A', hsub.trans h1, ?_, h3, h4, h5⟩
      have := Finset.card_insert_le x A
      omega

theorem cvv_rest_sound (rows : List (List SatSym)) (P : Str) (c : ℕ) (L : Str)
    (h : Pnp.Karp.Steiner.stv_restF rows rows.length P c L = true) :
    (∀ t < rows.length, P.getD t false = false) ∨
      ∃ A : Finset ℕ, A.card ≤ c + 1 ∧ (∀ v ∈ A, v < rows.length) ∧
        (∀ t < rows.length, P.getD t false = true → t ∈ A) ∧
        ∀ u ∈ A, ∀ v ∈ A, Relation.ReflTransGen (cvv_G rows A) u v := by
  set n := rows.length
  have hnil : Pnp.Karp.Steiner.stv_tc P (List.replicate n false) = true →
      ∀ t < n, P.getD t false = false := by
    intro h t ht
    rw [Pnp.Karp.Steiner.stv_tc_iff] at h
    by_contra hc
    have := h t (by simpa using ht) (by simpa using hc)
    rw [Pnp.Karp.Steiner.stv_getD_rep] at this
    exact absurd this (by decide)
  rcases L with _ | ⟨_ | _, y⟩
  · exact Or.inl (hnil (by simpa [Pnp.Karp.Steiner.stv_restF] using h))
  · exact Or.inl (hnil (by simpa [Pnp.Karp.Steiner.stv_restF] using h))
  · right
    simp only [Pnp.Karp.Steiner.stv_restF, Bool.and_eq_true] at h
    obtain ⟨hp, hm⟩ := h
    obtain ⟨x, hx1, -⟩ := (Pnp.Karp.Ham.hv_permOk_iff _ _).1 hp
    have hxn : x < n := by
      have := Pnp.Karp.Steiner.stv_lt_of_getD
        (show (Pnp.Karp.Ham.hv_tk n y).getD x false = true by rw [hx1]; simp)
      rwa [Pnp.Karp.Ham.hv_length_tk] at this
    obtain ⟨A', h1, h2, h3, h4, h5⟩ := cvv_main_sound rows P c (y.drop n)
      (Pnp.Karp.Ham.hv_orV (Pnp.Karp.Ham.hv_tk n y) (List.replicate n false)) {x} x
      (by rw [Pnp.Karp.Ham.hv_length_orV, Pnp.Karp.Ham.hv_length_tk])
      (by
        intro v
        rw [Pnp.Karp.Ham.hv_getD_orV, Pnp.Karp.Steiner.stv_getD_rep, Bool.or_false, hx1,
          Finset.mem_singleton]
        simp only [Bool.and_eq_true, decide_eq_true_eq, Pnp.Karp.Ham.hv_length_tk]
        constructor
        · exact fun h => h.2
        · rintro rfl; exact ⟨hxn, rfl⟩)
      (by intro v hv; rw [Finset.mem_singleton.1 hv]; exact hxn)
      (by intro v hv; rw [Finset.mem_singleton.1 hv])
      hm
    refine ⟨A', by simp at h2; omega, h3, h4, fun u hu v hv => ?_⟩
    exact (cvv_rtg_symm (h5 u hu)).trans (h5 v hv)

/-! ## The STEINER TREE verifier: completeness -/

theorem cvv_good_mem (F : Finset (ℕ × ℕ)) : ∀ (Ls A : List ℕ), Pnp.Karp.Steiner.stv_Good F Ls A →
    ∀ v ∈ Ls, ∃ u, Pnp.Karp.Steiner.adjF F v u
  | [], _, _ => by simp
  | v :: Ls, A, hG => by
    obtain ⟨⟨u, _, hu⟩, hG⟩ := hG
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨u, hu⟩
    · exact cvv_good_mem F Ls _ hG x hx

theorem cvv_rest_complete (rows : List (List SatSym)) (c : ℕ) (C : Finset ℕ)
    (t0 : ℕ) (ht0 : t0 ∈ C) (hC : ∀ v ∈ C, v < rows.length) (hcard : C.card ≤ c + 1)
    (hconn : ∀ v ∈ C, Relation.ReflTransGen (cvv_G rows C) t0 v) :
    ∃ L : Str, L.length ≤ 1 + rows.length * (rows.length + 1) ∧ rows.length < L.length ∧
      ∀ P : Str, (∀ t < rows.length, P.getD t false = true → t ∈ C) →
        Pnp.Karp.Steiner.stv_restF rows rows.length P c L = true := by
  classical
  set n := rows.length
  let F : Finset (ℕ × ℕ) := (C ×ˢ C).filter fun e => Pnp.Karp.Steiner.IsEdge rows e
  have hF : ∀ e ∈ F, Pnp.Karp.Steiner.IsEdge rows e := fun e he => (Finset.mem_filter.1 he).2
  have hFC : ∀ e ∈ F, e.1 ∈ C ∧ e.2 ∈ C := fun e he =>
    Finset.mem_product.1 (Finset.mem_filter.1 he).1
  obtain ⟨Ls, hG, hnd, hlt, hcl⟩ := Pnp.Karp.Steiner.stv_exists rows F hF t0 (hC t0 ht0)
  have hreach : ∀ x, Relation.ReflTransGen (Pnp.Karp.Steiner.adjF F) t0 x → x ∈ Ls ++ [t0] := by
    intro x h
    induction h with
    | refl => simp
    | tail _ hbc ih => exact hcl _ ih _ hbc
  have hCL : ∀ v ∈ C, v ∈ Ls ++ [t0] := by
    intro v hv
    refine hreach v ((hconn v hv).mono fun a b h => ?_)
    obtain ⟨⟨hab, he⟩, ha, hb⟩ := h
    rcases he with he | he
    · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩,
        hC a ha, hC b hb, hab, he⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hb, ha⟩,
        hC b hb, hC a ha, fun e => hab e.symm, he⟩)
  have hLC : ∀ v ∈ Ls ++ [t0], v ∈ C := by
    intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · obtain ⟨u, hu⟩ := cvv_good_mem F Ls [t0] hG v hv
      rcases hu with hu | hu
      · exact (hFC _ hu).1
      · exact (hFC _ hu).2
    · rw [List.mem_singleton.1 hv]; exact ht0
  have hlen : Ls.length + 1 ≤ C.card := by
    have h1 : (Ls ++ [t0]).toFinset ⊆ C := fun v hv => hLC v (List.mem_toFinset.1 hv)
    have h2 := Finset.card_le_card h1
    rw [List.toFinset_card_of_nodup hnd] at h2
    simpa using h2
  have hCn : C.card ≤ n := by
    calc C.card ≤ (Finset.range n).card :=
          Finset.card_le_card fun v hv => Finset.mem_range.2 (hC v hv)
      _ = n := Finset.card_range n
  refine ⟨true :: (Pnp.Karp.Steiner.stv_blk n t0 ++ Pnp.Karp.Steiner.stv_enc n Ls), ?_, ?_, ?_⟩
  · simp only [List.length_cons, List.length_append, Pnp.Karp.Steiner.stv_length_blk,
      Pnp.Karp.Steiner.stv_length_enc]
    have : (Ls.length + 1) * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  · simp only [List.length_cons, List.length_append, Pnp.Karp.Steiner.stv_length_blk,
      Pnp.Karp.Steiner.stv_length_enc]
    omega
  · intro P hP
    have htk : Pnp.Karp.Ham.hv_tk n (Pnp.Karp.Steiner.stv_blk n t0 ++
        Pnp.Karp.Steiner.stv_enc n Ls) = Pnp.Karp.Steiner.stv_blk n t0 := by
      have := Pnp.Karp.Steiner.stv_tk_append (Pnp.Karp.Steiner.stv_blk n t0)
        (Pnp.Karp.Steiner.stv_enc n Ls)
      rwa [Pnp.Karp.Steiner.stv_length_blk] at this
    have hdr : (Pnp.Karp.Steiner.stv_blk n t0 ++ Pnp.Karp.Steiner.stv_enc n Ls).drop n =
        Pnp.Karp.Steiner.stv_enc n Ls := by
      have := List.drop_left (l₁ := Pnp.Karp.Steiner.stv_blk n t0)
        (l₂ := Pnp.Karp.Steiner.stv_enc n Ls)
      rwa [Pnp.Karp.Steiner.stv_length_blk] at this
    simp only [Pnp.Karp.Steiner.stv_restF, htk, hdr, ← Pnp.Karp.Steiner.stv_Sv_nil,
      Pnp.Karp.Steiner.stv_orV_blk, Bool.and_eq_true]
    refine ⟨Pnp.Karp.Steiner.stv_permOk_blk n t0 [] (hC t0 ht0) (by simp), ?_⟩
    exact Pnp.Karp.Steiner.stv_main_ok rows F hF P Ls [t0] c hG hnd hlt (by omega)
      (fun t ht hPt => hCL t (hP t ht hPt))

end Pnp.Karp.ConnVC
