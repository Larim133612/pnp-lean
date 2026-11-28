import Pnp.Karp.SetSplit
import Pnp.Karp.NAENP

/-!
# SET SPLITTING is in NP (official definition)

Write `nz` for the symbol map `neg ↦ zero` (other symbols fixed).  A row `c` is split by `χ`
iff `c.map nz` is NAE-satisfied by `χ` (its members are exactly the `pos` literals of
`c.map nz`).  The checking relation is therefore
`ssv_R w y := SatRel (w.map nz) y ∧ SatRel ((w.map nz).map swp) y` (the certificate `y` lists
`χ` on the positions `< |w|`).

The verifier is the NAE-3SAT verifier without the `Is3` check (`chkLoop`), with a loop body
`ssv_body` that treats `neg` like `zero`.
-/

namespace Pnp.Karp.SetSplit

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.ThreeSAT
  Pnp.Karp.NAE

/-! ## The language side -/

/-- Forget negative literals. -/
def nz : SatSym → SatSym
  | neg => zero
  | s => s

theorem ssv_clausesAux_map : ∀ (w cur : List SatSym),
    clausesAux (w.map nz) (cur.map nz) = (clausesAux w cur).map (List.map nz)
  | [], _ => rfl
  | sep :: w, cur => by
    have := ssv_clausesAux_map w []
    simp only [List.map_cons, nz, clausesAux, List.map_reverse, List.map_nil] at this ⊢
    rw [this]
  | zero :: w, cur => by
    have := ssv_clausesAux_map w (zero :: cur)
    simpa [clausesAux, nz] using this
  | pos :: w, cur => by
    have := ssv_clausesAux_map w (pos :: cur)
    simpa [clausesAux, nz] using this
  | neg :: w, cur => by
    have := ssv_clausesAux_map w (neg :: cur)
    simpa [clausesAux, nz] using this

theorem ssv_clauses_map (w : List SatSym) :
    clauses (w.map nz) = (clauses w).map (List.map nz) := by
  have := ssv_clausesAux_map w []
  simpa [clauses] using this

theorem ssv_getD_map (c : List SatSym) (j : ℕ) :
    (c.map nz).getD j zero = nz (c.getD j zero) := by
  rw [show (zero : SatSym) = nz zero from rfl, List.getD_map]; rfl

theorem ssv_getD_pos {c : List SatSym} {e : ℕ} (h : c.getD e zero = pos) : e < c.length := by
  by_contra hc
  rw [List.getD_eq_default _ _ (by omega)] at h
  exact SatSym.noConfusion h

theorem ssv_nae_iff (a : ℕ → Bool) (c : List SatSym) : NAESat a (c.map nz) ↔ Split a c := by
  unfold NAESat ClauseSat Split
  simp only [List.length_map, ssv_getD_map]
  constructor
  · rintro ⟨⟨j, hj, h1⟩, ⟨k, hk, h2⟩⟩
    refine ⟨⟨j, ?_⟩, ⟨k, ?_⟩⟩
    · cases hs : c.getD j zero <;> simp_all [nz, litTrue]
    · cases hs : c.getD k zero <;> simp_all [nz, litTrue]
  · rintro ⟨⟨j, hj, h1⟩, ⟨k, hk, h2⟩⟩
    refine ⟨⟨j, ssv_getD_pos hj, ?_⟩, ⟨k, ssv_getD_pos hk, ?_⟩⟩
    · rw [hj]; simpa [nz, litTrue] using h1
    · rw [hk]; simpa [nz, litTrue] using h2

theorem ssv_lang_nae (w : List SatSym) :
    SSLang w ↔ ∃ a : ℕ → Bool, ∀ c ∈ clauses (w.map nz), NAESat a c := by
  unfold SSLang
  simp only [ssv_clauses_map, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, ssv_nae_iff]

/-- The checking relation of SET SPLITTING. -/
def ssv_R (w : List SatSym) (y : List Bool) : Prop :=
  SatRel (w.map nz) y ∧ SatRel ((w.map nz).map swp) y

theorem ssv_lang_iff (w : List SatSym) :
    SSLang w ↔ ∃ y : List Bool, y.length ≤ w.length ∧ ssv_R w y := by
  rw [ssv_lang_nae]
  unfold ssv_R SatRel
  constructor
  · rintro ⟨a, ha⟩
    rw [nav_nae_iff_eval] at ha
    refine ⟨(List.range w.length).map a, by simp, ?_, ?_⟩
    · rw [← ha.1]
      refine evalF_congr _ 0 false (fun i hi => ?_)
      simp only [zero_add, List.length_map] at hi
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    · rw [← ha.2]
      refine evalF_congr _ 0 false (fun i hi => ?_)
      simp only [zero_add, List.length_map] at hi
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  · rintro ⟨y, -, h1, h2⟩
    exact ⟨_, (nav_nae_iff_eval _ _).2 ⟨h1, h2⟩⟩

/-! ## The evaluation loop -/

/-- Loop body: as `nav_bodyN`, but the code of `neg` is handled like that of `zero`. -/
def ssv_body : Cmd :=
  .pop 3 (.halt true)
    (.pop 3 (.halt true)
      (.pop 4 (.halt false) (.halt false) (.pop 9 (.halt false) (.halt false) (move 5 0)))
      (.pop 0 .skip (.push 5 false) (.push 5 true)))
    (.pop 3 (.halt true)
      (.pop 0 nav_setG (.seq (.push 5 false) nav_setG) (.seq (.push 5 true) setF))
      (.pop 0 .skip (.push 5 false) (.push 5 true)))

/-- Evaluate the row word on stack `3`. -/
def ssv_phase : Cmd := .loop ssv_body

theorem ssv_loop {σ σ' : ℕ → Str} {r : Res} {T₁ T₂ T : ℕ} (hb : ExecLe ssv_body σ (.norm σ') T₁)
    (ih : ExecLe ssv_phase σ' r T₂) (hT : T₁ + T₂ ≤ T) : ExecLe ssv_phase σ r T :=
  (ExecLe.loop_norm hb ih).cast rfl hT

theorem ssv_exec_phase (N : ℕ) : ∀ (w : List SatSym) (σ : ℕ → Str) (Y U : Str) (F G : Bool),
    σ 3 = w.flatMap ic → σ 0 = Y → σ 5 = U → σ 4 = CookLevin.fl F → σ 9 = CookLevin.fl G →
    U.length + Y.length ≤ N →
    ExecLe ssv_phase σ (.halt (nav_runN (w.map nz) Y U F G)) (w.length * (2 * N + 8) + 2)
  | [], σ, Y, U, F, G, h3, _, _, _, _, _ =>
    (ExecLe.loop_halt (ExecLe.pop_nil h3 (ExecLe.halt true σ))).cast (by simp [nav_runN])
      (by simp)
  | sep :: w, σ, Y, U, F, G, h3, h0, h5, h4, h9, hN => by
    have h3' : σ 3 = false :: false :: w.flatMap ic := by simp [h3, ic]
    cases F
    · have hb : ExecLe ssv_body σ (.halt false) (1 + 1 + 1 + 1) :=
        ExecLe.pop_cons (b := false) h3' (ExecLe.pop_cons (b := false) (s := w.flatMap ic)
          (by simp) (ExecLe.pop_nil (by simpa [CookLevin.fl] using h4) (ExecLe.halt false _)))
      exact (ExecLe.loop_halt hb).cast (by simp [nav_runN, nz]) (by simp; nlinarith)
    cases G
    · have hb : ExecLe ssv_body σ (.halt false) (1 + 1 + 1 + 1 + 1) :=
        ExecLe.pop_cons (b := false) h3' (ExecLe.pop_cons (b := false) (s := w.flatMap ic)
          (by simp) (ExecLe.pop_cons (b := true) (s := []) (by simpa [CookLevin.fl] using h4)
            (ExecLe.pop_nil (by simpa [CookLevin.fl] using h9) (ExecLe.halt false _))))
      exact (ExecLe.loop_halt hb).cast (by simp [nav_runN, nz]) (by simp; nlinarith)
    · let σ' := update (update (update (update (update σ 3 (w.flatMap ic)) 4 []) 9 []) 5 [])
        0 (U.reverse ++ Y)
      have hb : ExecLe ssv_body σ (.norm σ') (2 * U.length + 2 + 1 + 1 + 1 + 1) :=
        ExecLe.pop_cons (b := false) h3' (ExecLe.pop_cons (b := false) (s := w.flatMap ic)
          (by simp) (ExecLe.pop_cons (b := true) (s := []) (by simpa [CookLevin.fl] using h4)
            (ExecLe.pop_cons (b := true) (s := []) (by simpa [CookLevin.fl] using h9)
            ((ExecLe.of (exec_move (a := 5) (b := 0) (by decide) U _ (by simp [h5]))).cast
              (by simp only [σ']; ueq) le_rfl))))
      have ih := ssv_exec_phase N w σ' (U.reverse ++ Y) [] false false (by simp [σ'])
        (by simp [σ']) (by simp [σ']) (by simp [σ', CookLevin.fl]) (by simp [σ', CookLevin.fl]) (by simp; omega)
      exact ssv_loop hb (ih.cast (by simp [nav_runN, nz]) le_rfl) (by simp; nlinarith)
  | zero :: w, σ, Y, U, F, G, h3, h0, h5, h4, h9, hN => by
    have h3' : σ 3 = false :: true :: w.flatMap ic := by simp [h3, ic]
    cases Y with
    | nil =>
      let σ' := update σ 3 (w.flatMap ic)
      have hb : ExecLe ssv_body σ (.norm σ') (1 + 1 + 1 + 1) :=
        ExecLe.pop_cons (b := false) h3' (ExecLe.pop_cons (b := true) (s := w.flatMap ic)
          (by simp) (ExecLe.pop_nil (by simp [h0])
            ((ExecLe.skip _).cast (by simp only [σ']; ueq) le_rfl)))
      have ih := ssv_exec_phase N w σ' [] U F G (by simp [σ']) (by simp [σ', h0])
        (by simp [σ', h5]) (by simp [σ', h4]) (by simp [σ', h9]) (by simpa using hN)
      exact ssv_loop hb (ih.cast (by simp [nav_runN, nz]) le_rfl) (by simp; nlinarith)
    | cons b Y =>
      let σ' := update (update (update σ 3 (w.flatMap ic)) 0 Y) 5 (b :: U)
      have hb : ExecLe ssv_body σ (.norm σ') (1 + 1 + 1 + 1) := by
        refine ExecLe.pop_cons (b := false) h3' (ExecLe.pop_cons (b := true) (s := w.flatMap ic)
          (by simp) (ExecLe.pop_cons (b := b) (s := Y) (by simp [h0]) ?_))
        cases b
        · exact (ExecLe.push 5 false _).cast (by simp only [σ']; ueq) le_rfl
        · exact (ExecLe.push 5 true _).cast (by simp only [σ']; ueq) le_rfl
      have ih := ssv_exec_phase N w σ' Y (b :: U) F G (by simp [σ'])
        (by simp [σ']) (by simp [σ'])
        (by simp [σ', h4]) (by simp [σ', h9]) (by simp at hN ⊢; omega)
      exact ssv_loop hb (ih.cast (by simp [nav_runN, nz]) le_rfl) (by simp; nlinarith)
  | pos :: w, σ, Y, U, F, G, h3, h0, h5, h4, h9, hN => by
    have h3' : σ 3 = true :: false :: w.flatMap ic := by simp [h3, ic]
    cases Y with
    | nil =>
      let σ' := update (update σ 3 (w.flatMap ic)) 9 [true]
      have hb : ExecLe ssv_body σ (.norm σ') (2 + 1 + 1 + 1) :=
        ExecLe.pop_cons (b := true) h3' (ExecLe.pop_cons (b := false) (s := w.flatMap ic)
          (by simp) (ExecLe.pop_nil (by simp [h0])
            ((nav_exec_setG G _ (by simp [h9])).cast
              (by simp only [σ']; ueq) le_rfl)))
      have ih := ssv_exec_phase N w σ' [] U F true (by simp [σ']) (by simp [σ', h0])
        (by simp [σ', h5]) (by simp [σ', h4]) (by simp [σ', CookLevin.fl]) (by simpa using hN)
      exact ssv_loop hb (ih.cast (by simp [nav_runN, nz]) le_rfl) (by simp; nlinarith)
    | cons b Y =>
      cases b
      · let σ' := update (update (update (update σ 3 (w.flatMap ic)) 0 Y) 5 (false :: U)) 9
          [true]
        have hb : ExecLe ssv_body σ (.norm σ') (1 + 2 + 1 + 1 + 1) :=
          ExecLe.pop_cons (b := true) h3' (ExecLe.pop_cons (b := false) (s := w.flatMap ic)
            (by simp) (ExecLe.pop_cons (b := false) (s := Y) (by simp [h0])
              ((ExecLe.seq_norm (ExecLe.push 5 false _)
                (nav_exec_setG G _ (by simp [h9]))).cast
                  (by simp only [σ']; ueq) le_rfl)))
        have ih := ssv_exec_phase N w σ' Y (false :: U) F true (by simp [σ'])
          (by simp [σ']) (by simp [σ'])
          (by simp [σ', h4]) (by simp [σ', CookLevin.fl]) (by simp at hN ⊢; omega)
        exact ssv_loop hb (ih.cast (by simp [nav_runN, nz]) le_rfl) (by simp; nlinarith)
      · let σ' := update (update (update (update σ 3 (w.flatMap ic)) 0 Y) 5 (true :: U)) 4
          [true]
        have hb : ExecLe ssv_body σ (.norm σ') (1 + 2 + 1 + 1 + 1) :=
          ExecLe.pop_cons (b := true) h3' (ExecLe.pop_cons (b := false) (s := w.flatMap ic)
            (by simp) (ExecLe.pop_cons (b := true) (s := Y) (by simp [h0])
              ((ExecLe.seq_norm (ExecLe.push 5 true _)
                (exec_setF F _ (by simp [h4]))).cast
                  (by simp only [σ']; ueq) le_rfl)))
        have ih := ssv_exec_phase N w σ' Y (true :: U) true G (by simp [σ'])
          (by simp [σ']) (by simp [σ'])
          (by simp [σ', CookLevin.fl]) (by simp [σ', h9]) (by simp at hN ⊢; omega)
        exact ssv_loop hb (ih.cast (by simp [nav_runN, nz]) le_rfl) (by simp; nlinarith)
  | neg :: w, σ, Y, U, F, G, h3, h0, h5, h4, h9, hN => by
    have h3' : σ 3 = true :: true :: w.flatMap ic := by simp [h3, ic]
    cases Y with
    | nil =>
      let σ' := update σ 3 (w.flatMap ic)
      have hb : ExecLe ssv_body σ (.norm σ') (1 + 1 + 1 + 1) :=
        ExecLe.pop_cons (b := true) h3' (ExecLe.pop_cons (b := true) (s := w.flatMap ic)
          (by simp) (ExecLe.pop_nil (by simp [h0])
            ((ExecLe.skip _).cast (by simp only [σ']; ueq) le_rfl)))
      have ih := ssv_exec_phase N w σ' [] U F G (by simp [σ']) (by simp [σ', h0])
        (by simp [σ', h5]) (by simp [σ', h4]) (by simp [σ', h9]) (by simpa using hN)
      exact ssv_loop hb (ih.cast (by simp [nav_runN, nz]) le_rfl) (by simp; nlinarith)
    | cons b Y =>
      let σ' := update (update (update σ 3 (w.flatMap ic)) 0 Y) 5 (b :: U)
      have hb : ExecLe ssv_body σ (.norm σ') (1 + 1 + 1 + 1) := by
        refine ExecLe.pop_cons (b := true) h3' (ExecLe.pop_cons (b := true) (s := w.flatMap ic)
          (by simp) (ExecLe.pop_cons (b := b) (s := Y) (by simp [h0]) ?_))
        cases b
        · exact (ExecLe.push 5 false _).cast (by simp only [σ']; ueq) le_rfl
        · exact (ExecLe.push 5 true _).cast (by simp only [σ']; ueq) le_rfl
      have ih := ssv_exec_phase N w σ' Y (b :: U) F G (by simp [σ'])
        (by simp [σ']) (by simp [σ'])
        (by simp [σ', h4]) (by simp [σ', h9]) (by simp at hN ⊢; omega)
      exact ssv_loop hb (ih.cast (by simp [nav_runN, nz]) le_rfl) (by simp; nlinarith)

/-! ## The whole verifier -/

/-- The SET SPLITTING verifier program. -/
def ssv_cmd : Cmd := .seq phaseA (.seq (move 2 3) ssv_phase)

theorem ssv_exec_cmd (z : Str) :
    ExecLe ssv_cmd (init [z]).stk
      (.halt (nav_runN ((dec z).1.map nz) (dec z).2 [] false false)) (Tsat z.length) := by
  have hl := dec_length z
  set w := (dec z).1
  set Y := (dec z).2
  have h0 : (init [z]).stk 0 = z := rfl
  have he : ∀ j, j ≠ 0 → (init [z]).stk j = [] := by
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [init]
  have hA := exec_phaseA z (init [z]).stk h0
  set σ₁ := update (update (init [z]).stk 0 Y) 2 ((w.flatMap ic).reverse ++ (init [z]).stk 2)
  have hM := exec_move (a := 2) (b := 3) (by decide) _ σ₁ rfl
  have hC := ssv_exec_phase Y.length w (update (update σ₁ 2 []) 3 ((σ₁ 2).reverse ++ σ₁ 3)) Y []
    false false
    (by simp [σ₁, he 3 (by decide), he 2 (by decide)])
    (by simp [σ₁]) (by simp [σ₁, he 5 (by decide)])
    (by simp [σ₁, he 4 (by decide), CookLevin.fl])
    (by simp [σ₁, he 9 (by decide), CookLevin.fl]) (by simp)
  refine (ExecLe.seq_norm hA (ExecLe.seq_norm (ExecLe.of hM) hC)).cast rfl ?_
  have hw : (w.flatMap ic).length = 2 * w.length := length_flatMap_ic w
  simp only [σ₁, update_self, List.length_append, List.length_reverse, hw, he 2 (by decide),
    List.length_nil, Tsat]
  have : w.length ≤ z.length := by omega
  have : Y.length ≤ z.length := by omega
  nlinarith

/-! ## Transfer to the official class -/

/-- **SET SPLITTING ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem ss_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      SSLang := by
  classical
  have hrun := fun z => ((ssv_exec_cmd z).mono (Tsat_le z.length)).runFor_toProg
  let S : Set Str := {z | runFor ∅ (toProg ssv_cmd) (tb 4 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg ssv_cmd, 4, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) ssv_R := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
    rw [nav_runN_eq, Bool.and_eq_true,
      run_eq y (w.map nz) y [] false 0 (by simp) (by simp) (by simp),
      run_eq y ((w.map nz).map swp) y [] false 0 (by simp) (by simp) (by simp)]
    rfl
  refine ⟨Bool, inferInstance, ssv_R, 1, hR, fun w => ?_⟩
  rw [ssv_lang_iff]
  simp only [Millennium.fin_encoding_string_encode, pow_one]
  exact Iff.rfl

end Pnp.Karp.SetSplit
