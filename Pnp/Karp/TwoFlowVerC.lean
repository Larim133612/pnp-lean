import Pnp.Karp.TwoFlowVerB

/-!
# DIRECTED TWO-COMMODITY INTEGRAL FLOW ∈ NP: the preprocessing loops

* `tcv_rdM k`: read a row into the marker `true^|r| ++ [false]` on stack `k` (halt `false` if
  there is no row left); `gpv_rd k [true]`: read a row into a unary counter;
* `tcv_cntL`: count the rows of the code on stack `19` (`N := true^n`);
* `tcv_aL`: the arc bits: for each row `r` of the matrix the first `n` bits
  `tcv_pb n r` (`r_x = pos`, missing entries `zero`), pushed onto stack `19`;
* `tcv_fin`: the final check (a sink `t ≥ n` needs `R = 0`).
-/

namespace Pnp.Karp.TwoFlow

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.GraphPart Classical

/-! ## Reading the terminal rows -/

def tcv_rdM (k : ℕ) : Cmd := .seq (.push k false) (gpv_rd k [true])

theorem tcv_ex_rdM (k : ℕ) (hk3 : k ≠ 3) (hk2 : k ≠ 2) (s : TS) (r : List SatSym)
    (t : List (List SatSym)) (hs : sep ∉ r) (h : s.Q = enc (r :: t)) (hk : s.st k = []) :
    ExecLe (tcv_rdM k) s.st
      (.norm (update (update (update s.st 3 (enc t)) 2
        ((r.flatMap ic ++ [false, false]).reverse ++ s.G)) k
        (List.replicate r.length true ++ [false])))
      (6 * r.length + 8) := by
  have h1 := gpv_ex_rd k [true] hk3 hk2 r t (update s.st k [false]) hs
    (by rw [update_of_ne (Ne.symm hk3)]; exact h)
  have hp := ExecLe.push k false s.st
  rw [hk] at hp
  refine (hp.seq_norm h1).cast ?_ (by simp; omega)
  congr 1; funext j
  simp only [update_apply, List.flatten_replicate_singleton, tcv_s2]
  split_ifs <;> simp_all

theorem tcv_ex_rdM_nil (k : ℕ) (hk3 : k ≠ 3) (s : TS) (h : s.Q = []) :
    ExecLe (tcv_rdM k) s.st (.halt false) 3 :=
  ((ExecLe.push k false s.st).seq_norm (gpv_ex_rd_nil k [true] _ (by
    rw [update_of_ne (Ne.symm hk3)]; exact h))).cast rfl le_rfl


/-! ## Counting the rows -/

/-- Pop a bit of `k` and push it back, then run `c` (stop on an empty `k`). -/
theorem tcv_ex_peekB (k : ℕ) (c : Cmd) (σ : ℕ → Str) (x : Bool) (L : Str) (h : σ k = x :: L)
    {r : Res} {T : ℕ} (hc : ExecLe c σ r T) :
    ExecLe (.pop k .brk (.seq (.push k false) c) (.seq (.push k true) c)) σ r (T + 2) := by
  refine ExecLe.pop_cons h ?_
  have e : update (update σ k L) k (x :: (update σ k L) k) = σ := by
    rw [update_idem, update_self, ← h, update_eq_self]
  cases x
  · exact ((ExecLe.push k false _).seq_norm (gpv_cast_st hc e)).cast rfl (by omega)
  · exact ((ExecLe.push k true _).seq_norm (gpv_cast_st hc e)).cast rfl (by omega)

def tcv_cB : Cmd := .seq (gpv_rowL 19 2 (pushList 12 [])) (.push 10 true)

def tcv_cntL : Cmd :=
  .loop (.pop 19 .brk (.seq (.push 19 false) tcv_cB) (.seq (.push 19 true) tcv_cB))

theorem tcv_ex_cntL : ∀ (rows : List (List SatSym)) (s : TS), (∀ r ∈ rows, sep ∉ r) →
    s.Ac = enc rows →
    ExecLe tcv_cntL s.st
      (.norm { s with Ac := [], G := (enc rows).reverse ++ s.G,
                      N := List.replicate rows.length true ++ s.N }.st)
      (5 * (rows.map List.length).sum + 8 * rows.length + 2)
  | [], s, _, h => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using h) (ExecLe.brk _))).cast ?_
      (by simp)
    congr 1; cases s; simp_all
  | r :: t, s, hs, h => by
    obtain ⟨x, L, hxl⟩ := gpv_enc_cons_ne r t
    have h1 := gpv_ex_rowP 19 2 12 [] (by decide) (by decide) (by decide) r (enc t) s.st
      (hs r (by simp)) (by rw [tcv_s19, h, enc_cons])
    simp only [tcv_u19, tcv_u2, tcv_u12, tcv_s2, tcv_s12, List.flatten_replicate_nil,
      List.nil_append] at h1
    have h2 := ExecLe.push 10 true
      { s with Ac := enc t, G := (r.flatMap ic ++ [false, false]).reverse ++ s.G, Nd := s.Nd }.st
    rw [tcv_u10] at h2
    have hb := tcv_ex_peekB 19 tcv_cB s.st x L (by rw [tcv_s19, h, hxl]) (h1.seq_norm h2)
    have ih := tcv_ex_cntL t
      { s with Ac := enc t, G := (r.flatMap ic ++ [false, false]).reverse ++ s.G, Nd := s.Nd,
               N := true :: s.N } (fun r hr => hs r (by simp [hr])) rfl
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    congr 1
    simp [enc_cons, List.replicate_succ']

/-! ## The arc bits -/

/-- The first `k` arc bits of the row `r`. -/
def tcv_pb : ℕ → List SatSym → Str
  | 0, _ => []
  | k + 1, r => decide (r.headD zero = pos) :: tcv_pb k r.tail

/-- One symbol of the row on stack `3`: emit its bit onto `19` (at the end of the row, put the
separator back and emit `false`). -/
def tcv_pS : Cmd :=
  .pop 3 (.push 19 false)
    (.pop 3 (.push 19 false) (.seq (.push 3 false) (.seq (.push 3 false) (.push 19 false)))
      (.push 19 false))
    (.pop 3 (.push 19 false) (.push 19 true) (.push 19 false))

theorem tcv_ex_pS (s : TS) (r : List SatSym) (rest : Str) (hs : sep ∉ r)
    (h : s.Q = r.flatMap ic ++ false :: false :: rest) :
    ExecLe tcv_pS s.st
      (.norm { s with Q := r.tail.flatMap ic ++ false :: false :: rest,
                      Ac := decide (r.headD zero = pos) :: s.Ac }.st) 5 := by
  rcases r with _ | ⟨x, r⟩
  · simp only [List.flatMap_nil, List.nil_append] at h
    refine ExecLe.pop_cons (b := false) (by simpa using h) ?_
    refine ExecLe.pop_cons (b := false) (s := rest) (by simp) ?_
    simp only [Bool.false_eq_true, if_false, tcv_u3]
    refine ((ExecLe.push 3 false _).seq_norm ((ExecLe.push 3 false _).seq_norm
      (ExecLe.push 19 false _))).cast ?_ (by omega)
    simp only [tcv_u3, tcv_u19, tcv_s3, tcv_s19]
    rfl
  · have hx : x ≠ sep := fun e => hs (e ▸ List.mem_cons_self ..)
    simp only [List.flatMap_cons, List.append_assoc] at h
    cases x with
    | sep => exact absurd rfl hx
    | zero =>
      refine ExecLe.pop_cons (b := false) (by simpa [ic] using h) ?_
      refine ExecLe.pop_cons (b := true) (s := r.flatMap ic ++ false :: false :: rest) (by simp) ?_
      refine (ExecLe.push 19 false _).cast ?_ (by omega)
      simp only [tcv_u3, tcv_u19, tcv_s19]
      rfl
    | pos =>
      refine ExecLe.pop_cons (b := true) (by simpa [ic] using h) ?_
      refine ExecLe.pop_cons (b := false) (s := r.flatMap ic ++ false :: false :: rest) (by simp) ?_
      refine (ExecLe.push 19 true _).cast ?_ (by omega)
      simp only [tcv_u3, tcv_u19, tcv_s19]
      rfl
    | neg =>
      refine ExecLe.pop_cons (b := true) (by simpa [ic] using h) ?_
      refine ExecLe.pop_cons (b := true) (s := r.flatMap ic ++ false :: false :: rest) (by simp) ?_
      refine (ExecLe.push 19 false _).cast ?_ (by omega)
      simp only [tcv_u3, tcv_u19, tcv_s19]
      rfl


def tcv_padL : Cmd := .loop (.pop 12 .brk tcv_pS tcv_pS)

theorem tcv_ex_padL (rest : Str) : ∀ (k : ℕ) (r : List SatSym) (s : TS), sep ∉ r →
    s.Q = r.flatMap ic ++ false :: false :: rest → s.Nd.length = k →
    ExecLe tcv_padL s.st
      (.norm { s with Nd := [], Q := (r.drop k).flatMap ic ++ false :: false :: rest,
                      Ac := (tcv_pb k r).reverse ++ s.Ac }.st) (6 * k + 2)
  | 0, r, s, _, h, hk => by
    have h0 : s.Nd = [] := List.eq_nil_of_length_eq_zero hk
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using h0) (ExecLe.brk _))).cast ?_
      (by omega)
    congr 1; cases s; simp_all [tcv_pb]
  | k + 1, r, s, hs, h, hk => by
    obtain ⟨x0, l, hx⟩ := List.exists_cons_of_length_eq_add_one hk
    have hp := tcv_ex_pS { s with Nd := l } r rest hs h
    have hb : ExecLe (.pop 12 .brk tcv_pS tcv_pS) s.st
        (.norm { s with Nd := l, Q := r.tail.flatMap ic ++ false :: false :: rest,
                        Ac := decide (r.headD zero = pos) :: s.Ac }.st) 6 :=
      ExecLe.pop_same (b := x0) (s := l) (by simpa using hx) (by rw [tcv_u12]; exact hp)
    have ih := tcv_ex_padL rest k r.tail
      { s with Nd := l, Q := r.tail.flatMap ic ++ false :: false :: rest,
               Ac := decide (r.headD zero = pos) :: s.Ac }
      (fun e => hs (List.mem_of_mem_tail e)) rfl (by simpa [hx] using hk)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by omega)
    congr 1
    rw [gpv_drop_succ r k]
    simp [tcv_pb]

def tcv_aB : Cmd := .seq (copyVia 10 12 1) (.seq tcv_padL (gpv_rowL 3 2 (pushList 12 [])))

def tcv_aL : Cmd :=
  .loop (.pop 3 .brk (.seq (.push 3 false) tcv_aB) (.seq (.push 3 true) tcv_aB))

/-- The junk left by the arc loop. -/
def tcv_jk (n : ℕ) : List (List SatSym) → Str
  | [] => []
  | r :: t => tcv_jk n t ++ ((r.drop n).flatMap ic ++ [false, false]).reverse

theorem tcv_jk_length (n : ℕ) : ∀ rows : List (List SatSym),
    (tcv_jk n rows).length ≤ (enc rows).length
  | [] => by simp [tcv_jk]
  | r :: t => by
    have := tcv_jk_length n t
    have h2 : ((r.drop n).flatMap ic).length ≤ (r.flatMap ic).length := by
      rw [length_flatMap_ic, length_flatMap_ic]; simp
    simp only [tcv_jk, enc_cons, List.length_append, List.length_reverse, List.length_cons,
      List.length_nil]
    omega

theorem tcv_ex_aL (n : ℕ) : ∀ (rows : List (List SatSym)) (s : TS), (∀ r ∈ rows, sep ∉ r) →
    s.Q = enc rows → s.Nd = [] → s.N = List.replicate n true →
    ExecLe tcv_aL s.st
      (.norm { s with Q := [], Ac := (rows.flatMap (tcv_pb n)).reverse ++ s.Ac,
                      G := tcv_jk n rows ++ s.G }.st)
      (rows.length * (11 * n + 15) + 5 * (rows.map List.length).sum + 2)
  | [], s, _, h, _, _ => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using h) (ExecLe.brk _))).cast ?_
      (by simp)
    congr 1; cases s; simp_all [tcv_jk]
  | r :: t, s, hs, h, hNd, hN => by
    obtain ⟨x, L, hxl⟩ := gpv_enc_cons_ne r t
    have hr : sep ∉ r := hs r (by simp)
    have c1 := tcv_ex_cv0 (a := 10) (b := 12) (by decide) (by decide) (by decide) s s.N rfl
      (by simpa using hNd)
    rw [tcv_u12] at c1
    have hp := tcv_ex_padL (enc t) n r { s with Nd := s.N } hr (by rw [h, enc_cons])
      (by simp [hN])
    have hw := gpv_ex_rowP 3 2 12 [] (by decide) (by decide) (by decide) (r.drop n) (enc t)
      { s with Nd := [], Q := (r.drop n).flatMap ic ++ false :: false :: enc t,
               Ac := (tcv_pb n r).reverse ++ s.Ac }.st
      (fun e => hr (List.mem_of_mem_drop e)) rfl
    simp only [tcv_u3, tcv_u2, tcv_u12, tcv_s2, tcv_s12, List.flatten_replicate_nil,
      List.nil_append] at hw
    have hb := tcv_ex_peekB 3 tcv_aB s.st x L (by rw [tcv_s3, h, hxl])
      (c1.seq_norm (hp.seq_norm hw))
    have ih := tcv_ex_aL n t
      { s with Nd := [], Q := enc t, Ac := (tcv_pb n r).reverse ++ s.Ac,
               G := ((r.drop n).flatMap ic ++ [false, false]).reverse ++ s.G }
      (fun r hr => hs r (by simp [hr])) rfl rfl hN
    refine (ExecLe.loop_norm hb ih).cast ?_ ?_
    · congr 1
      simp [tcv_jk, hNd]
    · have : (r.drop n).length ≤ r.length := by simp
      simp only [List.length_cons, List.map_cons, List.sum_cons, hN, List.length_replicate,
        List.length_nil]
      nlinarith

/-! ## The final check -/

def tcv_fB (r : ℕ) : Cmd := .pop r .skip (.halt false) (.halt false)

def tcv_fin : Cmd :=
  .seq (.pop 5 .skip (tcv_fB 8) (tcv_fB 8)) (.seq (.pop 7 .skip (tcv_fB 9) (tcv_fB 9)) (.halt true))

theorem tcv_ex_fB {r : ℕ} (σ : ℕ → Str) :
    (σ r = [] → ExecLe (tcv_fB r) σ (.norm σ) 2) ∧
    (σ r ≠ [] → ExecLe (tcv_fB r) σ (.halt false) 2) := by
  constructor
  · intro h; exact ExecLe.pop_nil h (ExecLe.skip _)
  · intro h
    obtain ⟨b, l, hb⟩ := List.exists_cons_of_ne_nil h
    exact ExecLe.pop_same hb (ExecLe.halt false _)

theorem tcv_ex_fin (s : TS) :
    ExecLe tcv_fin s.st
      (.halt (decide ((s.T1 = [] ∨ s.R1 = []) ∧ (s.T2 = [] ∨ s.R2 = [])))) 7 := by
  have part : ∀ (t r : ℕ) (σ : ℕ → Str) (hr : r ≠ t),
      (σ t = [] ∨ σ r = [] → ExecLe (.pop t .skip (tcv_fB r) (tcv_fB r)) σ (.norm (update σ t (σ t).tail)) 3) ∧
      (¬ (σ t = [] ∨ σ r = []) → ExecLe (.pop t .skip (tcv_fB r) (tcv_fB r)) σ (.halt false) 3) := by
    intro t r σ hr
    rcases ht : σ t with _ | ⟨b, l⟩
    · refine ⟨fun _ => ?_, fun h => absurd (Or.inl rfl) h⟩
      exact (ExecLe.pop_nil ht (ExecLe.skip _)).cast (by rw [List.tail_nil, ← ht, update_eq_self]) (by omega)
    · have e : (update σ t l) r = σ r := update_of_ne hr _ _
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hr0 : σ r = [] := by simpa using h
        exact (ExecLe.pop_same ht ((tcv_ex_fB (update σ t l)).1 (by rw [e, hr0]))).cast rfl (by omega)
      · have hr0 : σ r ≠ [] := fun e' => h (Or.inr e')
        exact (ExecLe.pop_same ht ((tcv_ex_fB (update σ t l)).2 (by rw [e]; exact hr0))).cast rfl (by omega)
  unfold tcv_fin
  have p1 := part 5 8 s.st (by decide)
  have p2 := part 7 9 { s with T1 := s.T1.tail }.st (by decide)
  simp only [tcv_s5, tcv_s8, tcv_u5, tcv_s7, tcv_s9, tcv_u7] at p1 p2
  by_cases h1 : s.T1 = [] ∨ s.R1 = []
  · by_cases h2 : s.T2 = [] ∨ s.R2 = []
    · exact ((p1.1 h1).seq_norm ((p2.1 h2).seq_norm (ExecLe.halt true _))).cast (by simp [h1, h2]) (by omega)
    · exact ((p1.1 h1).seq_norm (ExecLe.seq_halt (p2.2 h2))).cast (by simp [h2]) (by omega)
  · exact (ExecLe.seq_halt (p1.2 h1)).cast (by simp [h1]) (by omega)

end Pnp.Karp.TwoFlow
