import Pnp.Karp.CommonSubVer

/-!
# LARGEST COMMON SUBGRAPH ∈ NP: the verifier program

Program `cs_ver` on the code of `(w, y)`:
1. parse `w` (rows `M`, stack `1`), then parse the certificate `y = u.flatMap ec ++ [ff] ++ y'`
   (the rows of `u`, the pattern `P`, saved on stack `25`; the blocks `y'` on stack `0`);
2. count the first row `kr` (four `true`s per symbol, stack `26`) and the second row `nr`
   (`n`, stack `19`); the remaining rows `rest` are on `M`;
3. run 1: the outer loop with host `rest` (only rows `< n` are reachable), `n` vertices,
   pattern `P`, blocks `y'`;
4. skip `n` rows of `M`, count the rows of `rest.drop n` and check that there are `n`;
5. run 2: the outer loop with host `rest.drop n`, blocks `y'.drop (n * n)`;
6. accept iff `4 |kr| ≤` the number of counted entries (both runs count the same entries).
-/

namespace Pnp.Karp.CommonSub

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubIso

/-! ## Generic helpers -/

/-- Push `m` times `true` on stack `k`. -/
def cs_pk (k : ℕ) : ℕ → Cmd
  | 0 => .skip
  | m + 1 => .seq (.push k true) (cs_pk k m)

theorem cs_ex_pk (k : ℕ) : ∀ (m : ℕ) (σ : ℕ → Str),
    ExecLe (cs_pk k m) σ (.norm (update σ k (List.replicate m true ++ σ k))) (2 * m + 1)
  | 0, σ => (ExecLe.skip σ).cast (by simp) le_rfl
  | m + 1, σ => by
    have ih := cs_ex_pk k m (update σ k (true :: σ k))
    refine ((ExecLe.push k true σ).seq_norm ih).cast ?_ (by omega)
    simp [List.replicate_succ']

def cs_hdB (k m : ℕ) : Cmd :=
  .pop 1 (.halt false) (.pop 1 (.halt false) .brk (cs_pk k m))
    (.pop 1 (.halt false) (cs_pk k m) (cs_pk k m))

/-- Count the symbols of the first row of stack `1` onto `k` (`m` per symbol). -/
def cs_hdL (k m : ℕ) : Cmd := .loop (cs_hdB k m)

theorem cs_ex_hdL (k m : ℕ) (hk : k ≠ 1) (Q : Str) : ∀ (r : List SatSym) (σ : ℕ → Str), sep ∉ r →
    σ 1 = r.flatMap ic ++ false :: false :: Q →
    ExecLe (cs_hdL k m) σ
      (.norm (update (update σ 1 Q) k (List.replicate (m * r.length) true ++ σ k)))
      ((2 * m + 4) * r.length + 3)
  | [], σ, _, h1 => by
    refine (ExecLe.loop_brk (ExecLe.pop_cons (b := false) (s := false :: Q) (by simp [h1])
      (ExecLe.pop_cons (b := false) (s := Q) (by simp) (ExecLe.brk _)))).cast ?_ (by simp)
    congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all
  | x :: r, σ, hr, h1 => by
    have hx : x ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    have hr' : sep ∉ r := fun e => hr (List.mem_cons_of_mem _ e)
    set M1 := r.flatMap ic ++ false :: false :: Q
    set σ1 := update (update σ 1 M1) k (List.replicate m true ++ σ k)
    have ih := cs_ex_hdL k m hk Q r σ1 hr' (by simp [σ1, update_of_ne (Ne.symm hk), M1])
    have hpk : ∀ σ' : ℕ → Str, σ' 1 = M1 → (∀ j, j ≠ 1 → σ' j = σ j) →
        ExecLe (cs_pk k m) σ' (.norm σ1) (2 * m + 1) := by
      intro σ' h1' hj
      refine (cs_ex_pk k m σ').cast ?_ le_rfl
      congr 1; funext j; simp only [σ1, update_apply]
      split_ifs <;> simp_all
    have hb : ExecLe (cs_hdB k m) σ (.norm σ1) (2 * m + 3) := by
      unfold cs_hdB
      cases x with
      | sep => exact absurd rfl hx
      | zero =>
        exact ExecLe.pop_cons (b := false) (s := true :: M1)
          (by simp [h1, ic, M1]) (ExecLe.pop_cons (b := true) (s := M1) (by simp)
            (hpk _ (by simp) (fun j hj => by simp [update_of_ne hj])))
      | pos =>
        exact ExecLe.pop_cons (b := true) (s := false :: M1)
          (by simp [h1, ic, M1]) (ExecLe.pop_cons (b := false) (s := M1) (by simp)
            (hpk _ (by simp) (fun j hj => by simp [update_of_ne hj])))
      | neg =>
        exact ExecLe.pop_cons (b := true) (s := true :: M1)
          (by simp [h1, ic, M1]) (ExecLe.pop_cons (b := true) (s := M1) (by simp)
            (hpk _ (by simp) (fun j hj => by simp [update_of_ne hj])))
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; ring_nf; omega)
    have e : List.replicate (m * r.length) true ++ (List.replicate m true ++ σ k) =
        List.replicate (m * (x :: r).length) true ++ σ k := by
      rw [← List.append_assoc, ← List.replicate_add]; congr 2
    have e2 : σ1 k = List.replicate m true ++ σ k := by simp [σ1]
    rw [e2, e]
    congr 1; funext j; simp only [σ1, update_apply]
    split_ifs <;> simp_all

theorem cs_ex_hdL_nil (k m : ℕ) (σ : ℕ → Str) (h1 : σ 1 = []) :
    ExecLe (cs_hdL k m) σ (.halt false) 2 :=
  ExecLe.loop_halt (ExecLe.pop_nil h1 (ExecLe.halt false _))

def cs_eqB (a b : ℕ) : Cmd :=
  .pop a (.pop b .brk (.halt false) (.halt false)) (.pop b (.halt false) .skip .skip)
    (.pop b (.halt false) .skip .skip)

/-- Check `|σ a| = |σ b|`, emptying both. -/
def cs_eqL (a b : ℕ) : Cmd := .loop (cs_eqB a b)

theorem cs_ex_eqL {a b : ℕ} (hab : a ≠ b) : ∀ (p q : ℕ) (σ : ℕ → Str),
    σ a = List.replicate p true → σ b = List.replicate q true →
    ExecLe (cs_eqL a b) σ (if p = q then .norm (update (update σ a []) b []) else .halt false)
      (3 * p + 3)
  | 0, 0, σ, ha, hb => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil ha (ExecLe.pop_nil hb (ExecLe.brk _)))).cast ?_
      (by omega)
    simp only [if_true]; congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all
  | 0, q + 1, σ, ha, hb =>
    (ExecLe.loop_halt (ExecLe.pop_nil ha (ExecLe.pop_cons (b := true) (s := List.replicate q true)
      (by simp [hb, List.replicate_succ]) (ExecLe.halt false _)))).cast (by simp) (by omega)
  | p + 1, 0, σ, ha, hb =>
    (ExecLe.loop_halt (ExecLe.pop_cons (b := true) (s := List.replicate p true)
      (by simp [ha, List.replicate_succ]) (ExecLe.pop_nil (by simp [update_of_ne (Ne.symm hab), hb])
        (ExecLe.halt false _)))).cast (by simp) (by omega)
  | p + 1, q + 1, σ, ha, hb => by
    set σ1 := update (update σ a (List.replicate p true)) b (List.replicate q true)
    have ih := cs_ex_eqL hab p q σ1 (by simp [σ1, update_of_ne hab])
      (by simp [σ1])
    have hbd : ExecLe (cs_eqB a b) σ (.norm σ1) 3 :=
      ExecLe.pop_cons (b := true) (s := List.replicate p true)
        (by simp [ha, List.replicate_succ]) (ExecLe.pop_cons (b := true) (s := List.replicate q true)
          (by simp [update_of_ne (Ne.symm hab), hb, List.replicate_succ]) (ExecLe.skip _))
    refine (ExecLe.loop_norm hbd ih).cast ?_ (by omega)
    simp only [Nat.add_right_cancel_iff]
    split_ifs
    · congr 1; funext j; simp only [σ1, update_apply]; split_ifs <;> simp_all
    · rfl

def cs_skMB : Cmd := .pop 22 .brk (siv_skR 1) (siv_skR 1)

/-- Skip `|σ 22|` rows of stack `1`. -/
def cs_skM : Cmd := .loop cs_skMB

theorem cs_ex_skM (L : ℕ) : ∀ (m : ℕ) (rs : List (List SatSym)) (σ : ℕ → Str),
    (∀ r ∈ rs, sep ∉ r) → (enc rs).length ≤ L → σ 22 = List.replicate m true →
    σ 1 = enc rs →
    ExecLe cs_skM σ (.norm (update (update σ 22 []) 1 (enc (rs.drop m)))) ((m + 1) * (3 * L + 5))
  | 0, rs, σ, _, _, hK, hM => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hK]) (ExecLe.brk _))).cast ?_ (by omega)
    congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all
  | m + 1, rs, σ, hs, hL, hK, hM => by
    set σ1 := update σ 22 (List.replicate m true)
    have h1 := siv_ex_skR_enc 1 rs hs σ1 (by simp [σ1, hM])
    have ih := cs_ex_skM L m rs.tail (update σ1 1 (enc rs.tail))
      (fun r hr => hs r (List.mem_of_mem_tail hr))
      (le_trans (by simpa using siv_length_enc_drop rs 1) hL) (by simp [σ1]) (by simp)
    refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true) (s := List.replicate m true)
      (by simp [hK, List.replicate_succ]) (by simpa using h1)) ih).cast ?_ ?_
    · congr 1; funext j; simp only [σ1, update_apply, List.drop_tail]
      split_ifs <;> simp_all
    · nlinarith


/-! ## One run of the outer loop -/

def cs_setup : Cmd := .seq hv_initS (.seq (copyVia 19 5 10) (.seq (.push 8 true)
  (.seq (copyVia 25 2 10) (copyVia 0 20 10))))

def cs_run : Cmd := .seq cs_setup cs_outL

def cs_Trun (n Lr LP Lm Ts : ℕ) : ℕ :=
  12 * n + 5 * LP + 5 * Lr + 19 + (n + 1) * (cs_Tob n n Lr LP (cs_Tib n Lm Ts) + 2)

theorem cs_ex_run (G : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ G, sep ∉ r)
    (rs : List (List SatSym)) (hrs : ∀ r ∈ rs, sep ∉ r) (Lr LP : ℕ)
    (R CN KB : Str) (hR : R.length ≤ Lr) (hLP : (enc rs).length ≤ LP) :
    ExecLe cs_run
      (⟨⟨R, enc G, [], [], List.replicate n true, [], [], [], [], [], [], [], [], [], [], [], [],
        [], []⟩, List.replicate n true, [], [], [], [], CN, enc rs, KB, [], []⟩ : cs_S).st
      (if cs_outF G n n R n R (List.replicate n false) [true] rs then
        .norm (⟨⟨R.drop (n * n), enc G, enc (rs.drop n), [], List.replicate n true, [], [], [],
          List.replicate n false ++ [true], cs_outS n n R (List.replicate n false), [], [], [], [],
          [], [], [], [], []⟩, List.replicate n true, R, [], [], [],
          List.replicate (cs_outC n n [true] rs) true ++ CN, enc rs, KB, [], []⟩ : cs_S).st
        else .halt false)
      (cs_Trun n Lr LP (enc G).length (hv_Tsc n G)) := by
  let mk : Str → Str → Str → Str → Str → cs_S := fun P I Z S C0 =>
    ⟨⟨R, enc G, P, [], List.replicate n true, I, [], [], Z, S, [], [], [], [], [], [], [], [], []⟩,
      List.replicate n true, C0, [], [], [], CN, enc rs, KB, [], []⟩
  have h1 := cs_lift (c := hv_initS) (by decide) (s := mk [] [] [] [] [])
    (hv_ex_initS n (mk [] [] [] [] []).b rfl rfl rfl)
  simp only [cs_glR_norm] at h1
  have h1' : ExecLe hv_initS (mk [] [] [] [] []).st
      (.norm (mk [] [] [] (List.replicate n false) []).st) (7 * n + 6) := h1.cast (by simp [mk]) le_rfl
  have h2 : ExecLe (copyVia 19 5 10) (mk [] [] [] (List.replicate n false) []).st
      (.norm (mk [] (List.replicate n true) [] (List.replicate n false) []).st) (5 * n + 4) :=
    (hv_ex_copy (a := 19) (b := 5) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [mk]) (by simp [mk])
  have h3 : ExecLe (.push 8 true) (mk [] (List.replicate n true) [] (List.replicate n false) []).st
      (.norm (mk [] (List.replicate n true) [true] (List.replicate n false) []).st) 1 :=
    (ExecLe.push 8 true _).cast (by simp [mk]) le_rfl
  have h4 : ExecLe (copyVia 25 2 10)
      (mk [] (List.replicate n true) [true] (List.replicate n false) []).st
      (.norm (mk (enc rs) (List.replicate n true) [true] (List.replicate n false) []).st)
      (5 * (enc rs).length + 4) :=
    (hv_ex_copy (a := 25) (b := 2) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [mk]) (by simp [mk])
  have h5 : ExecLe (copyVia 0 20 10)
      (mk (enc rs) (List.replicate n true) [true] (List.replicate n false) []).st
      (.norm (mk (enc rs) (List.replicate n true) [true] (List.replicate n false) R).st)
      (5 * R.length + 4) :=
    (hv_ex_copy (a := 0) (b := 20) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [mk]) (by simp [mk])
  have hi : cs_OI G n n R (mk (enc rs) (List.replicate n true) [true] (List.replicate n false) R) := by
    constructor <;> (try constructor) <;> simp [mk]
  have h6 := cs_ex_outL G n n R hsep Lr LP hR n rs
    (mk (enc rs) (List.replicate n true) [true] (List.replicate n false) R) hrs hi rfl rfl
    (by simp [mk]; omega) hR hLP
  simp only [mk] at h6
  unfold cs_run cs_setup cs_Trun
  refine ((h1'.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm h5)))).seq_norm h6).cast ?_ ?_
  · split_ifs <;> rfl
  · omega


/-! ## The main program -/

def cs_mk (R M P Q N Z S NH C0 K2 CN PP KB T1 T2 : Str) : cs_S :=
  ⟨⟨R, M, P, Q, N, [], [], [], Z, S, [], [], [], [], [], [], [], [], []⟩, NH, C0, [], K2, [], CN, PP,
    KB, T1, T2⟩

def cs_clean : Cmd := .seq (drain 9) (.seq (drain 8) (.seq (drain 2) (.seq (drain 20) (drain 4))))

def cs_fin : Cmd := .seq (.push 24 true) (.seq (gtCmd 24 26) (.halt false))

def cs_main : Cmd :=
  .seq (cs_hdL 26 4) (.seq (cs_hdL 19 1) (.seq (copyVia 19 4 10) (.seq cs_run (.seq cs_clean
    (.seq (copyVia 19 22 10) (.seq cs_skM (.seq (copyVia 1 3 10) (.seq hv_cntL
      (.seq (copyVia 4 27 10) (.seq (copyVia 19 28 10) (.seq (cs_eqL 27 28)
        (.seq cs_run cs_fin))))))))))))

/-- The answer of the verifier on the rows `rows`, the pattern `rs` and the blocks `y`. -/
def cs_resR (rows rs : List (List SatSym)) (y : Str) : Bool :=
  match rows with
  | kr :: nr :: rest =>
      cs_outF rest nr.length nr.length y nr.length y (List.replicate nr.length false) [true] rs &&
      (decide ((rest.drop nr.length).length = nr.length) &&
      (cs_outF (rest.drop nr.length) nr.length nr.length (y.drop (nr.length * nr.length))
          nr.length (y.drop (nr.length * nr.length)) (List.replicate nr.length false) [true] rs &&
      decide (4 * kr.length < cs_outC nr.length nr.length [true] rs +
        cs_outC nr.length nr.length [true] rs + 1)))
  | _ => false

theorem cs_inC_le : ∀ (k : ℕ) (D : Str) (o : Option (List SatSym)), cs_inC k D o ≤ k
  | 0, _, _ => le_rfl
  | k + 1, D, o => by
    have := cs_inC_le k D.tail (o.map List.tail)
    simp only [cs_inC, cs_cE]; split_ifs <;> omega

theorem cs_outC_le (h : ℕ) : ∀ (m : ℕ) (Z : Str) (rs : List (List SatSym)), cs_outC h m Z rs ≤ m * h
  | 0, _, _ => by simp [cs_outC]
  | m + 1, Z, rs => by
    have := cs_outC_le h m (false :: Z) rs.tail
    have := cs_inC_le h Z rs.head?
    simp only [cs_outC]; rw [Nat.succ_mul]; omega

/-- A bound for one run. -/
def cs_TB (L : ℕ) : ℕ := 10000 * (L + 2) ^ 4

theorem cs_Trun_le (L n Lm Ts : ℕ) (hn : n ≤ L) (hm : Lm ≤ L) (hT : Ts ≤ 7 * (L * L) + 32 * L + 8) :
    cs_Trun n L L Lm Ts ≤ cs_TB L := by
  have hib : cs_Tib n Lm Ts ≤ 14 * (L * L) + 200 * L + 100 := by
    unfold cs_Tib siv_Tc; omega
  have hob : cs_Tob n n L L (cs_Tib n Lm Ts) ≤
      100 * L + 60 + (L + 1) * (14 * (L * L) + 200 * L + 101) := by
    unfold cs_Tob
    have := Nat.mul_le_mul (show n + 1 ≤ L + 1 by omega)
      (show cs_Tib n Lm Ts + 1 ≤ 14 * (L * L) + 200 * L + 101 by omega)
    omega
  unfold cs_Trun cs_TB
  have h1 := Nat.mul_le_mul (show n + 1 ≤ L + 1 by omega)
    (show cs_Tob n n L L (cs_Tib n Lm Ts) + 2 ≤
      100 * L + 62 + (L + 1) * (14 * (L * L) + 200 * L + 101) by omega)
  have e : (L + 2) ^ 4 = (L + 2) * (L + 2) * ((L + 2) * (L + 2)) := by ring
  rw [e]
  nlinarith [Nat.zero_le L, Nat.mul_le_mul (Nat.zero_le L) (Nat.zero_le L)]

theorem cs_Tsc_le (G : List (List SatSym)) (n L : ℕ) (hn : n ≤ L) (hG : (enc G).length ≤ L) :
    hv_Tsc n G ≤ 7 * (L * L) + 32 * L + 8 := by
  have hGs := siv_length_enc G
  rw [hv_Tsc_eq]
  have := Nat.mul_le_mul (show G.length ≤ L by omega) (show 7 * n + 20 ≤ 7 * L + 20 by omega)
  nlinarith


theorem cs_TB_ge (L : ℕ) : 1000 * (L * L) + 10000 * L + 1000 ≤ cs_TB L := by
  unfold cs_TB
  have e : (L + 2) ^ 4 = (L + 2) * (L + 2) * ((L + 2) * (L + 2)) := by ring
  rw [e]
  nlinarith [Nat.zero_le L, Nat.mul_le_mul (Nat.zero_le L) (Nat.zero_le L)]

theorem cs_ex_fin (s : cs_S) (k c : ℕ) (hK : s.KB = List.replicate k true)
    (hC : s.CN = List.replicate c true) :
    ExecLe cs_fin s.st (.halt (decide (k < c + 1))) (5 * k + 2 * c + 11) := by
  have h1 := ExecLe.push 24 true s.st
  rw [cs_u24] at h1
  have hg := exec_gtCmd (yes := 24) (no := 26) (by decide) {s with CN := true :: s.CN}.st
  have e24 : ({s with CN := true :: s.CN}.st 24).length = c + 1 := by simp [hC]
  have e26 : ({s with CN := true :: s.CN}.st 26).length = k := by simp [hK]
  rw [e24, e26] at hg
  unfold cs_fin
  by_cases hk : k < c + 1
  · refine (h1.seq_norm (ExecLe.seq_halt (d := Cmd.halt false) (hg.1 hk))).cast (by simp [hk]) (by omega)
  · refine (h1.seq_norm ((hg.2 hk).seq_norm (ExecLe.halt false _))).cast (by simp [hk]) (by omega)

theorem cs_length_enc_le (r : List SatSym) (L : List (List SatSym)) :
    2 * r.length + (enc L).length ≤ (enc (r :: L)).length := by
  rw [siv_length_enc_cons]; omega


set_option maxHeartbeats 2000000 in
theorem cs_ex_main (rows rs : List (List SatSym)) (y : Str) (hsep : ∀ r ∈ rows, sep ∉ r)
    (hrs : ∀ r ∈ rs, sep ∉ r) (L : ℕ) (hL : (enc rows).length ≤ L) (hP : (enc rs).length ≤ L)
    (hy : y.length ≤ L) :
    ExecLe cs_main (cs_mk y (enc rows) [] [] [] [] [] [] [] [] [] (enc rs) [] [] []).st
      (.halt (cs_resR rows rs y)) (3 * cs_TB L) := by
  have hTB := cs_TB_ge L
  rcases rows with _ | ⟨kr, _ | ⟨nr, rest⟩⟩
  · exact (ExecLe.seq_halt (cs_ex_hdL_nil 26 4 _ rfl)).cast rfl (by omega)
  · have h1 := cs_ex_hdL 26 4 (by decide) [] kr
      (cs_mk y (enc [kr]) [] [] [] [] [] [] [] [] [] (enc rs) [] [] []).st (hsep kr (by simp))
      (by simp [cs_mk, enc_cons]; rfl)
    have h2 := cs_ex_hdL_nil 19 1
      (update (update (cs_mk y (enc [kr]) [] [] [] [] [] [] [] [] [] (enc rs) [] [] []).st 1 [])
        26 (List.replicate (4 * kr.length) true ++
          (cs_mk y (enc [kr]) [] [] [] [] [] [] [] [] [] (enc rs) [] [] []).st 26)) (by simp)
    have hk := cs_length_enc_le kr []
    exact (h1.seq_norm (ExecLe.seq_halt h2)).cast rfl (by omega)
  have hkr : sep ∉ kr := hsep kr (by simp)
  have hnr : sep ∉ nr := hsep nr (by simp)
  have hrest : ∀ r ∈ rest, sep ∉ r := fun r h => hsep r (by simp [h])
  have hl1 := cs_length_enc_le kr (nr :: rest)
  have hl2 := cs_length_enc_le nr rest
  set k := kr.length
  set n := nr.length
  have hnL : n ≤ L := by omega
  have hkL : k ≤ L := by omega
  set PE := enc rs
  set KB := List.replicate (4 * k) true
  -- parsing the two header rows
  have h1 := cs_ex_hdL 26 4 (by decide) (enc (nr :: rest)) kr
    (cs_mk y (enc (kr :: nr :: rest)) [] [] [] [] [] [] [] [] [] PE [] [] []).st hkr
    (by simp [cs_mk, enc_cons])
  have h1' : ExecLe (cs_hdL 26 4) (cs_mk y (enc (kr :: nr :: rest)) [] [] [] [] [] [] [] [] [] PE [] [] []).st
      (.norm (cs_mk y (enc (nr :: rest)) [] [] [] [] [] [] [] [] [] PE KB [] []).st) (12 * k + 3) :=
    h1.cast (by simp [cs_mk, KB]; rfl) le_rfl
  have h2 := cs_ex_hdL 19 1 (by decide) (enc rest) nr
    (cs_mk y (enc (nr :: rest)) [] [] [] [] [] [] [] [] [] PE KB [] []).st hnr
    (by simp [cs_mk, enc_cons])
  have h2' : ExecLe (cs_hdL 19 1) (cs_mk y (enc (nr :: rest)) [] [] [] [] [] [] [] [] [] PE KB [] []).st
      (.norm (cs_mk y (enc rest) [] [] [] [] [] (List.replicate n true) [] [] [] PE KB [] []).st)
      (6 * n + 3) :=
    h2.cast (by simp [cs_mk]; rfl) le_rfl
  have h3 : ExecLe (copyVia 19 4 10)
      (cs_mk y (enc rest) [] [] [] [] [] (List.replicate n true) [] [] [] PE KB [] []).st
      (.norm (cs_mk y (enc rest) [] [] (List.replicate n true) [] [] (List.replicate n true) [] []
        [] PE KB [] []).st) (5 * n + 4) :=
    (hv_ex_copy (a := 19) (b := 4) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [cs_mk]) (by simp [cs_mk])
  -- run 1
  have h4 := cs_ex_run rest n hrest rs hrs L L y [] KB hy hP
  have hT4 := cs_Trun_le L n (enc rest).length (hv_Tsc n rest) (by omega) (by omega)
    (cs_Tsc_le rest n L (by omega) (by omega))
  unfold cs_main
  simp only [cs_resR]
  by_cases hr1 : cs_outF rest n n y n y (List.replicate n false) [true] rs = true
  swap
  · rw [if_neg hr1] at h4
    rw [Bool.eq_false_iff.mpr hr1, Bool.false_and]
    exact (h1'.seq_norm (h2'.seq_norm (h3.seq_norm (ExecLe.seq_halt h4)))).cast rfl (by omega)
  rw [if_pos hr1] at h4
  rw [hr1, Bool.true_and]
  set c := cs_outC n n [true] rs
  have hc : c ≤ n * n := cs_outC_le n n [true] rs
  set y1 := y.drop (n * n)
  set S1 := cs_outS n n y (List.replicate n false)
  have hS1 : S1.length = n := cs_length_outS n n _ _ (by simp)
  have hPd := siv_length_enc_drop rs n
  have h4' : ExecLe cs_run
      (cs_mk y (enc rest) [] [] (List.replicate n true) [] [] (List.replicate n true) [] []
        [] PE KB [] []).st
      (.norm (cs_mk y1 (enc rest) (enc (rs.drop n)) [] (List.replicate n true)
        (List.replicate n false ++ [true]) S1 (List.replicate n true) y [] (List.replicate c true)
        PE KB [] []).st) (cs_TB L) :=
    h4.cast (by simp [cs_mk]; rfl) hT4
  -- cleaning
  have h5 : ExecLe cs_clean
      (cs_mk y1 (enc rest) (enc (rs.drop n)) [] (List.replicate n true)
        (List.replicate n false ++ [true]) S1 (List.replicate n true) y [] (List.replicate c true)
        PE KB [] []).st
      (.norm (cs_mk y1 (enc rest) [] [] [] [] [] (List.replicate n true) [] [] (List.replicate c true)
        PE KB [] []).st) (20 * L + 20) := by
    unfold cs_clean
    refine ((hv_ex_drain 9 _).seq_norm ((hv_ex_drain 8 _).seq_norm ((hv_ex_drain 2 _).seq_norm
      ((hv_ex_drain 20 _).seq_norm (hv_ex_drain 4 _))))).cast ?_ ?_
    · simp [cs_mk]
    · have e1 : (enc (rs.drop n)).length ≤ (enc rs).length := siv_length_enc_drop rs n
      have e2 : (enc rs).length ≤ L := hP
      simp [cs_mk]
      omega
  -- skipping `n` rows, counting the rest
  have h6 : ExecLe (copyVia 19 22 10)
      (cs_mk y1 (enc rest) [] [] [] [] [] (List.replicate n true) [] [] (List.replicate c true)
        PE KB [] []).st
      (.norm (cs_mk y1 (enc rest) [] [] [] [] [] (List.replicate n true) [] (List.replicate n true)
        (List.replicate c true) PE KB [] []).st) (5 * n + 4) :=
    (hv_ex_copy (a := 19) (b := 22) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [cs_mk]) (by simp [cs_mk])
  set G2 := rest.drop n
  have h7 := cs_ex_skM L n rest
    (cs_mk y1 (enc rest) [] [] [] [] [] (List.replicate n true) [] (List.replicate n true)
        (List.replicate c true) PE KB [] []).st hrest (by omega) rfl rfl
  have h7' : ExecLe cs_skM
      (cs_mk y1 (enc rest) [] [] [] [] [] (List.replicate n true) [] (List.replicate n true)
        (List.replicate c true) PE KB [] []).st
      (.norm (cs_mk y1 (enc G2) [] [] [] [] [] (List.replicate n true) [] []
        (List.replicate c true) PE KB [] []).st) ((n + 1) * (3 * L + 5)) :=
    h7.cast (by simp [cs_mk, G2]) le_rfl
  have hG2 : (enc G2).length ≤ (enc rest).length := siv_length_enc_drop rest n
  have hG2s : ∀ r ∈ G2, sep ∉ r := siv_enc_sep rest hrest n
  have h8 : ExecLe (copyVia 1 3 10)
      (cs_mk y1 (enc G2) [] [] [] [] [] (List.replicate n true) [] []
        (List.replicate c true) PE KB [] []).st
      (.norm (cs_mk y1 (enc G2) [] (enc G2) [] [] [] (List.replicate n true) [] []
        (List.replicate c true) PE KB [] []).st) (5 * (enc G2).length + 4) :=
    (hv_ex_copy (a := 1) (b := 3) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [cs_mk]) (by simp [cs_mk])
  set m := G2.length
  have h9 := cs_lift (c := hv_cntL) (by decide)
    (s := cs_mk y1 (enc G2) [] (enc G2) [] [] [] (List.replicate n true) [] []
        (List.replicate c true) PE KB [] [])
    (hv_ex_cntL (G2.flatMap (· ++ [sep])) (cs_mk y1 (enc G2) [] (enc G2) [] [] []
      (List.replicate n true) [] [] (List.replicate c true) PE KB [] []).b (by simp [cs_mk, enc]))
  rw [hv_count_sep G2 hG2s] at h9
  have hfl : (G2.flatMap (· ++ [sep])).length * 2 = (enc G2).length := by
    simp only [enc, length_flatMap_ic]; ring
  have h9' : ExecLe hv_cntL
      (cs_mk y1 (enc G2) [] (enc G2) [] [] [] (List.replicate n true) [] []
        (List.replicate c true) PE KB [] []).st
      (.norm (cs_mk y1 (enc G2) [] [] (List.replicate m true) [] [] (List.replicate n true) [] []
        (List.replicate c true) PE KB [] []).st) (3 * L + 2) :=
    h9.cast (by simp [cs_mk, m]) (by omega)
  have h10 : ExecLe (copyVia 4 27 10)
      (cs_mk y1 (enc G2) [] [] (List.replicate m true) [] [] (List.replicate n true) [] []
        (List.replicate c true) PE KB [] []).st
      (.norm (cs_mk y1 (enc G2) [] [] (List.replicate m true) [] [] (List.replicate n true) [] []
        (List.replicate c true) PE KB (List.replicate m true) []).st) (5 * m + 4) :=
    (hv_ex_copy (a := 4) (b := 27) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [cs_mk]) (by simp [cs_mk])
  have h11 : ExecLe (copyVia 19 28 10)
      (cs_mk y1 (enc G2) [] [] (List.replicate m true) [] [] (List.replicate n true) [] []
        (List.replicate c true) PE KB (List.replicate m true) []).st
      (.norm (cs_mk y1 (enc G2) [] [] (List.replicate m true) [] [] (List.replicate n true) [] []
        (List.replicate c true) PE KB (List.replicate m true) (List.replicate n true)).st)
      (5 * n + 4) :=
    (hv_ex_copy (a := 19) (b := 28) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [cs_mk]) (by simp [cs_mk])
  have h12 := cs_ex_eqL (a := 27) (b := 28) (by decide) m n
    (cs_mk y1 (enc G2) [] [] (List.replicate m true) [] [] (List.replicate n true) [] []
        (List.replicate c true) PE KB (List.replicate m true) (List.replicate n true)).st rfl rfl
  have hm : m ≤ L := by
    have := siv_length_enc G2; have := siv_length_enc rest; omega
  have hnn : (n + 1) * (3 * L + 5) ≤ 100 * (L * L) + 1000 * L + 5 := by
    nlinarith [Nat.mul_le_mul_right L hnL]
  have hnn2 : n * n ≤ L * L := Nat.mul_le_mul hnL hnL
  by_cases hmn : m = n
  swap
  · rw [if_neg hmn] at h12
    rw [decide_eq_false hmn, Bool.false_and]
    refine (h1'.seq_norm (h2'.seq_norm (h3.seq_norm (h4'.seq_norm (h5.seq_norm (h6.seq_norm
      (h7'.seq_norm (h8.seq_norm (h9'.seq_norm (h10.seq_norm (h11.seq_norm
        (ExecLe.seq_halt h12)))))))))))).cast rfl ?_
    generalize (n + 1) * (3 * L + 5) = X at hnn ⊢
    omega
  rw [if_pos hmn] at h12
  rw [decide_eq_true hmn, Bool.true_and]
  have h12' : ExecLe (cs_eqL 27 28)
      (cs_mk y1 (enc G2) [] [] (List.replicate m true) [] [] (List.replicate n true) [] []
        (List.replicate c true) PE KB (List.replicate m true) (List.replicate n true)).st
      (.norm (cs_mk y1 (enc G2) [] [] (List.replicate n true) [] [] (List.replicate n true) [] []
        (List.replicate c true) PE KB [] []).st) (3 * m + 3) :=
    h12.cast (by simp [cs_mk, hmn]) le_rfl
  have hy1 : y1.length ≤ L := by simp only [y1, List.length_drop]; omega
  have h13 := cs_ex_run G2 n hG2s rs hrs L L y1 (List.replicate c true) KB hy1 hP
  have hT13 := cs_Trun_le L n (enc G2).length (hv_Tsc n G2) hnL (by omega)
    (cs_Tsc_le G2 n L hnL (by omega))
  by_cases hr2 : cs_outF G2 n n y1 n y1 (List.replicate n false) [true] rs = true
  swap
  · rw [if_neg hr2] at h13
    rw [Bool.eq_false_iff.mpr hr2, Bool.false_and]
    refine (h1'.seq_norm (h2'.seq_norm (h3.seq_norm (h4'.seq_norm (h5.seq_norm (h6.seq_norm
      (h7'.seq_norm (h8.seq_norm (h9'.seq_norm (h10.seq_norm (h11.seq_norm
        (h12'.seq_norm (ExecLe.seq_halt h13))))))))))))).cast rfl ?_
    generalize (n + 1) * (3 * L + 5) = X at hnn ⊢
    omega
  rw [if_pos hr2] at h13
  rw [hr2, Bool.true_and]
  have h14 := cs_ex_fin (⟨⟨y1.drop (n * n), enc G2, enc (rs.drop n), [], List.replicate n true, [],
    [], [], List.replicate n false ++ [true], cs_outS n n y1 (List.replicate n false), [], [], [],
    [], [], [], [], [], []⟩, List.replicate n true, y1, [], [], [],
    List.replicate c true ++ List.replicate c true, enc rs, KB, [], []⟩ : cs_S) (4 * k) (c + c) rfl
    (by rw [List.replicate_add])
  refine (h1'.seq_norm (h2'.seq_norm (h3.seq_norm (h4'.seq_norm (h5.seq_norm (h6.seq_norm
    (h7'.seq_norm (h8.seq_norm (h9'.seq_norm (h10.seq_norm (h11.seq_norm
      (h12'.seq_norm (h13.seq_norm h14))))))))))))).cast rfl ?_
  generalize (n + 1) * (3 * L + 5) = X at hnn ⊢
  generalize n * n = Y at hnn2 hc ⊢
  generalize L * L = Z at hnn2 hnn hTB ⊢
  omega

end Pnp.Karp.CommonSub
