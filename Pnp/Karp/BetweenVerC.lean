import Pnp.Karp.BetweenVerB

/-!
# BETWEENNESS ∈ NP: the whole verifier program

Program (`btv_ver`):
1. `phaseA`, `trimC 2`, `move 2 1`: parse the input, the code of the rows goes to stack `1`;
2. `btv_pre`: read the header row into the unary `n` (stack `4`); halt `false` if there is none;
3. `btv_main`: per triple of rows `a, b, c` (accept when no row is left, reject if the rows end
   inside a triple): look up the values of `a`, `b`, `c` (halt `false` unless `< n`) and run
   the betweenness test `btv_btw`.

* `btv_go`: what the main loop computes;
* `btv_exec_ver`: the program halts with `btv_res (dec z).1 (dec z).2` within
  `btv_Tver |z| ≤ tb 11 |z|` steps.
-/

namespace Pnp.Karp.Between

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-- What the main loop computes on the triple rows `T`. -/
def btv_go (n : ℕ) (y : Str) : List (List SatSym) → Bool
  | [] => true
  | a :: b :: c :: T => (decide (a.length < n ∧ b.length < n ∧ c.length < n) &&
      btv_bw (btv_val y a.length) (btv_val y b.length) (btv_val y c.length)) && btv_go n y T
  | _ => false

/-- The answer of the verifier on the rows `rows` and the certificate `y`. -/
def btv_resR (rows : List (List SatSym)) (y : Str) : Bool :=
  match rows with
  | [] => false
  | hr :: T => btv_go hr.length y T

/-- The answer of the verifier on `(w, y)`. -/
def btv_res (w : List SatSym) (y : Str) : Bool := btv_resR (clauses w) y

/-- The state between two triples. -/
abbrev btv_st (y M : Str) (n : ℕ) : hv_HS := {hv_s0 y M with N := List.replicate n true}

theorem btv_seq_if {c d : Cmd} {σ σ' : ℕ → Str} {p : Prop} [Decidable p] {r : Res} {T₁ T₂ : ℕ}
    (h : ExecLe c σ (if p then .norm σ' else .halt false) T₁) (hd : p → ExecLe d σ' r T₂)
    (hr : ¬p → r = .halt false) : ExecLe (.seq c d) σ r (T₁ + T₂) := by
  by_cases hp : p
  · rw [if_pos hp] at h; exact h.seq_norm (hd hp)
  · rw [if_neg hp] at h; rw [hr hp]; exact (ExecLe.seq_halt h).mono (by omega)

theorem btv_ex_mv {a b : ℕ} (hab : a ≠ b) (σ : ℕ → Str) :
    ExecLe (move a b) σ (.norm (update (update σ a []) b ((σ a).reverse ++ σ b)))
      (2 * (σ a).length + 2) := ExecLe.of (exec_move hab _ σ rfl)

/-! ## One triple -/

def btv_body : Cmd :=
  .seq (btv_rd true) (.seq btv_look (.seq (move 7 9)
    (.seq (btv_rd false) (.seq btv_look (.seq (move 7 8) (.seq (copyVia 8 11 10)
      (.seq (btv_rd false) (.seq btv_look btv_btw))))))))

/-- Cost bound of one triple. -/
def btv_Tbd (L : ℕ) : ℕ := 3 * btv_Tlk L + 40 * L + 40

theorem btv_ex_body (y : Str) (n L : ℕ) (hy : y.length ≤ L) (hn : n ≤ L)
    (a b c : List SatSym) (T : List (List SatSym)) (hs : ∀ r ∈ a :: b :: c :: T, sep ∉ r)
    (hl : ∀ r ∈ a :: b :: c :: T, r.length ≤ L) :
    ExecLe btv_body (btv_st y (enc (a :: b :: c :: T)) n).st
      (if (a.length < n ∧ b.length < n ∧ c.length < n) ∧
          btv_bw (btv_val y a.length) (btv_val y b.length) (btv_val y c.length) = true
        then .norm (btv_st y (enc T) n).st else .halt false) (btv_Tbd L) := by
  have hla := hl a (by simp); have hlb := hl b (by simp); have hlc := hl c (by simp)
  set va := btv_val y a.length
  set vb := btv_val y b.length
  set vc := btv_val y c.length
  have hva : va ≤ L := (btv_val_le y _).trans hy
  have hvb : vb ≤ L := (btv_val_le y _).trans hy
  have hvc : vc ≤ L := (btv_val_le y _).trans hy
  have h1 := btv_ex_rd true (enc (b :: c :: T)) a (btv_st y (enc (a :: b :: c :: T)) n)
    (hs a (by simp)) (enc_cons _ _)
  have h2 := btv_ex_look L a.length n {btv_st y (enc (a :: b :: c :: T)) n with M := enc (b :: c :: T), X := List.replicate a.length true ++ []} (by simp) rfl rfl rfl rfl
    rfl hy hn hla
  refine (h1.seq_norm (btv_seq_if (T₂ := btv_Tbd L - (3 * a.length + 3) - btv_Tlk L) h2
    (fun ha => ?_) (fun ha => by rw [if_neg (by tauto)]))).mono (by unfold btv_Tbd; omega)
  set s2 : hv_HS := {btv_st y (enc (b :: c :: T)) n with Y := List.replicate va true}
  set s3 : hv_HS := {btv_st y (enc (b :: c :: T)) n with S := List.replicate va true}
  have h3 : ExecLe (move 7 9) s2.st (.norm s3.st) (2 * va + 2) :=
    (btv_ex_mv (a := 7) (b := 9) (by decide) _).cast (by simp [s2, s3]) (by simp [s2])
  have h4 := btv_ex_rd false (enc (c :: T)) b s3 (hs b (by simp)) (enc_cons _ _)
  have h5 := btv_ex_look L b.length n {s3 with M := enc (c :: T), X := List.replicate b.length true ++ s3.X} (by simp [s3]) rfl rfl rfl rfl rfl hy hn hlb
  refine h3.seq_norm (h4.seq_norm (btv_seq_if
    (T₂ := btv_Tbd L - (3 * a.length + 3) - btv_Tlk L - (2 * va + 2) - (3 * b.length + 3) -
      btv_Tlk L) h5 (fun hb => ?_) (fun hb => by rw [if_neg (by tauto)]))) |>.mono
    (by unfold btv_Tbd; omega)
  set s5 : hv_HS := {s3 with M := enc (c :: T), Y := List.replicate vb true}
  set s6 : hv_HS := {btv_st y (enc (c :: T)) n with S := List.replicate va true, Z := List.replicate vb true}
  have h6 : ExecLe (move 7 8) s5.st (.norm s6.st) (2 * vb + 2) :=
    (btv_ex_mv (a := 7) (b := 8) (by decide) _).cast (by simp [s3, s5, s6]) (by simp [s5])
  have h7 : ExecLe (copyVia 8 11 10) s6.st (.norm {s6 with K := List.replicate vb true}.st)
      (5 * vb + 4) :=
    (hv_ex_copy (a := 8) (b := 11) (by decide) (by decide) (by decide) _ (by simp [s6])).cast
      (by simp [s6]) (by simp [s6])
  have h8 := btv_ex_rd false (enc T) c {s6 with K := List.replicate vb true} (hs c (by simp))
    (enc_cons _ _)
  have h9 := btv_ex_look L c.length n {s6 with K := List.replicate vb true, M := enc T, X := List.replicate c.length true ++ s6.X} (by simp [s6]) rfl rfl rfl rfl rfl hy hn hlc
  refine h6.seq_norm (h7.seq_norm (h8.seq_norm (btv_seq_if
    (T₂ := 5 * va + 7 * vb + 2 * vc + 23) h9 (fun hc => ?_) (fun hc => by
      rw [if_neg (by tauto)])))) |>.mono (by unfold btv_Tbd; omega)
  have h10 := btv_ex_btw va vb vc {s6 with K := List.replicate vb true, M := enc T, X := [], Y := List.replicate vc true} (by simp [s6]) (by simp [s6]) rfl rfl (by simp [s6])
  refine h10.cast ?_ le_rfl
  by_cases hbw : btv_bw va vb vc = true
  · rw [if_pos hbw, if_pos ⟨⟨ha, hb, hc⟩, hbw⟩]
  · rw [if_neg hbw, if_neg (by tauto)]

/-! ## The main loop -/

def btv_main : Cmd := .loop btv_body

theorem btv_ex_main (y : Str) (n L : ℕ) (hy : y.length ≤ L) (hn : n ≤ L) :
    ∀ T : List (List SatSym), (∀ r ∈ T, sep ∉ r) → (∀ r ∈ T, r.length ≤ L) →
    ExecLe btv_main (btv_st y (enc T) n).st (.halt (btv_go n y T))
      ((T.length + 1) * btv_Tbd L)
  | [], _, _ => (ExecLe.loop_halt (ExecLe.seq_halt (btv_ex_rd_nil true _ rfl))).mono
      (by simp only [List.length_nil, btv_Tbd]; omega)
  | [a], hs, hl => by
    have h1 := btv_ex_rd true (enc []) a (btv_st y (enc [a]) n) (hs a (by simp)) (enc_cons _ _)
    have h2 := btv_ex_look L a.length n {btv_st y (enc [a]) n with M := enc [], X := List.replicate a.length true ++ []} (by simp) rfl rfl rfl rfl
      rfl hy hn (hl a (by simp))
    have := hl a (by simp)
    refine ExecLe.loop_halt (h1.seq_norm (btv_seq_if (T₂ := 2 * L + 4) h2 (fun _ => ?_)
      (fun _ => rfl))) |>.mono (by simp only [List.length_cons, List.length_nil, btv_Tbd]; omega)
    set s2 : hv_HS := {btv_st y (enc []) n with Y := List.replicate (btv_val y a.length) true}
    have := (btv_val_le y a.length)
    have h3 : ExecLe (move 7 9) s2.st
        (.norm {btv_st y (enc []) n with S := List.replicate (btv_val y a.length) true}.st)
        (2 * L + 2) :=
      (btv_ex_mv (a := 7) (b := 9) (by decide) s2.st).cast (by simp [s2]) (by simp [s2]; omega)
    exact (h3.seq_norm (ExecLe.seq_halt (btv_ex_rd_nil false _ rfl))).mono (by omega)
  | [a, b], hs, hl => by
    have h1 := btv_ex_rd true (enc [b]) a (btv_st y (enc [a, b]) n) (hs a (by simp))
      (enc_cons _ _)
    have h2 := btv_ex_look L a.length n {btv_st y (enc [a, b]) n with M := enc [b], X := List.replicate a.length true ++ []} (by simp) rfl rfl rfl rfl
      rfl hy hn (hl a (by simp))
    refine ExecLe.loop_halt (h1.seq_norm (btv_seq_if
      (T₂ := 2 * L + 2 + (3 * L + 3) + btv_Tlk L + (2 * L + 2) + (5 * L + 4) + 2) h2
      (fun _ => ?_) (fun _ => rfl))) |>.mono (by
        have := hl a (by simp); simp only [List.length_cons, List.length_nil, btv_Tbd]; omega)
    set va := btv_val y a.length
    set vb := btv_val y b.length
    have hva : va ≤ L := (btv_val_le y _).trans hy
    have hvb : vb ≤ L := (btv_val_le y _).trans hy
    set s2 : hv_HS := {btv_st y (enc [b]) n with Y := List.replicate va true}
    set s3 : hv_HS := {btv_st y (enc [b]) n with S := List.replicate va true}
    have h3 : ExecLe (move 7 9) s2.st (.norm s3.st) (2 * va + 2) :=
      (btv_ex_mv (a := 7) (b := 9) (by decide) _).cast (by simp [s2, s3]) (by simp [s2])
    have h4 := btv_ex_rd false (enc []) b s3 (hs b (by simp)) (enc_cons _ _)
    have h5 := btv_ex_look L b.length n {s3 with M := enc [], X := List.replicate b.length true ++ s3.X} (by simp [s3]) rfl rfl rfl rfl rfl hy hn
      (hl b (by simp))
    refine h3.seq_norm (h4.seq_norm (btv_seq_if (T₂ := 2 * L + 2 + (5 * L + 4) + 2) h5
      (fun _ => ?_) (fun _ => rfl))) |>.mono (by have := hl b (by simp); omega)
    set s5 : hv_HS := {s3 with M := enc [], Y := List.replicate vb true}
    set s6 : hv_HS := {btv_st y (enc []) n with S := List.replicate va true, Z := List.replicate vb true}
    have h6 : ExecLe (move 7 8) s5.st (.norm s6.st) (2 * vb + 2) :=
      (btv_ex_mv (a := 7) (b := 8) (by decide) _).cast (by simp [s3, s5, s6]) (by simp [s5])
    have h7 : ExecLe (copyVia 8 11 10) s6.st (.norm {s6 with K := List.replicate vb true}.st)
        (5 * vb + 4) :=
      (hv_ex_copy (a := 8) (b := 11) (by decide) (by decide) (by decide) _ (by simp [s6])).cast
        (by simp [s6]) (by simp [s6])
    exact (h6.seq_norm (h7.seq_norm (ExecLe.seq_halt (btv_ex_rd_nil false _ rfl)))).mono
      (by omega)
  | a :: b :: c :: T, hs, hl => by
    have hB := btv_ex_body y n L hy hn a b c T hs hl
    have ih := btv_ex_main y n L hy hn T (fun r h => hs r (by simp [h]))
      (fun r h => hl r (by simp [h]))
    have hlen : (a :: b :: c :: T).length + 1 = T.length + 1 + 3 := by simp
    rw [hlen, Nat.add_mul]
    by_cases hp : (a.length < n ∧ b.length < n ∧ c.length < n) ∧
        btv_bw (btv_val y a.length) (btv_val y b.length) (btv_val y c.length) = true
    · rw [if_pos hp] at hB
      refine (ExecLe.loop_norm hB ih).cast ?_ (by omega)
      simp only [btv_go, hp.1, hp.2]; simp
    · rw [if_neg hp] at hB
      refine (ExecLe.loop_halt hB).cast ?_ (by omega)
      have : (decide (a.length < n ∧ b.length < n ∧ c.length < n) &&
          btv_bw (btv_val y a.length) (btv_val y b.length) (btv_val y c.length)) = false := by
        by_contra h'; simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at h'
        exact hp h'
      simp only [btv_go, this, Bool.false_and]

end Pnp.Karp.Between
