import Pnp.Karp.MinKeyProgB

/-!
# MINIMUM CARDINALITY KEY, the program (part C): the printed word

The rows printed by `mkp_row` are exactly the rows of `MKI x` (`mkp_nr_eq`, `mkp_vRow_eq`,
`mkp_nRow_eq`, `mkp_lRow_eq`); only the first row `kr` is printed as `zero ^ |kr|`.  Hence
`MKLang (mkp_T x) ↔ MKLang (MKI x)` (`mkp_lang`).
-/

namespace Pnp.Karp.MinKey

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-- The prefix and pair symbols of the other rows. -/
def mkp_gz (_ : Bool) : SatSym := zero
def mkp_fz (_ _ _ _ : Bool) : SatSym := zero
def mkp_fn (_ _ c h : Bool) : SatSym := if !c && h then zero else neg
def mkp_gl (_ : Bool) : SatSym := neg
def mkp_fl (_ _ _ _ : Bool) : SatSym := pos

theorem mkp_range_mul (n : ℕ) : ∀ m, List.range (m * n) =
    (List.range' 0 m).flatMap fun u => (List.range n).map fun v => u * n + v
  | 0 => by simp
  | m + 1 => by
    rw [Nat.succ_mul, List.range_add, mkp_range_mul n m, List.range'_concat, List.flatMap_append]
    simp

theorem mkp_map_split (F : ℕ → SatSym) (n : ℕ) :
    (List.range (n + n * n)).map F = (List.range n).map F ++
      (List.range' 0 n).flatMap fun u => (List.range n).map fun v => F (n + (u * n + v)) := by
  rw [List.range_add, mkp_range_mul, List.map_append, List.map_map, List.map_flatMap]
  congr 1
  apply List.flatMap_congr
  intro u _
  rw [List.map_map]
  rfl

theorem mkp_dm (n u v : ℕ) (hv : v < n) : (u * n + v) / n = u ∧ (u * n + v) % n = v := by
  have h0 : 0 < n := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ h0, Nat.div_eq_of_lt hv, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]

theorem mkp_isPos (s : SatSym) : isPos s = true ↔ s = pos := by cases s <;> simp [isPos]

theorem mkp_isEdge (rows : List (List SatSym)) (u v : ℕ) (hv : v < rows.length) :
    isEdge rows (u * rows.length + v) ↔ u ≠ v ∧ ent rows u v = pos := by
  obtain ⟨h1, h2⟩ := mkp_dm rows.length u v hv
  unfold isEdge
  rw [h1, h2]

theorem mkp_rowL_eq (g : Bool → SatSym) (f : Bool → Bool → Bool → Bool → SatSym)
    (rows : List (List SatSym)) (i : ℕ) (F : ℕ → SatSym)
    (hg : ∀ k < rows.length, g (decide (k = i)) = F k)
    (hf : ∀ u v, v < rows.length →
      f (decide (u = i)) (decide (v = i)) (decide (v = u)) (isPos (ent rows u v)) =
        F (rows.length + (u * rows.length + v))) :
    mkp_rowL g f rows rows.length i = (List.range (rows.length + rows.length * rows.length)).map F := by
  rw [mkp_map_split]
  unfold mkp_rowL mkp_useg
  congr 1
  · apply List.map_congr_left
    intro k hk
    exact hg k (by simpa using hk)
  · apply List.flatMap_congr
    intro u _
    apply List.map_congr_left
    intro v hv
    exact hf u v (by simpa using hv)

theorem mkp_nr_eq (rows : List (List SatSym)) :
    mkp_rowL mkp_gz mkp_fz rows rows.length 0 =
      List.replicate (rows.length + rows.length * rows.length) zero := by
  rw [mkp_rowL_eq mkp_gz mkp_fz rows 0 (fun _ => zero) (fun _ _ => rfl) (fun _ _ _ => rfl),
    List.map_const', List.length_range]

theorem mkp_vRow_eq (rows : List (List SatSym)) (i : ℕ) (hi : i < rows.length) :
    mkp_rowL mkp_gv mkp_fv rows rows.length i = vRow rows i := by
  unfold vRow
  refine mkp_rowL_eq _ _ rows i _ ?_ ?_
  · intro k hk
    by_cases h : k = i
    · simp [h, mkp_gv]
    · simp [h, mkp_gv, show ¬ rows.length ≤ k by omega]
  · intro u v hv
    have hE := mkp_isEdge rows u v hv
    obtain ⟨h1, h2⟩ := mkp_dm rows.length u v hv
    simp only [Nat.add_sub_cancel_left, h1, h2]
    rw [if_neg (by omega)]
    by_cases ha : u = i <;> by_cases hb : v = i <;> by_cases hc : v = u <;>
      by_cases he : ent rows u v = pos <;>
      (simp_all [mkp_fv, isPos]; try omega)

theorem mkp_nRow_eq (rows : List (List SatSym)) :
    mkp_rowL mkp_gz mkp_fn rows rows.length rows.length = nRow rows := by
  unfold nRow
  refine mkp_rowL_eq _ _ rows _ _ ?_ ?_
  · intro k hk
    simp [mkp_gz, show ¬ rows.length ≤ k by omega]
  · intro u v hv
    have hE := mkp_isEdge rows u v hv
    simp only [Nat.add_sub_cancel_left]
    by_cases hc : v = u <;> by_cases he : ent rows u v = pos <;>
      (simp_all [mkp_fn, isPos]; try omega)

theorem mkp_lRow_eq (rows : List (List SatSym)) :
    mkp_rowL mkp_gl mkp_fl rows rows.length rows.length = lRow rows := by
  unfold lRow
  refine mkp_rowL_eq _ _ rows _ _ ?_ ?_
  · intro k hk
    simp [mkp_gl, show ¬ rows.length ≤ k by omega]
  · intro u v _
    simp [mkp_fl]

/-- The word printed by the program. -/
def mkp_T (x : List SatSym) : List SatSym :=
  match clauses x with
  | [] => []
  | kr :: rows => (List.replicate kr.length zero ::
      List.replicate (rows.length + rows.length * rows.length) zero :: mkRows rows).flatMap
      (· ++ [sep])

/-- The printed word of the rows `kr :: rows`. -/
def mkp_out (kr : List SatSym) (rows : List (List SatSym)) : List SatSym :=
  (List.replicate kr.length zero ++ [sep]) ++
    ((mkp_rowL mkp_gz mkp_fz rows rows.length 0 ++ [sep]) ++ (mkp_vrows rows 0 rows.length ++
    ((mkp_rowL mkp_gz mkp_fn rows rows.length rows.length ++ [sep]) ++
    (mkp_rowL mkp_gl mkp_fl rows rows.length rows.length ++ [sep]))))

theorem mkp_out_eq (x : List SatSym) (kr : List SatSym) (rows : List (List SatSym))
    (h : clauses x = kr :: rows) : mkp_out kr rows = mkp_T x := by
  have hv : mkp_vrows rows 0 rows.length =
      (List.range rows.length).flatMap (fun i => vRow rows i ++ [sep]) := by
    unfold mkp_vrows
    rw [← List.range_eq_range']
    apply List.flatMap_congr
    intro i hi
    rw [mkp_vRow_eq rows i (by simpa using hi)]
  unfold mkp_T mkp_out
  rw [h, hv]
  simp only [List.flatMap_cons, mkRows, List.flatMap_append, List.flatMap_nil, List.append_nil,
    mkp_nr_eq, mkp_nRow_eq, mkp_lRow_eq, List.append_assoc, List.flatMap_map]

theorem mkp_sep_map (m : ℕ) (F : ℕ → SatSym) (hF : ∀ a, F a ≠ sep) :
    sep ∉ (List.range m).map F := by
  simp only [List.mem_map, not_exists, not_and]
  exact fun a _ h => hF a h

theorem mkp_sep_rows (rows : List (List SatSym)) : ∀ c ∈ mkRows rows, sep ∉ c := by
  intro c hc
  simp only [mkRows, List.mem_append, List.mem_map, List.mem_cons, List.mem_nil_iff,
    or_false] at hc
  rcases hc with ⟨i, -, rfl⟩ | rfl | rfl
  · exact mkp_sep_map _ _ (fun a => by split_ifs <;> simp)
  · exact mkp_sep_map _ _ (fun a => by split_ifs <;> simp)
  · exact mkp_sep_map _ _ (fun a => by split_ifs <;> simp)

/-- **The printed word is equivalent to the reduction instance.** -/
theorem mkp_lang (x : List SatSym) : MKLang (mkp_T x) ↔ MKLang (MKI x) := by
  unfold mkp_T MKI
  rcases hc : clauses x with _ | ⟨kr, rows⟩
  · exact Iff.rfl
  · have hkr : sep ∉ kr := sep_not_mem_clauses x kr (by simp [hc])
    have hz : ∀ m, sep ∉ List.replicate m zero := fun m h => by
      simp [List.mem_replicate] at h
    have e1 := clauses_flatMap (List.replicate kr.length zero ::
      List.replicate (rows.length + rows.length * rows.length) zero :: mkRows rows) (by
        intro c h
        simp only [List.mem_cons] at h
        rcases h with rfl | rfl | h
        · exact hz _
        · exact hz _
        · exact mkp_sep_rows rows c h)
    have e2 := clauses_flatMap (kr ::
      List.replicate (rows.length + rows.length * rows.length) zero :: mkRows rows) (by
        intro c h
        simp only [List.mem_cons] at h
        rcases h with rfl | rfl | h
        · exact hkr
        · exact hz _
        · exact mkp_sep_rows rows c h)
    unfold MKLang
    rw [e1, e2]
    simp only [List.length_replicate]

end Pnp.Karp.MinKey
