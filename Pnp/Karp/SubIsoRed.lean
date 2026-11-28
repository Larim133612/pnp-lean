import Pnp.Karp.SubIso

/-!
# SUBGRAPH ISOMORPHISM: correctness of the reduction from CLIQUE
-/

namespace Pnp.Karp.SubIso

open Pnp.CookLevin SatSym Pnp.Karp.Clique

theorem sir_clauses (kr : List SatSym) (rows : List (List SatSym)) (h : ∀ r ∈ rows, sep ∉ r) :
    clauses ((List.replicate kr.length zero :: List.replicate kr.length
      (List.replicate kr.length pos) ++ rows).flatMap (· ++ [sep])) =
    List.replicate kr.length zero :: List.replicate kr.length (List.replicate kr.length pos) ++
      rows := by
  refine clauses_flatMap _ fun c hc => ?_
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_replicate] at hc
  rcases hc with rfl | ⟨_, rfl⟩ | hc
  · simp [List.mem_replicate]
  · simp [List.mem_replicate]
  · exact h c hc

theorem sir_ent_complete (k i j : ℕ) (hi : i < k) (hj : j < k) :
    ent (List.replicate k (List.replicate k pos)) i j = pos := by
  simp [ent, List.getD_eq_getElem?_getD, hi, hj]

theorem sir_generic (x : List SatSym) : CliqueLang x ↔ SILang (siT x) := by
  unfold CliqueLang SILang siT
  have hsep := sep_not_mem_clauses x
  generalize hc : clauses x = c at hsep
  rcases c with _ | ⟨kr, rows⟩
  · simp [clauses, clausesAux]
  have hrows : ∀ r ∈ rows, sep ∉ r := fun r hr => hsep r (by simp [hr])
  rw [sir_clauses kr rows hrows]
  rw [List.cons_append]; dsimp only; simp only [List.length_replicate]
  have ht : (List.replicate kr.length (List.replicate kr.length pos) ++ rows).take kr.length =
      List.replicate kr.length (List.replicate kr.length pos) := by simp
  have hd : (List.replicate kr.length (List.replicate kr.length pos) ++ rows).drop kr.length =
      rows := by simp
  rw [ht, hd]
  constructor
  · rintro ⟨S, hk, hS, hp⟩
    obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq hk
    let e := T.orderEmbOfFin hT
    refine ⟨fun i => if h : i < kr.length then e ⟨i, h⟩ else 0, ?_, ?_, ?_⟩
    · intro i hi
      simp only [hi, dite_true]
      exact hS _ (hTS (T.orderEmbOfFin_mem hT _))
    · intro i hi j hj hij
      simp only [hi, hj, dite_true] at hij
      exact congrArg Fin.val (e.injective hij)
    · intro i hi j hj hne _
      simp only [hi, hj, dite_true]
      refine hp _ (hTS (T.orderEmbOfFin_mem hT _)) _ (hTS (T.orderEmbOfFin_mem hT _)) ?_
      intro h
      exact hne (congrArg Fin.val (e.injective h))
  · rintro ⟨f, hf, hinj, hp⟩
    refine ⟨(Finset.range kr.length).image f, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn]
      · simp
      · intro a ha b hb hab
        exact hinj a (by simpa using ha) b (by simpa using hb) hab
    · intro i hi
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
      exact hf a (by simpa using ha)
    · intro i hi j hj hij
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
      have ha' : a < kr.length := by simpa using ha
      have hb' : b < kr.length := by simpa using hb
      have := hp a ha' b hb' (fun e => hij (e ▸ rfl)) (sir_ent_complete _ _ _ ha' hb')
      exact this

theorem sat_iff_si (w : List SatSym) : SATLang w ↔ SILang (SII w) :=
  (sat_iff_clique w).trans (sir_generic (G w))

end Pnp.Karp.SubIso
