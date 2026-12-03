import Mathlib
import PEqualNP.Defs.Represents
import PEqualNP.MetaComplexity.Helpers.Support

namespace PEqualNP.Outside.LMeta123881Scratch

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers PEqualNP.Represents

def supportTarget (i j : Fin 5) : Bool := Nat.testBit 16065733 (5 * i.val + j.val)

def active (i j : Fin 5) : Fin (5 + 5) → Bool :=
  Fin.addCases (fun a => decide (a = i)) (fun b => decide (b = j))

lemma oneEach_eq (i j : Fin 5) : oneEach i j = List.ofFn (active i j) := by
  rw [List.ofFn_add]
  rfl

lemma row_distinct : ∀ i i' : Fin 5, i ≠ i' →
    ∃ j : Fin 5, supportTarget i j ≠ supportTarget i' j := by decide +kernel

lemma col_distinct : ∀ j j' : Fin 5, j ≠ j' →
    ∃ i : Fin 5, supportTarget i j ≠ supportTarget i j' := by decide +kernel

lemma support_at_least_eight (S : Finset (Fin (5 + 5)))
    (h : ∀ i j i' j' : Fin 5, (∀ k ∈ S, active i j k = active i' j' k) →
      supportTarget i j = supportTarget i' j') : 8 ≤ S.card := by
  classical
  let rows := Finset.univ.filter (fun i : Fin 5 => i.castAdd 5 ∉ S)
  let cols := Finset.univ.filter (fun j : Fin 5 => j.natAdd 5 ∉ S)
  have hrows : rows.card ≤ 1 := Finset.card_le_one.mpr (by
    intro i hi i' hi'
    by_contra hne
    obtain ⟨j, hj⟩ := row_distinct i i' hne
    apply hj (h i j i' j ?_)
    intro k hk
    induction k using Fin.addCases with
    | left a =>
      have h₁ : a ≠ i := fun eq => (Finset.mem_filter.mp hi).2 (eq ▸ hk)
      have h₂ : a ≠ i' := fun eq => (Finset.mem_filter.mp hi').2 (eq ▸ hk)
      simp [active, h₁, h₂]
    | right b => simp only [active, Fin.addCases_right])
  have hcols : cols.card ≤ 1 := Finset.card_le_one.mpr (by
    intro j hj j' hj'
    by_contra hne
    obtain ⟨i, hi⟩ := col_distinct j j' hne
    apply hi (h i j i j' ?_)
    intro k hk
    induction k using Fin.addCases with
    | left a => simp [active]
    | right b =>
      have h₁ : b ≠ j := fun eq => (Finset.mem_filter.mp hj).2 (eq ▸ hk)
      have h₂ : b ≠ j' := fun eq => (Finset.mem_filter.mp hj').2 (eq ▸ hk)
      simp only [active, Fin.addCases_right, h₁, h₂, decide_false])
  have hsub : Sᶜ ⊆ rows.map (Fin.castAddEmb 5) ∪ cols.map (Fin.natAddEmb 5) := by
    intro k hk
    induction k using Fin.addCases with
    | left a =>
      apply Finset.mem_union_left
      exact Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hk⟩, rfl⟩
    | right b =>
      apply Finset.mem_union_right
      exact Finset.mem_map.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hk⟩, rfl⟩
  have hbound : Sᶜ.card ≤ 2 := by
    calc
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ rows.card + cols.card := by
        simpa using (Finset.card_union_le (rows.map (Fin.castAddEmb 5))
          (cols.map (Fin.natAddEmb 5)))
      _ ≤ 2 := by omega
  rw [Finset.card_compl] at hbound
  simp only [Fintype.card_fin] at hbound
  omega

theorem support_lower (C : Circuit) (ok : FanInTwo C)
    (computes : Represents supportTarget C) : 7 ≤ C.size := by
  let S := (suppsFrom C.gates (inputSupps 10)).getD C.output ∅
  have hcard : 8 ≤ S.card := support_at_least_eight S (by
    intro i j i' j' agree
    rw [← computes i j, ← computes i' j', oneEach_eq, oneEach_eq]
    exact (agree_wiresFrom (active i j) (active i' j') C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output agree)
  have henough := cnt_suppsFrom C.gates 0 (inputSupps 10) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at henough
  change S.card ≤ C.size + 1 at henough
  omega

end PEqualNP.Outside.LMeta123881Scratch
