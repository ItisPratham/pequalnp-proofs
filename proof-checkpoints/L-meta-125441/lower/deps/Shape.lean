import Mathlib
import PEqualNP.MetaComplexity.Helpers.Support

namespace PEqualNP.Outside.LMeta123881Scratch

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers

variable {n : ℕ}

def front (L : List (Finset (Fin n))) (W : Finset ℕ) : Finset (Fin n) :=
  W.biUnion (fun j => L.getD j ∅)

def predecessors (L : List (Finset (Fin n))) (g : Gate) (W : Finset ℕ) : Finset ℕ :=
  W.erase L.length ∪ g.inputs.toFinset

theorem front_replace (L : List (Finset (Fin n))) (g : Gate) (W : Finset ℕ)
    (h : L.length ∈ W) :
    front (L ++ [gateSupp L g]) W = front L (predecessors L g W) := by
  ext i
  simp only [front, predecessors, Finset.mem_biUnion]
  constructor
  · rintro ⟨j, hj, hi⟩
    by_cases he : j = L.length
    · subst j
      rw [getD_snoc_eq] at hi
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).mp hi
      exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.mpr ha), hia⟩
    · rw [getD_snoc_ne _ _ _ _ he] at hi
      exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨he, hj⟩), hi⟩
  · rintro ⟨j, hj, hi⟩
    rcases Finset.mem_union.mp hj with hother | hop
    · obtain ⟨he, hw⟩ := Finset.mem_erase.mp hother
      exact ⟨j, hw, by rwa [getD_snoc_ne _ _ _ _ he]⟩
    · refine ⟨L.length, h, ?_⟩
      rw [getD_snoc_eq]
      exact (mem_gateSupp L g i).mpr ⟨j, List.mem_toFinset.mp hop, hi⟩

theorem front_full_step (L : List (Finset (Fin n))) (g : Gate) (W : Finset ℕ)
    (t : ℕ) (hc : Cnt t L) (hg : g.inputs.length ≤ 2)
    (hs : (front (L ++ [gateSupp L g]) W).card = t + 1 + W.card) :
    L.length ∈ W ∧ (front L (predecessors L g W)).card =
      t + (predecessors L g W).card ∧
    g.inputs.toFinset.card = 2 ∧ Disjoint (W.erase L.length) g.inputs.toFinset := by
  have hw : L.length ∈ W := by
    by_contra h
    have he : front (L ++ [gateSupp L g]) W = front L W := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => h (e ▸ hj))
    have hle : (front L W).card ≤ t + W.card := hc W
    rw [he] at hs
    omega
  let W' := predecessors L g W
  have hc' : (front L W').card ≤ t + W'.card := hc W'
  have h' : (front L W').card = t + 1 + W.card := (front_replace L g W hw).symm ▸ hs
  have hu := Finset.card_union_add_card_inter (W.erase L.length) g.inputs.toFinset
  change W'.card + _ = _ at hu
  have herase := Finset.card_erase_add_one hw
  have hinput := (List.toFinset_card_le g.inputs).trans hg
  have htwo : g.inputs.toFinset.card = 2 := by omega
  have hdis : Disjoint (W.erase L.length) g.inputs.toFinset := by
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
    omega
  refine ⟨hw, ?_, htwo, hdis⟩
  change (front L W').card = t + W'.card
  omega

def separated (L : List (Finset (Fin n))) (W : Finset ℕ) : Prop :=
  ∀ a ∈ W, ∀ b ∈ W, a ≠ b → Disjoint (L.getD a ∅) (L.getD b ∅)

theorem separated_step (L : List (Finset (Fin n))) (g : Gate) (W : Finset ℕ)
    (hsep : separated L (predecessors L g W))
    (hdis : Disjoint (W.erase L.length) g.inputs.toFinset) :
    separated (L ++ [gateSupp L g]) W := by
  have hext : ∀ a ∈ W, a ≠ L.length → a ∈ W.erase L.length :=
    fun a ha h => Finset.mem_erase.mpr ⟨h, ha⟩
  have hspecial : ∀ a ∈ W, a ≠ L.length →
      Disjoint (L.getD a ∅) (gateSupp L g) := by
    intro a ha hne
    rw [Finset.disjoint_left]
    intro i hi hib
    obtain ⟨b, hb, hbi⟩ := (mem_gateSupp L g i).mp hib
    have hb' := List.mem_toFinset.mpr hb
    have ha' := hext a ha hne
    have hab : a ≠ b := fun e => (Finset.disjoint_left.mp hdis ha') (e ▸ hb')
    exact Finset.disjoint_left.mp
      (hsep a (Finset.mem_union_left _ ha') b (Finset.mem_union_right _ hb') hab) hi hbi
  intro a ha b hb hab
  by_cases aa : a = L.length
  · subst a
    rw [getD_snoc_eq, getD_snoc_ne _ _ _ _ (Ne.symm hab)]
    exact (hspecial b hb (Ne.symm hab)).symm
  · by_cases bb : b = L.length
    · subst b
      rw [getD_snoc_ne _ _ _ _ aa, getD_snoc_eq]
      exact hspecial a ha aa
    · rw [getD_snoc_ne _ _ _ _ aa, getD_snoc_ne _ _ _ _ bb]
      exact hsep a (Finset.mem_union_left _ (hext a ha aa))
        b (Finset.mem_union_left _ (hext b hb bb)) hab

theorem input_separated (W : Finset ℕ) : separated (inputSupps n) W := by
  intro a _ b _ hab
  by_cases ha : a < n <;> by_cases hb : b < n <;> simp [inputSupps, ha, hb, hab]

theorem front_full (gs : List Gate) (hf : ∀ g ∈ gs, Ok g) (W : Finset ℕ)
    (hs : (front (suppsFrom gs (inputSupps n)) W).card = gs.length + W.card) :
    separated (suppsFrom gs (inputSupps n)) W ∧ ∀ g ∈ gs, g.inputs.length = 2 := by
  induction gs using List.reverseRecOn generalizing W with
  | nil => exact ⟨input_separated W, by simp⟩
  | append_singleton gs g ih =>
    let L := suppsFrom gs (inputSupps n)
    have hg := hf g (by simp)
    have hgs : ∀ g' ∈ gs, Ok g' := fun g' hg' => hf g' (by simp [hg'])
    have hs' : (front (L ++ [gateSupp L g]) W).card = gs.length + 1 + W.card := by
      simpa [L, suppsFrom, List.foldl_append] using hs
    have hL : Cnt gs.length L := by simpa [L] using cnt_suppsFrom gs 0 (inputSupps n) hgs cnt_inputs
    obtain ⟨_, hprev, htwo, hdis⟩ := front_full_step L g W gs.length hL hg.2 hs'
    obtain ⟨hsep, hall⟩ := ih hgs _ hprev
    exact ⟨by simpa [L, suppsFrom, List.foldl_append] using separated_step L g W hsep hdis,
      by
        intro g' hg'
        rcases List.mem_append.mp hg' with hp | hlast
        · exact hall g' hp
        · have he : g' = g := by simpa using hlast
          subst g'
          have hle := List.toFinset_card_le g.inputs
          have hlim := hg.2
          omega⟩

end PEqualNP.Outside.LMeta123881Scratch
