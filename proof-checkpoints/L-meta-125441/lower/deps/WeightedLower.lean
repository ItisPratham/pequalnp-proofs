import Mathlib
import MonotoneLower

namespace PEqualNP.Outside.LMeta123881Scratch

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers PEqualNP.Represents

def binaryCount (gs : List Gate) : ℕ :=
  (gs.filter fun g => g.inputs.length == 2).length

def isNot : GateOp → Bool
  | .not => true
  | _ => false

def notCount (gs : List Gate) : ℕ := (gs.filter fun g => isNot g.op).length

theorem unary_does_not_add_support {n t : ℕ} (L : List (Finset (Fin n))) (g : Gate)
    (hg : g.inputs.length ≤ 1) (hc : Cnt t L) : Cnt t (L ++ [gateSupp L g]) := by
  intro W
  by_cases h : L.length ∈ W
  · change (front (L ++ [gateSupp L g]) W).card ≤ _
    rw [front_replace L g W h]
    have hp := hc (predecessors L g W)
    have hs : (predecessors L g W).card ≤ (W.erase L.length).card + g.inputs.toFinset.card :=
      Finset.card_union_le _ _
    have hW := Finset.card_erase_add_one h
    have hg' := (List.toFinset_card_le g.inputs).trans hg
    change (front L (predecessors L g W)).card ≤ _ at hp
    omega
  · have he : ((W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)) =
        W.biUnion (fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => h (e ▸ hj))
    rw [he]
    exact hc W

theorem weighted_support {n : ℕ} (gs : List Gate) (hok : ∀ g ∈ gs, Ok g) :
    ∀ t (L : List (Finset (Fin n))), Cnt t L → Cnt (t + binaryCount gs) (suppsFrom gs L) := by
  induction gs with
  | nil =>
      intro t L h
      simpa [binaryCount, suppsFrom] using h
  | cons g gs ih =>
      intro t L h
      have hg := (hok g List.mem_cons_self).2
      have hrest := fun g' h' => hok g' (List.mem_cons_of_mem g h')
      change Cnt (t + binaryCount (g :: gs)) (suppsFrom gs (L ++ [gateSupp L g]))
      by_cases h2 : g.inputs.length = 2
      · have he : t + binaryCount (g :: gs) = t + 1 + binaryCount gs := by
          simp only [binaryCount, List.filter_cons, h2, beq_self_eq_true, ↓reduceIte, List.length_cons]
          omega
        rw [he]
        exact ih hrest (t + 1) _ (cnt_step t L g hg h)
      · have he : binaryCount (g :: gs) = binaryCount gs := by simp [binaryCount, h2]
        rw [he]
        exact ih hrest t _ (unary_does_not_add_support L g (by omega) h)

theorem counted_ops (gs : List Gate) :
    binaryCount (gs.map effective) + notCount gs ≤ gs.length := by
  induction gs with
  | nil => simp [binaryCount, notCount]
  | cons g gs ih =>
      obtain ⟨op, ins⟩ := g
      cases op <;> simp only [binaryCount, notCount, List.map_cons, List.filter_cons,
        effective, isNot, ↓reduceIte, Bool.false_eq_true, List.length_cons] at ih ⊢
      all_goals
        have hle : (ins.take 1).length ≤ 1 := List.length_take_le _ _
        split <;> simp_all <;> omega

theorem lower_by_not_count (C : Circuit) (ok : FanInTwo C)
    (computes : Represents supportTarget C) : 7 + notCount C.gates ≤ C.size := by
  let D : Circuit := ⟨C.gates.map effective, C.output⟩
  have fit : FanInTwo D := by
    intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    exact effective_isOk g' (ok g' hg')
  have ev : Represents supportTarget D := by
    intro i j
    change (PEqualNP.MetaComplexity.Helpers.wiresFrom _ _).getD C.output false = _
    rw [effective_wires]
    exact computes i j
  let S := (suppsFrom D.gates (inputSupps 10)).getD D.output ∅
  have hcard : 8 ≤ S.card := support_at_least_eight S (by
    intro i j i' j' agree
    rw [← ev i j, ← ev i' j', oneEach_eq, oneEach_eq]
    exact (agree_wiresFrom (active i j) (active i' j') D.gates _ _ _
      (agree_inputs _ _)).2.2 D.output agree)
  have hw := weighted_support D.gates fit 0 (inputSupps 10) cnt_inputs {D.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hw
  change S.card ≤ binaryCount (C.gates.map effective) + 1 at hw
  have hops := counted_ops C.gates
  change _ ≤ C.gates.length
  omega

end PEqualNP.Outside.LMeta123881Scratch
