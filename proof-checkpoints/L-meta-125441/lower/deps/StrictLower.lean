import SaturatedSplit

namespace PEqualNP.Outside.LMeta123881Scratch

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers PEqualNP.Represents

lemma effective_not_small (g : Gate) (h : (effective g).op = .not) :
    (effective g).inputs.length ≤ 1 := by
  obtain ⟨op,ins⟩ := g
  cases op <;> simp [effective] at h ⊢

theorem lower_by_not_count_strict (C : Circuit) (ok : FanInTwo C)
    (computes : Represents supportTarget C) : 8 + notCount C.gates ≤ C.size := by
  let D : Circuit := ⟨C.gates.map effective, C.output⟩
  have fit : FanInTwo D := by
    intro g hg
    obtain ⟨g',hg',rfl⟩ := List.mem_map.mp hg
    exact effective_isOk g' (ok g' hg')
  have normal : ∀ g ∈ D.gates, g.op = .not → g.inputs.length ≤ 1 := by
    intro g hg hn
    obtain ⟨g',_,rfl⟩ := List.mem_map.mp hg
    exact effective_not_small g' hn
  have ev : Represents supportTarget D := by
    intro i j
    change (PEqualNP.MetaComplexity.Helpers.wiresFrom _ _).getD C.output false = _
    rw [effective_wires]
    exact computes i j
  let S := (stock D.gates 10).getD D.output ∅
  have h8 : 8 ≤ S.card := support_at_least_eight S (by
    intro i j i' j' h
    rw [← ev i j, ← ev i' j', oneEach_eq, oneEach_eq]
    exact (agree_wiresFrom (active i j) (active i' j') D.gates _ _ _
      (agree_inputs _ _)).2.2 D.output h)
  have hb := weighted_support D.gates fit 0 (inputSupps 10) cnt_inputs {D.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hb
  change S.card ≤ _ at hb
  have rank : 8 ≤ binaryCount D.gates := by
    by_contra small
    have eq : S.card = binaryCount D.gates + 1 := by omega
    have se : (front (stock D.gates 10) {D.output}).card =
        binaryCount D.gates + ({D.output} : Finset ℕ).card := by
      simpa only [front, Finset.singleton_biUnion, Finset.card_singleton] using eq
    have sat := (weighted_full D.gates fit {D.output} se).2 D.output (by simp)
    have sub : usedInputs ⊆ S := useful_of_controlled D ev sat
    have sEq : S = usedInputs := by
      apply (Finset.eq_of_subset_of_card_le sub _).symm
      rw [usedInputs_card]
      omega
    obtain ⟨A,B,f,g,pol,hab,ha,hb,sep,fa,fb,out⟩ :=
      saturated_dichotomy D.gates fit normal (by omega) D.output eq
    have ab : A ∪ B = usedInputs := hab.trans sEq
    have sa : A ⊆ usedInputs := ab ▸ Finset.subset_union_left
    have sb : B ⊆ usedInputs := ab ▸ Finset.subset_union_right
    apply partition_conflict A B f g sa sb ha hb sep fa fb pol
    intro p
    change combine pol (f (sample p)) (g (sample p)) = _
    rw [← out]
    exact eval_sample ev p sEq.le
  have hops := counted_ops C.gates
  change 8 ≤ binaryCount (C.gates.map effective) at rank
  change _ ≤ C.gates.length
  omega

end PEqualNP.Outside.LMeta123881Scratch
