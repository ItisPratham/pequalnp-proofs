import Lower125441

/-! What a 10-gate representative would have to look like: monotone, reading all of
`F = {1..10}`, output support of size 10 or 11. -/

namespace PEqualNP.Outside.LMeta125441Scratch

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers PEqualNP.Represents PEqualNP.MetaComplexity.LowMergeProof
open PEqualNP.Outside.LMeta123881Scratch

lemma monotone_controls6 (C : Circuit) (mono : IsMonotoneCircuit C) (k : Fin 12) :
    controlled (wireValue C.gates C.output) k := by
  refine ⟨true,?_⟩
  intro a b changes output
  have ord : LeL (List.ofFn a) (List.ofFn b) := by
    intro i on
    by_cases small : i < 12
    · rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using small),List.getElem_ofFn] at on ⊢
      let j : Fin 12 := ⟨i,small⟩
      change a j = true at on
      change b j = true
      by_cases eq : j = k
      · simpa [eq] using changes.2.1
      · rwa [← changes.2.2 _ eq]
    · simp [small] at on
  exact wires_mono C mono _ _ (by simp) ord C.output output

theorem ten_gate_shape (C : Circuit) (fit : FanInTwo C) (rep : Represents tgt C)
    (small : C.size ≤ 10) :
    IsMonotoneCircuit C ∧ usedF ⊆ (stock C.gates 12).getD C.output ∅ ∧
      ((stock C.gates 12).getD C.output ∅).card ≤ 11 := by
  have need := binary_and_not_lower6 C fit rep
  have none : notCount C.gates = 0 := by omega
  have mono : IsMonotoneCircuit C := by
    intro g hg
    have typ := (fit g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at typ
    rcases typ with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · have allowed : g ∈ C.gates.filter (fun g => isNot g.op) :=
        List.mem_filter.mpr ⟨hg,by simp [h,isNot]⟩
      have empty : C.gates.filter (fun g => isNot g.op) = [] := List.length_eq_zero_iff.mp none
      simp [empty] at allowed
  refine ⟨mono, useful_of_controlled6 C rep (monotone_controls6 C mono), ?_⟩
  have cnt := cnt_suppsFrom C.gates 0 (inputSupps 12) fit cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at cnt
  change _ ≤ C.gates.length + 1 at cnt
  change C.gates.length ≤ 10 at small
  exact cnt.trans (by omega)

end PEqualNP.Outside.LMeta125441Scratch
