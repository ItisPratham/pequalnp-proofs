import Mathlib.Tactic.IntervalCases
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.ProofCheckpoints.LMeta124005

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def witness : Circuit :=
  ⟨[⟨.and, [0, 9]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [4, 5]⟩,
    ⟨.or, [1, 2]⟩, ⟨.and, [7, 13]⟩, ⟨.not, [0]⟩, ⟨.and, [8, 15]⟩,
    ⟨.or, [10, 11]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [18, 19]⟩,
    ⟨.not, [20]⟩], 21⟩

theorem table23776879_upper_bound :
    ∃ C : Circuit, FanInTwo C ∧ ReadsBack 10 C ∧ C.size ≤ 12 ∧
      Represents (fun (i j : Fin 5) => Nat.testBit 23776879 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, by decide +kernel⟩
  · simp [witness, FanInTwo]
  · intro j hj i hi
    change j < 12 at hj
    interval_cases j <;> simp [witness, gateAt] at hi <;>
      (first | subst i | rcases hi with rfl | rfl) <;> decide

end PEqualNP.ProofCheckpoints.LMeta124005
