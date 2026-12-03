import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.LMeta125441Scratch

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def witness14 : Circuit :=
  ⟨[⟨.or,[2,8]⟩, ⟨.or,[3,7]⟩, ⟨.or,[5,10]⟩, ⟨.or,[9,13]⟩, ⟨.and,[12,13]⟩, ⟨.or,[6,13]⟩, ⟨.and,[4,17]⟩, ⟨.or,[12,15]⟩, ⟨.or,[1,16]⟩, ⟨.or,[14,20]⟩, ⟨.and,[10,20]⟩, ⟨.or,[19,22]⟩, ⟨.and,[21,23]⟩, ⟨.or,[18,24]⟩], 25⟩

theorem table_upper14 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 15088035712 (6 * i.val + j.val)) C := by
  refine ⟨witness14, ?_, ?_, by decide, by decide +kernel⟩
  · simp [witness14, FanInTwo]
  · intro j hj i hi
    change j < 14 at hj
    interval_cases j <;> simp [witness14, gateAt] at hi <;>
      (first | subst i | rcases hi with rfl | rfl) <;> decide

#print axioms table_upper14

end PEqualNP.Outside.LMeta125441Scratch
