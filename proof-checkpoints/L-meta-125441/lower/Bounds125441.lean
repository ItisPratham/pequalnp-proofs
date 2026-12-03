import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import Lower125441

open PEqualNP.Outside.LMeta125441Scratch

/-- Lower half of the L-meta-125441 template with `@@VALUE@@ := 10`. -/
theorem table15088035712_lower :
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C →
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
      PEqualNP.Represents.Represents
        (fun (i j : Fin 6) => Nat.testBit 15088035712 (6 * i.val + j.val)) C →
      10 ≤ C.size :=
  fun C fit _ rep => table_lower_ten C fit rep

/-- The NOT-weighted form: `10 + #NOT ≤ size`. -/
theorem table15088035712_not_weighted :
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C →
      PEqualNP.Represents.Represents
        (fun (i j : Fin 6) => Nat.testBit 15088035712 (6 * i.val + j.val)) C →
      10 + PEqualNP.Outside.LMeta123881Scratch.notCount C.gates ≤ C.size :=
  fun C fit rep => binary_and_not_lower6 C fit rep

#print axioms table15088035712_lower
#print axioms table15088035712_not_weighted
