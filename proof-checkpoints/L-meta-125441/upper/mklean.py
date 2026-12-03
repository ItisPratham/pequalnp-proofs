"""Independent replay of a witness JSON on all 36 promised inputs, then emit upper/Upper<K>.lean."""
import json, sys
from pathlib import Path
T = 15088035712
w = json.loads(Path(sys.argv[1]).read_text())
gates, out = w["gates"], w["output"]
K = len(gates)
# independent replay: literal eval of the Lean semantics on each oneEach input (list of 12 bools)
for i in range(6):
    for j in range(6):
        x = [k == i for k in range(6)] + [k == j for k in range(6)]
        for op, ins in gates:
            assert len(ins) <= 2 and all(a < len(x) for a in ins)  # fan-in two, reads back
            vals = [x[a] for a in ins]
            x.append(all(vals) if op == "and" else any(vals) if op == "or" else not (vals[0] if vals else False))
        got = x[out] if out < len(x) else False
        assert got == bool(T >> (6*i+j) & 1), (i, j)
print(f"replay ok: {K} gates, output {out}")
gs = ", ".join(f"⟨.{op},[{','.join(map(str, ins))}]⟩" for op, ins in gates)
Path(Path(sys.argv[1]).parent / f"Upper{K}.lean").write_text(f"""import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.LMeta125441Scratch

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def witness{K} : Circuit :=
  ⟨[{gs}], {out}⟩

theorem table_upper{K} : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ {K} ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 15088035712 (6 * i.val + j.val)) C := by
  refine ⟨witness{K}, ?_, ?_, by decide, by decide +kernel⟩
  · simp [witness{K}, FanInTwo]
  · intro j hj i hi
    change j < {K} at hj
    interval_cases j <;> simp [witness{K}, gateAt] at hi <;>
      (first | subst i | rcases hi with rfl | rfl) <;> decide

#print axioms table_upper{K}

end PEqualNP.Outside.LMeta125441Scratch
""")
