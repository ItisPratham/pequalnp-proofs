# L-meta-125441 lower bound (table 15088035712, 6x6, 12 wires)

Checkpoint: December 3, 21:45 IST. Everything here is scratch. Nothing is tracked, committed or submitted.

## Checked in Lean (`./check.sh`, about 80 s)

- `Bounds125441.lean`, `table15088035712_lower`: the lower half of the exact template with
  `@@VALUE@@ = 10`. For every `C` with `FanInTwo C`, `ReadsBack 12 C` and `Represents (table) C`,
  we have `10 ≤ C.size`.
- `Bounds125441.lean`, `table15088035712_not_weighted`: `10 + #NOT ≤ C.size`. Here `#NOT` is
  `notCount` from L-meta-123881.
- `Ten125441.lean`, `ten_gate_shape`: a representative with at most 10 gates has no NOT gates.
  Its output reads every wire in `F = {1..10}`, and its output support has at most 11 wires.
- `Audit125441.lean` (output in `check.log`): every result depends only on `propext`,
  `Classical.choice` and `Quot.sound`. No `native_decide` is used and nothing is admitted.

So the checked interval is **10 to 14**. A circuit with at least one NOT needs at least 11 gates.
Only a 10-gate monotone circuit could still meet the bound of 10.

## How `Lower125441.lean` works (ported from 123881/124005)

1. Every NOT gate is rewritten to read one input. 123881 `counted_ops` gives
   `binaryCount + #NOT ≤ size`.
2. The rows are pairwise distinct, and so are the columns. A determining input set can therefore
   omit at most one row wire and one column wire, so the support is at least 10 (`support_ten`).
3. Suppose `binaryCount ≤ 9`. Then the output support has exactly `binaryCount + 1` wires, so the
   count is saturated. 123881 `weighted_full` then makes the output unate in every wire.
4. Unate forcing (`useful_conflict6`): for each wire 1 through 10 there are opposite-direction
   sample pairs. These force every unate representative to read all of `F = {1..10}`. Wires 0
   (row 0) and 11 (column 5) cannot be forced, because that row and that column are all zero.
   So the support is exactly `F`.
5. `saturated_dichotomyN` is the 123881 `saturated_dichotomy` made generic in `n`. It splits the
   output as `combine pol (f_A) (g_B)`, where `A ⊔ B = F` and `f`, `g` are arbitrary.
6. `partition_conflict6` handles every proper split of `F` (1022 marks) for both polarities. It
   uses a kernel-checked certificate list of 18 triples per polarity (`orCerts`, `andCerts`, from
   `cover.py`). Each triple is a wrong-valued cell `p`, a cell `q` that agrees with `p` on `A`, and
   a cell `r` that agrees with `p` on `B`. Step 6 rules out the saturated case of step 5, so
   `binaryCount ≥ 10`.

Note: the first version used a 1024-entry certificate `Array` literal and a nested-`Bool`
`decide`. It had not finished after about 30 minutes on a loaded machine, so the run was stopped.
The 18-certificate cover with `Nat`-level checks (`cinN`, `tgtN`) compiles in seconds.

## Monotone bound (target 2)

The Factor/Mono argument from 124005 gives nothing new for this table. It only applies to a
saturated last gate, and for this table the saturated case is already ruled out for arbitrary
(not just monotone) factors. Checked result: a monotone representative needs at least 10 gates,
which follows from the general bound.

## Numerical facts (Python, not Lean)

- `analyze.py`: the forced wires. The unate and monotone opposite pairs exist exactly for wires 1
  through 10.
- `part.py`: no split of `F` works with arbitrary factors. Splits do exist for the 11-wire
  supports `F ∪ {0}` (36) and `F ∪ {11}` (34).
- `monosplit.py`: even with both factors monotone, 4 disjoint splits survive for each 11-wire
  support. So the saturated 11-wire monotone case is not ruled out by one level of factoring.
- `monofac.py`: with overlapping factors, the top-level OR split already survives with overlap 1,
  for example `A = {1,2,3,5,7,8,9,10}` and `B = {4,6,7}`.
- The desk row states that the monotone minimum is 14. This was not rechecked here.

## Next missing step (for an unconditional 11)

Rule out a **10-gate monotone** circuit. `ten_gate_shape` already gives monotone, all of `F`
read, and support size 10 or 11. Two cases remain:
- support `F ∪ {x}`, `x ∈ {0, 11}`: saturated, so a recursive read-once factor search is needed,
  not just a split at the top;
- support exactly `F`: one unit of slack, which means a dead gate, a gate read twice, or a raw wire
  read twice. This needs a cone-level form of the `Cnt` count and the case analysis that 124005
  did numerically (`OneNotFanout`/`RepeatShape`). The same slack case blocks `11 + #NOT`.
A cheaper route is to prove that no 10-gate monotone circuit exists with a SAT/LRAT certificate
and bridge it into Lean. No such bridge exists yet.

## Files

`Lower125441.lean`, `Ten125441.lean`, `Bounds125441.lean`, `Audit125441.lean`, `check.sh`,
`check.log`, `Lower125441.log`, and the Python scripts `analyze.py`, `part.py`, `certs.py`
(unate-pair witnesses), `cover.py` (certificate cover), `monofac.py` and `monosplit.py`.
It depends on the compiled L-meta-123881 oleans (`../../L-meta-123881/olean`, built by that
unit's `check-bounds.sh`).
