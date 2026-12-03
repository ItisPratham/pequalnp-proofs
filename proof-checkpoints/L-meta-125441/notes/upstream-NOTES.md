# Upstream results for table 15088035712 (scout for L-meta-125441)

Read-only research, 3 December 2026. Nothing here was compiled locally because heavy compute is paused.

## 1. What upstream has for this table

| unit | file | bytes | merge commit | statement |
|---|---|---|---|---|
| L-meta-124472 | `lean/PEqualNP/Outside/V_meta_124472__k14.lean` | 485037 (blob `b09d4e97d570`) | `45535b3dc11f17345ca611a679d229fc5933ea61`, PR #137053 by b-chase, merged 2026-12-02 01:16 UTC | `Monotone2` and `ReadsBack 12`: exactly 14 |
| L-meta-67986 | `lean/PEqualNP/Outside/L_meta_67986.lean` | 1150 (blob `9fc2ba916330`) | `77409b53abfa`, PR #68549, 2026-11-29 | monotone upper bound 16 (already saved as `../L_meta_67986.upstream.lean`) |

No other result is checked for this table.
- L-meta-125039 (at most one NOT) is open, and its row has `checked: []`.
- The at-most-two-NOTs family has no unit for this table. Its units 125121 (table 14319357919) and 125122 (table 15099623247) are consecutive.
- No unrestricted or bounded-NOT result exists.

How I found it: the monotone family (124092 to 124594) is posted in table order. 15088035712 falls between 124471 (table 15003831337) and 124473 (table 15096395655), and `desk/row?gap=L-meta-124472` returns the file. The local copy `V_meta_124472__k14.lean` has the same git blob hash. All desk probes are listed in `desk-scan.txt`.

## 2. How the monotone lower bound is proved

There is no SAT or LRAT certificate. The proof is an exhaustive search over AND/OR straight-line programs on truth tables. The kernel runs it through `decide +kernel` (45 calls, no `native_decide`), and the same file proves the search sound.

- Each wire is a 36-bit truth table stored as a `Nat`, and `op d a b` is AND or OR. `x9 R m tg q S` says that q AND/OR steps reach `tg` from the set `S`, which holds the inputs restricted to the cell mask `m` plus the constants 0 and `m`.
- `Imp m L` says that `T &&& m` is not constant on `m` and that no program with fewer than `L` steps reaches it from the 12 inputs restricted to `m`.
- `chk` (section `FastEval`, about 300 obfuscated CPS definitions) is a Boolean backward search over live sets. `k6` is a set of wires that collapses to `{tg}` in k gate steps with every wire used. The packed lists `so*` and the `Shard`/`mFull` data are hints from an outside generator. `imp_of_chk` proves `chk = true → Imp mz (K+1)`, and it can reuse `Imp` facts already proved for sub-masks (the list `Q`).
- The soundness proof justifies four kinds of pruning:
  - a canonical gate order by rank keys (`j8`, with `T6` over `rankP`);
  - a cover of true/false cell pairs (`k6.cov` via `gj`: if an AND/OR output separates true cell t from false cell f, one of its inputs does too);
  - dominance replacement (`m7`, `V0`, `x9.dom_replace`);
  - removal of wires that become constant under restriction (`Z1`, `H7.const`).
- Restriction carries bounds upward. In `x9.project` and `imp_inherit`, ANDing every wire with a sub-mask `n ⊆ m` commutes with AND/OR, so a bound on `n` also holds on `m`.
- `impKept` chains 31 `Imp` facts on masks of 12 to 30 cells, with L from 7 to 14. The last search step is `imp30 : Imp 0xfffffffc0 14`. It covers 30 cells (row 0, which is all zero, is dropped) and uses `imp_of_chk` with K = 13, 8 sub-mask lemmas and 12 shards. `imp31 : Imp FULL 14` then follows by `imp_inherit`.
- The bridge (`no_rep`, section `Bridge`) simulates a `Monotone2` circuit on the 36 truth tables (`ev`). An AND or OR with no inputs gives a constant, one input gives a copy, and two inputs give `op`. So the size is at least the number of `x9` steps, and `lower` gives `14 ≤ C.size`.

## 3. Do its statement and definitions match ours?

- It uses the same `Circuit`, `GateOp.eval`, `C.size` and `ReadsBack 12`, and the same `Represents (fun i j => Nat.testBit 15088035712 (6*i+j))` on the 36 `oneEach` inputs.
- The one difference is `Monotone2 C` in place of `FanInTwo C`. `Monotone2` requires every gate to be AND or OR with at most 2 inputs, and `FanInTwo` also allows NOT. So `FanInTwo C` plus "no NOT gate" gives `Monotone2 C` in a two-line lemma.
- `lower` never uses `ReadsBack` (`intro C mono _ rep`).
- The witness has 14 gates, all OR or AND. It is `FanInTwo` and `ReadsBack 12`, so it gives our upper half at k = 14 directly.
- Axioms: the file has no `native_decide`, `sorry`, `axiom`, `implemented_by` or `ofReduceBool`. Step 3 of `tools/check-lean.mjs` rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`, and this file passed the checker, so it uses only those three. I did not rerun `#print axioms` locally.

## 4. Copying it into a V_meta_125441 file

The copy is mechanical:
1. Drop `import PEqualNP.Defs.CircuitLowerBounds`. `PEqualNP.Defs` and `Represents` already import it, and the other imports are on our allowed list.
2. Rename the namespace `PEqualNP.Outside.V_meta_124472__k14_aux` (for example to `..._125441_mono`) and drop the final theorem `PEqualNP.Outside.V_meta_124472__k14`.
3. Add `FanInTwo C → (∀ g ∈ C.gates, g.op ≠ .not) → Monotone2 C`.

The copy adds 485 KB and 4579 lines, with 45 kernel `decide` calls and 37 `maxHeartbeats 0` blocks. Upstream build time is unknown, so expect minutes rather than seconds. Checked files of about 0.5 MB are accepted (124924 is 493 KB and 125156 is 524 KB).

What the copy buys: with no NOT, `14 ≤ size`. Our `10 + #NOT ≤ size` already gives `size ≥ 14` when there are at least 4 NOTs. Three cases are left: one NOT at sizes 11 to 13, two NOTs at sizes 12 and 13, and three NOTs at size 13. Counted another way, at most 12 binary gates with 1 to 3 NOTs.

## 5. Can the technique cover 1 to 3 NOTs?

Not by reuse. The search and every pruning rule assume AND/OR only.
- `x9` and `k6` have only AND/OR steps. A NOT step needs a new constructor and a new soundness proof for every pruning rule.
- `gj`/`k6.cov` fails for NOT, which swaps the sides of a true/false pair. Dominance replacement (`m7`/`V0`) is false once a NOT sits downstream, and the rank order assumes AND/OR only.
- Restriction does survive. For `n ⊆ m`, `(m ^^^ x) &&& n = n ^^^ (x &&& n)`, so `x9.project` and `imp_inherit` carry over.
- The hint data (`so*`, shards, `Q` lists) comes from a generator that is not in the repository (`tools/` has none). Without it, even the monotone certificate cannot be regenerated for a changed statement.

Upstream has NOT-aware engines, and any of them is a better start than 124472. Copies are in `templates/`.

| file | engine | NOT handling | result |
|---|---|---|---|
| `V_meta_125152__k13` (369 KB, merge `8c0404f7903e`, table 19279872058) | same family as 124472 (`op d`, `C m S`, `Im`, `Bi`); `yh m T q n S` adds a step that inserts `a ^^^ m` | NOT budget `n` | at most 1 NOT, exactly 13 |
| `V_meta_124924__k14` (493 KB, merge `35dea3d2017c`, table 15163145737) | obfuscated `q*` names; `q1u6 nb mask roots target minimum` | NOT budget `nb` (here 1) | at most 1 NOT, refutes size ≤ 13. This is the only NOT-aware depth-13 proof I found. |
| `V_meta_125233__k13` (133 KB, table 11832392101) | "bose317" build/live engine (credit theorem `engine_credit_bose317_V_meta_124620_k12_Apache2`): about 95 to 100 true/false row pairs as samples, `uopP` = complement, enumeration of input sub-lists with projection plans and `nopt` | any number of NOTs | unrestricted, exactly 13 (refutes ≤ 12) |
| `V_meta_125342__k13` (279 KB, merge `c354bba37cfc`, table 7025194424) | restriction and gate elimination (`elimStep`, `relGate`, `HasCircuitSize`) on top of the build/live search | any number | unrestricted, exactly 13 |

Also from the scan:
- The bounded-NOT proofs 125040 and 125122 ignore their `notCount` hypothesis, so they actually prove unrestricted bounds.
- About 54 checked unrestricted rows (125152 to 125243, 125342) have values from 7 to 13, and none has 14. A sample of the at-most-one-NOT family turned up one 14 (124924).

## Verdict

- The monotone proof settles the no-NOT case at 14 and supplies the upper witness. Copying it inline is mechanical but large.
- For 1 to 3 NOTs at 13 gates or fewer, the closest route is the 124924 engine run with `nb = 3`, since that engine takes the NOT budget as a parameter. The other route is the bose317 engine run one level deeper than any checked run (13 instead of 12), which needs no split by NOT count. Both need a certificate generator that we would have to write (none is published) and a lot of kernel time. A run of the 124924 engine with `nb = 1` on this table would also settle L-meta-125039, if its value is 14.
- Caveat: 14 is not known to be the unrestricted minimum. A 13-gate circuit with 1 to 3 NOTs may exist. L-meta-125039 is still open, so nobody has ruled out 13 gates with a single NOT either. When compute resumes, first search for such a circuit, before any Lean work.
