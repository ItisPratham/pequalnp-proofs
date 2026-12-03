# L-meta-125441 upper bound search

Table 15088035712 (6x6), wires r0..r5 = 0..5, c0..c5 = 6..11, sample 6i+j. Desk bound 14 (monotone).
Row 0 and column 5 are empty; the core ones are r1{1,2,3,4} r2{1,4} r3{2,4} r4{0,1} r5{1,2,3}.

## Result so far
Best size found: **14** (equal to the desk bound, so no progress yet). `witness-14-s0.json` (monotone,
found by SAT in 25 s) is replayed by `mklean.py` and `Upper14.lean` passes `lake env lean` with
axioms [propext, Classical.choice, Quot.sound].

## Tools (all in this directory)
- `synth.py K [--distinct --ordered --productive --max-not N --min-not N --last-op OP --not-inputs --fix g:op:a[:b] ...]`:
  exact CaDiCaL synthesis on the 36 promised inputs (adapted from L-meta-124005/synthesize.py,
  uses the CaDiCaL dylib wrapper from L-meta-18683/synthesize.py). Writes `witness-K-sSEED.json`.
- `synth_cegar.py`: same encoding with samples added lazily (counterexample-guided). Slower here.
- `anneal.cpp` / `anneal_w.cpp` / `anneal2.cpp`: simulated annealing over fixed-size circuits (36-bit masks).
- `cover.py`: exact rectangle / cross-product cover search under a no-sharing cost model with NOT complements.
- `analyze.py`: scans annealer 14-gate solutions for pure row/col sub-ORs that a NOT could shorten.
- `mklean.py witness.json`: independent replay of the Lean semantics on all 36 `oneEach` inputs, writes `UpperK.lean`.
- Lean check: `cd lean && lake env lean ../.pnp/scout/L-meta-125441/upper/UpperK.lean`.

## Encoding assumptions (for reading SAT results)
K gates; gate g is wire 12+g; op one-hot {and,or,not}; operands left<=right chosen among earlier wires;
NOT has left==right; output = last gate; every non-output gate is read; two inputs on the same side with
different table lines are not both unread. `--distinct`: AND/OR operands differ. `--ordered`: adjacent
gates where the later one does not read the earlier are in (right,left) lexicographic order (same rule as
124005). `--productive`: no constant gate, no gate equal to an input or an earlier gate. All are
size-preserving normalizations, so an UNSAT would be a lower-bound hint, but **no UNSAT was obtained**.

## SAT runs (CaDiCaL, all on the 36 promised inputs). No run returned UNSAT.
| size | options | time limit | result |
|---|---|---|---|
| 14 | --distinct, seed 0 | 900 s | **SAT in 25 s** (witness-14-s0.json) |
| 14 | --distinct, seed 106 | 600 s | timeout (calibration: even the known size is seed-luck) |
| 14 | --distinct --ordered --productive | 600 s | timeout |
| 14 | --distinct --ordered --max-not 0 | 900 s | timeout |
| 14 | CEGAR (synth_cegar.py) --distinct --ordered | 280 s | timeout |
| 13 | --distinct (seeds 1, 103) | 900 s / 1500 s | timeout |
| 13 | --distinct --ordered (seeds 6, 104, 105) | 1200 s / partial | timeout |
| 13 | --distinct --ordered --productive | 600 s | timeout |
| 13 | --distinct --ordered --max-not 2 | 900 s | timeout |
| 13 | exactly 1 NOT, last gate and / or / not (3 runs) | 1500 s each | timeout |
| 13 | exactly 2 NOT | 1500 s | timeout |
| 13 | at least 3 NOT | 1500 s | timeout |
| 13 | NOT only on input wires or as output (`--not-inputs --min-not 1`) | ~20 min | timeout (stopped) |
| 13 | fixed mask: g0=or(r0,c5), g1=not(g0), out=and(g1,g11) (V1) | 1500 s | timeout |
| 13 | fixed g0=or(r0,c5), g11=or(g0,g10), out=not(g11) (V2) | 1500 s | timeout |
| 13 | fixed g0=not(r0), out=and(g0,g11) (V3) | 1500 s | timeout |
| 13 | fixed g0=not(c5), out=and(g0,g11) (V4) | 1500 s | timeout |
| 12 | --distinct | 1200 s | timeout |
| 12 | --distinct --ordered --productive | 600 s | timeout |
| 10 | --distinct --ordered | 100 s | timeout |

`synth_lit.py` (AND/OR gates over the 12 inputs and their 12 negations; cost = gates + distinct
negations read, each one NOT gate) runs: see the bottom of this file.

## Local search
- `anneal 14`: finds exact 14-gate circuits in about 1 minute per core (4 distinct ones in `seeds14.txt`,
  one of them uses a NOT: f = r4c0 OR (P AND NOT Q), P = r1|r3|r5|c1|c4,
  Q = r0|c0|c5|(c4|r3)&(c1|c3|r4|r5)).
- `anneal 13`, `anneal_w 13` (random reweighting), `anneal_seed` (start from a 14 with one gate deleted):
  about 2 core-hours total, best was always 1 wrong cell. No 13-gate circuit found.
- `cover.py ones`: exact cover by rectangles and cross products (R1|C1)&(R2|C2) with NOT-complemented
  row/col sets, no sharing between terms: optimum 14 (r4(c0|c1), (r1|r5)(c1|c2|c3), r2(c1|c4), (r1|r3)(c2|c4)).
  `cover.py zeros` (NOT of a cover of the 23 zeros) found no cover of cost <= 15 within 900 s.

## Hand analysis
Tried: NOT(r0|c5|Z) with Z a monotone cover of the core zeros; NOT(r0|r4|c0|c5|Z) OR r4(c0|c1) (needs Z<=5
for the 5 leftover zeros, Z needs >=6); CNF with 4 zero-rectangle clauses (about 20); masks NOT r0 / NOT c5
plus a core circuit; reshaping the SAT 14 cross product (r1|r5|c4|..)&(r2|r3|c1|c2|c3|..). None beat 14.

## Pause at 22:09 IST (coordinator request)
All solvers were SIGSTOPped by the coordinator (PIDs in `../paused.pids`); compute resumes around 22:39.
Suspended at that moment:
- `synth_lit.py 12 --neg 1 --distinct --ordered` (seed 301, 1500 s), `synth_lit.py 11 --neg 2 --distinct --ordered` (302),
  `synth_lit.py 10 --neg 3 --distinct --ordered` (303), each about 22 min in: no result yet.
- `synth_lit.py 12 --neg 1 --distinct` (311, 1200 s) and `synth_lit.py 11 --neg 2 --distinct` (312, 900 s), about 9 min in.
- `synth.py 13 --distinct` seeds 401, 402, 403 (900 s), about 9 min in.
- `anneal 13 600 91`, 3 min in.
- `anneal_seed` (seeded from the four 14s with one gate deleted) had already finished: 6.5e9 moves, best 1 wrong cell.
If CaDiCaL's limit is wall-clock, these will report TIMEOUT right after resume; rerun them then.

## Next encodings (planned, not run)
1. Cube-and-conquer for size 13: split `synth.py 13 --distinct --ordered` on the output gate (op and both
   operand wires, about 3 x C(24,2) cubes), short limit per cube, run cubes in parallel. Single monolithic
   calls are seed-luck dominated (size 14 was found in 25 s by one seed and timed out at 600-900 s by three others).
2. `synth_lit.py` with extra free-standing inputs for the complements of same-side pairs, NOT(a|b), each
   costing 2 when used. This covers the "NOT of a small OR of rows/cols" trick without internal NOT gates.
3. One-NOT shape f = Y | (P & ~Q), as in the 14-gate annealer solution: enumerate P = OR of a row set R and a
   col set C, then do an exact cover of P\f by zero rectangles and cross products (cover.py model with don't-cares
   on the other zeros). Count shared gates between P and Q by hand for the best few.
Hand attempts at shape 3 (R={1,3,5},C={1,4}; R={1,4,5},C={1,2,4}; R=all-but-0; P with c0 added) all cost >= 14.

## Phase 2 (from 22:39): decide the only open cases below 14
Facts used (from the coordinator): monotone circuits need 14 (upstream L-meta-124472, kernel-checked) and
Lean checks `10 + #NOT <= size` (lower/Bounds125441.lean). Open cases: size 11 with 1 NOT, 12 with 1-2,
13 with 1-3. A minimum circuit has no dead gate, so each case is "exactly S live gates, exactly n NOTs".

`decide.py S --nots P... --canon` encodes one cube (exact NOT positions); `cubes.py S n secs` runs all
canonical cubes in parallel and appends to `cubes.jsonl`. Encoding assumptions are listed in the decide.py
docstring; summary:
- NOT gates exactly at the listed positions; AND/OR gates read two distinct earlier wires; output = last gate;
  every non-output gate read; at most one row wire and one column wire unread;
- read budget: excess reads (reads of an already-read wire) <= B - 9, B = #AND/OR gates
  (total reads 2B+n, distinct wires read >= (S-1)+10);
- no NOT of a NOT;
- canonical form: NOTs of inputs form a prefix in increasing input order; every other NOT immediately follows
  the AND/OR gate it negates; consecutive AND/OR units that do not read each other are ordered by
  (right,left) operand key. Cubes enumerate all NOT position sets compatible with this form
  (11/1: 11 cubes, 12/1: 12, 12/2: 56, 13/1: 13, 13/2: 67, 13/3: 176).
Sanity check: canonical forms of two known 14-gate circuits (one with a NOT) are accepted when forced
(`canon.py`, `decide.py 14 ... --force`, SAT in 0.0 s).
