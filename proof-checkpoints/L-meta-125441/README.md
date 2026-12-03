# L-meta-125441: findings so far

Desk unit L-meta-125441 asks for the exact number of AND/OR/NOT gates (fan-in at most two, each reading
earlier wires) needed to compute 6x6 table 15088035712 on the 36 inputs with one active row and one active
column. The exact statement is in `notes/desk-row.json`.

```
......
.1111.
.1..1.
..1.1.
11....
.111..
```

We leased the unit on December 3, 2026 and handed it back with `missing_lemma`. The answer is between 10 and
14 gates. We expect 14: no search found anything smaller, and the proof of 14 is missing one lemma.

## Kernel-checked

Everything listed here builds with the pinned toolchain and Mathlib and depends only on `propext`,
`Classical.choice` and `Quot.sound`.

| Result | File |
|---|---|
| Every circuit has `10 + #NOT ≤ size`, so `10 ≤ size` for the exact lower half of the template | `lower/Bounds125441.lean` (`table15088035712_lower`, `table15088035712_not_weighted`) |
| A 10-gate circuit has no NOT, reads all of wires 1–10, and its output depends on 10 or 11 wires | `lower/Ten125441.lean` (`ten_gate_shape`) |
| A 14-gate circuit exists (the upper half at k = 14) | `upper/Upper14.lean` |
| NOT-free circuits need 14 gates | upstream L-meta-124472, `V_meta_124472__k14.lean`, merged in PR #137053 |

`lower/check.sh` rebuilds the lower bound from this folder in about 4 minutes. It compiles the L-meta-123881
modules in `lower/deps/` first, in the order given in `deps/ORDER`.

## The proof skeleton

`final/Skeleton.lean` states the exact k = 14 theorem with only the allowed imports. It inlines the
L-meta-124472 search for the NOT-free case, plus a lemma turning a NOT-free `FanInTwo` circuit into a
`Monotone2` one. It builds with one `sorry`, the lemma `notCase`: a circuit with at least one NOT needs 14
gates. The NOT-free part alone costs about 6 CPU minutes of the 20-minute check budget.

Given `10 + #NOT ≤ size`, `notCase` only has to rule out three shapes:

- 11 gates with exactly 1 NOT
- 12 gates with 1 or 2 NOTs
- 13 gates with 1, 2 or 3 NOTs

## Search results (numerical, not Lean-checked)

`upper/decide.py` encodes each case as SAT, with the NOT positions fixed and the circuit in canonical form.
The encoding assumptions are in its docstring and in `upper/STATUS.md`. Results are in `upper/cubes.jsonl`.

- 11 gates, 1 NOT: 10 of 11 position sets UNSAT, 1 timed out.
- 12 gates, 2 NOTs: 7 position sets UNSAT. The remaining sets were not run.
- 13 gates: every run timed out at 1,500 s, whether the NOT count was fixed or left free.
- About 2 core-hours of annealing and SAT found no circuit below 14. The best near misses were one cell
  wrong.

## Why `notCase` is still open

- SAT at 13 gates does not finish, so there is no LRAT certificate to replay.
- The upstream NOT-budget engine (L-meta-124924) is about 5,600 lines with no published hint generator.
- The upstream engine that allows any number of NOTs (L-meta-125233) has been checked only down to 12 gates. A C++ port of its
  search (`final/bose.cpp`) did not finish any 13-gate root in 7 minutes.

The route we would try next is a NOT-aware version of the L-meta-124472 sub-table search, with its own soundness proof
and hint generator, built so the NOT-free case shares the same run and the whole file fits the 20-minute
budget. `notes/upstream-NOTES.md` describes the upstream proofs in more detail.

The sibling unit L-meta-125039 (at most one NOT) would follow from the 1-NOT part of the same work.
