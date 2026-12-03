# L-meta-125441 final file (k = 14): status

Checkpoint 23:05 IST, 3 Dec (final for this run). Scratch only; nothing placed under `lean/PEqualNP/Outside/`.

## Done

- `Skeleton.lean`: the exact k = 14 template, theorem `PEqualNP.Outside.V_meta_125441__k14`,
  all helpers inside `namespace PEqualNP.Outside.V_meta_125441__k14`, allowed imports only.
  - upper half: 124472's 14-gate monotone witness (AND/OR only, so `FanInTwo`).
  - NOT-free circuits: 124472's monotone search inlined verbatim (namespace renamed, `private`
    dropped, `CircuitLowerBounds` import dropped) plus `mono_of_noNot`.
  - circuits with at least one NOT: `notCase`, **`sorry`**. This is the whole remaining gap.
- `lake env lean Skeleton.lean`: exit 0, no errors; the only `sorry` warning is `notCase`.

## Not done: the NOT case

`notCase` needs a kernel-checked refutation of every circuit with 1 to 3 NOT gates and at most
13 gates (with the 10 + #NOT bound from `../lower`), or of every circuit of size <= 13.
No upstream engine fits without a new certificate generator:

- 124924 (NOT budget, depth 13): ~5600 obfuscated lines; the hint/shard data format has no
  published generator. Not adaptable in the time left.
- bose317 / 125233 (unrestricted, generic soundness, no hints): replicated in C++ (`bose.cpp`, same
  `nopt`/`kidsL` semantics on 36-bit tables, all 299 pairs). Measurements below.
- SAT: the `upper/` CaDiCaL runs at size 13 time out (1500 s) even with fixed NOT counts, so no
  LRAT route.

## Measurements

| what | result |
|---|---|
| bose317 replica, upstream table 11832392101, k = 12, its 95 sample pairs | root 0x6df alone: 2.6 M nodes |
| bose317 replica, our table, k = 12 | roots 0x7df..0x7fd: 7k-19k nodes each; root 0x7fe (R1-R5, C0-C4) did not finish in 5 min |
| bose317 replica, our table, k = 13 | roots 0xfff (all 12 wires, slack 2), 0xffe, 0x7ff, 0x7fe: none finished in 7 min wall (~3.5 CPU-min each); stopped |
| `Skeleton.lean` build (load average 30-85 from other jobs) | 654 s wall, 355 s CPU (`skeleton.log`) |

## Verdict

The NOT case is not reachable in this lease. The monotone half alone costs ~6 CPU-min of the
20-min budget, and the bose317 search one level deeper does not finish even in C++ on the easiest
k = 13 root. Finishing needs a NOT-aware mask-chain engine (124472 style, with NOT steps and
restriction `(m ^^^ x) &&& n = n ^^^ (x &&& n)`) plus its own hint generator, and the monotone
part should then be folded into that engine to stay under 20 min. That is multi-day work.
