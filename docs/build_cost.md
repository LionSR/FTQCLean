# Build cost of the heaviest modules

Wall-clock time and peak resident memory of single modules, each checked alone with

    /usr/bin/time -v lake env lean -DwarningAsError=true FTQCLean/Path.lean

on a machine with 4 cores and 15 GB, with Lean and Mathlib `v4.37.0-rc2` and the imports already
built. The profiler option `-Dtrace.profiler=true` was on in every run; it costs little.

Before and after refer to branch `claude/build-cost-heavy-modules`, one commit per module. No
statement used by another module changed.

## What the floor is

Importing Mathlib and the library already costs about **2.7 GB** of resident memory (the `.olean`
files are mapped into memory), in about 10 seconds. No module that imports Mathlib can reach the
target of 2 GB; the figures below are to be read against that floor.

In a `lake build` several modules run at once, so the peaks add up. The original three-hour build
came from four of these modules running together and exhausting the 15 GB. The times in the issue
were measured under that contention; alone, the same modules took far less time. The "before"
figures below were measured alone.

## The modules

| module (under `FTQCLean/`) | before | after | how |
|---|---|---|---|
| `FT/Postselection/MagicCheck/CoherentPhys` | 86 s, 12.0 GB | 35 s, 3.8 GB | tests on the lists instead of `Fin` indices; five chunk sums |
| `FT/Flag/Schedules/TwoFlagsDistance` | 114 s, 12.8 GB | 110 s, 4.7 GB | `core_four` split into 24 decisions |
| `FT/Tower/Codes/Steane/SigCheck` | 290 s, 11.2 GB | 79 s, 4.2 GB | each fault simulated from its position, record as a number |
| `FT/Tower/Codes/Steane/ECCheck` | 294 s, 11.5 GB | 86 s, 4.4 GB | the same |
| `FT/Postselection/MagicCheck/GSJCertificate` | 30 s, 7.6 GB | 36 s, 3.4 GB | ten chunks |
| `FT/Tower/Codes/D5/WRun` | 88 s, 8.7 GB | 69 s, 5.1 GB | four quarters through literal tableaux |
| `FT/Tower/Codes/D5/WCheckG` | 169 s, 7.1 GB | not changed | see below |
| `FT/Tower/Codes/BaconShor/TowerGadgets` | 95 s, 10.3 GB | 93 s, 4.9 GB | `roundL_single` split by basis and round |
| `Codes/Quantum/Transversal/QuadraticResidue47` | 95 s, 11.6 GB | 52 s, 6.5 GB | popcount of the mask at the leaves of the search |
| `FT/Flag/Codes/QRM15` | 70 s, 10.7 GB | 109 s, 5.0 GB | `dist_flag` one generator at a time (slower) |
| `Stabilizer/Measurement/GHZDoubleCheckTri7` | 62 s, 12.3 GB | 55 s, 5.0 GB | the enumeration split by constructor and time step |
| `Codes/Quantum/Distillation/BH49` | 96 s, 10.3 GB | 52 s, 5.1 GB | triples of columns on the printed codes; split by row |
| `Cert/RotatedSurfaceCircuit` | 315 s, 9.4 GB | 134 s, 4.7 GB | one pass over the fault list, in 14 chunks |

New shared lemmas:

* `FTQCLean/Cert/Chunks.lean`: `Chunks.all_of_chunks` and `Chunks.sum_of_chunks`, a test or a
  sum over a list from its chunks, each chunk its own kernel decision.
* `FTQCLean/FT/Tower/Certificates/Reflect/Skip.lean`: `Reflect.runBits`, the bit-mask simulation
  of a single fault started at its position, with the record as the bits of one number, and its
  agreement with `Reflect.run` (`run_single`, `testBit_runBits_single`, `runBits_single_fst`).
* `Packed.colMapOK_of_zip` in `FTQCLean/Cert/PackedCircuit.lean`.

## Not done

* `FT/Tower/Codes/D5/WCheckG`: every kind costs about 14 s, most of it in
  `CSS.Numbering.certOK`, which runs the certificate search `Reflect.search` inside the statement
  `wNum.kindOK … = true`. Any proof of that statement must evaluate the search. Checking a literal
  certificate instead, as `WCheckE` does for error correction, needs a change of the statement
  of `kindOK_wNum` and of its users.
* `FT/Flag/Codes/QRM15` became slower (70 s to 109 s) in exchange for half the memory: each of the
  fourteen decisions repeats a setup of about 4 s (the Paulis of the generators, as functions on
  `QRM15Point`). Two halves gave 79 s and 7.0 GB.
* `FT/Flag/Schedules/TwoFlagsDistance` and `Cert/RotatedSurfaceCircuit` are near or above two
  minutes. A bit-level checker for `core_four`, along the lines of `FlagSchedule.check`, and a
  faster packed propagation would bring them down.
* Peak memory stays between 3.4 and 6.5 GB, above the target of 2 GB and the floor of 2.7 GB.
* Seven modules of the list are edited on another branch and were left alone: `FT/Tower/Codes/D5/ECFT`,
  `Stabilizer/Bounds/RainsSmall`, `FT/Tower/AGP/MalignantPairs`, `FT/Tower/Codes/Hamming/Q15Checks`,
  `FT/Tower/AGP/FigureCount`, `Codes/Quantum/Small/KnillC4C6`,
  `Codes/Quantum/Distillation/BH49Enumerator`.
* `FTQCLean.lean` is edited on another branch, so the two new modules are not listed there. They
  are reached through the modules that import them; add `import FTQCLean.Cert.Chunks` and
  `import FTQCLean.FT.Tower.Certificates.Reflect.Skip` to it when the branches are merged.
* `scripts/redundant.lean` of QICLean was not run (it needs a QICLean checkout and about 14 GB).
