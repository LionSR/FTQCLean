# Plan: formalizing Gottesman's book, coordinated with Trivedi's course notes

**Status.** Plan, written 2026-12-07; the status of each work package was updated on
2026-12-08 (§4). Section 3 is the count of 2026-12-07 and is not updated. It records what the
library covered then, what was missing, and the order of work. Coverage statements were obtained by counting the source lines of the
modules in `FTQCLean/`. Chapter and section titles of Gottesman's book are those of the contents
pages of the draft dated 31 March 2026; individual numbered results have not yet been compared.

## 1. Sources

| Short name | Source | Local copy | Role |
|---|---|---|---|
| **G** | D. Gottesman, *Surviving as a Quantum Computer in a Classical World*. The library cites the draft of 7 May 2024; a complete draft dated 31 March 2026 is posted on the author's page, and the author asks that the book be cited as "the 2026 draft". | `References/Gottesman/QECCbook-2026.pdf` (377 pages) | Spine: order of chapters, numbering of definitions and theorems |
| **T1** | R. Trivedi, NAT3045 *Quantum Error Correction and Fault Tolerance* (MPQ/TUM, Summer 2026): Preliminaries, Parts 1–3, 25 lectures of slides, 11 tutorials with solutions, practice exam | `References/Trivedi/NAT3045-2026/` | Second source for the core; first source for topological codes and chain complexes |
| **T1′** | The same course, Summer 2025: 12 sets of notes, 22 lectures, 9 tutorials | `References/Trivedi/NAT3045-2025/` | Only for what the 2026 notes drop: GF(4) codes in full, and "Clifford unitaries, universal computation with magic states" |
| **T2** | R. Trivedi, NAT7038 *High-rate codes: construction and logical operations* (from 26 October 2026, in progress): notes on classical LDPC codes, hypergraph product codes, quantum Tanner codes; 5 lectures; 4 tutorials | `References/Trivedi/NAT7038/` | First source for expander codes and their decoders; reading order for the qLDPC papers |

`References/Trivedi/manifest.json` lists the 120 downloaded files with the Drive identifier and
the label each has on the course page. The papers T2 is based on (Sipser–Spielman; Tillich–Zémor
0903.0566; Bravyi–Hastings 1311.0885; Kovalev–Pryadko; Hastings–Haah–O'Donnell 2009.03921;
Panteleev–Kalachev 2012.04068; Dinur et al. 2111.04808; Leverrier–Zémor 2202.13641;
Cohen et al. 2110.10794) stay the primary sources for their theorems, as in
`docs/references.md`.

## 2. Division of labour between the sources

1. **G gives the statement and its number.** Every declaration that formalizes a result of the
   book cites `Gottesman (2026 draft), Theorem n.m`. The faithfulness rule is checked against
   G's hypotheses.
2. **T1 gives a second statement where it has one.** The docstring adds
   `Trivedi NAT3045 (2026), Part p, Theorem n.m`. Where T1 states a result with different
   hypotheses (for instance qubits only, distance 3 only), the Lean theorem follows G and the
   T1 form is a corollary, stated only if something uses it.
3. **T1 and T2 are the primary source where G is thin or the library has gone elsewhere.**
   This is the case for: the toric code by explicit lattice coordinates (T1 Part 2 §4), planar
   and rotated surface codes, defects and holes (§5), CSS codes as chain complexes and the
   product complex (§6.1–6.2), the expander mixing lemma and the edge-bit Tanner code
   (§6.3, T2 Recap §2–5), the flip decoder, quantum expander codes and their decoder
   (T2 HGP §3), quantum Tanner codes (T2).
4. **The quantum-information preliminaries are not FTQCLean's.** Purifications, Uhlmann,
   Naimark, fidelity, trace distance, Holevo–Helstrom, Stinespring, the diamond norm
   (T1 Preliminaries §1–2) belong in QICLean. The first step is an audit of what QICLean
   already has; only the gaps are formalized, there.
5. **Tutorials feed the catalogue.** A tutorial problem that computes the parameters,
   stabilizers or logical operators of a specific code becomes a kernel-checked instance in
   `Codes/`, with the tutorial cited. Problems that are exercises in a proof technique are
   not formalized.

## 3. Coverage today

49,701 lines, no `sorry`. "Cites" is the number of source references to that chapter in
module text, a rough measure of how much of the chapter is touched.

| G chapter | Topic | Trivedi | Modules | Cites | Missing |
|---|---|---|---|---|---|
| 1 | Quantum errors, channels, error models | T1 Prelim §2, Part 1 §1 | `Quantum/Channel`, `Quantum/Code/Erasure` | 43 | Repetition code and its failure probability as a statement (T1 Part 1 §1.1) |
| 2 | Quantum error correction conditions, distance | T1 Part 1 §2 (Thm 2.2, 2.3, 2.5, 2.7, 2.10) | `Quantum/Code` | 67 | Check that local indistinguishability (T1 Thm 2.10) is present in T1's form |
| 3 | Stabilizer codes | T1 Part 1 §4 (Thm 4.3–4.12) | `Pauli`, `Stabilizer` | 180 | Nothing known; audit against T1 Thm 4.12 (`N(S)/S ≅ P_k`) |
| 4 | Classical codes | T1 Part 1 §3 | `Classical`, `Codes/Classical` | 128 | — |
| 5 | CSS codes, GF(4) codes | T1 Part 2 §1–2; T1′ GF(4) notes | `Stabilizer/CSS`, `GF4`, `GraphState` | 59 | T1 Thm 2.4 (CSS error correction operation with `2 e_X < d_Z⊥`) as stated; quantum Hamming family from GF(4) Hamming codes (T1 Thm 1.8) |
| 6 | Clifford group, encoders | T1 Part 3 §2 (Thm 2.2, 2.3) | `Clifford` | 143 | — |
| 7 | Bounds | T2 Recap Lemma 3.2 | `Stabilizer/Bounds`, `MacWilliams`, `Quantum/Code/Singleton` | 45 | Linear-programming bound, if G has it |
| 8 | Qudits and generalizations | — | `Pauli/Qudit` | 22 | Qudit stabilizer codes beyond the Pauli group |
| 9 | Concatenated codes (9.1), convolutional codes (9.2), information-theoretic approach (9.3) | T1 Part 2 §3 | `Stabilizer/Concatenation`, `Quantum/Code/Concatenation` | 46 | 9.2 and 9.3. The library cites "Section 9.3" for subsystem codes, which is wrong in both drafts; subsystem coding is 18.3, an unwritten section |
| 10 | Basics of fault tolerance: the scenario, formal definition, statement of the threshold theorem for the basic model | T1 Part 3 §1.1–1.2 | `FT/Location`, `FT/Noise` | 28 | The formal definition (10.2) for gate, error-correction, preparation and measurement gadgets with composition lemmas |
| 11 | Transversal gates: for stabilizer codes, the 7-qubit code, CSS codes and measurement | T1 Part 3 §2.1 | `FT/Transversal` (cited under Chapters 10, 12, 13) | 0 | Re-cite; 11.2–11.5 compared item by item |
| 12 | Fault-tolerant Pauli measurement (12.1), Shor (12.2), Steane (12.3), Knill (12.4) error correction, efficiency (12.5) | T1 Part 3 §2.2–2.4; T1′ notes 12 | — (the 9 cites to "12.1" are about transversal gates) | 9 | The whole chapter |
| 13 | Preparation of encoded stabilizer states (13.1), gate teleportation (13.2–13.3), Clifford eigenstates by measurement (13.4), magic state distillation (13.5) | T1 Part 3 §2.3; T1′ notes 11 | `Clifford/Hierarchy`, `FT/GateTeleportation`, `Codes/Quantum/TransversalInstances` | 30 | 13.1, 13.3, 13.4 |
| 14 | Threshold theorem: adversarial errors, good and bad extended rectangles, correctness, incorrectness, probability of a bad rectangle, level reduction, concatenation | T1 Part 3 §1.3 | `FT/Threshold`, `FT/Counting`, `FT/Tower` | 35 | 2026-12-07: proved from an abstract level-reduction hypothesis. Since then: the circuit-level tower `FT/Tower` (see W4) |
| 15 | Assumptions re-examined: Solovay–Kitaev, short-range gates, slow measurement, fresh ancillas, parallelism, leakage, biased errors, non-Markovian errors | — | `FT/Noise/Amplitude` | 2 | Nearly all of the chapter (42 pages) |
| 16 | Other topics in fault tolerance | — | — | 0 | Not written in the draft (section titles only) |
| 17 | Topological codes: toric and surface codes (17.1), decoding (17.2), fault tolerance with surface codes (17.3); 36 pages | T1 Part 2 §4–5; T1 outline, lattice surgery | `Stabilizer/HGP` (surface and toric codes as products) | 0 | The whole chapter |
| 18–21 | Other methods of error control, channel capacity, graph states, cryptography | — | `Stabilizer/Subsystem`, `GraphState` | 1 | Not written in the draft. The one cite, "Chapter 20" for the hypergraph product, is wrong: Chapter 20 is graph states |
| — | Quantum LDPC and high-rate codes: **not in the book** | T1 Part 2 §6; all of T2 | `Stabilizer/HGP`, `BivariateBicycle` | — | Chain complexes, expander codes, decoders, quantum Tanner codes; T1, T2 and the papers are the only sources |

Two findings from this table decide the order of work.

- **The static theory (Chapters 1–9) is nearly done; the fault-tolerance half is thin exactly
  where the threshold theorem needs it.** `FT/Threshold` proves the conclusion from level
  reduction, and nothing in the library builds gadgets that satisfy it. Chapters 11 and 12
  are the missing link.
- **Some source lines match neither draft.** Chapters 1–15 have the same sections and the same
  count of numbered results per chapter in the 7 May 2024 and 31 March 2026 drafts, so the
  numbering has not moved. But transversal gates are cited as Section 12.1 (they are Chapter
  11), subsystem codes as Section 9.3 (9.3 is the information-theoretic approach; subsystem
  coding is an unwritten section, 17.2 in 2024 and 18.3 in 2026), and level reduction as
  Section 14.3 (it is 14.6). Every citation has to be checked against the text, not
  renumbered mechanically.
- **The book ends, in substance, at Chapters 15 and 17.** Chapters 16 and 18–21 are section
  titles only, and there is no chapter on LDPC codes. For W6 the book is not a source at all.

## 4. Work packages, in order

**W0. Pin the sources (small; first).**
Fix the 2026 draft as the edition; add G, T1, T1′, T2 to `docs/references.md` §2 with the
citation forms of §2 above; record the book's full contents, down to subsections, in a table
with one row per section and the columns "module" and "status". This table replaces §3 and is
the checklist for everything below. Re-check every existing `Gottesman, …` citation against
the 2026 numbering and make the form uniform.

**W1. Close Part I of the book (small to medium).**
Per chapter, list the numbered definitions, theorems and propositions not yet in the library,
from the W0 table, and close them. Add the T1 cross-references in the same pass. Known
items: the CSS correction statement, quantum Hamming codes from GF(4), the repetition code
as a worked failure-probability statement, the remaining sections of Chapters 8 and 9.
Exit: every numbered result of Chapters 1–9 has a row with a declaration name, or a reason
for exclusion.

**W2. QICLean preliminaries audit (small; parallel to W1).**
Compare T1 Preliminaries (Defs 1.1–2.4, Thms 1.2–2.2) with QICLean. Open QICLean issues for
what is missing. FTQCLean statements use QICLean's distance notions; nothing is restated.

**W3. Fault-tolerant gadgets (large; the main work).** Status: items 1–6 done in the
Kraus-family model `FT/Gadget/` for Pauli faults (Shor error correction for `t = 1`, Steane
error correction, verified preparation, transversal gates and measurement), and as frame
gadgets in `FT/Tower/FrameGadget.lean`; open items are in `docs/trivedi_coverage.md`.
Order follows T1 Part 3 §2, which is the shortest complete path, with G Chapters 10–12 giving
the general statements.

1. Gadget conditions: the properties of a fault-tolerant gate, error-correction, preparation
   and measurement gadget, in the `r` faults / `s` errors form (T1 §2.2 states them for
   distance 3; G for general `t`). State for general `t`.
2. Transversal gates satisfy the gate conditions (extends `FT/Transversal`).
3. Syndrome measurement: the one-ancilla circuit measures a Pauli; it is not fault tolerant
   (a counterexample fault). Cat-state measurement; verification of the cat state.
4. Shor error correction: repeated syndrome extraction, the agreement rule, proof of the
   error-correction conditions.
5. Steane error correction for CSS codes (T1 §2.4), and Knill error correction if G has it.
6. Fault-tolerant preparation of encoded states and fault-tolerant measurement (T1 §2.3).

Exit: for the [[7,1,3]] code, a complete gadget set for a universal gate set, each gadget
proved to satisfy its condition.

**W4. Instantiate the threshold theorem (medium; after W3).** Status: the threshold theorem
for concatenation by a fixed set of gadgets is proved at circuit level
(`FTQCLean.Tower.Gadgets.toleratesRate_iterate`, `FT/Tower/Threshold.lean`, `t = 1`), with no
hypothesis on the circuit or on a level, under six hypotheses on the fixed fragments. For the
[[7,1,3]] gadgets of `FT/Tower/Steane/`, `IsWellFormed`, `IsFT`, `IsFrameLogical` and
`IsTracked`, `IsLogical` and `SupportedIn` are all proved, so the threshold theorem holds for
the Steane code with no hypothesis (`FTQCLean.Tower.Steane.steane_toleratesRate`, rates
`p < 1/183921`). The exit below is reached for the model of `FT/Tower` (non-adaptive
stabilizer circuits, Pauli faults).
Show that the W3 gadget set for [[7,1,3]] satisfies the level-reduction hypothesis of
`FT/Threshold/LevelReduction`: good extended rectangles are correct (T1 §1.3, G Chapter 14).
Exit: a threshold theorem with no hypothesis about gadgets, for concatenated [[7,1,3]], under
local stochastic noise, with an explicit lower bound on the threshold from the count of
malignant pairs of locations. This is the first statement in the library that a reader would
call "the threshold theorem".

**W5. Topological codes (medium; independent of W3–W4).** Status: items 1–4 done
(`Codes/Quantum/ToricLattice`, `Planar`, `PlanarHoles`, `Rotated`; the rotated code of odd
distance with its exact parameters is `rotatedSurfaceCode`); items 5–6 open.
Sources: G Chapter 17 for statements and numbering, T1 Part 2 §4–5 for the explicit lattice
constructions.

1. The toric code on the `L × L` lattice by coordinates (T1 Def 4.1–4.2), `[[2L², 2, L]]`
   (Thm 4.3), and its identification with the existing hypergraph-product presentation.
2. Planar codes with rough and smooth boundaries, logical operators as paths, distance.
3. Holes and defects: the count of logical qubits (§5.3–5.4).
4. Rotated planar code (§5.6) and its parameters for general `d`. `docs/roadmap.md` lists
   the source for these parameters as open; T1 §5.6 is a candidate.
5. Minimum-weight matching correctness for the toric code (§4.2, G 17.2) as a statement about
   homology classes, without an algorithm.
6. Fault tolerance with surface codes (G 17.3), after W3.

**W6. Chain complexes and high-rate codes (large; independent of W3–W4).** Status: items 1–6
done as far as the notes go (the distance of quantum Tanner codes is not in the notes); the
chain complexes are bridged to `BasedComplex` of `Stabilizer/Homological`.
Sources: T1 Part 2 §6 and T2, then the papers. The book has no chapter on this.

1. CSS codes as three-term complexes over `F₂`; homology and cohomology; `k` and `d` in
   these terms (T1 Defs 6.1–6.4). Use Mathlib's homological algebra only if it does not cost
   computability; the existing check-matrix code layer stays the definition.
2. Product complex and Künneth for 1D ⊗ 1D (T1 Def 6.5, Thm 6.6–6.7); re-derive the existing
   `Stabilizer/HGP` parameters as a corollary, so that the two presentations are tied.
3. Spectral expanders, the expander mixing lemma (T1 Thm 6.9, T2 Lemma 2.2), edge-bit Tanner
   codes and their distance (T1 Thm 6.10, T2 Lemma 2.3). Check Mathlib for the mixing lemma
   first.
4. Parallel flip decoding of the edge-bit Tanner code (T2 Thm 5.1).
5. Quantum expander codes: constant rate, distance `Θ(√n)`, the small-set-flip decoder
   (T2 HGP §3, Lemma 3.1).
6. Left–right Cayley complexes and quantum Tanner codes: the CSS condition (T2 Thm 1.1),
   rate. The distance theorem is a separate, later target with Leverrier–Zémor as source.

T2 is in progress. Items 4–6 are restated against the notes when the course ends; the notes
on quantum Tanner codes are two pages today.

**W7. Logical operations (later).**
Lattice surgery (T1 outline, Part 3; no notes yet in the 2026 files), logical operations in
high-rate codes (second half of T2, not yet taught), the rest of Chapter 13 and Chapter 15 of
G (Solovay–Kitaev first, since 15.1 is self-contained), and Chapters 16 and 18–21 when the
author writes them.

Order and parallelism: W0 first. Then W1 and W2 together. W3 → W4 is one line; W5 and W6
are two more, and the three lines do not depend on each other.

## 5. Relation to the existing design documents

`docs/roadmap.md` plans a different product: an executable kernel, certificates, machines,
and the thresholds F1, F2, C1, C2 for qLDPC memories. The directory tree that exists
(`Stabilizer/`, `Quantum/`, `FT/`, `Codes/`) follows the book, not that design. This plan
does not resolve the difference. It treats the book formalization as the textbook layer of
the library; W4 and W6 produce what the roadmap's F2 needs as input (a worked threshold
proof, and the code families). `README.md` still says the repository has no Lean code and
should be corrected in W0.

## 6. Open points

1. Numbered definitions and theorems of the book have not been compared with the library one
   by one; that is W0.
2. The course files and the book draft are committed under `References/`. They are third-party
   material; the repository should stay private while they are in it.
3. Lecture 22 of NAT3045 (2026) has no slide link on the page.
4. NAT7038's page lists "Recap of Quantum Error Correction" and "Classical LDPC codes" under
   the same file.
