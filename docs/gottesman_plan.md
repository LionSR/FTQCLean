# Plan: formalizing Gottesman's book, coordinated with Trivedi's course notes

**Status.** Plan, written 2026-12-07. It records what the library covers today, what is missing,
and the order of work. Coverage statements were obtained by counting the source lines of the
modules in `FTQCLean/`; chapter titles of Gottesman's book from Chapter 10 on are inferred from
those source lines and are not checked against the book (see §6).

## 1. Sources

| Short name | Source | Local copy (not committed) | Role |
|---|---|---|---|
| **G** | D. Gottesman, *Surviving as a Quantum Computer in a Classical World*. The library cites the draft of 7 May 2024; a complete draft dated 31 March 2026 is posted on the author's page, and the author asks that the book be cited as "the 2026 draft". | not downloaded, see §6 | Spine: order of chapters, numbering of definitions and theorems |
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
| 9 | Concatenation, subsystem codes, further topics | T1 Part 2 §3 | `Stabilizer/Concatenation`, `Subsystem`, `Quantum/Code/Concatenation` | 46 | The remaining sections of the chapter; which ones is not known until the contents are read |
| 10 | Basics of fault tolerance | T1 Part 3 §1.1–1.2 | `FT/Location`, `FT/Noise` | 28 | Gadget conditions for gates, error correction, preparation, measurement as definitions with their composition lemmas |
| 11 | (not cited anywhere in the library) | T1 Part 3 §2.1 | — | 0 | The whole chapter |
| 12 | Transversal gates / fault-tolerant error correction | T1 Part 3 §2.1–2.4; T1′ notes 12 | `FT/Transversal` | 9 | Shor error correction with cat states, Steane error correction, Knill error correction, fault-tolerant state preparation and measurement |
| 13 | Magic states, universality | T1′ notes 11 | `Clifford/Hierarchy`, `FT/GateTeleportation`, `Codes/Quantum/TransversalInstances` | 30 | Eastin–Knill, if G states it; distillation beyond 15-to-1 |
| 14 | Threshold theorem | T1 Part 3 §1.3 | `FT/Threshold`, `FT/Counting` | 35 | The theorem is proved from an abstract level-reduction hypothesis. No concrete gadget set discharges it |
| 15 | Refinements of the threshold | — | `FT/Noise/Amplitude` | 2 | Most of the chapter |
| 16–18 | not known | — | — | 0 | Unknown |
| 19–20 | Topological codes, LDPC codes | T1 Part 2 §4–6; all of T2 | `Stabilizer/HGP`, `BivariateBicycle` | 1 | Lattice presentation of toric and planar codes, chain complexes, expander codes, decoders, quantum Tanner codes |
| 21– | not known | T1 outline: lattice surgery | — | 0 | Unknown |

Two findings from this table decide the order of work.

- **The static theory (Chapters 1–9) is nearly done; the fault-tolerance half is thin exactly
  where the threshold theorem needs it.** `FT/Threshold` proves the conclusion from level
  reduction, and nothing in the library builds gadgets that satisfy it. Chapters 11 and 12
  are the missing link.
- **The source lines are inconsistent.** 27 modules name the 7 May 2024 draft, others name no
  draft, and transversal gates are cited once as Section 12.1 and once under Chapter 10.
  Numbering may also have moved between the 2024 and 2026 drafts.

## 4. Work packages, in order

**W0. Pin the sources (small; first).**
Fix the 2026 draft as the edition; add G, T1, T1′, T2 to `docs/references.md` §2 with the
citation forms of §2 above; record the book's full contents, down to subsections, in a table
with one row per section and the columns "module" and "status". This table replaces §3 and is
the checklist for everything below. Re-check every existing `Gottesman, …` citation against
the 2026 numbering and make the form uniform. Blocked on reading the book (§6).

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

**W3. Fault-tolerant gadgets (large; the main work).**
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

**W4. Instantiate the threshold theorem (medium; after W3).**
Show that the W3 gadget set for [[7,1,3]] satisfies the level-reduction hypothesis of
`FT/Threshold/LevelReduction`: good extended rectangles are correct (T1 §1.3, G Chapter 14).
Exit: a threshold theorem with no hypothesis about gadgets, for concatenated [[7,1,3]], under
local stochastic noise, with an explicit lower bound on the threshold from the count of
malignant pairs of locations. This is the first statement in the library that a reader would
call "the threshold theorem".

**W5. Topological codes (medium; independent of W3–W4).**
Primary source T1 Part 2 §4–5.

1. The toric code on the `L × L` lattice by coordinates (T1 Def 4.1–4.2), `[[2L², 2, L]]`
   (Thm 4.3), and its identification with the existing hypergraph-product presentation.
2. Planar codes with rough and smooth boundaries, logical operators as paths, distance.
3. Holes and defects: the count of logical qubits (§5.3–5.4).
4. Rotated planar code (§5.6) and its parameters for general `d`. `docs/roadmap.md` lists
   the source for these parameters as open; T1 §5.6 is a candidate.
5. Minimum-weight matching correctness for the toric code (§4.2) as a statement about
   homology classes, without an algorithm.

**W6. Chain complexes and high-rate codes (large; independent of W3–W4).**
Primary sources T1 Part 2 §6 and T2, then the papers.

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
high-rate codes (second half of T2, not yet taught), Chapters 13 and 15 of G in full, and
whatever Chapters 16–18 and 21 onward turn out to contain.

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

1. **The book has not been read in this session.** The download of the 2026 draft was
   refused by the session's permission check. Chapter titles for 10 and above, the contents
   of Chapters 11, 16–18 and 21 onward, and all numbering are unverified. W0 cannot be done
   until the PDF is available in `References/Gottesman/`.
2. **The course files are in an uncommitted directory of a temporary machine.** They are
   third-party teaching material; whether they are committed (to a private repository), or
   re-downloaded when needed from `manifest.json`, is undecided.
3. Lecture 22 of NAT3045 (2026) has no slide link on the page.
4. NAT7038's page lists "Recap of Quantum Error Correction" and "Classical LDPC codes" under
   the same file.
