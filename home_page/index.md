---
layout: default
---

FTQCLean is a [Lean 4](https://lean-lang.org/) formalization of quantum error
correction and fault-tolerant quantum computation, built on
[Mathlib](https://github.com/leanprover-community/mathlib4). It covers
classical and quantum codes (linear codes and their bounds, the Pauli group and
its symplectic description, stabilizer, CSS and subsystem codes, topological,
hypergraph-product, lifted-product and balanced-product codes), the Clifford
group and stabilizer circuits, detector error models and decoding
(minimum-weight matching through Edmonds' blossom algorithm), threshold
theorems for concatenated and topological codes, magic-state distillation and
lattice surgery, constant-overhead constructions, and transversal algorithmic
fault tolerance. The library follows a fixed set of sources, each pinned to an
exact version: D. Gottesman's book draft *Surviving as a Quantum Computer in a
Classical World*, R. Trivedi's course notes, the threshold proofs of
Aharonov&ndash;Ben-Or, Aliferis&ndash;Gottesman&ndash;Preskill and
Dennis&ndash;Kitaev&ndash;Landahl&ndash;Preskill, the review of quantum
low-density parity-check codes by Breuckmann and Eberhardt, the papers of the
Harvard&ndash;QuEra collaboration on reconfigurable atom arrays, and papers on
magic-state distillation, cultivation and lattice surgery. The parts are
developed at varying levels of completeness; the coverage ledgers below record,
source by source, what is formalized.

## Relation to QICLean and TNLean

FTQCLean is the third library of a family. The finite-dimensional quantum
information theory it rests on &mdash; quantum channels, Kraus families, norms,
fidelity, entropies, gates and circuits on sites &mdash; is developed in
[QICLean](https://github.com/LionSR/QICLean), published at
[sirui-lu.com/QICLean](https://sirui-lu.com/QICLean/); FTQCLean depends on it
as an ordinary Lake package and does not duplicate it. The tensor-network
library [TNLean](https://github.com/LionSR/TNLean), published at
[sirui-lu.com/TNLean](https://sirui-lu.com/TNLean/), builds on QICLean in the
same way; FTQCLean does not import it.

## Paper-Gap Notes

Where the formalization deviates from a cited source &mdash; a missing
hypothesis, a wrong printed constant or sign, a scope restriction, a printed
claim refuted by a counterexample, a replacement proof route &mdash; the
deviation is recorded as a standalone mathematical note. The
[paper-gap notes](paper-gaps/) are indexed by status and by source; each note
has a stable link, a PDF, and a citation entry. The protocol is stated in the
[policy note](paper-gaps/policy.pdf) and in
[`docs/paper-gaps/README.md`](https://github.com/LionSR/FTQCLean/blob/main/docs/paper-gaps/README.md).

## Coverage Ledgers

Each ledger compares the numbered statements of its sources with the Lean
declarations, by reading the Lean statements, and records what is done,
restricted, open or excluded:

- [Gottesman, *Surviving as a Quantum Computer in a Classical World*](https://github.com/LionSR/FTQCLean/blob/main/docs/gottesman_coverage.md)
- [Trivedi's course notes](https://github.com/LionSR/FTQCLean/blob/main/docs/trivedi_coverage.md)
- [Aliferis&ndash;Gottesman&ndash;Preskill](https://github.com/LionSR/FTQCLean/blob/main/docs/coverage/agp.md)
- [Dennis&ndash;Kitaev&ndash;Landahl&ndash;Preskill, *Topological quantum memory*](https://github.com/LionSR/FTQCLean/blob/main/docs/coverage/dklp.md)
- [Breuckmann&ndash;Eberhardt, *Quantum low-density parity-check codes*](https://github.com/LionSR/FTQCLean/blob/main/docs/coverage/breuckmann_eberhardt.md)
- [Constant-overhead fault tolerance](https://github.com/LionSR/FTQCLean/blob/main/docs/coverage/constant_overhead.md)
- [Transversal fault tolerance and the atom-array papers](https://github.com/LionSR/FTQCLean/blob/main/docs/coverage/lukin.md)
- [Transversal gates, magic states and lattice surgery](https://github.com/LionSR/FTQCLean/blob/main/docs/coverage/magic_surgery.md)

## Error Correction Zoo

The code definitions of the library are linked to the entries of the
[Error Correction Zoo](https://errorcorrectionzoo.org) in
[`docs/eczoo.md`](https://github.com/LionSR/FTQCLean/blob/main/docs/eczoo.md),
with the relation of each Lean definition to its entry (the same code, an
instance, a family, a special case or a generalization).
