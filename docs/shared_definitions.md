# Shared definitions

Every development in this library (Gottesman's book, Aharonov–Ben-Or, the surface-code thresholds,
and the papers) builds on one set of definitions. Before you introduce a notion, find the
existing one and use it, or generalize it; do not set up a parallel core.

1. Paulis: `Pauli`/`QuditPauli`/`FieldPauli` (`GenPauli`), vectors `Symp`. Registers: `ι → X`, `∀ i, X i`.
2. Codes: `StabCode`, `CSSCode`, `SubsystemCode`; subspace `QCode` via `codeSpace`; distance `DistGE`/`distance`
   of these, `DistProblem` for check matrices. Block of a tower: `HilbertMB.BlockCode`.
3. Operators, channels, instruments: QICLean `KrausFamily` (`KFam` only inside `FT/ExRec`, through its bridge).
4. Circuits: Clifford `FlatCircuit`; timed/layered `TimedCircuit`; with classical memory `CMCircuit`
   (programs: `Kit.Prog`); Pauli-frame towers `STower.Circuit`/`FCircuit`. Semantics: a `KrausFamily`.
5. Noise: `IsLocalStochastic`; adversarial `NoisyCircuit` + `AdvNoise`; Pauli faults `FaultModel`; coherent
   `QNoise` (built by `QNoise.ofKraus`); Hamiltonian `HamNoise.HamModel`; leakage/loss `IsLRU`, `LossPattern`.
6. Decoders: classical `Decoder` on `DistProblem`; ideal `QCode.IdealDecoder` (= `BlockCode.D`, `filt`).
7. FT gadgets: `IsFTGate/IsFTPrep/IsFTEC`, `FTProtocol`; table of gadgets `Kit`. ExRecs: `FT/ExRec/Generic`,
   `HilbertMB.MBSim.Malignant`. `Book`/`Net` only inside `FT/AharonovBenOr`.
8. Levels and thresholds: every level theorem is a `LevelReduction` or a `LevelReduces`; every threshold is
   a corollary of `threshold_exists_level` / `statDist_le_thresholdRate_pow_of_exRecs` or a `BadFamily` bound.
9. Magic: `FCircuit`/`ILevel`/`MagicIn` in towers, `FTProtocol` gadgets, `DistTree` for distillation.
10. Do not declare a new `structure` for a circuit, a noise model, a code, a kit, a level or a realization.
    Search first: `git grep -nE 'structure .*(Circuit|Noise|Realization|Level|Kit|Code)' origin/main`.
11. If none fits: (a) add fields or a parameter to the canonical one, or (b) define yours as an instance
    of it with the map and the lemma that the canonical statement implies yours — in the same change.
12. If neither works, stop and report: the notion, the canonical one it is closest to, and what is missing.

When two developments already carry two versions of a notion, the version on `main` is
the one to keep; the other becomes an instance of it, with a map and a lemma relating the two
statements.
