<div align="center">

# FTQCLean

<p><b>Quantum error correction and fault-tolerant quantum computation, formalized in Lean 4.</b></p>

<p>
  <a href="https://github.com/LionSR/QICLean">QICLean</a> ·
  <a href="https://github.com/LionSR/TNLean">TNLean</a> ·
  <a href="docs/architecture.md">Architecture</a> ·
  <a href="docs/paper-gaps/">Paper-gap notes</a>
</p>

</div>

**FTQCLean** is a [Lean 4](https://lean-lang.org/) library built on [Mathlib](https://github.com/leanprover-community/mathlib4) (Lean `v4.37.0-rc2`) and the companion quantum-information library [QICLean](https://github.com/LionSR/QICLean). It formalizes quantum error-correcting codes, stabilizer and Clifford theory, circuit-level noise models, fault-tolerant gadgets, and threshold theorems: concatenated thresholds and their overhead, the Aharonov–Ben-Or theorem for polynomial codes, Knill's C4/C6 scheme, surface-code computation by lattice surgery, and constant-overhead fault tolerance. Much of the fault-tolerance material follows D. Gottesman's book draft *Surviving as a Quantum Computer in a Classical World*.

FTQCLean is the third library in the family with QICLean and [TNLean](https://github.com/LionSR/TNLean) and uses the same conventions: docstrings cite the source theorem they formalize, hypotheses match the cited statement, and discrepancies found against cited sources are written up in [`docs/paper-gaps/`](docs/paper-gaps/). It imports QICLean but not TNLean. The library has about 2,200 modules and contains no `sorry`; unfinished target statements live in the separate `FTQCSkel` library under [`skeleton/`](skeleton/). The entire library loads as a single import:

```lean
import FTQCLean
```

## What is formalized

### Codes

- **Classical codes:** linear codes over finite fields, Hamming, Reed–Muller, Reed–Solomon, and convolutional codes, MacWilliams identities, and the Singleton bound.
- **Stabilizer codes:** qubit and qudit Pauli groups and their symplectic representation, stabilizer, CSS, subsystem, and codeword-stabilized codes, codes over GF(4), concatenation, local Clifford equivalence of graph states, and code-counting and hashing bounds, including the entanglement-assisted case.
- **Code families:** small codes, the Steane and five-qubit codes, Bacon–Shor, color codes, bivariate bicycle and hypergraph-product codes, Floquet codes, and surface and toric codes with their detectors, matching decoders, and readout.

### Clifford circuits and simulation

- **Clifford group:** generation, counting, tableau simulation (Aaronson–Gottesman), CNOT and layered synthesis, encoders, and the Clifford hierarchy.
- **Circuits and noise:** flat circuits with locations, detector error models, Kraus marginals and the Born rule, atom loss, and addressed fault histories.
- **Decoding:** Edmonds' blossom algorithm with matching duality and matching certificates, used by the toric and surface-code decoders.

### Fault tolerance and thresholds

- **Concatenated thresholds** (Gottesman Ch. 14; Aliferis–Gottesman–Preskill): extended rectangles, malignant-set counting, level reduction, and the threshold and polylogarithmic-overhead theorems (`FTQCLean/FT/ThresholdTheorem.lean`):

```lean
theorem ConcatThreshold.threshold_exists_level {N : ℕ} {ε C p : ℝ}
    (hN : 1 ≤ N) (hε : 0 < ε) (hC : 0 < C) (hp0 : 0 ≤ p) (hp : p < C⁻¹) :
    ∃ L : ℕ, (N : ℝ) * levelErr C 2 p L ≤ ε
```

- **Gadgets:** verified ancilla and cat-state preparation, Steane, Shor, and Knill error correction, fault-tolerant measurement, transversal gates, gate teleportation, magic-state injection, and distillation.
- **Threshold schemes:** concatenated towers for Clifford and universal gate sets under stochastic, coherent, and block-local CP noise; the Aharonov–Ben-Or theorem for polynomial codes; Knill's C4/C6 scheme with postselection and flagged decoding; surface-code computation by lattice surgery, patch rotation, and code growth; and constant-overhead fault tolerance (Gottesman 2014). Composable statements are given as statistical distance from the ideal output, in the form of He–Nguyen–Pattison.
- **Universality and synthesis:** the Solovay–Kitaev theorem for `SU(D)` with its running time, exact synthesis, Eastin–Knill, and encoded universality from exchange interactions (`FTQCLean/FT/SolovayKitaev/SpecialUnitary.lean`):

```lean
theorem SolovayKitaev.solovayKitaev_specialUnitary {S : Set SU[n]} (hS : IsInvClosed S)
    (hdense : Dense (Subgroup.closure S : Set SU[n])) :
    ∃ K : ℝ, ∀ (U : SU[n]) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∃ l : List SU[n], IsWord S l ∧ ‖((l.prod : SU[n]) : Matrix n n ℂ) - U‖ < ε ∧
        (l.length : ℝ) ≤ K * Real.log (1 / ε) ^ skExponentM (Fintype.card n - 1)
```

### Channels and cryptography

- **Quantum codes and channels:** the Knill–Laflamme conditions, approximate error correction, recovery maps, erasure correction, quantum and entanglement-assisted capacities with converses, no-cloning, decoherence-free subspaces and noiseless subsystems, entanglement distillation, and quantum repeaters.
- **Cryptography:** BB84 and QKD security, authentication, secret sharing and verifiable quantum secret sharing, and multiparty quantum computation.

## Organization of the source

| Path | Contents |
| --- | --- |
| `FTQCLean/ForMathlib` | Mathlib candidates: connected-set counting, binomial tails, Krawtchouk polynomials, total variation distance (stated on QICLean's), GF(4), symplectic bases. |
| `FTQCLean/Binary` | Linear algebra over F₂, Edmonds' blossom algorithm, matching duality and certificates. |
| `FTQCLean/Symplectic`, `.../Pauli`, `.../Clifford` | Symplectic spaces, qubit and qudit Pauli groups, the Clifford group, tableaux, synthesis, and the Clifford hierarchy. |
| `FTQCLean/Classical` | Classical linear codes and their bounds. |
| `FTQCLean/Stabilizer` | Stabilizer, CSS, subsystem, and graph-state theory; code families; MBQC; hashing bounds. |
| `FTQCLean/Codes` | Concrete codes: small codes, Steane, surface and toric codes, magic-state distillation and factories, Knill C4/C6. |
| `FTQCLean/Circuit` | Flat circuits, detector error models, Kraus marginals, loss, fault histories. |
| `FTQCLean/Quantum` | Quantum codes and channels, capacities, decoherence-free subspaces, exchange-only universality. |
| `FTQCLean/FT` | Locations and noise, exRecs, gadgets, thresholds and towers, Aharonov–Ben-Or, Knill, surface-code computation, constant overhead, Solovay–Kitaev. |
| `FTQCLean/Crypto` | QKD, authentication, secret sharing, multiparty computation. |
| `FTQCLean/Semantics`, `.../Machine`, `.../Cert` | Denotation into QICLean circuits and loss semantics; atom arrays and schedules; kernel-checked certificates. |
| `tests/` | Regression files for concrete instances (Aharonov–Ben-Or, Steane, surface-code seams, toric code). |
| `skeleton/` | `FTQCSkel`: target statements with `sorry` proofs, not built by `lake build`; see [`skeleton/README.md`](skeleton/README.md). |
| `docs/` | Design documents and paper-gap notes. |

## Building

The Lean version is pinned in [`lean-toolchain`](lean-toolchain); Mathlib and QICLean are pinned in [`lakefile.toml`](lakefile.toml) and [`lake-manifest.json`](lake-manifest.json).

```bash
# Download prebuilt Mathlib artifacts before building.
lake exe cache get

# Build the default library target (FTQCLean); warnings are errors.
lake build

# Build a single module.
lake build FTQCLean.FT.ThresholdTheorem
```

On a shared machine, run Lean through `tools/lake.sh`. It passes on only `build`, `lean`, and `env lean`, mounts the shared packages read-only, and limits the number of concurrent compilations with `tools/slot.sh`. `tools/new_tree.sh` creates a private working tree that reuses the existing build outputs.

```bash
tools/lake.sh lean tests/SteaneWiring.lean
```

The root file [`FTQCLean.lean`](FTQCLean.lean) imports every module of the library and is generated: after adding, moving, or deleting a module, run `bash tools/gen_root.sh` (optional arguments are directory prefixes to leave out of the root while work is in progress).

## Proof standards

- Theorems depend only on the three standard axioms: no `sorry`, `admit`, new axioms, `native_decide`, or `bv_decide`. `sorry` is allowed only in `skeleton/`.
- No hypothesis is added that the cited statement does not have; inequalities are transcribed as printed; restricted versions are stated separately; cases the source does not cover are recorded in `docs/paper-gaps/`.

## Design documents

The design documents (in Chinese) were written before the code. Their status paragraphs and directory trees describe the planned library; where they disagree with the source, the source is current.

| Document | Covers |
| --- | --- |
| [`docs/architecture.md`](docs/architecture.md) | Scope, invariants, layers and import rules, trust levels |
| [`docs/definitions.md`](docs/definitions.md) | Core definitions as Lean sketches |
| [`docs/roadmap.md`](docs/roadmap.md) | Theorem targets, build order, open questions |
| [`docs/references.md`](docs/references.md) | Primary sources pinned to arXiv versions, conventions, declaration-to-source map |
| [`docs/qiclean_reuse.md`](docs/qiclean_reuse.md) | Definitions and lemmas replaced by QICLean's, and what moves upstream next |

## Paper-gap protocol

Every place where the formalization departs from its cited source (an added hypothesis, a misprinted constant or sign, only a special case proved, a printed statement refuted by a counterexample, a different proof route) gets a mathematical note in [`docs/paper-gaps/`](docs/paper-gaps/). The rules are in [`docs/paper-gaps/README.md`](docs/paper-gaps/README.md) and [`docs/paper-gaps/policy.tex`](docs/paper-gaps/policy.tex), and the template is [`docs/paper-gaps/template.tex`](docs/paper-gaps/template.tex). Notes are named `<key>_<topic>.tex`, with the source keys registered under `[paper_gaps.sources]` in [`texra-blueprint.toml`](texra-blueprint.toml); each note carries `\gapnote{kind}{status}` on the line after `\maketitle`. Check them with `texra-blueprint paper-gaps check` ([texra-blueprint](https://github.com/LionSR/texra-blueprint) v0.3.8). Notes with old-style names are renamed with [`tools/rename_gap_notes.py`](tools/rename_gap_notes.py) (run with `--dry-run` first).

## Site

The project site is <https://sirui-lu.com/FTQCLean/>. The home page sources are in [`home_page/`](home_page/) (Jekyll); the PDFs and index of the notes are generated by `texra-blueprint paper-gaps build` and `paper-gaps site`. The workflow [`.github/workflows/site.yml`](.github/workflows/site.yml) builds the home page and the notes and uploads the `site-home` artifact; [`.github/workflows/deploy-pages.yml`](.github/workflows/deploy-pages.yml) fetches it with [`scripts/fetch-latest-artifact.sh`](scripts/fetch-latest-artifact.sh), assembles it with [`scripts/assemble-pages-site.sh`](scripts/assemble-pages-site.sh), and publishes to GitHub Pages; the blueprint and API documentation are reserved optional components. These workflows do not build Lean.

## References

- D. Aharonov, M. Ben-Or, *Fault-Tolerant Quantum Computation with Constant Error Rate*, [arXiv:quant-ph/9906129](https://arxiv.org/abs/quant-ph/9906129), SIAM J. Comput. **38**, 1207–1282 (2008).
- A. R. Calderbank, E. M. Rains, P. W. Shor, N. J. A. Sloane, *Quantum Error Correction via Codes over GF(4)*, [arXiv:quant-ph/9608006](https://arxiv.org/abs/quant-ph/9608006), IEEE Trans. Inf. Theory **44**, 1369–1387 (1998).
- S. Aaronson, D. Gottesman, *Improved Simulation of Stabilizer Circuits*, [arXiv:quant-ph/0406196](https://arxiv.org/abs/quant-ph/0406196), Phys. Rev. A **70**, 052328 (2004).
- E. Knill, *Quantum computing with realistically noisy devices*, [arXiv:quant-ph/0410199](https://arxiv.org/abs/quant-ph/0410199), Nature **434**, 39–44 (2005).
- P. Aliferis, D. Gottesman, J. Preskill, *Quantum accuracy threshold for concatenated distance-3 codes*, [arXiv:quant-ph/0504218](https://arxiv.org/abs/quant-ph/0504218), Quantum Inf. Comput. **6**, 97–165 (2006).
- P. Aliferis, D. Gottesman, J. Preskill, *Accuracy threshold for postselected quantum computation*, [arXiv:quant-ph/0703264](https://arxiv.org/abs/quant-ph/0703264), Quantum Inf. Comput. **8**, 181–244 (2008).
- D. Gottesman, *An Introduction to Quantum Error Correction and Fault-Tolerant Quantum Computation*, [arXiv:0904.2557](https://arxiv.org/abs/0904.2557) (2009).
- D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*, [arXiv:1310.2984](https://arxiv.org/abs/1310.2984), Quantum Inf. Comput. **14**, 1338–1372 (2014).
- H. Zhou et al., *Low-Overhead Transversal Fault Tolerance for Universal Quantum Computation*, [arXiv:2406.17653](https://arxiv.org/abs/2406.17653).
- Z. He, Q. T. Nguyen, C. A. Pattison, *Composable Quantum Fault-Tolerance*, [arXiv:2508.08246](https://arxiv.org/abs/2508.08246).
- D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft, 2026).
- [Mathlib4](https://github.com/leanprover-community/mathlib4), the Lean 4 mathematics library.

## License

FTQCLean is released under the Apache License 2.0 (see [`LICENSE`](LICENSE)), matching QICLean and TNLean.
