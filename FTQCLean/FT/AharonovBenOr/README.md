# Aharonov–Ben-Or: source guide

D. Aharonov, M. Ben-Or, *Fault-tolerant quantum computation with constant error rate*,
SIAM J. Comput. **38** (2008) 1207–1282, [arXiv:quant-ph/9906129](https://arxiv.org/abs/quant-ph/9906129).

Module names follow directories; namespaces do not (they start with `FTQCLean.AharonovBenOr`).

## Layers

A module may import only from its own directory's layer or from layers above it in this table.
Subdirectories do not import each other in a cycle either. Keep both properties when you add a file.

A module covers one topic, in about 300 to 1000 lines and never more than 1500. Its docstring says what
it proves, and its `##` headings divide it into parts. Put a new lemma in the module on its topic; do not
start a module for one lemma.

| Directory | Content | Specific to the paper? |
|---|---|---|
| `Foundation/` | Recursive majority, hierarchically sparse sets, bad-rectangle counting, supported channels, signed fault expansions | no |
| `Network/` | Timed noisy circuits as finite networks: substitution, channels and pullbacks, level reduction, responses to faults, implementation by another gate set | no |
| `Gadget/` | Gadgets for CSS and polynomial codes: syndromes, cats, recovery, verified ancilla factories, targets, native rectangles, repetition codes | partly |
| `PolynomialMachine/` | The timed gate library of the polynomial code, from primitive programs to its thresholds | yes |
| `Density/` | Density of finite gate sets in the projective unitary group | no |
| `Compiler/` | Finite-precision Solovay–Kitaev, dilation and compilation of a circuit gate by gate | no |
| `Hardware/` | Change of local dimension; compilation to any finite universal gate set | no |
| `Gates/` | Universality of the paper's CSS and prime-field gate sets (Theorems 10 and 11); effectivity of gate descriptions | yes |
| `Threshold/` | Thresholds for stochastic and general local noise on one circuit, with repeated classical inputs | yes |
| `BitMachine/` | Closure properties of polynomial-time Turing-machine functions, and a machine for the compiler | no |
| `Numbers/` | Polynomial-time computable and algebraic matrix entries, and printing of approximating circuits (Theorems 7 and 8) | no |
| `Printer/` | Polynomial-time machines that print the fault-tolerant circuit, and the reader of the printed file | yes |
| `Computation/` | Quantum computation codes (Definitions 17 and 20) and the theorems for a supplied code (Theorems 12–14) | yes |

## Inside `Computation/`

From the bottom up:

| Directories | Content |
|---|---|
| `Post`, `Code`, `Procedure` | The definition of a computation code; correction, spread, and the noisy one-pass rectangle |
| `Book`, `Response`, `Run`, `Input` | Recursive substitution of the procedures, responses to sparse faults, one timed run, raw classical inputs |
| `Reserve`, `Supply`, `Radius`, `Seam` | Procedures of larger spread, and the padding needed at their joins |
| `Charge`, `Memory`, `Pulse`, `Exposure` | Signed fault weights at spread two, and noisy readout |
| `Quantum`, `Reference`, `Coding`, `Digits`, `Interface` | Encoded inputs, reference systems, digit readout and quantum interfaces |
| `Printer`, `Selector`, `Selection`, `Bank` | Circuits chosen by the classical input, and their machines |
| `Press`, `Bridge`, `DigitPress`, `Recast` | The final resource statements: polynomial time, input width, and codes given over another gate set |
| `Concatenation` | Tools for building a computation code out of a one-level book: splitting a noisy run, blocks in an arbitrary state, faults that stay in their blocks |

The main theorems:

| Theorem | Module |
|---|---|
| Theorems 12 and 13 at unit spread | `Run/UnitSpread` |
| Repeated classical inputs; larger spread; spread two | `Input/Threshold`; `Radius/Threshold`; `Charge/SignedWeights` |
| Inputs selected by a classical word, without a logical control | `Selection/Threshold`, `Bank/Threshold` |
| Another universal hardware | `Digits/Threshold`, `Supply/Hardware`, `Bridge/Threshold` |
| Open circuits and quantum inputs | `Quantum/EncodedInput`, `Reference/ReferenceSystem`, `Coding/OpenCompiler`, `Interface/OpenHardware` |
| Polynomial-time compilation | `Press/Compiler`, `DigitPress/Compiler`, `Printer/OpenCompiler`, `Recast/ChangeOfGates` |

## What is not proved

The theorems of `Computation/` take a computation code (`Definition20`) as a hypothesis. The library has
no instance of it yet: the factory and correction circuits of Theorems 5 and 6 have not been shown to
satisfy the definition.
