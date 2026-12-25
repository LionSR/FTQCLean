# Are postselected thresholds strictly higher? (Knill 2004–05)

Status: paper note, no Lean yet. Quotes were checked against arXiv full texts (pdftotext) by a
literature pass on 2026-12-25, unless marked otherwise.

## 1. Sources

**Knill, quant-ph/0410199** ("Quantum Computing with Very Noisy Devices"; Nature 434, 39 (2005)).

Definition, from the paragraph "Low error logical Gmin gates":
- "Postselected computing is like standard quantum computing except that when a gate is applied,
  the gate may fail. If it fails, this is known."
- "The probability of success must be non-zero."
- "fault-tolerant postselected computing requires that such errors are small. Purely postselected
  computing has little computational power, but we can use it to prepare states needed to enable
  scalable quantum computing."

The question, from the closing "Discussion" (not the introduction): "Can the high thresholds
evidenced by our simulations be mathematically proven? Are thresholds for postselected computing
strictly higher than thresholds for scalable standard quantum computing?"

Numbers (heuristic and simulation, not theorems), with γ the error per gate:
- postselected: "thresholds of above γ = 0.03" from heuristics, "above γ = 0.06 by
  extrapolation";
- standard: "scalable quantum computing is possible at γ = 0.03 and perhaps up to γ ≈ 0.05".

**Knill, quant-ph/0402171** ("Fault-tolerant postselected quantum computation: Schemes"). The
abstract says postselected computation means "accepting the output only if measurement outcomes
satisfy predetermined conditions. The output must be accepted with nonzero probability."

**Knill, quant-ph/0404104** ("Threshold analysis"):
- §I: "A postselected computation is one whose output is conditional on the outcomes of
  measurements of ancilla qubits".
- §XV asks the converse: "Is it true that if postselected quantum computation is scalable for an
  error model, then so is standard quantum computation? … error models for which one can quantum
  compute arbitrarily accurately, but only with exponentially small probability of success."

**Aliferis–Gottesman–Preskill (AGP), quant-ph/0504218:**
- §7.2.3: "It is an important open problem to derive a rigorous lower bound on the quantum
  accuracy threshold based on Knill's circuitry".
- §12: Knill's estimate is "three orders of magnitude higher (!)" than their 2.73×10⁻⁵.

**Rigorous lower bounds on postselected thresholds:**
- AGP, quant-ph/0703264, Theorem 1, for locally correlated stochastic noise: ε₀ ≥ 1.04×10⁻³.
  - The bound comes from counting malignant pairs and uses the |H⟩ distillation threshold.
  - Their §14 notes: "the probability of acceptance by every gate declines exponentially with
    the circuit size L". It is therefore used only for fixed-size ancillas, and the theorem is a
    threshold for *standard* computation.
- Reichardt, quant-ph/0608018: proves that a positive postselection threshold exists for a
  biased-noise example ("We do not prove any numerical threshold lower bounds").
- Reichardt, quant-ph/0612004 (thesis): about 10⁻³ under Pauli noise.

**Exponentially small acceptance:**
- Aaronson, quant-ph/0412187: PostBQP = PP.
- Fujii, 1610.03632: a "postselected threshold theorem" with exponentially small acceptance.
  Its estimates, 2.84% against 0.75% for the surface code, are for one specific scheme. They are
  not a proof of a separation between true thresholds.

No paper found proves a strict separation, or proves that none exists, for Knill's question.

## 2. Formal versions, sorted by acceptance regime

Fix a gate set `G`, a noise family `N_p` (for example independent depolarizing after each gate),
noisy |0⟩ preparations and measurements, and noiseless classical control.
- `p_std(G,N)`: the supremum of the `p` at which every ideal circuit of size `L` can be simulated
  with error `ε` and overhead `poly(L, log 1/ε)`.
- `p_post^a(G,N)`: the same with postselection allowed, where the acceptance probability is at
  least `a(L, ε)`.
- `p_prep(G,N)`: Knill's notion. The supremum of the `p` at which a fixed-size resource (for
  example a magic state, or an encoded ancilla of fixed size) can be prepared with fidelity
  `1 − ε` for every `ε > 0`, with any nonzero acceptance.

**(A) Acceptance ≥ 1/poly, decision problems: no separation (trivial).** A postselected run that
accepts with probability `a ≥ 1/poly(L)` is simulated by standard computation. Repeat it
`O(log(1/δ)/a)` times with fresh qubits and output the first accepted answer. Hence
`p_post^{1/poly} = p_std`.

On the upper-bound side, Razborov's argument also survives postselection with a `1/a` loss.
- In the library's form, `UpperBounds.abs_sub_le_card_mul_pow`: for tests on `S`, two inputs
  give probabilities that differ by at most `|S|(k(1−q))^t`.
- Take an accept test `A` on `S_A` and an output test `T` on `S_T` disjoint from it, so they
  commute and `AT` is a test on `S_A ∪ S_T`.
- Elementary algebra then bounds the conditional probabilities:
  `|Pr_x(T|A) − Pr_y(T|A)| ≤ 2|S_A ∪ S_T|(k(1−q))^t / min_z Pr_z(A)`.
- So for `q > 1 − 1/k` and acceptance at least `1/poly`, postselected deep circuits also forget
  their input. This is new as a stated lemma but routine.

**(B) Perfect Clifford gates plus noisy non-Clifford gates (the BCLLSU model): no separation in
any acceptance regime.**

The model is Buhrman–Cleve–Laurent–Linden–Schrijver–Unger, quant-ph/0604141: perfect Clifford
operations, measurements and |0⟩, and single-qubit non-Clifford gates with depolarizing noise.

- **Upper bound, valid with postselection.** Above the BCLLSU threshold `(6−2√2)/7 ≈ 45.3%`,
  every noisy non-Clifford gate is a stabilizer-implementable channel: its resource state lies in
  the octahedron STAB₁.
  - Gate teleportation turns a depolarized T or H gate into a depolarized resource state used
    with Clifford corrections, because depolarizing noise commutes with the Clifford
    correction.
  - The library's `BoundMagic.Reach.isInCone` covers stabilizer protocols with any postselection
    (`measure` with a chosen outcome) and any number of copies. Every output on one qubit is a
    nonnegative multiple of an element of `B₁ = STAB₁` (`BoundMagic.mem_boundSet_unit_iff`,
    the octahedron). So no postselected protocol, whatever its acceptance, prepares a
    non-stabilizer single-qubit state.
  - For decisions, postselected stabilizer mixtures remain classically sampleable with
    postselection, i.e. PostBPP = BPP_path. They therefore cannot decide PP unless PH collapses.
- **Lower bound.** Below the threshold, Reichardt's distillation (quant-ph/0608085; tight by
  BCLLSU) gives *standard* universality: distillation is a postselected protocol with constant
  acceptance per round.
- **Hence** in this model `p_std = p_post^a = p_prep = (6−2√2)/7` for every acceptance regime
  `a`. This answers Knill's question **negatively** in a clean model. Postselection does not
  raise the threshold when Clifford operations are perfect, because the only obstruction
  (stabilizer simulability) is closed under postselection.
- What is new is the statement and the remark that the stabilizer obstruction is closed under
  postselection, which is the library's `Reach` theorem. Reichardt's Lemma 1 already treats
  postselected stabilizer reductions.

**(C) Fully noisy gates, exponentially small acceptance: a precise open window.**

Take VHP's noisy CNOT (quant-ph/0408076, eq. (17)), `(1−p)²U + p(1−p)(D⊗I)U + p(1−p)(I⊗D)U +
p²D⊗D`, with perfect single-qubit operations.
- **Postselected upper bound.** At `p ≥ (8−2√6)/5 ≈ 0.6202` the operation is bi-entangling. The
  library has `Clifford.BiEntanglingCNOT.noisyChoi_mem_biEnt_iff`, which shows this threshold is
  exact for bi-entanglement.
  - Bi-entangling operations, together with single-qubit operations and postselection, keep
    states fully separable. Postselecting on a product effect maps separable states to separable
    states.
  - So postselected computation prepares no entangled resource and has at most PostBPP power:
    `p_post^{any} ≤ 0.6202`. This is an inference to be checked: VHP state classical
    simulability but do not mention postselection.
- **Standard upper bound.** Kempe–Regev–Unger–de Wolf (0802.1464) get 35.7% for depolarizing
  noise on the inputs of 2-qubit gates, with noise-free single-qubit gates: deep outputs become
  independent of the input. Razborov gets `q > 1/2` with noise on every qubit each step. The
  noise parameters have to be matched to VHP's `p`; this is not done here.
- **The window.** For `p` between about `0.357` and `0.6202`, standard (deep) computation is
  impossible. The (A)-type argument excludes postselected computation with ≥ 1/poly acceptance,
  and decision problems with exponentially small acceptance are excluded only by VHP above
  0.6202.

  **Open question (precise form of Knill's question):** in VHP's noisy-CNOT model, can
  postselected computation with exponentially small acceptance prepare entangled resources of
  arbitrary fidelity, or decide PP, for some `p ∈ (0.357, 0.6202)`? A yes would be a *strict
  separation* `p_post^{exp} > p_std`. One noisy CNOT applied to `|+⟩|0⟩` already gives a separable
  Bell-diagonal state for `p > 1 − 1/√3 ≈ 0.4226`, since Bell fidelity `> 1/2` needs
  `(1−p)² > 1/3`. So entanglement would have to come from many noisy CNOTs plus postselection.
  No construction is known to me.
- **Knill's own regime** (all gates noisy at a few percent, postselected preparation of fixed-size
  states) lies far below every known upper bound. A separation there needs a better upper bound
  on `p_std`, which no current technique gives.

## 3. What is provable, and Lean estimates

| Item | Status | Lean estimate |
|---|---|---|
| (A1) Repetition: postselection with acceptance ≥ 1/poly reduces to standard computation | trivial, model-level | 100–200 lines (abstract probability) |
| (A2) Razborov under postselection: `|ΔPr(T|A)| ≤ 2|S|(k(1−q))^t / a` | new lemma, routine | 200–300 lines on `FT/UpperBounds.lean` |
| (B-upper) BCLLSU model: no postselected protocol, at any acceptance, outputs a non-stabilizer qubit above `(6−2√2)/7` | assembly of library results (`BoundMagic.Reach`, octahedron) plus gate teleportation and the depolarized-T membership | 400–700 lines |
| (B-lower) Reichardt's tight distillation | known, large | 3000+ lines |
| (C-upper) bi-entangling ⇒ postselected separability | inference to check; library has the bi-entangling set | 500–900 lines |
| (C) window question | open | — |

**Recommendation.** (A2) and (B-upper) are cheap and give a clean formal answer: in the
perfect-Clifford model, postselection does not raise the threshold at any acceptance. (C) is the
precise open form of Knill's question for fully noisy gates.
