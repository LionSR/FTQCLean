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
| (A2) Razborov under postselection: `|ΔPr(T|A)| ≤ 2|S|(k(1−q))^t / a` | new lemma, routine | 200–300 lines on `FT/Limits/NoiseThreshold/UpperBounds.lean` |
| (B-upper) BCLLSU model: no postselected protocol, at any acceptance, outputs a non-stabilizer qubit above `(6−2√2)/7` | assembly of library results (`BoundMagic.Reach`, octahedron) plus gate teleportation and the depolarized-T membership | 400–700 lines |
| (B-lower) Reichardt's tight distillation | known, large | 3000+ lines |
| (C-upper) bi-entangling ⇒ postselected separability | inference to check; library has the bi-entangling set | 500–900 lines |
| (C) window question | open | — |

**Recommendation.** (A2) and (B-upper) are cheap and give a clean formal answer: in the
perfect-Clifford model, postselection does not raise the threshold at any acceptance. (C) is the
precise open form of Knill's question for fully noisy gates.

## 4. Version (C) in detail: VHP's noisy CNOT with postselection (paper analysis)

**Model `V_p`:**
- The noisy CNOT of VHP eq. (17):
  `N_p = (1−p)²U + p(1−p)(D⊗I)U + p(1−p)(I⊗D)U + p²(D⊗D)U = (D_p⊗D_p)∘U`, where `D` is
  `ρ ↦ I/2` and `D_p = (1−p)·id + p·D` is applied to each qubit after the CNOT.
- Single-qubit operations are arbitrary and perfect.
- Fresh `|0⟩` qubits are perfect, idle qubits are noiseless, and measurements are perfect
  single-qubit measurements.
- *Postselected* means that the output is conditioned on some measured qubits having designated
  outcomes. The acceptance probability may be exponentially small.

### 4.1 The standard upper bound in `V_p`: 29.3% (KRUW §4), with one matching step

The library proves KRUW's CNOT result (`KRUW.cnot_threshold`, `KRUW.cnot_threshold_channels`):
- **Setting.** Circuits whose only multi-qubit gate is the CNOT, with depolarizing noise
  `depolSite q` (replacement by `I/2` with probability `q`, the same as VHP's `D` with
  probability `p`) on the two *input* wires of each CNOT. Arbitrary one-qubit channels may be
  inserted, perfect or noisy.
- **Conclusion.** The output forgets the input as soon as `q > 1 − 1/√2 ≈ 0.2929`. For every
  test on output qubits `S` of noisy-CNOT depth `≥ m`,
  `(Pr_x − Pr_y)² ≤ 2^{|S|+1} θ^m` with `θ < 1`.

*Matching.* In `V_p` the noise sits on the CNOT's *outputs*. Between a CNOT and the next one on
the same wire there are only perfect one-qubit operations.
- For unital one-qubit channels, unitaries included, `D_p` commutes with them
  (`Φ∘D_p = (1−p)Φ + pD = D_p∘Φ`). So the output noise of one CNOT moves to the input of the next
  CNOT on that wire.
- The only CNOT inputs without noise are wires that have not yet been through a CNOT, such as
  fresh `|0⟩` qubits or input qubits. Giving those wires extra input noise only adds noise. The
  KRUW invariant counts depth from each wire's first noisy gate, so it still applies with `m`
  shifted by one.
- Non-unital one-qubit channels between CNOTs, such as mid-circuit resets, are fresh qubits and
  are treated the same way.
- **To check:** whether `KRUW.preserves_noisyCNOT` (noise on both inputs) can be used when only
  one input of a CNOT carries noise. I expect yes, since a noise-free wire of depth 0 contributes
  nothing to the depth count; this is not verified.

*Conclusion:* in `V_p`, standard non-adaptive computation is impossible for
`p > 1 − 1/√2 ≈ 0.2929`. Adaptive classical control of later gates is not covered by KRUW. It is
the usual caveat for this kind of bound, and it makes no difference for the postselected
comparison, which is non-adaptive too.

### 4.2 Upper bound under postselection: bi-entangling ⇒ pair-product states (new lemma, proof)

**Lemma 4.2.** Let `p ≥ (8−2√6)/5`, so that `N_p` is bi-entangling (VHP; exact by the library's
`Clifford.BiEntanglingCNOT.noisyChoi_mem_biEnt_iff`). Then every state produced in `V_p` from
product inputs, *conditioned on any postselection event of positive probability*, is a convex
combination of states `⊗_{pairs} σ_{ij} ⊗ ⊗_{singles} τ_k`. These are products of one- and
two-qubit pure states over some pairing of the qubits; call this set `P₂`.

*Proof.*
1. **Kraus operators.** The Jamiołkowski state of `N_p` is a finite convex combination of
   products of states across one of the three pairings `A1B1|A2B2`, `A1B2|A2B1`, `A1A2|B1B2`.
   Expand each factor into pure states. A pure product term across `A1B1|A2B2` is the Choi
   vector of a Kraus operator `K⊗K'`, with `K` and `K'` single-qubit operators. Across
   `A1B2|A2B1` it gives `(K⊗K')·SWAP`. Across `A1A2|B1B2` it gives `|φ⟩⟨ψ̄|`, with `ψ` and `φ`
   two-qubit vectors. So `N_p` has a Kraus representation by operators of these three types.
2. **Invariant.** A branch state is a pure product over a pairing. Each Kraus type maps such a
   state to an (unnormalized) state of the same kind:
   - `K⊗K'` acts inside the pairs that contain the two qubits;
   - SWAP relabels qubits;
   - `|φ⟩⟨ψ̄|` on qubits `i ∈ {i,i'}` and `j ∈ {j,j'}` contracts `ψ̄` with the pairs and leaves a
     two-qubit vector on `{i',j'}` and `φ` on `{i,j}`. If `i` and `j` are already paired, the
     result is just `φ`.
3. **Single-qubit maps.** Single-qubit Kraus operators, preparations, and postselection on a
   single-qubit effect (a product of single-qubit Kraus operators) act inside pairs.
4. **Conclusion.** Every unnormalized branch is in `P₂`. The conditioned state is the normalized
   sum of the branches in the accepted event, so it lies in `conv P₂`. ∎

**Consequences.**
- **(i) No GHZ.** No postselected circuit in `V_p`, at any acceptance, prepares a 3-qubit state
  with fidelity `> 1/2` to GHZ₃. Every element of `P₂` is biseparable, and the GHZ fidelity of
  biseparable states is at most `1/2`. So postselected universality (PostBQP-universality via
  state preparation) fails.
- **(ii) Decision problems.** A trajectory sampler stores the list of pair states, samples Kraus
  branches with their exact weights (constant-size linear algebra) and checks the accept event.
  This is a polynomial-time classical randomized process, conditioned on an event. Postselected
  decision power is therefore contained in PostBPP = BPP_path (Han–Hemaspaandra–Thierauf), up
  to the precision of the gate entries. Branch weights must be computed with error below the
  acceptance probability, which costs polynomially many more bits if the gate entries are
  efficiently computable.
- PP ⊆ BPP_path would put PH inside `P^{BPP_path} ⊆ BPP^{NP}`-type classes, collapsing PH (Toda;
  Han–Hemaspaandra–Thierauf). So postselected `V_p` at `p ≥ 0.6202` decides PP only if PH
  collapses.
- *New:* the lemma and its consequences. VHP state classical simulability without
  postselection. The PPT obstruction (the noisy CNOT is a PPT operation for `p ≥ 0.7388`,
  computed numerically, matching Harrow–Nielsen's 74%) is weaker.

### 4.3 The window `0.2929 < p < 0.6202`: what can and cannot be said

- **A natural construction fails early.** A noisy CNOT on `|+⟩|0⟩` gives the Werner state
  `(1−p)²Φ + (1−(1−p)²)I/4`, with Bell fidelity `F₀ = (1−p)² + (1−(1−p)²)/4`. It is entangled
  iff `(1−p)² > 1/3`, i.e. `p < 1 − 1/√3 ≈ 0.4226`.
- **Distillation runs into a cap.** Distilling needs CNOTs between pairs, and these depolarize
  each surviving qubit afterwards. Every pair whose two qubits were last touched by noisy CNOTs
  has the form `(D_p⊗D_p)(σ)`, so its Bell fidelity before local filtering is at most `F₀`.
  Postselection on *other* qubits does not change this. The randomization events on the
  surviving pair are independent of the measured qubits, because the noise acts after the gate.
  So recurrence protocols cannot raise the fidelity above `F₀` in one step. Local filtering of a
  full-rank `(D_p⊗D_p)(σ) ≥ p²·I/4` cannot reach fidelity 1 either.
- **Encoding does not obviously help.** Encoded schemes (error detection with postselection,
  MBQC on noisy cluster states with perfect single-qubit measurements) need several noisy CNOTs
  per physical qubit. At `p ≈ 0.3` each CNOT leaves a Pauli error with probability
  `1 − (1 − 3p/4)² ≈ 0.40`. The best postselected threshold estimates are a few percent at
  circuit level (Knill; Fujii 2.84%) and 11.8% phenomenological (Fujii). No known scheme comes
  near 0.29.
- **Status.** The window question is **open**. My guess is that the postselected threshold of
  `V_p` lies well below 0.2929. If so, the VHP model gives no separation with current tools; a
  separation there would need a standard upper bound far below KRUW's. *Not proved:* any
  postselection upper bound below 0.6202.

## 5. A clean model where the separation *is* provable: ABIN's model without fresh qubits

**Model** (ABIN quant-ph/9611028, quantum version; see `abin_qnc1.md` §3.1):
- noise on every wire each step (a damaged qubit is replaced by a random basis state, §6);
- noiseless gates, including ABIN's basic measurement gates;
- no fresh qubits: all qubits start at time 0, with the input convention of `abin_qnc1.md`.

The *postselected* version also lets the output be conditioned on designated basic measurement
gates having outcome 0. ABIN's measurement gates are non-selective; the conditioning is the
postselection.

**Theorem 5.1** (new, a short proof from known results). Let `p₀` be the Aharonov–Ben-Or
threshold for circuits with fresh noisy ancillas (quant-ph/9906129).
1. **Standard.** For every `p > 0`, a circuit of size `s` and depth `d` that is not worthless has
   `s = 2^{Ω(d)}` (ABIN Thm 3). No scalable deep computation exists; in particular no single
   qubit can be stored for more than `O(log s)` steps.
2. **Postselected, acceptance `2^{−poly}`.** For every `p < p₀`, every quantum circuit of size `L`
   is simulated with error `ε` by a postselected noisy circuit of size `poly(L, log 1/ε)` with
   acceptance at least `2^{−poly(L, log 1/ε)}`.

So the postselected threshold of this model is at least `p₀ > 0`, while the standard threshold
is `0`: **strictly higher**.

*Proof of 2.*
- **Pool.** Add a pool of `P = poly` qubits, initialized to `|0⟩` at time 0, that no gate touches
  until use. A pool qubit `r` is in a product state with everything else at all times, and its
  outcome-0 probability is at least `1/2`, since noise mixes towards `I/2` and `|0⟩` is the
  start.
- **Fresh ancillas.** When the Aharonov–Ben-Or scheme needs a fresh ancilla at time `t`, apply a
  basic measurement gate to an unused pool qubit at `t−1` and postselect on `0`.
  - Because `r` is in a product with the rest, conditioning on its outcome does not change the
    state of the other qubits. It leaves `r` exactly in `|0⟩`.
  - From then on `r` suffers the same wire noise as an Aharonov–Ben-Or fresh ancilla.
  - The garbage ancillas of the scheme are never measured or postselected, so no correlated
    conditioning occurs (Reichardt's warning about postselection amplifying correlations does
    not apply).
- **Conclusion.** The conditioned process is exactly an Aharonov–Ben-Or noisy circuit with fresh
  ancillas, which simulates the ideal circuit for `p < p₀`. The acceptance is a product of at
  most `P` factors, each at least `1/2`. ∎

**Remarks.**
- **Acceptance ≥ 1/poly.** Postselection can then supply only `O(log n)` fresh qubits' worth of
  entropy removal. For the output bit, the bound `I(ρ|A) ≤ (I(ρ) + h(a))/a` does not by itself
  give worthlessness, so this regime is left open here; repetition is unavailable without fresh
  qubits.
- **What the separation does and does not mean.** The separation comes from *entropy removal by
  postselection*, not from Knill's mechanism (detecting errors in error-correction gadgets).
  With fresh qubits allowed, it disappears. It does answer Knill's question in the affirmative
  for a clean, standard model of the literature, and it shows that the answer depends on the
  model.

## 6. Summary of what is provable, and Lean estimates (version (C) and §5)

| Item | Status | Lean estimate |
|---|---|---|
| 4.1 standard bound 29.3% in `V_p` | library KRUW plus a matching lemma for output noise and first CNOTs | 200–400 lines |
| 4.2 bi-entangling ⇒ `conv P₂` under postselection; no GHZ₃ fidelity > 1/2 | new, proof above | 600–1000 lines (Kraus types from the BiEnt decomposition, invariance, GHZ biseparable bound) |
| 4.2(ii) PostBPP containment | needs a complexity-class framework | not recommended |
| 4.3 window | open; no construction near 0.29 | — |
| 5.1 ABIN-model separation | new, from ABIN Thm 3 + AB theorem | ≫ 5000 lines (needs AB fault tolerance; the library has an AB development, so possibly fewer) |
