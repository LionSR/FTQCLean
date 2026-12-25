# A concrete ancilla factory for the constant-overhead theorem

`ConstantOverheadProtocol.constant_overhead_circuit_output` proves Gottesman's constant-overhead
theorem (`arXiv:1310.2984v3`) with the factories as a hypothesis (see
[assumptions.md](assumptions.md)). For Clifford gates,
`ConstantOverheadProtocol.constant_overhead_clifford_output` replaces the hypothesis by circuits. For
Clifford + `T` circuits, with gates that may depend on outcomes,
`ConstantOverheadProtocol.constant_overhead_word_output` does so, without faults on the waits inside
the factories. `ConstantOverheadProtocol.constant_overhead_waits_output` has faults on all of them.
This page states what a factory must satisfy and how it is built. Every step has a Lean name. What
is missing is at the end.

## What the theorem asks of the factories

1. **Quality.** The law `w` of the faulty locations of the register (`RegLoc`) satisfies
   `IsNearLS w (fun _ => p) δ`, with `δ ≤ 2 D ε₀` and `ε₀ = ancTarget ε (2 (D + 1)²)`. The errors of
   the two ancilla blocks sit at the locations `inr (inl (b, t, q))` and `inr (inr (b, t, q))`,
   together with the faults of the gates and measurements of the teleportation.
2. **State.** The ancilla of step `t` is `vecState (U Π)` with a Pauli error (`teleBranch`), `U` the
   gate and `Π` the projector on the code of the at most two active blocks.
3. **Size.** Two factories have at most `2 facQubits Cf b a n ε₀ = 2 Cf n ^ b (log (n / ε₀)) ^ a`
   qubits, for any `b` with `α b < 1`.

The power `b` is needed. The programs of the tower act one location after another on fresh ancillas.
An encoding circuit of a block of `n` qubits has about `n²` gates, so the size is about
`n² polylog`, not `n polylog`. With all waits it is `n³ polylog` for the Clifford factories, and
`n⁴ polylog` for those with distillation. The theorem allows every `0 < α < 1`, so the block size
`n ≤ γ W ^ α` can be chosen with `α b < 1`, and the factories are still a vanishing fraction of `W`.

The time to run a factory is not a hypothesis. Steps without an active block are allowed, and such
steps count in the depth `D ≤ A W ^ β`.

## The tower

Let `B` be a Clifford circuit whose last location on every output qubit is a wait. Define
`T₀ = B` and `T_{k+1} = FT(T_k)` followed by a decoding circuit of the Steane code on the block of
every output of `T_k`, and again a wait. The decoding circuit is eleven `CNOT`s and measures nothing:
the correction comes from the syndromes that `FT(T_k)` has measured. The outputs of every `T_k` are those of `B`. For local
stochastic Pauli noise of rate `p` on `T_L`, with `2 A p ≤ 1`:

* on every record, the state of the outputs, after a Pauli correction computed from the record, is
  the ideal output of `B` on the decoded record, with a Pauli error;
* the law of the qubits with an error is `IsNearLS` with the rate `2 m p` and
  `δ = |B| (A p) ^ (2 ^ L) / A`. Here `A` bounds the number of malignant pairs of an extended
  rectangle, and `m` the number of locations of the last rectangle and decoding circuit of one
  output. Neither depends on `L`.

This is `STower.OutCircuit.tower_out` with `STower.OutCircuit.isNearLS_tower`. It is for Clifford
gates `U`, and the theorem names say so.

## Waits

Only listed locations have faults, and the gadgets of `FT(C)` do not list the waits of the qubits
that they do not touch. So waits are added at every level: `T_{k+1}` is `FT(T_k)` with its decoding
circuits, and then with a wait in every step between two consecutive locations on a qubit, at most
`w` of them. The waits must be added at every level. If they were added only at the end, their
number between two locations would grow with `L`.

A fault of an added wait is a fault of the location before it, so the rectangles only become larger
by the factor `2 w + 1`. The number `w` is constant: if `T_k` has no unlisted waits, the gadgets of
one time step of `T_k` run at the same time, one gadget with its error correction takes 270 steps,
and a qubit waits for at most `2 · 270 = 540` steps in `FT(T_k)`.

One theorem covers both noise models, with the flag `idle`:

| | `idle = true` | `idle = false` |
|---|---|---|
| Faults in a factory | on every qubit in every step from its first to its last location | only at the locations listed in the preparation circuit and in the gadgets |
| `w` | 540 | 0 |
| `A` (`STower.OutCircuit.pairs w`) | 383345998245 | 327645 |
| `m` (`STower.OutCircuit.nears w`) | 888582 | 822 |
| Bound on `p` from the factories, `1 / (2 A)` | about `1.3 · 10⁻¹²` | about `1.5 · 10⁻⁶` |
| Locations of the preparation circuit | at most `1912 n³` | at most `484 n²` |
| Block sizes `n ≤ γ W ^ α` | `α < 1/3` | `α < 1/2` |

The outputs of a factory may also wait before they are used, `u` steps each, with faults. These
waits come after the last decoding circuit, so they do not go through the levels: they add `u p` to
the rate at an output. The condition of the theorem is `(c + u + 2 m) p < histThreshold F S`. If two
factories take turns, `u` has to cover the time in which a finished ancilla waits for its step.

The value of `A` for `idle = true` is not optimized. The locations of one gadget run one after
another; a parallel schedule of the gadgets would make `w` much smaller.

## Steps

| Step | Content | State |
|---|---|---|
| Noise | Union over the levels: rate `2 m p`, independent of `L` | `DecodingNoise.isLocalStochastic_decoded` |
| Noise | A common failure of small probability gives `IsNearLS`, with no assumption on the conditional law | `DecodingNoise.isNearLS_of_region` |
| Output state | Faults act on the output state as a Pauli error that does not depend on the outcomes | `STower.Circuit.outVal_shift` |
| Output state | The ideal output of `FT(C)` decodes to the output of `C` | `STower.sum_chiR_outVal_sft` |
| Output state | If the last wait of an output is good and its rectangle has no fault, the error of its block, corrected by the tracked frame, is the codeword of the error of `C` | `STower.frame_simS_out` |
| Decoding | The Steane decoding circuit of one block | `STower.dec_back`, `STower.decPost_frame` |
| Decoding | One level: `FT(C)` with decoded and corrected outputs gives the outputs of `C`, with no error on an output whose last wait is good and whose rectangle and decoder have no fault | `STower.level_out` |
| Decoding | The regions of the outputs on every level | `STower.OutRegions.dft` |
| Decoding | The recursion `T_k` | `STower.OutCircuit.tower_out` |
| Decoding | The law of the errors of the outputs of `T_k` | `STower.OutCircuit.isNearLS_tower` |
| Waits | A fault of an added wait is a fault of the location before it | `STower.Circuit.sum_outVal_pad` |
| Waits | With the waits added, no wait is unlisted | `STower.gaps_padP` |
| Waits | `FT(C)` with decoders has gaps of at most 540 steps, if `C` has none | `STower.gaps_dprog` |
| Waits | The tower has no unlisted waits | `STower.OutCircuit.Tight.tower`, `STower.tight_factory` |
| Waits | Outputs that wait `u` steps get a Pauli error only from their own waits | `STower.OutCircuit.hold_out`, `STower.OutCircuit.Tight.hold` |
| Feed-forward | Gates that depend on earlier outcomes: the output of all levels is a mixture over the decoded records, with weights that sum to one | `STower.OutCircuit.Flags.tower_out` |
| Feed-forward | The output is exact if no malignant set of faults occurs | `STower.OutCircuit.Flags.tower_out_exact` |
| Input | One level with an input: each of its qubits goes through an injection encoder | `STower.level_out_inj` |
| Input | All levels with an input and feed-forward: a mixture as above, where the faults of the circuit depend only on earlier outcomes | `STower.InjCircuit.tower_out` |
| Distillation | Factories for the magic states, then a circuit with outputs: a mixture of its outputs on perfect magic states, each with a Pauli error | `DistillTower.Consumer.distilled_out` |
| Distillation | One noise on many such factories: the errors are near local stochastic of rate `(c + 1644 a) p`, if at most `a` outputs have the same place | `DistillTower.Consumer.isNearLS_distilled` |
| Distillation | A Clifford + `T` circuit `U` with its magic states distilled in the tower: the output is `U \|0…0⟩` with a Pauli error, for every record. The size is at most `462^k (20 · 15^r g + 4 g + 2 n)` for `g` gates on `n` qubits | `CDist.word_out`, `CDist.card_word_le` |
| Distillation | The ancilla `vecState (U Π)` of any Clifford + `T` circuit `U`, with at most `238 n² + \|U\|` gates | `MagicRealize.exists_factory_word_ancilla` |
| Distillation | For a target `ε` and `M` gates and qubits, a number of levels and rounds for which the factory has at most `24 M (4 log₂ (M / ε)) ^ 13` locations | `CDist.exists_level`, `MagicRealize.exists_level_word_ancilla` |
| Preparation | Information sets: `KX` in `\|0⟩`, `KZ` in `\|+⟩`, the logical state on the other qubits | `CSSCode.exists_infoSets` |
| Preparation | At most `119 n²` gates prepare `vecState (U Π)`, for a stabilizer code of `n` qubits | `STower.exists_prepare_ancilla` |
| Preparation | The tower over this circuit delivers `vecState (U Π)` with a Pauli error | `STower.exists_factory_ancilla` |
| Main theorem | The space bound for factories of polynomial size | `ConstantOverheadTeleport.space_le` |
| Main theorem | The number of levels, and the size `C n ^ b (log (n / ε₀)) ^ a` | `STower.exists_levels` |
| Main theorem | One noise on the factories and the code blocks gives `IsNearLS` on `RegLoc` | `STower.OutCircuit.isNearLS_errPlaces` |
| Main theorem | Substitution | `ConstantOverheadProtocol.constant_overhead_clifford_output` |
| Main theorem | Clifford + `T` words of length at most `K n²`, with a factory for each of the `a` possible gates of a step: `α < 1/2` and `(c + 1644 a) p < histThreshold F S` | `ConstantOverheadProtocol.constant_overhead_word_output` |
| Main theorem | The probabilities of all branches of a noisy round and teleportation add up to one | `ConstantOverheadProtocol.sum_sqNorm_extractionRound`, `ConstantOverheadProtocol.sum_sqNorm_teleBranch` |
| Main theorem | The outcome law of a circuit whose gates depend on outcomes, within `ε` in total variation distance, if the ideal computation has the same law on every record that the noise can cause | `ConstantOverheadProtocol.constant_overhead_word_law` |
| Section 6 | Every circuit of Hadamard, `T`, `T†` and controlled-NOT gates on encoded qubits compiles into teleported gates with corrections | `MagicRealize.IsEncoder.exists_compiled` |
| Main theorem | The first state of the computation is the product of the outputs of one factory for each block, prepared one after the other | `ConstantOverheadProtocol.Encoding.state_nil_eq_prod`, `ConstantOverheadProtocol.facPlace` |
| Main theorem | The outcome law of every such circuit with `N + 1 ≤ A W^β` gates on `W` qubits, within `ε` in total variation distance. One controller, which knows only the outcomes, chooses the gates for all noises. The gates are the encoded gates of the circuit, and the ideal final state is its encoded state up to a known Pauli operator | `ConstantOverheadProtocol.constant_overhead_universal_law` |
| Waits | A circuit in layers with all its waits; the factories with distillation and their consumer | `STower.InjCircuit.Layers.fill`, `DistillTower.Consumer.EndWaits.timed` |
| Waits | The tower with injection and feed-forward has no unlisted waits | `STower.TInj.Tight.tower`, `CDist.tight_wordTower` |
| Waits | In a tower with `k` levels a gate that depends on outcomes acts more than `270^k` steps after them | `STower.TInj.Lag.tower`, `CDist.lag_wordTower` |
| Waits | The output, the noise and the size of the factories with distillation and all waits | `CDist.wordTower_out`, `DistillTower.Consumer.isNearLS_timed`, `CDist.exists_level_waits` |
| Main theorem | The theorems for Clifford + `T` circuits with faults on all waits of the factories: `α < 1/4` and `(c + 1777164 a) p < histThreshold F S` | `ConstantOverheadProtocol.constant_overhead_waits_output`, `ConstantOverheadProtocol.constant_overhead_waits_law` |
| Waits | No location of a factory acts after its outputs are finished, and a factory takes no more time steps than the bound on its size | `CDist.inTime_wordTower`, `CDist.exists_level_waits` |
| Main theorem | At every time only the factories of one gate and its correction run, or that of one block | `ConstantOverheadProtocol.sum_runs_le` |
| Main theorem | The theorem for all circuits, with faults on all waits of the factories and at most `(κ / R + η) W` qubits at every time. Every gate comes after `2 u` steps without gates, `u = ⌈(κ / R + η) W⌉` | `ConstantOverheadProtocol.constant_overhead_universal_timed_law` |
| Causal faults | The Born rule is normalized if the gates and the Pauli faults at a location depend on the outcomes of earlier time steps | `MTower.sum_timed_recDistI` |
| Causal faults | A factory whose Pauli faults depend on earlier outcomes, at places that do not: on every record the output is `P_e U \|0…0⟩`, with an error `e` at the outputs that have a fault next to them | `CDist.wordTower_causal` |
| Causal faults | The errors at the faulty locations depend on the earlier outcomes of the computation: the outcome law is a probability law, and it is within `ε` of the ideal one | `ConstantOverheadProtocol.IsCausal`, `ConstantOverheadProtocol.AdaptiveRun.sum_law`, `ConstantOverheadProtocol.AdaptiveRun.sum_abs_mean_strategy_le` |
| Causal faults | The output state of a factory on a record is the weight times a pure state, and it is not correlated with the other qubits of the factory | `CDist.Branch.trace_physState`, `CDist.Branch.trace_physState_mul` |
| Joint computation | Components with a common clock, each of which may use the earlier outcomes of all others: if every component has total probability one for all causal answers of the others, then the products of their weights sum to one | `CausalProduct.sum_prod` |
| Joint computation | All factories and the main computation with one clock and one adversary, whose errors may depend on the earlier outcomes of all parts: the joint outcome law is a probability law, and it is the ideal one if no factory fails and the output is exact | `ConstantOverheadProtocol.JointStrategy`, `ConstantOverheadProtocol.JointRun.sum_law`, `ConstantOverheadProtocol.JointRun.law_eq` |
| Joint computation | Under local stochastic noise the mean joint law is within `ε` of the ideal one. It is the last part of the main theorem | `ConstantOverheadProtocol.sum_abs_mean_joint_le`, `ConstantOverheadProtocol.constant_overhead_universal_timed_law` |
| Joint computation | An extraction round on two sets of blocks is the product of two rounds. Blocks without errors keep their state | `ConstantOverheadProtocol.extractionRound_blkTensor`, `ConstantOverheadProtocol.extractionRound_idle` |
| Joint computation | In the main computation all blocks are in the encoded state from the step 0. In a real circuit the block `b` exists only from the round `pt b` on. If the errors on `b` before that round are zero, as in a circuit without locations there, the outcome law is the same | `ConstantOverheadProtocol.bornRun`, `ConstantOverheadProtocol.circRun_eq_bornRun`, `ConstantOverheadProtocol.AdaptiveRun.recLaw_eq_bornRun` |
| Joint computation | A computation that gets each ancilla just before its step, and one that has all ancillas from the start, have the same state | `AncillaFromStart.runAll_eq` |

The noise is one law on all locations. The regions of two different outputs must be disjoint, which
is why every output ends with a wait: the leading error correction of a wait acts on one block only.

## Not proved

* **Places that depend on outcomes.** The set of the faulty locations has a law that does not depend
  on the outcomes. Only the Pauli error at each of them can depend on earlier outcomes.
* **The product form of the joint law.** The factories and the main computation run at the same time
  on disjoint qubits, and the outputs of a factory go to the main computation when it has ended. The
  probability of a joint record is defined as the product of the probabilities of the parts, each
  with the errors chosen on the joint record (`ConstantOverheadProtocol.JointRun.law`). It is not
  derived from the state of one circuit on all qubits.
  Proved is the case without a handover: under operations that act on one part each, a product state
  stays a product, and the probability of a record is the product of those of the parts
  (`CausalProduct.trace_run_piKron`). For the handover the state of a factory is known: on every
  record its output is the weight times a pure state (`CDist.Branch.trace_physState`), without
  correlation with the other qubits (`CDist.Branch.trace_physState_mul`). Missing are:
  1. The main computation as Kraus operators on one register that has all ancillas from the start.
     For linear maps in general, the state is the same as with ancillas that come one by one
     (`AncillaFromStart.runAll_eq`). It is not yet applied to the main computation.
  2. The equality with the product form. `ConstantOverheadProtocol.circuitProb` is the Born
     probability in one circuit on the qubits of all factories, with the events in the order of a
     common clock. Such an order exists (`exists_isOrder`), the probabilities are not negative
     (`circuitProb_nonneg`), and they do not depend on the order (`circuitProb_eq`), so the factories
     can act before the main computation. It is not proved that they are those of `JointRun.law`, or
     that they sum to one.
* **Outcomes inside one round.** All check outcomes of a round become known at one time. If the
  blocks are measured one after the other, an adversary could use the first outcomes in the same
  round. The theorems do not cover this. The source does not ask for it: its adversary chooses the
  places and types of the errors, and outcomes are not mentioned (`arXiv:1310.2984v3`, Section 2). A
  proof needs the extraction round as a composition of rounds on single blocks, and the sum of the
  probabilities block by block. The probabilities have a chain form and are not a product, because
  the blocks can be entangled.
* **Classical computation.** It has no faults. In the factories with all waits it has more than
  `270^k` steps for `k` levels, and it is not proved that these are enough. In the main computation
  it takes no time.
* **Large blocks.** The gates of the preparation circuit act one after another. With all waits
  counted, a Clifford factory has about `n³` locations, and the theorem needs `α < 1/3`. In the
  factories with distillation all magic states are made first and wait. These factories have about
  `n⁴` locations, and the theorem needs `α < 1/4`. Layers of parallel gates would give about `n²`.

## Design: factories for a gate outside the Clifford group

This section is a plan. Nothing in it is proved unless a theorem is named. The line counts are
estimates.

### Goal

The final theorem should say: for every `η > 0` there is a threshold `p₀ > 0`, and for every `ε >
0`, every `W` that is large enough and every circuit of Clifford and `T` gates on `W` logical
qubits, with measurements, gates that depend on outcomes and polynomially many steps, there is a
circuit that

* uses at most `(κ / R + η) W` physical qubits at any time, factories included;
* under local stochastic Pauli noise of rate `p < p₀` on all its locations, has an outcome law
  within total variation distance `ε` of the ideal law.

The source is the Main Theorem of `arXiv:1310.2984v3`. The two compare as follows.

| Main Theorem of the source | Goal above |
|---|---|
| At most `η' k / R` physical qubits for every `η' > 1` | `(κ / R + η) W`; the constant `κ` counts the data blocks and the qubits of the syndrome extraction |
| Any sequential circuit of `f(k)` locations | The same. At most two blocks are active in a step, which is enough for a sequential circuit |
| Any decoder that satisfies condition 4 of the theorem | Decoders with the property `IsClusterHalving` |
| Depth of the classical computation: `O(h(2 k^α') + log log (k / ε))` per step | No bound. The classical computation is free, without faults and without delay, as in the basic model of the source |
| Bound on the total number of locations | Not stated |

The source allows adversarial local stochastic noise. Here the faults are Pauli faults at places that
do not depend on the measurement outcomes. The Pauli errors can depend on earlier outcomes, with the
restriction on the factories under "Not proved".

The proved theorem `constant_overhead_universal_timed_law` differs from this goal in three points.
The circuit `L` consists of `H`, `T`, `T†` and `CNOT` gates and is measured at the end only. The
noise is as described above. The computation is longer than `L` by a factor of
about `(κ / R + η) W`, the distance between the gates.

### What every route needs

* **The ancilla.** `(I ⊗ T)|Φ⟩ = CNOT (|A⟩ ⊗ |0⟩)` with `|A⟩ = T |+⟩`. So the ancilla
  `vecState (T̄ Π)` of a logical `T` is the output of a Clifford circuit on one state `|A⟩` and
  qubits in `|0⟩`. A Pauli error on `|A⟩` gives the ancilla of another logical gate, one of
  `T^{±1} Z^b`, and not an error on the block.
* **The correction.** The correction after a teleported `T` is `T̄ P T̄†` for a logical Pauli `P`.
  It is a Clifford gate, not a Pauli operator, and depends on the Bell outcome. So the next gate of
  the main computation depends on the record. `ConstantOverheadTeleport.regRun_eq` and
  `CircuitExactOutput` hold for every sequence of steps on each branch, so they already allow this.
  For the noise, each of the `a` possible gates of a step gets a factory and one output is used. This
  multiplies the share of the factories in the rate and in the space by `a`
  (`ConstantOverheadProtocol.constant_overhead_word_output`). The sum over the
  branches gives the outcome law (`ConstantOverheadProtocol.AdaptiveRun.law_eq`). Every logical
  circuit has a program with corrections (`MagicRealize.IsEncoder.exists_compiled`), two steps for a
  gate and two possible gates in a step.
* **An input.** `STower.OutCircuit.Flags.tower_out` starts from `|0…0⟩`. The version with raw magic
  states that are injected at every level is `STower.InjCircuit.tower_out`. It is needed by (a) and
  (c).

### (a) Distillation inside the tower

The factory is `r` rounds of 15-to-1 distillation, then the Clifford circuit above, all in one tower
with feed-forward.

* **Done.** The tower with an input and with flags `had`, `ph` that depend on the record
  (`STower.InjCircuit`). The composite of `Fac.depth r` and a circuit with outputs
  (`DistillTower.Consumer.distilled_out`). The noise of many such factories
  (`DistillTower.Consumer.isNearLS_distilled`), with the failure weight
  `|L| (A p)^(2^k) / A + |R| 105^(2^r - 1) (37 p)^(2^r)` for each. The circuit that prepares the
  ancilla (`CDist.wordConsumer`, `MagicRealize.exists_word_ancilla`), its size for given `k` and `r`
  (`CDist.card_word_le`), and `k = r` as a function of the target error (`CDist.exists_level`). The
  main theorem with these factories (`ConstantOverheadProtocol.constant_overhead_word_output`).
* **Waits: done.** A schedule for `InjCircuit` (`STower.TInj`), the waits at every level, and the
  main theorem (`ConstantOverheadProtocol.constant_overhead_universal_timed_law`). The factories run
  first and the consumer last, one location after another, so the size is about `n⁴`. If each
  distillation ended just before its magic state is used, it would be about `n³`. This is not proved.
* **Main risk, now removed.** The Pauli error of the output and the faults on the raw magic states
  could depend on the whole decoded record `κ` of the factory. A fault on a magic state that depends
  on later outcomes would defeat the distillation. `STower.InjCircuit.tower_out` shows that a fault
  depends only on earlier outcomes, that the weights of the slices sum to one, and that the *places*
  that can have an error do not depend on `κ`. So the theorem of the main computation can still be
  used: its adversary may choose the errors at random, given the fault path.
* **Total.** Done, up to the restrictions under "Not proved".

### (b) The adaptive tower of AGP

* **To reuse.** The adaptive level reduction of `FT/Tower/AGP`.
* **To prove.** An invariant for output states with rewiring and Pauli frames, in place of the
  outcome law, and the locality of the errors: 1500 to 3000 lines, before injection and
  distillation.
* **Main risk.** The two-bit model rests on phase-point operators. CSS gates, rewiring and Pauli
  operators preserve them; the gate `S` does not, and `|T⟩` has negative quasi-probabilities. So the
  model has no `S` corrections and no magic states. The extended rectangle of a location also
  depends on the outcomes of the verification, so "near an output" depends on the record.
* **Total.** Not estimated further. This route is excluded by the first risk.

### (c) Noisy magic states from the factories, distillation outside

The tower stays without feed-forward. Its output is `vecState (T̄ Π)`, or with probability at most
`37 p` the ancilla of another gate. The main computation distils on extra blocks, with teleported
Clifford gates.

* **To reuse.** `DistillTower.Fac.output` and `comp_adaptLaw`: bad leaves may carry any states.
  `ConstantOverheadProtocol.constant_overhead_clifford_output` for the Clifford gates.
* **To prove.** (1) The noise of the raw outputs, about 100. (2) Measurement of a block
  during the computation, and a fresh block in its place, about 800: now all blocks are measured at
  the end. (3) The distillation circuit on logical qubits of the register, about 500. (4) Joint
  noise of the bad leaves and the qubit errors, about 300. (5) Space for `15^r` noisy states,
  polylogarithmic in the size, and time, about 200.
* **Main risk.** (2): it changes the windows of the decoder, `start`, `act` and `CircuitExactOutput`.
* **Total.** About 2000 lines, and 400 for the adaptive gates. The protocol also differs from the
  source, where the factories deliver good ancillas.

### (d) A tower on the `[[15, 1, 3]]` code

The transversal `T` gate of this code would make distillation unnecessary, and only Clifford gates
follow the `T` in the ancilla circuit. The route is excluded for the present noise model and tower:
an `X` error before a `T` gate becomes `(X + Y) / √2`, which is not a Pauli fault, so the Pauli
tracking of the tower does not apply. The tower would also need new gadgets for error correction,
for the logical Hadamard gate and for the outputs. It is probably not cheaper than (a).

### Recommendation

Route (a). The interface to the main computation stays the same, the factories are those of the
source, and the causal level reduction with distillation is proved for the outcome laws.

Order: the tower with feed-forward, with an input, with distillation, its noise, and the circuit
that prepares the ancilla, the choice of the levels, and the noise and the size in the main
computation, its outcome law and the program with the corrections, and the waits. All of this is
done.
