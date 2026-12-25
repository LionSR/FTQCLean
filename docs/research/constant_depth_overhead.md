# Constant depth overhead in quantum fault tolerance: Aharonov–Ben-Or's conjecture without classical input

Status: paper note, no Lean. Quotes were checked against the arXiv PDFs by a literature pass on
2026-12-25 (texts in the session scratchpad) unless marked otherwise.

## 1. The conjecture and its model

Aharonov–Ben-Or, quant-ph/9906129 (SIAM J. Comput. 2008), §12:
> "Our scheme requires a polylogarithmic blow-up in the depth of the circuit. It might be
> possible to use a quantum analogue of multi linear codes[67], to reduce the multiplicative factor
> of O(log(n)) to a factor of O(log(log(n)). An open question is whether it is possible to reduce
> the time cost to a constant, as in the classical case. We conjecture that the answer is negative."

quant-ph/9611025 §6 says the same thing ("… reducing this to a constant, as in the classical case,
remains an open problem").

**Model of AB08:**
- **No mid-circuit measurement or classical operations:** "No measurements, or classical
  operations, are required during the quantum computation". The ~10⁻⁶ estimate is the one case
  that assumes noiseless classical operations.
- **Fresh qubits allowed, and necessary:** "It is also crucial that we allow qubits to be input at
  different times to the circuit".
- **Output:** a final measurement of output qubits (Def. 4), decoded by "taking recursive majority
  on the outputs" (§7). This is classical post-processing at the end, done *block by block*.
- **Noise:** independent probabilistic faults per location, with arbitrary operations at faulty
  locations.
- **Time cost** (Thms 10/12): a circuit of `t` steps is simulated in time `t·log^c(v/ε)`, where
  `v` is the number of locations. So the "time cost" is the multiplicative depth overhead
  `polylog(v/ε)`.

**Formal statement.** Write `D*(C, ε)` for the least depth of a noisy circuit in AB08's model that
simulates the ideal circuit `C` (width `W`, depth `D`) to total-variation error `ε` on the decoded
output.

> **Conjecture AB (negative answer).** There is no constant `K` such that `D*(C, ε) ≤ K·D` for
> all `C`. Two readings: (a) with `ε` a fixed constant such as `1/10`; (b) uniformly in `ε`.

## 2. What the literature settles

| Model | Best depth overhead | Effect on Conjecture AB |
|---|---|---|
| AB08 (no mid-circuit measurement or classical computation, fresh qubits, final decoding) | ACLNP arXiv:2612.27326 Thm 4.9: `D·polyloglog(WD/ε) + O(log(WD/ε))` ("resolving an open question of Aharonov and Ben-Or") | open; not a constant |
| Mid-circuit measurement, noiseless **instantaneous** classical computation | Bombín 1404.5504: "Assuming the time for efficient classical computations negligible … all elementary logical operations can be performed in constant time"; Bombín 1412.5079 (3D, local); Zhou et al. 2406.17653: O(1) extraction rounds per logical layer "provided that decoding can be implemented efficiently" | refuted *in this model*, but only by disregarding decoder time |
| Same, with decoder time counted | Takada–Yamasaki 2503.13601: doubly-polylog time overhead; Tamiya–Koashi–Yamasaki 2411.03683: polylog | open |
| Constant space overhead, auxiliary constant-depth classical circuit per step | Nguyen–Pattison 2411.03632: `O(log^{1+o(1)})`; their Outlook gives a heuristic pigeonhole argument for `Ω(log W)` | open |
| Clifford targets, relation outputs | Bravyi–Gosset–König–Tomamichel 1904.01502: noisy constant-depth 3D circuits solve a relation; decoding is absorbed into the relation | constant overhead for constant-depth Clifford targets with redefined output |
| Classical input read through noisy gates | library `NoisyReads.time_overhead`: `Ω(log(WD))` for parity, tight | conjecture holds in this model (input case) |

No paper proves a lower bound of `ω(1)` on the depth overhead for a task without classical input.

## 3. A barrier for purely quantum tasks (new, with proof)

**Proposition 3.1.** Consider any model in which the noisy circuit's final measurement outcomes
are post-processed by a noiseless classical randomized polynomial-time algorithm; AB08's final
decoding is a special case. Let `X_n` be a sampling task without input: output a sample from a
fixed distribution `P_n` to TV error `ε`. If one proves that no polynomial-size noisy circuit of
depth `≤ 1` (plus post-processing) achieves `X_n`, then `P_n` has no classical polynomial-time
sampler. The same holds for any fixed depth bound `D₀ ≥ 1`.

*Proof.* A depth-1 noisy circuit can measure fresh qubits after `H` to produce random bits (biased
by noise, but extractable). Together with the post-processing it is a randomized classical
algorithm, and every randomized classical sampler arises this way. So the lower bound for the
circuit gives a lower bound for every classical sampler. ∎

**Consequence.** An unconditional proof of Conjecture AB through a *sampling or decision* task
without input, in a model with polynomial-time post-processing, would prove an unconditional
classical sampling lower bound for an explicit family. That is beyond current techniques for
natural families. So a purely quantum witness must be of one of three kinds:
- (i) its target depth is small enough that only the *additive* or `ε`-dependent part of the
  overhead is in question (§4);
- (ii) the post-processing is restricted, for example to AB08's block-by-block decoding with
  small blocks (§4);
- (iii) it is a quantum-output task (state preparation judged by fidelity of the encoded output),
  or the bound is conditional on a complexity assumption.

The library's parity theorem avoids the barrier because the input is read through noisy gates.

## 4. A new lower bound in the block-decoding model: overhead `Ω(log log(1/ε))` for a depth-2 target

**Task `BELL`.** The ideal circuit is `H` on qubit 1, then `CNOT(1→2)`, then measuring both in
`Z`: depth 2, output `(b, b)` with `b` uniform.

**Model `AB_r` (AB08 with block decoding).**
- AB08's static noisy circuits: bounded fan-in 2 gates, fresh qubits, no mid-circuit measurement.
  Faults are random: each location independently becomes a depolarizing fault with probability
  `p`.
- Each logical output bit `i` is decoded from its own block `B_i` of `r` physical output qubits by
  an arbitrary function `g_i : {0,1}^r → {0,1}`. AB08's recursive majority is such a decoder.
- The final measurement locations are noisy: each outcome is flipped with probability `q ≥ p/2`,
  independently.

**Theorem 4.1** (new; conditional on the concentration inequality (★) below). There is a constant
`c > 0` such that every circuit in `AB_r` that simulates `BELL` to error `ε`, with block size
`r ≤ log^{2−δ}(1/ε)`, has depth `D' ≥ (cδ)·log₂ log(1/ε) − O(1)`. In particular `D*/D` is unbounded
as `ε → 0`: constant overhead fails in reading (b).

*Proof.*
1. **Stability.** Let `X_1` and `X_2` be the outcomes on `B_1` and `B_2` before the final flips,
   and `T g(x) = Pr_E[g(x⊕E) = 1]`. For fixed `X`, the probability that the decoded bits differ is
   `a(1−b) + b(1−a) ≥ min(a, 1−a)`, with `a = T g_1(X_1)` and `b = T g_2(X_2)`. So
   `E[min(Tg_1(X_1), 1 − Tg_1(X_1))] ≤ ε`.
   - With `A_1 = {Tg_1 ≥ 1 − √ε}` and `A_0 = {Tg_1 ≤ √ε}` we get `Pr[X_1 ∉ A_0 ∪ A_1] ≤ √ε`.
   - Fairness of `b` gives `Pr[X_1 ∈ A_0], Pr[X_1 ∈ A_1] ≥ 1/2 − O(√ε)`.
2. **Separation.** For `x ∈ A_1` and `y ∈ A_0`, the laws of `x⊕E` and `y⊕E` have TV distance at
   least `1 − 2√ε`. If `x` and `y` differ in `m` coordinates, this TV distance is at most
   `1 − (1 − 2√(q(1−q)))^{…}` and, more simply, at most `1 − (2√(q(1−q)))^m / 2` by the Hellinger
   bound. Hence `m ≥ m_ε := c_q log(1/ε)`.
3. **Concentration (★).** Let `f(x) = d_H(x, A_0)`, which is 1-Lipschitz. Then `f(X_1) = 0` with
   probability `≥ 1/2 − O(√ε)`, and `f(X_1) ≥ m_ε` with probability `≥ 1/2 − O(√ε)`. A
   sub-Gaussian concentration `Pr[|f − med f| ≥ t] ≤ 2 exp(−t²/σ²)` therefore forces
   `m_ε ≤ C σ`.
4. **(★), imported.** For the outcome distribution of `r` qubits of a state produced by a depth-`D'`
   circuit of 2-qubit gates from a product state, with independent random faults, every
   1-Lipschitz `f` satisfies (★) with `σ² ≤ C' r·8^{D'}`.
   - **Fault randomness:** McDiarmid. A fault affects at most `2^{D'}` outputs, and at most
     `r·2^{D'}` faults lie in the light cone of `B_1`.
   - **Measurement randomness, for fixed faults:** the shallow-circuit concentration of De Palma,
     Marvian, Rouzé and Stilck França (PRX Quantum 4, 010309 (2023), arXiv:2204.03455), whose
     constant grows like `2^{O(D')}`. **To verify:** the exact constant and its applicability to
     a subset of output qubits.
5. **Conclusion.** `c_q log(1/ε) ≤ C√r·2^{1.5D'}`. With `r ≤ log^{2−δ}(1/ε)` this gives
   `2^{1.5D'} ≥ c log^{δ/2}(1/ε)`, which is the claim. ∎

**Remarks.**
- **Comparison with known upper bounds.** The ideal depth is 2. The bound is additive in nature,
  `Ω(log log(1/ε))`, against ACLNP's additive `O(log(WD/ε))` and AB08's multiplicative
  `polylog(v/ε)`. It settles reading (b) of Conjecture AB in `AB_r` with small blocks, by an
  argument close to the classical one.
- **It does not separate quantum from classical.** A classical noisy circuit with block decoding
  needs the same fan-out of `Θ(log 1/ε)` copies. ABO's "as in the classical case" refers to
  constant `ε` (reading (a)), where von Neumann and Pippenger give constant overhead classically.
- **Reading (a)** (fixed `ε`, overhead uniform in `W` and `D`) is **open** in AB08's model. The
  barrier of §3 says that a no-input witness for it needs restricted post-processing, a
  quantum-output task, or an assumption.
- **The block-size restriction is necessary for this argument.** With huge blocks
  (`r ≫ log²(1/ε)`), majority-like decoders over many weakly correlated bits evade the
  concentration step. I do not know whether depth `O(1)` then suffices for `BELL` at error `ε`.

## 5. Status and Lean estimate

| Item | Status | Lean estimate |
|---|---|---|
| Prop. 3.1 (barrier) | proved, elementary | not worth formalizing |
| Thm 4.1 (`Ω(log log 1/ε)` with block decoding, `r ≤ log^{2−δ}(1/ε)`) | new; proof above; one imported step (★) to verify | 1500–3000 lines (McDiarmid for faults, the light-cone influence count; quantum concentration (★) is the hard part) |
| Thm 4.1 with *classical* (stochastic) circuits only | same proof with McDiarmid alone, no (★) | 600–1000 lines |
| Reading (a), fixed `ε`, in AB08's model | open; ACLNP's `polyloglog` is the best upper bound | — |
| Refutation in the instantaneous-classical model | in the literature (Bombín; Zhou et al.), with decoder time ignored | — |
