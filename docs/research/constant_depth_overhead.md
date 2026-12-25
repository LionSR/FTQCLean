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

*Proof.* A depth-1 noisy circuit can measure fresh qubits after `H` to produce random bits. With AB's
arbitrary operations at independent faulty locations, each measured `H|0⟩` bit is uniform with
probability `≥ 1 − η` and arbitrary otherwise. So its bias is at most `η`, independently across
locations, and the XOR of `k` such bits has bias at most `η^k`. Near-uniform bits are therefore
extractable; von Neumann's extractor would not do, since it needs identical distributions. Together with the post-processing it is a randomized classical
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

**Theorem 4.1** (new; unconditional after the referee's fixes,
`docs/research/referee_constant_depth.md`). Every circuit in `AB_r` that simulates `BELL` to error `ε`,
with block size `r ≤ log^{2−δ}(1/ε)`, has depth `D' ≥ (δ/3)·log₂ log(1/ε) − O(1)`. In particular `D*/D` is unbounded
as `ε → 0`: constant overhead fails in reading (b).

*Proof.*
1. **Stability.** Let `X_1` and `X_2` be the outcomes on `B_1` and `B_2` before the final flips,
   and `T g(x) = Pr_E[g(x⊕E) = 1]`. For fixed `X`, the probability that the decoded bits differ is
   `a(1−b) + b(1−a) ≥ min(a, 1−a)`, with `a = T g_1(X_1)` and `b = T g_2(X_2)`. So
   `E[min(Tg_1(X_1), 1 − Tg_1(X_1))] ≤ ε`.
   - With `A_1 = {Tg_1 ≥ 1 − √ε}` and `A_0 = {Tg_1 ≤ √ε}` we get `Pr[X_1 ∉ A_0 ∪ A_1] ≤ √ε`.
   - Fairness of `b` gives `Pr[X_1 ∈ A_0], Pr[X_1 ∈ A_1] ≥ 1/2 − O(√ε)`.
2. **Separation.** For `x ∈ A_1` and `y ∈ A_0`, the laws of `x⊕E` and `y⊕E` have TV distance at
   least `1 − 2√ε`. If `x` and `y` differ in `m` coordinates, the two laws are `Bern(q)^m` against
   `Bern(1−q)^m` on those coordinates. Le Cam's inequality `1 − TV ≥ ½ BC²`, with Bhattacharyya
   coefficient `BC = (2√(q(1−q)))^m`, gives `1 − TV ≥ ½ (4q(1−q))^m`. Hence
   `m ≥ m_ε := log(1/(4√ε)) / log(1/(4q(1−q))) = c_q log(1/ε)`.
3. **Two-set bound.** `A_0` and `A_1` each have measure `≥ 1/2 − O(√ε)` under the law of
   `X_1`, and Hamming distance `≥ m_ε`. De Palma–Marvian–Rouzé–Stilck França (DMRS,
   arXiv:2204.03455) give, from a (2,∞)-Poincaré inequality with constant `C`, Thm III.1(2),
   eq. (12):
   `d_H(A, B) ≤ √(C|V|)·(μ(A)^{−1/2} + μ(B)^{−1/2})`.
   So `m_ε ≤ 2√2 (1 + o(1))·√(C|V|)`. No sub-Gaussian bound is needed. DMRS prove sub-Gaussian
   concentration only near the fixed point of noisy circuits (§IV), not for the noiseless or
   fixed-fault circuits used here.
4. **The Poincaré constant.** Restrict to the past light cone of `B_1`: at most `|V| ≤ r·2^{D'}`
   qubits, fresh ones included, in a product initial state, with depth `≤ D'`. The marginal on
   `B_1` is unchanged, and the lifted sets differ only on `B_1`.
   - **For a fixed fault realization** (each depolarizing fault is a uniformly random Pauli or
     the identity), the circuit is unitary. DMRS Prop. III.2 gives a (2,∞)-Poincaré inequality
     with `C ≤ 4 I²`, where the largest light cone is `I ≤ 2^{D'}`. So `C|V| ≤ 4r·8^{D'}`.
   - **For the mixture over faults:** `Var(f) = E_F Var(f|F) + Var_F(E[f|F])`. The first term is
     at most `C|V|`. For the second, Efron–Stein over the at most `r·2^{D'+1}` independent fault
     locations in the light cone. Changing one fault moves `E[f|F]` by at most its forward light
     cone, `2^{D'}`, by a coupling that agrees outside that cone. So the mixture satisfies a
     (2,∞)-Poincaré inequality with constant `O(r·8^{D'})`.
   - DMRS's derivation of eq. (12) from Poincaré is classical (transport–variance duality), so
     it applies to the mixture.
5. **Conclusion.** `c_q log(1/ε) ≤ C√r·2^{1.5D'}`. With `r ≤ log^{2−δ}(1/ε)` this gives
   `2^{1.5D'} ≥ c log^{δ/2}(1/ε)`, which is the claim. ∎

**Remarks.**
- **Comparison with known upper bounds.** The ideal depth is 2. The bound is additive in nature,
  `Ω(log log(1/ε))`, against ACLNP's additive `O(log(WD/ε))` and AB08's multiplicative
  `polylog(v/ε)`. It settles reading (b) of Conjecture AB in `AB_r` with small blocks, by an
  argument close to the classical one.
- **Which schemes it covers.** It covers schemes with blocks of `r = Θ(log(1/ε))`, such as
  ACLNP's `n_L = Θ(log(WD/ε))`. It does **not** cover AB08's own construction: its
  recursive-majority blocks at level `k` have `n_c^k` qubits with `2^k ≈ log(1/ε)`, i.e.
  `(log 1/ε)^{log₂ n_c} ≈ (log 1/ε)^{2.8}` for the 7-qubit code, above `log^{2−δ}(1/ε)`.
- **It does not separate quantum from classical.** A classical noisy circuit with block decoding
  needs the same fan-out of `Θ(log 1/ε)` copies. ABO's "as in the classical case" refers to
  constant `ε` (reading (a)), where von Neumann and Pippenger give constant overhead classically.
- **Reading (a)** (fixed `ε`, overhead uniform in `W` and `D`) is **open** in AB08's model. The
  barrier of §3 says that a no-input witness for it needs restricted post-processing, a
  quantum-output task, or an assumption.
- **The block-size restriction is necessary for this argument.** With huge blocks
  (`r ≫ log²(1/ε)`), majority-like decoders over many weakly correlated bits evade the two-set
  step. I do not know whether depth `O(1)` then suffices for `BELL` at error `ε`.
  - The referee suggests a route: Witsenhausen's maximal-correlation bound for non-interactive
    correlation distillation would keep the agreement of balanced decoders away from 1, for any
    `r`, if the source were a product seen through flips.
  - This is not worked out.

## 5. Status and Lean estimate

| Item | Status | Lean estimate |
|---|---|---|
| Prop. 3.1 (barrier) | proved, elementary | not worth formalizing |
| Thm 4.1 (`Ω(log log 1/ε)` with block decoding, `r ≤ log^{2−δ}(1/ε)`) | new; proof above, refereed (fixes applied), unconditional | 1500–3000 lines (Efron–Stein for faults, the light-cone count; DMRS's Poincaré inequality is the hard part) |
| Thm 4.1 with *classical* (stochastic) circuits only | same proof with Efron–Stein alone | 600–1000 lines |
| Reading (a), fixed `ε`, in AB08's model | open; ACLNP's `polyloglog` is the best upper bound | — |
| Refutation in the instantaneous-classical model | in the literature (Bombín; Zhou et al.), with decoder time ignored | — |
