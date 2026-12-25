# Referee report: `constant_depth_overhead.md` (Prop. 3.1, Thm 4.1)

**Referee.** An independent referee in another session. The model is Claude Opus 5.5 (`claude-opus-5-5`).

**Text read.** `docs/research/constant_depth_overhead.md` on `claude/eager-pasteur-1slsni`.

**Sources** (arXiv PDFs, pdftotext):
* Aharonov–Ben-Or, quant-ph/9906129: §1, §2.1–2.9, §7, Lemma 11, Thms 10/12, conclusion;
* De Palma–Marvian–Rouzé–Stilck França (DMRS), arXiv:2204.03455: §§I–III.

I worked on paper only.

## Verdict

| Item | Verdict |
|---|---|
| Model and quotes (AB08) | **no error found** in the quotes. **Scope point:** Thm 4.1's block bound `r ≤ log^{2−δ}(1/ε)` excludes AB08's own decoder |
| Step 1 (stability) | **no error found** |
| Step 2 (Hellinger) | **fixable error.** The bound `1 − TV ≥ (2√(q(1−q)))^m / 2` is not valid as stated; Le Cam's form with the square is. Same conclusion `m ≥ c_q log(1/ε)`, with another constant |
| Step 3 and (★) | **fixable error.** DMRS do not prove the sub-Gaussian (★) for noiseless shallow circuits. They prove a (2,∞)-Poincaré inequality and a two-set Hamming-distance bound, which is exactly what step 3 needs. The result stands with that replacement |
| Step 4, fault randomness | **fixable.** Use Efron–Stein (variance) through a coupling. Not McDiarmid as stated, which would need a sub-Gaussian conditional bound that is not available |
| Step 5 | **no error found** |
| Prop. 3.1 (barrier) | **no error found** (one sentence to add on randomness extraction under adversarial faults) |
| Novelty | **plausible.** The classical analogue is folklore-level; I found no quantum statement. Not an exhaustive search |

No fatal error. **Theorem 4.1 can be made unconditional**: (★) is replaced by DMRS Prop. III.2 with Thm III.1(2), plus
Efron–Stein for the faults.

## The model

The quotes check out:
* "It is also crucial that we allow qubits to be input at different times to the circuit" (§1);
* "No measurements, or classical operations, are required during the quantum computation" (abstract);
* "each qubit or gate undergoes a fault (i.e. an arbitrary quantum operation) with independent probability η" (§1);
* "The output of Mr is defined by taking recursive majority on the outputs" (§7, Lemma 11 setting);
* Thm 10's `t log^{c₂}(v/ε)` time.

The note's `AB_r` takes depolarizing faults. That is a special case of AB's arbitrary faults at faulty locations, so a
lower bound against depolarizing faults is a lower bound in AB's model. The final flips `q ≥ p/2` come from the fault at
the last location of each output qubit, which is independent of everything before. That is legitimate, since AB's
locations include idle qubits.

**Scope point (to state explicitly).**
* AB08 decode by recursive majority over a block of the concatenated code. At level `k` the block has `n_c^k` qubits,
  with `2^k ≈ log(1/ε)` for target error `ε`. So the block size is `(log 1/ε)^{log₂ n_c}`, which is about
  `(log 1/ε)^{2.8}` for the 7-qubit code.
* That exceeds `log^{2−δ}(1/ε)`. So Thm 4.1 **does not cover AB08's own scheme**. It covers schemes with smaller
  blocks, such as ACLNP's `n_L = Θ(log(WD/ε))`.
* The note says "the block-size restriction is necessary for this argument", but its remark that the theorem "settles
  reading (b) … in `AB_r` with small blocks" should add that AB08's construction lies outside `AB_r` for `r ≤ log^{2−δ}`.

## Step 1 (stability)

* For fixed `X`, `a(1−b) + b(1−a)` lies between `a` and `1 − a`, so it is at least `min(a, 1−a)`.
* An error of at most `ε` in TV against `(b, b)` gives `P(differ) ≤ ε`.
* Markov gives `Pr[X₁ ∉ A₀ ∪ A₁] ≤ √ε`.
* Fairness gives both classes measure `≥ 1/2 − O(√ε)`.

No error found.

## Step 2 (Hellinger): fixable

* For `x ∈ A₁` and `y ∈ A₀`, `TV(x⊕E, y⊕E) ≥ 1 − 2√ε` is right.
* For `x`, `y` at distance `m`, the two laws differ only on `m` coordinates, as `Bern(q)^m` against `Bern(1−q)^m`. The
  valid general bound is Le Cam's `1 − TV ≥ ½ BC²`, with `BC = (2√(q(1−q)))^m`. Proof: by Cauchy–Schwarz,
  `BC ≤ (Σ min)^{1/2} (Σ max)^{1/2}` and `Σ max ≤ 2`.
* So `1 − TV ≥ ½ (4q(1−q))^m`, and `m ≥ log(1/(4√ε)) / log(1/(4q(1−q))) = c_q log(1/ε)` for `q` bounded away
  from `1/2`.
* The note's "`≥ (2√(q(1−q)))^m / 2`" without the square is not a valid general inequality. The true overlap here is
  `≍ m^{−1/2} BC`, so `BC/2` fails for large `m`. Only the constant changes.

## Step 3 and (★): fixable, and the fix makes Thm 4.1 unconditional

**What DMRS prove.**
* Prop. III.2: "For any tensor product input state `ρ`, the output `U_V(ρ)` [of a noiseless circuit] satisfies a
  (2,∞)-Poincaré inequality with constant `C ≤ 4 I²_{N_V}`". Here `I_{N_V}` is the largest light cone, at most `2^D`
  for 2-qubit gates.
* Thm III.1(2), from that inequality: for any two sets `A`, `B`,
  `d_H(A, B) ≤ √(C|V|) (μ(A)^{−1/2} + μ(B)^{−1/2})` (eq. (12)).
* Sub-Gaussian concentration appears in DMRS only for noisy circuits near their fixed point (§IV, Thm IV.1). It is
  **not** available for the noiseless or fixed-fault circuits used here. So (★) as stated, "`Pr[|f − med f| ≥ t] ≤ 2
  exp(−t²/σ²)`", is not what the paper gives.

**It is not needed.**
* Step 3 uses only two sets, `A₀` and `A₁` (lifted to full outcome strings), each of measure `≥ 1/2 − O(√ε)`, at
  Hamming distance `≥ m_ε`. Eq. (12) gives `m_ε ≤ √(C|V|) · 2√2 (1 + o(1))`.
* **Restriction to the block.** Apply it to the past light cone of `B₁`: the gates on which the outputs in `B₁` depend.
  That subcircuit has `|V| ≤ r·2^{D'}` qubits, including fresh ones initialized in a product state, and depth at most
  `D'`.
  * The marginal on `B₁` is the same as for the full circuit, since gates outside the past light cone do not affect it.
  * The lifted sets differ only on `B₁`, so their Hamming distance is that of `A₀` and `A₁`.
  * With `I ≤ 2^{D'}`, `C|V| ≤ 4·4^{D'}·r 2^{D'} = 4r·8^{D'}`. This gives `m_ε ≤ C₁ √r 2^{1.5D'}`, which is the note's
    step 5. **So the subset/block version holds.**

**Fault randomness (step 4).** The measure is a mixture over fault realizations.
* For a fixed realization, a depolarizing fault is a uniformly random Pauli or the identity. With the Pauli choice
  included, the circuit is unitary and DMRS applies.
* For the mixture, use the variance decomposition `Var(f) = E_F Var(f | F) + Var_F(E[f | F])`.
  * The first term is at most `C|V|`.
  * For the second, Efron–Stein over the independent fault variables in the light cone (at most `r 2^{D'+1}`
    locations).
  * Changing one location's fault changes `E[f | F]` by at most its forward light cone, at most `2^{D'}` for
    1-Lipschitz `f`. The coupling: the two output laws agree on the complement of the forward light cone, so sample
    that part jointly.
  * So the mixture satisfies a (2,∞)-Poincaré inequality with constant `O(r 8^{D'})` per `|V|`.
* DMRS's derivation of (12) from a Poincaré inequality is classical (the measured transport–variance inequality, by
  duality), so it applies to the mixture.
* McDiarmid, as in the note, would give sub-Gaussian tails for `E[f | F]`, but they would have to be combined with a
  sub-Gaussian conditional bound, which is not available. The variance route avoids the issue.

**Result.** Thm 4.1 holds with the same exponents, unconditionally:
`c_q log(1/ε) ≤ C√r · 2^{1.5D'}`, which gives `D' ≥ (δ/3) log₂ log(1/ε) − O(1)` for `r ≤ log^{2−δ}(1/ε)`. Rewrite
(★) and step 4 accordingly, and drop "conditional on (★)".

## Prop. 3.1 (barrier): no error found

The statement is a contrapositive: a classical polynomial-time sampler plus random bits gives a depth-1 noisy circuit
with post-processing.

**To add:** with AB's arbitrary operations at independent faulty locations, a measured `H|0⟩` bit is uniform with
probability `≥ 1 − η` and arbitrary otherwise. So its bias is at most `η`, independently across locations. The XOR of
`k` such bits has bias at most `η^k`, so near-uniform bits are extractable. "(biased by noise, but extractable)"
should say this, because von Neumann's extractor needs identical distributions.

## Novelty

* The classical counterpart is close to folklore: spreading one random bit to `Θ(log 1/ε)` copies needs fan-out depth
  `log log(1/ε)`. The note says so ("an argument close to the classical one").
* Known depth lower bounds for noisy circuits concern other quantities:
  * Evans–Schulman, signal propagation, and Pippenger's formula bounds: depth in terms of the number of inputs a
    function depends on;
  * Kempe–Regev–Unger–de Wolf and Ben-Or–Gottesman–Hassidim: entropy and information decay, giving thresholds or
    `O(log n)` lifetimes without fresh qubits;
  * Evans–Kenyon–Peres–Schulman, broadcasting on trees: reconstruction thresholds rather than `ε`-dependence of depth.
* None, as far as I know, states an `Ω(log log 1/ε)` depth bound for an input-free quantum task with block decoding.
  This is from memory plus the note's literature table; I did not do a fresh search.
* The quantum ingredient is DMRS's Poincaré inequality. The note's novelty claim is plausible, if modest.

**A suggestion for the open large-block case.** If the output source were a product of independent coordinates seen
through final flips of rate `q`, Witsenhausen's maximal-correlation bound (non-interactive correlation distillation)
would bound the agreement of balanced `g₁`, `g₂` away from 1, whatever `r`. The obstruction to `ε → 0` at constant
depth may therefore persist for large blocks. That is a route to try, not a claim.

## Minor points

* **Status.** The note's status line says "conditional on (★)". With the DMRS replacement this can be removed; cite
  DMRS Prop. III.2 and Thm III.1(2), eq. (12).
* **Constants.** `D' ≥ (δ/3)·log₂ log(1/ε) − O(1)` makes the `cδ` explicit.
