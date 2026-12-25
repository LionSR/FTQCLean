# A malicious bath for Terhal–Burkard's question: second-order bath data cannot give a threshold

Date: 2026-12-25. This is a paper note; nothing here is in Lean. The construction in §3 is new as
far as my search went (§2). It is elementary, and its point is to make Terhal–Burkard's question
precise. It does not settle the question in every form.

## 1. The question

Terhal–Burkard, arXiv:quant-ph/0402104v2, §6, read in the PDF:

> Most importantly, is there a threshold result for non-Markovian error models with system-local
> Hamiltonians and no further assumptions on the bath? Is this a technical problem, i.e. how can
> one efficiently estimate Q_B^r, or are there specific malicious system-bath Hamiltonians that
> have such effect that the norm of the bad faults does not become smaller when increasing r?

**Their framework.**
- Their Theorem 1 assumes a bounded coupling. Eq. (4) requires `Δ_SB[q] ≤ λ₀` for every qubit,
  where `Δ_SB[q]` is the spread of the spectrum of `H_SB[q]`, and the threshold parameter is
  `λ₀ t₀`.
- For unbounded couplings, their §5 replaces the operator norm by **state-dependent** norms. For
  the spin–boson model, eqs. (37)–(42) bound `‖H_int |ψ_SB⟩‖` by the bath energy or by a cooled
  occupation, for instance `‖H_int|ψ⟩‖ ≤ 2 (⟨H_B⟩_ψ ∫ J(ω)/ω dω)^{1/2}`.
- So the natural precise versions of the question ask: is there a threshold in a parameter built
  from such state-dependent quantities, or from the bath's correlation functions?

## 2. What is known (arXiv; search of 25 December 2026, not exhaustive)

* **Bounded couplings, common baths allowed.** These are Aliferis–Gottesman–Preskill
  (quant-ph/0504218) and Aharonov–Kitaev–Preskill (quant-ph/0510231).
  - The parameter is `max ‖H_SB,a‖ t₀`, or `Σ_j ‖H_ij‖ t₀` for long-range couplings.
  - This settles Terhal–Burkard's "technical problem" of shared baths (their §3) when the norms
    are finite.
* **Ng–Preskill (arXiv:0810.4953).**
  - Gaussian baths, with unbounded couplings allowed.
  - The threshold parameter is a functional of the **two-point function** only, as quoted in
    `correlated_noise_exponent.md`: `ε² = C max_Loc ∫_{1,Loc} ∫_{2,All} |Δ̄(1,2)|`.
  - Gaussianity enters through Wick's theorem: every multi-point function is a sum of products of
    two-point functions.
  - They say: "If it is not satisfied, then scalable quantum computing might still be possible,
    but our version of the threshold theorem does not guarantee it."
* **Preskill (arXiv:1207.6131).**
  - Bounded `k`-body terms.
  - "the condition for scalability derived in Theorem 1 is merely sufficient and not necessary".
  - "scalability may be provable even if the system-bath Hamiltonian has unbounded norm, but in
    that case further assumptions are needed about the state of the bath".
* **Kam, Gicev, Modi, Southwell, Usman (arXiv:2410.23779, QST 10, 035060 (2025)).**
  - Numerics with circuit-level Pauli noise and the surface code, up to `d = 15`.
  - Pairwise (two-time) correlated errors are benign: "surface code memory is generally robust
    against two-time correlated errors".
  - "Streaky" multi-time correlated errors degrade the scaling: "strong indications that a true
    threshold does not exist under a standard decoder".
  - This is not a theorem, there is no system–bath model, and it does not cite
    Terhal–Burkard or Ng–Preskill.

  It is consistent with §3: the damage comes from higher-order correlations.
* I found **no paper giving a malicious bath** in Terhal–Burkard's sense, and no threshold for
  non-Gaussian unbounded baths beyond norm-type conditions.

## 3. The construction

**Setting.** `N` system qubits. Over the whole computation, `H(t) = H_S(t) + H_B + H_SB(t)` with
a system-local coupling:

`H_SB(t) = Σ_j Σ_{a ∈ {x,y,z}} σ^a_j ⊗ B^a_j(t)`

Here `B^a_j(t)` acts on the bath only. The bath may be prepared in any state; the model makes no
assumption on it.

**The malicious bath.** Fix `0 < p ≤ 1` and `g = π/(4 t₀)`. For each time step `τ` the bath has:
- a flag qubit `f_τ` in the state `(1−p)|0⟩⟨0| + p|1⟩⟨1|`, or its purification;
- one qubit `r_{j,τ}` per system qubit `j`, in the maximally mixed state.

All bath registers start independent. Take `H_B = 0`, and set

`B^a_j(t) = g · 1[t ∈ step τ] · |1⟩⟨1|_{f_τ} ⊗ σ^a_{r_{j,τ}}`.

The dependence on time can be removed with a bath Hamiltonian that shifts fresh registers into
place, a conveyor. The model makes no assumption on `H_B`, so this is allowed.

**Dynamics.**
- In step `τ`, on the branch `f_τ = 0` the coupling vanishes.
- On the branch `f_τ = 1` it is `g Σ_j (X_jX_{r_j} + Y_jY_{r_j} + Z_jZ_{r_j})`, a sum of
  commuting terms on disjoint pairs.
- Also `e^{−i(π/4)(XX+YY+ZZ)} = e^{iπ/4}(−i) SWAP`, checked numerically.
- So for any `H_S` acting during that step, in the interaction picture, the evolution over the step
  on the branch `f_τ = 1` swaps every system qubit with its fresh maximally mixed partner. Take the
  catastrophic step to be one in which `H_S` idles, or conjugate the coupling by the ideal gates
  of the step.

Hence, conditioned on `f_τ = 1`, the entire system state after step `τ` is maximally mixed,
whatever the scheme and the state before.

**Theorem (malicious bath; elementary, new as far as I know).** For every fault-tolerant scheme
(any code, concatenation level `r`, distance or decoder) and every `p ∈ (0,1]`, the computation
in this model satisfies the following.

1. *Logical failure does not decrease with `r`.* Each step independently erases all information
   with probability `p`. The implemented logical channel on any encoded memory, over `T` steps, is
   `(1 − p)^T Φ_good + (1 − (1 − p)^T) Φ_const`, where `Φ_const` is a constant (replacement)
   channel. Its worst-case trace-distance error is therefore at least `(1 − (1 − p)^T)/2 ≥ p/2`.
   This holds for every `r`, `N` and code.
2. *Second-order data are small.*
   - `⟨B^a_j(t)⟩ = 0`.
   - The two-point functions are `⟨B^a_j(t) B^c_k(s)⟩ = g² p δ_{jk} δ_{ac}` if `t, s` lie in
     the same step, and `0` otherwise. Different steps and different qubits use independent
     zero-mean registers.
   - Hence any functional of the two-point function that is linear in `|Δ|` and integrates over
     one step and all space-time is of order `p`. Ng–Preskill's `ε²` is of the form
     `C · 3 (π/4)² p`.
   - Terhal–Burkard's state-dependent coupling, at every time and qubit, is
     `‖H_SB,j |ψ⟩‖ t₀ ≤ 3 g t₀ √p = (3π/4) √p`. The coupling acts only on the `f_τ = 1` branch,
     whose weight `p` the dynamics never changes.
   - The bath energy is `⟨H_B⟩ = 0`.
3. *Higher orders are not small.* The four-point function `⟨(B^a_j)² (B^c_k)²⟩ = g⁴ p` for
   `j ≠ k` in the same step. The Gaussian (Wick) value is `g⁴ p²`, so the bath is non-Gaussian
   by a factor `1/p`.

*Proof.* Item 1 follows from the swap computation and the independence of the steps; item 2 is
computed above; item 3 is a direct computation. For item 1, a replacement channel `σ ↦ ρ₀`
satisfies `max_{i=0,1} ‖ρ₀ − |ī⟩⟨ī|‖₁/2 ≥ 1/2` for two orthogonal logical states. ∎

**Corollary (what a threshold parameter must see).** Let `F(H, ψ_B)` be any numerical noise
parameter. Suppose a threshold theorem holds of the form: "if `F < F₀`, logical errors can be made
smaller than any `δ > 0` by increasing `r`". Then on the family above, `F ≥ F₀` for every
`p > 0`, while at `p = 0` the noise vanishes.

So `F` cannot be continuous in the bath state at `p = 0` (trace distance `√p` for the
purification). In particular it cannot be any of these:
- a function of the two-point functions;
- Terhal–Burkard's state-dependent norms `‖H_SB|ψ⟩‖`;
- the bath energy;
- any finite set of moments.

Moments of order `2k` behave like `p g^{2k}`, and their `2k`-th roots tend to `g` only as
`k → ∞`. A valid parameter must control correlations of **all orders**. Examples are the
operator norm of the coupling on the support of the bath state (Aliferis–Gottesman–Preskill,
Aharonov–Kitaev–Preskill), or a Gaussian structure that fixes all orders through the second
(Ng–Preskill).

## 4. Answer to the question, as far as it goes

* **"Malicious system-bath Hamiltonians for which the norm of the bad faults does not become
  smaller with r":** yes, with the norm taken in the state, as in Terhal–Burkard §5. The bad part
  `Q_B^r|ψ⟩` has norm at least `c√p` for every `r`, while every per-qubit state-dependent coupling
  is `O(√p)` and every two-point functional is `O(p)`. The bath is two-dimensional per register,
  so **unboundedness is not the issue; non-Gaussian higher-order correlation is.** With the
  operator norm, the answer is no: Aliferis–Gottesman–Preskill and Aharonov–Kitaev–Preskill give
  a threshold. Here the operator norm is `λ₀t₀ = 3π/4`, far above any threshold, so there is no
  contradiction.
* **"No further assumptions on the bath":** there is no threshold theorem whose parameter is
  computed from second-order data or other state-continuous quantities. A threshold for unbounded
  couplings needs an all-orders assumption. Gaussianity is one; norm bounds are another.
* **The coordinator's caution ("a fixed large rotation is not no assumption").** The bath here
  applies a large unitary only on a branch of probability `p`, invisible to second-order
  quantities. Its content is precisely the statement of the Corollary: which parameters can carry
  a threshold. The noise is adversarial in Terhal–Burkard's sense (a specific `H_SB` and bath
  state). It does not depend on the code, because it erases all qubits. It needs a bath that is
  correlated across all qubits through the flag `f_τ`, and that correlation is invisible in the
  two-point functions.

## 5. What remains open

1. **Gaussian-dominated baths.** Suppose every time-ordered (Keldysh) multi-point function of the
   bath operators is bounded in absolute value by the hafnian of `|Δ̄|`, the Gaussian value with
   absolute values. Does Ng–Preskill's proof then go through with the same `ε`? I expect so,
   since their bound uses only the absolute values of the Wick contractions, but I have not checked
   their proof line by line. The example in §3 violates the hypothesis by a factor `1/p` at order
   four.
2. **Cumulant conditions.** A threshold under summable bounds on the connected `k`-point
   functions of all orders, with `k!`-type growth. This is the natural non-Gaussian
   generalization; it is not proved.
3. **Fixed (non-adversarial) baths.** For example, a single non-Gaussian bath that is the same for
   all schemes. §3 tailors nothing to the code, but it is fine-tuned in time (a fresh register per
   step), which is allowed by "no further assumptions".

## 6. Lean outlook

The finite core of item 1 is easy to formalize: a channel `(1−p)Φ + p·replacement` has
worst-case error `≥ p/2`. The swap identity is a `4 × 4` matrix exponential. The Hamiltonian
model itself (time-dependent system–bath evolution in the interaction picture) is not in the
library in a form that would make the statement short. I do not recommend Lean for this note.
