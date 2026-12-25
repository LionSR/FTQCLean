# Baths whose correlations are dominated by a Gaussian: what Ng–Preskill's proof does and does not give

Date: 2026-12-25. Paper only, nothing in Lean. This is the positive counterpart of
`malicious_bath.md` and `referee_malicious_bath.md`.

<<<<<<< HEAD
=======
**Refereed** in `referee_gaussian_domination.md`. The fixes asked there are applied: the mixtures of
§3 have zero-mean components, and the spin bath of §4 has independent spins.

>>>>>>> origin/claude/outlook-qldpc-lean
**Summary.**
- The statement the task aimed for is **not proved here**: "every Keldysh-ordered multi-point
  function is bounded in absolute value by the hafnian of a kernel `|Δ|` satisfying Ng–Preskill's
  condition, hence the threshold holds with the same `ε`".
- The reason is specific. Ng–Preskill's proof uses Gaussianity **twice**:
  1. through Wick's theorem followed by absolute values, which domination would cover;
  2. through an **exact resummation** of all diagrams that dress a fixed skeleton into hybrid-picture
     operators of norm 1. This is an identity, not a bound, and domination does not give it (§2).
<<<<<<< HEAD
- What is proved: a threshold for **mixtures of Gaussian baths** with a uniform Ng–Preskill
=======
- What is proved: a threshold for **mixtures of zero-mean Gaussian baths** with a uniform Ng–Preskill
>>>>>>> origin/claude/outlook-qldpc-lean
  parameter (§3). This is elementary.
- Also: a lemma that static spin baths at infinite temperature are Gaussian-dominated (§4), and a
  precise statement of what remains open (§5).

## 1. Sources (read in the PDF of arXiv:0810.4953v1)

Ng–Preskill, "Fault-tolerant quantum computation versus Gaussian noise".

* **What is bounded.** Eq. (44): `‖|Ψ^bad_SB(I_r)⟩‖² = ⟨Ψ⁰_SB|U^bad†U^bad|Ψ⁰_SB⟩ ≤ ε^{2r}`, for a
  product initial state with a Gaussian bath state.
* **Keldysh diagrams.** Eq. (45) writes a diagram as (system expectation) × (bath expectation of
  Keldysh-ordered interaction-picture fields). "Using the Gaussian statistics (i.e., 'Wick's
  theorem'), the bath expectation value can be expressed as a sum of products of Keldysh-ordered
  two-point correlation functions."
* **The hybrid picture, eqs. (47)–(48).** Fix the earliest insertion in the marked location on
  each branch, and fix how the skeleton is contracted. Then the sum over **all legal dressings**
  (further insertions and contractions) equals
  `⟨Ψ⁰_SB|σ^hyb_β(y,s) σ^hyb_α(x,t)|Ψ⁰_SB⟩ × ⟨Ψ⁰_B|φ_β(y,s) φ_α(x,t)|Ψ⁰_B⟩`,
  where `σ^hyb` evolves under the hybrid Hamiltonian, which has `H_SB` switched off in the marked
  location before the earliest insertion. Verbatim, p. 15: **"Thus, the assumption that the bath
  fluctuations are Gaussian is crucial for the derivation of eq. (48)."**
* **The bounds.** Eq. (50): `‖σ^hyb‖ = 1`, so `|Σ class 1| ≤ ∫_{1,Loc} ∫_{2,Loc} |Δ̄(1,2)|`.
  Eqs. (52)–(54) do the same for class 2. Eqs. (57)–(59) generalize to `r` marked locations, and
  eqs. (60)–(67) do the combinatorics, giving `ε = √(2eE)` with
  `E = max_Loc ∫_{1,Loc} ∫_{2,All} |Δ̄(1,2)|`.
* **The open problem.** Preskill, arXiv:1207.6131: "Extending that argument to a nonlinear
  oscillator bath with non-Gaussian correlations remains a technically challenging open problem."
  Ng–Preskill's introduction: the analysis "should be possible to extend … to the case where the
  bath variables have sufficiently weak self-interactions", not pursued.
* **Search.** I found no later paper proving a threshold for non-Gaussian unbounded baths under a
  correlation-function hypothesis. I searched arXiv for "non-Gaussian bath threshold", cumulant
  conditions and Gaussian domination, and read abstracts only. Clader et al. (arXiv:2101.11631)
  study heavy-tailed classical noise numerically. They note that moment and cumulant
  characterizations break down for heavy tails.

## 2. Why Gaussian domination does not run Ng–Preskill's proof

**The hypothesis (D).** Let `B_α(x,t)` be the interaction-picture bath operators coupled to the
qubits, `H_SB = Σ σ_α(x) ⊗ B_α(x,t)`, and let `D ≥ 0` be a kernel. Assume, for all `n`, all
insertion points and all Keldysh orderings,

`|⟨T*(B(1) ⋯ B(n))⟩| ≤ Haf_n(D) := Σ_{pairings π} Π_{{i,j} ∈ π} D(i,j)`,  (D)

with `Haf_n = 0` for odd `n`.

**What (D) gives.** A fully expanded diagram, with every insertion explicit, is bounded by the
hafnian. Summing over pairings, this is the absolute-value form of Wick's theorem.

**What (D) does not give.** Ng–Preskill never sum the fully expanded diagrams in absolute value.
The dressings of a skeleton are summed **exactly** into the hybrid evolution, which is unitary.
That unitarity is the only reason the dressing costs a factor `1`.

If the dressings are summed in absolute value instead, two things go wrong:
- the system parts are bounded by 1 one insertion at a time;
- the contractions among good insertions are bounded by `|Δ̄|`.

The dressing then contributes a factor of order `exp(c ∫_{All} ∫_{All} D)`. That grows with the
volume and duration of the computation, and no threshold follows.

**Where exactness is needed.** In the Gaussian case, eq. (48) is the factorization
`Σ_{dressings} = Δ(skeleton) × (hybrid expectation)`. It holds because, in a Wick sum, fixing the
partner of the earliest insertions leaves a Wick sum over the remaining insertions, and that sum
reassembles into the hybrid evolution (Gaussian integration by parts).

For a non-Gaussian bath, the earliest insertion also appears in connected correlations of order
`≥ 3` with dressing insertions. Then:
- "the diagrams in which the earliest insertion is paired with `(z,u)`" is not a well-defined
  class;
- the remainder is not an expectation in a hybrid evolution.

An inequality on the absolute values of the full correlators, such as (D), does not restore an
identity of this kind.

**Conclusion of §2.** Under (D) alone, Ng–Preskill's proof does not go through. It does go
through, essentially verbatim, under any hypothesis that gives the exact factorization of eq. (48)
with a kernel `|Δ̄|`. The simplest such hypothesis is a mixture of Gaussians (§3).

I did not find a counterexample showing that (D) with small `ε` allows no threshold. The
malicious bath of `malicious_bath.md` violates (D) by a factor `1/p` at order four
(`referee_malicious_bath.md` §3), so it is not one.

## 3. What is proved: mixtures of Gaussian baths

<<<<<<< HEAD
**Theorem (mixtures).** Let the bath state be a mixture `ρ_B = ∫ dμ(θ) ρ_θ` of Gaussian states
`ρ_θ` of the field in Ng–Preskill's setting (eqs. (19)–(21); linear coupling). Here `μ` is any
probability measure, and the means, covariances and squeezing may depend on `θ`. Suppose each
=======
**Theorem (mixtures).** Let the bath state be a mixture `ρ_B = ∫ dμ(θ) ρ_θ` of zero-mean
Gaussian states `ρ_θ` of the field in Ng–Preskill's setting (eqs. (19)–(21); linear coupling; odd
correlation functions vanish). Here `μ` is any probability measure, and the covariances and
squeezing may depend on `θ`. The means may not: NP's eq. (66) is proved for zero-mean states. Suppose each
>>>>>>> origin/claude/outlook-qldpc-lean
`ρ_θ` satisfies Ng–Preskill's condition uniformly:
`E(θ) = max_Loc ∫_{1,Loc} ∫_{2,All} |Δ̄_θ(1,2)| ≤ E` for all `θ`.

Then the local noise condition (their eq. (9)) holds with `ε = √(2eE)`. So the threshold theorem
holds with the same `ε` as for a single Gaussian bath.

*Proof.*
- Purify each `ρ_θ` to a Gaussian pure state `|ψ_θ⟩`, as in Ng–Preskill §VI.A.
- Purify the mixture with an inert reference register `R`:
  `|Ψ_B⟩ = ∫ dμ(θ)^{1/2} |ψ_θ⟩|θ⟩_R`, with orthonormal (or, for continuous `μ`, direct-integral)
  states `|θ⟩_R`.
- `R` does not evolve and is not coupled, so
  `‖U^bad(I_r)(ψ_S ⊗ Ψ_B)‖² = ∫ dμ(θ) ‖U^bad(I_r)(ψ_S ⊗ ψ_θ)‖² ≤ ∫ dμ(θ) (2eE(θ))^r ≤ (2eE)^r`,
  by eq. (66) for each `θ`. ∎

**What this covers.**
<<<<<<< HEAD
- Non-Gaussian bath states that are classical mixtures of Gaussians: random displacements with
  any law, random temperatures, random squeezing. A random displacement of a Gaussian state, for
  example, produces a classical field with an arbitrary, non-Gaussian distribution added to the
  quantum noise.
=======
- Non-Gaussian bath states that are classical mixtures of zero-mean Gaussians: random
  temperatures, random squeezing. **Not covered:** random displacements. A displaced component
  has nonzero one-point functions, a coherent c-number field, and NP's eq. (66) is not proved
  for it.
>>>>>>> origin/claude/outlook-qldpc-lean
- The condition is the **supremum** over components. The mean of `E(θ)` is not enough, and the
  malicious bath shows that this is necessary in general. It is a mixture of a component with
  `E = 0` (flag down) and a component with large coupling (flag up), at weight `p`. It has
  `E_mean = O(p)`, but its supremum is above any threshold, and there is no threshold.

**The topological memory version.** The same convexity argument applies to `finite_bath_memory`
and `noncommuting_bath_memory`. Trace distance is convex, so a mixture over bath parameters
(couplings `f`, Ising `Jc`) satisfies the bound whenever every component satisfies its hypotheses
uniformly. Those proofs use the exact Gaussian structure:
- Weyl relations;
- the vacuum kernel as the exponential of a quadratic form;
- the realization by a positive semidefinite Gram matrix;
- the thermal split through the Gaussian characteristic function.

So, like Ng–Preskill, they do **not** extend to (D).

## 4. Which baths are Gaussian-dominated

* **Gaussian baths.** (D) holds with equality, up to the absolute values inside, with
  `D(i,j) = |Δ(i,j)|`.
* **Static spin baths at infinite temperature.** Let `B(i) = Σ_k a_{ik} s_k` with independent
<<<<<<< HEAD
  `s_k ∈ {±1}`. These are commuting spins `σ^z_k` with `H_B` diagonal in that basis, at infinite
  temperature or any temperature with zero mean. Then (D) holds with
=======
  `s_k ∈ {±1}`. These are commuting spins `σ^z_k` in a product state with zero mean, for example
  `H_B` diagonal in that basis without interactions, at infinite temperature. The count needs
  independence: a diagonal `H_B` with interactions between the spins (Ising type) correlates them
  even at zero mean. Then (D) holds with
>>>>>>> origin/claude/outlook-qldpc-lean
  `D(i,j) = Σ_k |a_{ik}| |a_{jk}|`.

  *Proof.*
  - Expand: `E Π_i B(i) = Σ_{k_1,…,k_n} Π_i a_{i k_i} · E Π_i s_{k_i}`.
  - The expectation is `1` if every value occurs an even number of times, and `0` otherwise.
  - Each such tuple is compatible with at least one pairing of `{1,…,n}` into pairs with equal
    `k`.
  - So `|E Π B| ≤ Σ_{tuples} Π |a| ≤ Σ_π Π_{{i,j}∈π} Σ_k |a_{ik}| |a_{jk}|`. ∎

  This is a Khintchine-type domination.
* **Spin baths with dynamics.** With `H_B = Σ_k h_k σ^x_k` and coupling through `σ^z_k`,
  single-spin three-point functions such as `tr(σ^z(t_1) σ^z(t_2) σ^z(t_3))/2` are in general
  nonzero. So (D), which forces odd functions to vanish, fails. The natural replacement bounds the
  correlation by a sum over set partitions into blocks of size `≥ 2`, a cumulant or cluster
  bound, with a block of size `m` weighted by `Σ_k Π_{i ∈ block} |a_{ik}|`. Independent spins
  satisfy such a bound with the same proof as above.
* **Weakly coupled large spin baths** (`a_{ik} ~ N^{−1/2}`, `N → ∞`) are Gaussian only in the
  limit (Caldeira–Leggett). The higher cumulants are `O(N^{1−m/2})` relative to the Gaussian part,
  and are small but nonzero.

## 5. What remains open, stated precisely

1. **(D) ⇒ threshold?** Open. A proof would need an organization of the Keldysh expansion that
   never sums dressings in absolute value. One candidate is a cluster (polymer) expansion around
   the Gaussian part: write the bath correlators as Gaussian plus connected corrections, keep the
   Gaussian part resummed as in eq. (48), and expand the corrections, whose smallness would then
   be needed. Domination (D) is the wrong form of hypothesis for this. The natural one bounds the
   **connected** correlations (cumulants) of order `m ≥ 3`. An example condition:
   `max_Loc ∫_{1,Loc} ∫_{All^{m−1}} |κ_m| ≤ E_m` with `Σ_m E_m z^m` convergent for some `z > 1`.
2. **Bounded non-Gaussian baths.** Here the operator norm gives a threshold anyway
   (Aliferis–Gottesman–Preskill, Aharonov–Kitaev–Preskill). The open case is unbounded and
   non-Gaussian.
3. **A counterexample** satisfying (D) with small `ε` and no threshold would show that (D) is the
   wrong hypothesis. I have none. The malicious bath is not dominated.

## 6. What is new

- §2 is a reading of Ng–Preskill. They state it themselves ("crucial for the derivation of
  eq. (48)"). What this note adds is the consequence: absolute-value domination of the
  correlators cannot replace that step.
- §3 is elementary. I found no statement of it, but I do not claim novelty: it is the convexity
  that every threshold argument has.
- §4 is a standard Khintchine-type estimate.
- No new threshold theorem for non-Gaussian unbounded baths is proved here.
