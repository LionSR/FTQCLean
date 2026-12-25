# Does Gaussian domination imply a threshold?

Date: 2026-12-25. Paper only. This continues `gaussian_dominated_bath.md`, whose §2 shows that
Ng–Preskill's proof (arXiv:0810.4953) needs the exact Gaussian factorization of their eq. (48).

<<<<<<< HEAD
**Answer.**
- **Classical baths: yes, by a route that avoids eq. (48).** This covers classical random fields
  and quantum baths whose coupled operators all commute.
  - The hypothesis is domination of the *absolute* moments, (D_abs) below.
  - The threshold parameter is Ng–Preskill's `E`, and the constant is better than theirs:
    `ε = √(2E)` instead of `√(2eE)`.
=======
**Refereed** in `referee_gaussian_domination.md`. The fixes asked there are applied: (D_abs) is
assumed only for the tuples the proof uses, the comparison with Gaussian fields and with NP's
constant is withdrawn, and the static-spin remark has the missing step and the independence
hypothesis.

**Answer.**
- **Classical baths: yes, by a route that avoids eq. (48).** This covers classical random fields
  and quantum baths whose coupled operators all commute.
  - The hypothesis is domination of the *absolute* moments, for tuples with two points in each
    of a set of locations: (D_abs) below.
  - The threshold parameter has Ng–Preskill's form `E`, with the dominating kernel `D` in place
    of `|Δ|`, and `ε = √(2E)`. This `E` is not comparable with NP's: `D` dominates absolute
    moments, NP's `|Δ|` signed ones.
>>>>>>> origin/claude/outlook-qldpc-lean
  - The proof replaces the resummation of eq. (48) by an operator-norm bound for each realization
    and the inequality `haf(A)² ≤ perm(A)`.
- **Quantum baths that do not commute: undecided.** I found neither a proof under (D) nor a
  counterexample. §3 states what blocks each side.

## 1. Setting and the local noise condition

As in Ng–Preskill §II and §V, the joint evolution runs from the initial time to the final
measurement. The noise satisfies the **local noise condition** (their eq. (9)) with strength `ε`
if, for every set `I_r` of `r` locations,

`‖Ψ^bad(I_r)‖² = ⟨Ψ⁰|U^bad(I_r)† U^bad(I_r)|Ψ⁰⟩ ≤ ε^{2r}`  (eq. (44)).

Here `U^bad(I_r)` is the sum of the perturbative terms with at least one insertion of `H_SB` in
every location of `I_r`. By the threshold theorem they quote (Aliferis–Gottesman–Preskill;
Terhal–Burkard), this condition with `ε < ε₀` gives scalability. Only the local noise condition is
proved below.

## 2. Classical (commuting) baths

**Model.** `H_SB(t) = Σ_x Σ_α σ_α(x) ⊗ B_α(x,t)`, in the interaction picture of the bath, with the
following conditions:
- all the operators `B_α(x,t)` commute with each other, for all `α, x, t`;
- the initial state is `ψ_S ⊗ ρ_B`.

**Examples.**
- A classical random field `ξ_α(x,t)`; the `B` are multiplication operators on the probability
  space.
- A static spin bath with `B = Σ_k a_k σ^z_k` and `H_B` diagonal in the `σ^z` basis. This
  includes the commuting quantum baths of `commuting_bath_memory`.

**Reduction to a random field.** Let the commuting family be jointly diagonal, with joint spectral
measure `μ(dξ) = ⟨ρ_B, P(dξ)⟩` on the realizations `ξ = (ξ_α(x,t))`. The evolution is block
diagonal: on the block `ξ` it is the system evolution `U_ξ` with the c-number fields `ξ`. Hence
(purifying `ρ_B` if it is mixed)

`‖Ψ^bad(I_r)‖² = ∫ μ(dξ) ‖U_ξ^bad(I_r) ψ_S‖²`.  (1)

**One realization.** Write the noisy location `l` as `U_l(ξ) = U_l^0 + Bad_l(ξ)`, where `U_l^0` is
the ideal gate. By Duhamel's formula,

`‖Bad_l(ξ)‖ ≤ θ_l(ξ) := Σ_{x∈l} Σ_α ∫_{t∈l} |ξ_α(x,t)| dt`.

The terms with at least one insertion in `l` are exactly `Bad_l`. So
`U_ξ^bad(I_r) = T[Π_{l∈I_r} Bad_l · Π_{l∉I_r} U_l(ξ)]`, and the `U_l(ξ)` are unitary. Hence

`‖U_ξ^bad(I_r)‖ ≤ Π_{l∈I_r} θ_l(ξ)`.  (2)

<<<<<<< HEAD
**Hypothesis (D_abs).** There is a kernel `D ≥ 0` on (label, qubit, time) such that, for all `n`
and all points,

`∫ μ(dξ) Π_{i=1}^n |ξ(i)| ≤ Haf_n(D) = Σ_{pairings π of {1..n}} Π_{{i,j}∈π} D(i,j)`.
=======
**Hypothesis (D_abs).** There is a kernel `D ≥ 0` on (label, qubit, time) such that, for every
set `I_r` of `r` locations and all points `1, …, 2r` with exactly two points in each location of
`I_r`,

`∫ μ(dξ) Π_{i=1}^{2r} |ξ(i)| ≤ Haf_{2r}(D) = Σ_{pairings π of {1..2r}} Π_{{i,j}∈π} D(i,j)`.

*Why only these tuples.* For all `n` and all points, (D_abs) at `n = 2` would force
`D(1,2) ≥ E|ξ(1)| E|ξ(2)| > 0` for independent points, so `E` would grow with the volume of the
whole computation. With the restriction, `D` may vanish between locations where the field is
independent. The proof below uses only these tuples.
>>>>>>> origin/claude/outlook-qldpc-lean

Let `D̄(1,2) = Σ_{α₁,α₂} D(α₁x₁t₁; α₂x₂t₂)` and `E = max_Loc ∫_{1,Loc} ∫_{2,All} D̄(1,2)`.
These are Ng–Preskill's definitions, with `D` in place of `|Δ|`.

**Lemma (hafnian).** For a nonnegative symmetric matrix `A` of even order `2r`,
<<<<<<< HEAD
`haf(A)² ≤ perm(A) ≤ Π_i (Σ_j A_ij)`.
=======
`haf(A)² ≤ perm(A) ≤ Π_i (Σ_j A_ij)`. Both inequalities need `A ≥ 0`; for the second,
`A = [[1,−1],[−1,1]]` has `perm = 2 > 0`. The first is folklore (pairs of perfect matchings give
permutations with even cycles); the proof is given here.
>>>>>>> origin/claude/outlook-qldpc-lean

*Proof.* The second inequality is clear. For the first, map a pair of perfect matchings
`(π₁, π₂)` to a permutation `σ`:
- the union `π₁ ∪ π₂` is a disjoint union of even cycles, counting a doubled edge as a 2-cycle;
- orient each cycle so that it leaves its smallest vertex along its `π₁`-edge;
- let `σ` follow the orientation.

`σ` determines `π₁` and `π₂`: read the edges alternately from the smallest vertex of each cycle.
So the map is injective, and `Π_{π₁} A · Π_{π₂} A = Π_i A_{iσ(i)}`. ∎

**Theorem (classical Gaussian-dominated baths).** Under (D_abs), the local noise condition holds
with `ε² = 2E`.

*Proof.*
- **Expanding the product.** By (1) and (2),
  `‖Ψ^bad(I_r)‖² ≤ ∫ μ(dξ) Π_{l∈I_r} θ_l(ξ)²`.
  The product is a product of `2r` factors, two for each location: the "legs" `a = 1, …, 2r`,
  with location `l(a)`. Expand each `θ` as a sum over labels and qubits and an integral over time.
- **Applying the hypothesis.** By (D_abs) and Fubini,
  `∫ μ Π_a θ_{l(a)} ≤ Σ_π Π_{{a,b}∈π} M_{ab} = haf(M)`,
  where `M_{ab} = ∫_{1∈l(a)} ∫_{2∈l(b)} D̄(1,2)` for `a ≠ b` and `M_{aa} = 0`.
  The diagonal does not enter, since a pairing never pairs a leg with itself.
- **Bounding the rows.** The second legs range over at most two legs in each location of `I_r`,
  so `Σ_b M_{ab} ≤ 2 ∫_{1∈l(a)} ∫_{2∈All} D̄ ≤ 2E`.
- **Conclusion.** By the Lemma, `haf(M) ≤ Π_a (2E)^{1/2} = (2E)^r`. ∎

**Remarks.**
- **No resummation.** The proof never resums dressings. Unitarity enters through (2), for each
  realization, and that is possible only because the bath operators commute.
<<<<<<< HEAD
- **The constant.** `ε = √(2E)`, compared with Ng–Preskill's `√(2eE)` for Gaussian baths. For a
  Gaussian *classical* field, `E|ξ(1)…ξ(n)|` is bounded by the hafnian of `|Δ|` only up to
  constants, because absolute moments of Gaussian vectors are not hafnians of `|Δ|`. So this does
  not reprove NP; it complements it.
=======
- **Not a comparison with NP.** Absolute moments are not bounded by hafnians of `|Δ|`: two
  independent standard Gaussians have `E|x₁x₂| = 2/π` and `Δ₁₂ = 0`. So `D` cannot be taken as
  `|Δ|`, and `ε = √(2E)` here is not comparable with NP's `√(2eE)`. This does not reprove NP; it
  complements it. For a field independent between locations the theorem reduces to
  `ε² ≈ max_l E θ_l²`, which is elementary; the hafnian bound matters for correlations between
  locations.
>>>>>>> origin/claude/outlook-qldpc-lean
- **The bath of `gaussian_dominated_bath.md` §4.** The static spin bath `B(i) = Σ_k a_{ik} s_k`
  satisfies (D_abs) only in the `L²` sense. A pointwise absolute moment of a Rademacher sum is not
  bounded by a hafnian of `Σ_k|a_{ik}||a_{jk}|` in general. For time-independent `B`, however,
  `θ_l = t₀ Σ|B|`, and one can work with `θ_l² ≤ t₀² m_l Σ_{x,α} B_α(x)²` instead
  (`m_l` = number of terms). Then only *signed* moments of the squares enter, and those are
  bounded by the hafnian of the doubled kernel, by the counting argument of
<<<<<<< HEAD
  `gaussian_dominated_bath.md` §4. So static spin baths satisfy the local noise condition with
=======
  `gaussian_dominated_bath.md` §4, which needs independent spins `s_k` of zero mean. The two
  legs of a location carry the same point `x_l`; since every term is nonnegative,
  `Σ_x f(x, x) ≤ Σ_{x, x′} f(x, x′)` decouples them, and the sum is at most `haf(M)` with
  `M_ab = t₀² m Σ_{x∈l(a), y∈l(b)} D(x, y)`. So static spin baths with independent spins satisfy the local noise condition with
>>>>>>> origin/claude/outlook-qldpc-lean
  `ε² = 2 t₀² m E'`, where `E' = max_l Σ_{x∈l, y∈All} Σ_k |a_{xk}||a_{yk}|`.
- **The malicious bath of `malicious_bath.md`.** A commuting version (flag `⊗ σ^z`) violates
  (D_abs) by the factor `1/p` at order four, as it must.

**Signed domination (D) for classical fields.** The proof needs absolute moments, because
`θ_l` contains `|ξ|`. A classical field that satisfies (D) but not (D_abs) needs sign cancellation
in time, for example `ξ(t) = A(t) η(t)` with fast random signs `η`. Such fields are physically
*weaker*: the error angle grows like a random walk ("motional narrowing"). I found no
counterexample among them. (D) applied at coincident points already forces
`E A^{2m} ≤ (2m−1)!! (E A²)^m`, which excludes the rare large amplitudes of the malicious bath.

## 3. Quantum baths that do not commute: what blocks each side

**Towards a proof.** For a single realization there is no operator norm: the bath operators are
not c-numbers, and they may be unbounded. Two routes do not work:
- the route of §2, because the factorization (1) into blocks fails;
- summing the Dyson series in absolute value, which loses unitarity and costs `exp(c∫∫_{All} D)`.

What remains is Ng–Preskill's exact resummation, eq. (48), which needs Gaussianity or a
replacement for it.

A natural replacement is a **cumulant (cluster) hypothesis**. Write each Keldysh correlator as a
sum over set partitions of products of connected functions `κ_m`. Keep the pairs (`m = 2`) inside
an exact Gaussian reference measure, so that eq. (48) applies to it, and expand the connected
`κ_m`, `m ≥ 3`, as extra vertices. A bound like `max_Loc ∫_{Loc} ∫_{All^{m−1}} |κ_m| ≤ c^m η^m`
with small `η` should give a threshold with `ε² ≈ 2e(E + O(η))`.

The step I could not close: after a connected vertex is inserted, the remaining resummed evolution
is no longer the hybrid evolution of a Gaussian bath. Each `κ_m` vertex must be pulled out by an
identity of the type of eq. (48), and that identity again needs the remainder to be Gaussian. This
is the standard difficulty of cluster expansions for interacting fields. I expect it can be done
with a polymer expansion in the "bad" locations only, but I have not done it.

**Towards a counterexample.** The idea is to exploit Keldysh phases. The two-point function sets
`E`. If the higher correlators equal the hafnian of `|Δ|` in modulus but carry phases that undo
the cancellations which keep the hybrid evolution unitary, the bad-path norm might exceed
`ε^{2r}`.

Obstacle: `‖Ψ^bad(I_r)‖² = ⟨Ψ⁰|U^bad†U^bad|Ψ⁰⟩` is bounded by the norm of the full joint state,
which is 1, for every bath, whatever its correlators. A counterexample must therefore make this
quantity of order 1 for all `r`, by the mechanism of the malicious bath: a large effect on a
branch of small weight. That mechanism violates (D) at coincident points (§2), as above. I found
no other mechanism, and I do not believe one exists with bounded `E`, but I have no proof.

## 4. Status

- **Proved:** the threshold (local noise condition with `ε² = 2E`) for commuting or classical
<<<<<<< HEAD
  baths under absolute-moment Gaussian domination (D_abs), and for static spin baths. The
  hafnian–permanent lemma replaces Ng–Preskill's eqs. (62)–(66) and gives a better constant.
- **Open:** (D) for baths that do not commute, and the cumulant version.
- **Literature:** I know of no threshold for non-Gaussian classical random fields stated with
  moment domination; the argument is elementary. The inequality `haf² ≤ perm` for nonnegative
  matrices is classical (used, for example, by Alon and Friedland in their work on perfect
  matchings). I proved it above rather than rely on the citation. Novelty is not claimed beyond
=======
  baths under absolute-moment Gaussian domination (D_abs) for tuples with two points in each
  location, and for static spin baths with independent spins. The hafnian–permanent lemma
  replaces Ng–Preskill's eqs. (62)–(66); the constants are not comparable with theirs.
- **Open:** (D) for baths that do not commute, and the cumulant version.
- **Literature:** I know of no threshold for non-Gaussian classical random fields stated with
  moment domination; the argument is elementary. The inequality `haf² ≤ perm` for nonnegative
  matrices is folklore; it is proved above, and no citation is relied on. Novelty is not claimed beyond
>>>>>>> origin/claude/outlook-qldpc-lean
  that.
