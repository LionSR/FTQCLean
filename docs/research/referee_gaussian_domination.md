# Referee report: `gaussian_dominated_bath.md` and `gaussian_domination_question.md`

**Papers refereed.** Both notes as on `claude/eager-pasteur-1slsni` on 2026-12-25. **Paper only, nothing in Lean.**
Source: H. K. Ng, J. Preskill, arXiv:0810.4953v1 ("NP"), read in the HTML version. Only v1 exists.

**Verdict.**
- **(i) is right**: NP's proof needs the exact factorization of their eq. (48).
- **(ii) is right for zero-mean components.** The examples "random displacements with any law" are **not** covered as
  written.
- **(iii): the proof is correct, but the hypothesis as stated is too strong.** (D_abs) for all `n` and all points makes
  NP's `E` grow with the size of the computation, for any field whose values at distant points are independent. So the
  theorem is close to vacuous for standard noise.
  - The fix is easy: assume (D_abs) only for the tuples the proof uses.
  - The remark comparing with Gaussian fields is wrong.
- **(iv) is correct in substance**, but one step is missing and one hypothesis is needed (§5).
- **The lemma `haf(A)² ≤ perm(A) ≤ ∏ row sums` is correct.** Both inequalities need `A ≥ 0`.

## 1. NP's definitions

Checked against the HTML of arXiv:0810.4953v1.
- **Coupling.** The coupling is linear, `H_SB = Σ_x Σ_α σ_α(x) ⊗ φ̃_α(x,t)` (eq. 20). The bath is a set of free
  oscillators (eq. 19).
- **Two-point function.** `Δ` is the plain two-point function `⟨Ψ_B⁰|φ φ|Ψ_B⁰⟩` (eq. 23). Then
  `|Δ̄| = Σ_{α₁α₂} |Δ|` (eq. 24).
- **Gaussianity.** NP state that "all n-point bath correlation functions vanish for n odd", followed by the Wick
  expansion (eq. 25). The bath state is a "generalized 'squeezed' state". **NP's states have zero mean.** Displaced
  states are not treated.
- **Threshold parameter.** Eq. (27): `ε² = 2e · max_Loc ∫_{1,Loc} ∫_{2,All} |Δ̄(1,2)|`.
- **Equations used.** The local noise condition is eq. (9), and eq. (44) in squared form. The hybrid factorization is
  eq. (48).
- **Not seen verbatim by me.** The sentence "crucial for the derivation of eq. (48)", quoted in
  `gaussian_dominated_bath.md` §1 from p. 15, was not returned verbatim by my fetch. The §III sentence "The crucial
  assumption in the derivation of eq. (27) is eq. (20)" was. Either supports claim (i).

## 2. Claim (i): domination does not run NP's proof

Correct. The dressings of a skeleton are resummed exactly into a hybrid evolution of norm 1. The argument of
`gaussian_dominated_bath.md` §2 holds: summing them in absolute value costs `exp(c ∫_All ∫_All D)`. Once connected
correlators of order ≥ 3 are nonzero, "the partner of the earliest insertion" no longer defines a class of diagrams.
This is a reading of NP, as the note itself says, and not a theorem that (D) fails. No counterexample is claimed.

## 3. Claim (ii): mixtures of Gaussian baths

The convexity argument is correct. Purify with an inert register `R`. Because `R` is untouched, the bad-path norm
becomes `∫ dμ(θ) ‖U^bad(ψ_S ⊗ ψ_θ)‖²`. Apply NP's eq. (66) to each `θ`, and the supremum condition `E(θ) ≤ E`
gives `(2eE)^r`. ✓

**Correction needed.** NP's eq. (66) is proved for zero-mean Gaussian states: odd correlators vanish. A displaced
component has nonzero one-point functions, so Wick's theorem in NP's form fails for it, and eq. (66) is not available.
So the examples "means … may depend on `θ`" and "random displacements with any law" are not covered.
- Random temperatures and random squeezing are covered.
- A displacement adds a c-number field `⟨φ⟩_θ(t)`, which is a coherent error. To include it, one must
  either absorb it into the system Hamiltonian and bound it separately, or prove NP's eq. (66) with one-point
  functions.

The topological-memory remark (convexity of trace distance) is fine under the same restriction to zero-mean
components.

## 4. Claim (iii): classical baths under (D_abs)

**The lemma.** The steps are:
- The union of two perfect matchings is a disjoint union of even cycles, with a doubled edge counted as a 2-cycle.
- The orientation rule, leaving the smallest vertex along its `π₁`-edge, makes `(π₁, π₂) ↦ σ` injective.
- The weights agree, because `A` is symmetric.
- So `haf(A)² ≤ perm(A)`. This step uses `A ≥ 0`, since the permutations not in the image must contribute
  nonnegatively.
- `perm(A) ≤ ∏_i Σ_j A_ij` holds because the right side expands to a sum over all maps `i ↦ j`, of which permutations
  are a part. This also needs `A ≥ 0`. Without it the inequality fails, e.g. `A = [[1,−1],[−1,1]]` has
  `perm = 2 > 0 = ∏ row sums`.

Here `M ≥ 0` because `D ≥ 0`, so both inequalities apply. ✓
- *Citation.* I could not confirm that Alon–Friedland state `haf² ≤ perm`. The note proves it itself, so nothing
  depends on the citation. Cite it as folklore unless the page is checked.

**The other steps are correct.**
- Factorization (1) holds for any `ρ_B`, even one that does not commute with the `B`. The reason is
  `(U^bad)†U^bad = ∫ (U_ξ^bad)†U_ξ^bad ⊗ P(dξ)`.
- The per-realization Duhamel bound `‖Bad_l(ξ)‖ ≤ θ_l(ξ)` holds.
- Factors at locations outside `I_r` are unitary, so they cost nothing.
- Expansion over legs, the hypothesis and Fubini give `haf(M)`.
- Row sums are at most `2E`, because each location of `I_r` carries two legs and the locations are disjoint.
- Hence `haf(M) ≤ (2E)^r`. ✓

**The hypothesis is too strong (main point).** (D_abs) is required "for all `n` and all points". At `n = 2` it says
`E|ξ(1)ξ(2)| ≤ D(1,2)` for every pair of points. If `ξ(1)` and `ξ(2)` are independent, as at distant points of almost
any physical field, then `E|ξ(1)ξ(2)| = E|ξ(1)| E|ξ(2)| > 0`. So `D(1,2) ≥ E|ξ(1)| E|ξ(2)|`, and

`E ≥ max_Loc ∫_{1,Loc} E|ξ(1)| · ∫_{2,All} E|ξ(2)|`,

which grows with the volume and duration of the whole computation. With a fixed noise strength at each location, `E`
is unbounded as the circuit grows, and the theorem gives nothing. The signed `Δ` of NP vanishes for independent
points, but absolute moments do not.

- *Example.* Two independent standard Gaussians have `E|x₁x₂| = 2/π ≈ 0.64`, checked by sampling, while `Δ₁₂ = 0`.
- So the remark "bounded by the hafnian of `|Δ|` only up to constants" is **false**: no constant works.

**Fix.** The proof uses (D_abs) only for tuples of `2r` points with exactly two points in each location of some set
`I_r`. State the hypothesis only for those tuples. Then `D` may vanish between different locations whenever the field
is independent there, and `E` is local again. With this change the theorem holds, with `ε² = 2E`.

For a field independent between locations it reduces to `ε² ≈ max_l E θ_l²`, which is elementary. The hafnian bound
matters only for correlations between locations. The claim that `√(2E)` improves on NP's `√(2eE)` compares different
`E`s. The two parameters are not comparable in general: here `D` dominates absolute moments, there `|Δ|` dominates
signed ones.

## 5. Claim (iv): static spin baths

The route through squares is correct:
- Cauchy–Schwarz gives `θ_l² ≤ t₀² m_l Σ B²`.
- Signed moments of the doubled family are bounded by the hafnian of `D(i,j) = Σ_k |a_ik||a_jk|`, by the
  Khintchine-type count of `gaussian_dominated_bath.md` §4.
- Pairing the two legs of one location is allowed, so independent distant locations cause no problem here.

Two repairs:
1. **Missing step.** In `E ∏_l Σ_{x_l} B(x_l)²` the two legs of a location carry the *same* point `x_l`, so the sum is
   not directly `haf(M)` with independent sums for each leg. It is, because every term is nonnegative:
   `Σ_x f(x, x) ≤ Σ_{x, x′} f(x, x′)` for `f ≥ 0`. Add this line.
2. **Hypothesis.** The count needs *independent* zero-mean spins `s_k`. The phrase "at any temperature with zero mean"
   is too broad. A diagonal `H_B` with interactions between the spins, for example of Ising type, gives correlated
   spins even at zero mean, and the count fails. Say "independent spins with zero mean", i.e. a product state, for
   example infinite temperature.

## 6. Novelty

- **(i)** is NP's own statement.
- **(ii)** is convexity.
- **(iv)** with the repairs is a short corollary.
- **The lemma** is folklore. It is the standard proof that the number of perfect matchings squared is at most the
  permanent.
- **Earlier thresholds.** Those I know for non-Markovian noise assume bounded system–bath couplings:
  Terhal–Burkard; Aliferis–Gottesman–Preskill; Aharonov–Kitaev–Preskill, quant-ph/0510231; and Preskill,
  arXiv:1207.6131, whose condition is on operator norms. A classical *Gaussian* field is already covered by NP, as a
  commuting special case. I know of no earlier statement with absolute-moment domination for unbounded classical
  fields, but I did not search beyond these. With the fix of §4, (iii) is new as far as I know, and modest.

## 7. Requested changes

1. Restrict (D_abs) to tuples with exactly two points in each of a set of locations. Delete or correct the Gaussian
   remark, and the comparison of constants with NP.
2. In (ii), require zero-mean components, or treat displacements separately. Remove "random displacements with any
   law".
3. In (iv), add the step `Σ_x f(x, x) ≤ Σ_{x, x′} f(x, x′)`, and require independent spins.
4. Cite `haf² ≤ perm` as folklore, or check the Alon–Friedland page.
5. Section 3 of the question note (what blocks the non-commuting case) is a discussion, and makes no claims. No
   changes are needed there.
