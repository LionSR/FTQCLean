# Audit: vacuity and faithfulness of five Lean theorems (2026-12-25)

**Auditor.** An independent auditor in another session. It is an AI session.

**Source.** I read the Lean source on `claude/eager-pasteur-1slsni` at `70f7275`. This container has no Lean toolchain,
so I wrote no scratch examples and compiled nothing. The instances below are sketched on paper, and each one points to
the library lemma that supplies it where one exists.

**Questions asked of each theorem.**
* Can the hypotheses be met by a nontrivial instance?
* Does any definition degenerate?
* Does the statement say what `results_by_importance.md` claims?

## Summary

| Theorem | Verdict |
|---|---|
| 1. `MemorylessPostselection.memoryless_bound` (item 6a) | **nonvacuous.** One wording point in item 6a: "for every `M`" |
| 2a. `SweepRule.slow_threshold` (item 10d) | **nonvacuous, faithful** |
| 2b. `SweepRule.Balanced.no_threshold_sublog` (item 10d) | **nonvacuous, faithful.** The item's headline "necessary and sufficient" is slightly wider than what is proved |
| 3. `Clifford.WorstCaseNoise.thetaTilde_eq` (item 0a) | **nonvacuous, faithful** |
| 4. `WeylDephasing.weylKernel_eq`, `bathState_eq_pairHist` | **true but uninstantiated.** No nontrivial `WeylSystem` exists in the library; `QuasiFree` is not required to be positive. No item cites these theorems |
| 5. `SweepRule.Dim.threshold_both` (item 10c) | **nonvacuous, faithful.** The cost of counting `Y` as two faults should be spelled out |

I found no degenerate definition, meaning one that forces the zero map or a probability that can only be 0.

## 1. `MemorylessPostselection.memoryless_bound`

**Hypotheses** (`GradedContraction.lean`, `MemorylessPostselection.lean`):
* `Setting`: `wt` is injective, `wt w₀ = 0`, `0 ≤ η ≤ 1/32`, `ρ ≤ 1/4`, and `coord v • e₀ = v` with `‖e₀‖ = 1`. The last
  condition makes `V w₀` a line spanned by `e₀`, as intended.
* `IsGood` (for each round): `S w₀ w₀ = id`, off-diagonal blocks have norm at most `η^{|wt w − wt w'|}`, and junk
  diagonal blocks have norm at most `ρ`.
* `BadBound`: `0 ≤ ν ≤ 1`, `|wt w − wt w'| ≤ E`, `1 ≤ E`, `d ≤ wt w + wt w' + E`, and `‖B w' w‖ ≤ ν η^E`.
* `hD`: `D ≤ 1/4`.

**A nontrivial instance:**
* `ι = Fin 3`, `wt = id`, `w₀ = 0`, `V w = ℂ`, `e₀ = 1`, `coord = id`, `η = 1/1024`, `ρ = 1/4`, `κ = Fin 2`;
* `S` with `S 0 0 = 1`, `S w w = 1/4` for `w ≠ 0`, and every off-diagonal block equal to `η^{|w − w'|}` times the
  identity of `ℂ`;
* `d = 3`, `E w w' = 3`, `ν = 1`, and `B w' w` any operator of norm at most `η³` (nonzero is allowed);
* then `16η = 1/64`, `a = 14/64³ ≈ 5.3·10⁻⁵` and `b = 8/64² ≈ 2.0·10⁻³`, and `hD` holds for every `M ≤ 4441`.
* At `η = 1/64` the term `(3/2) b` alone is `0.75 > 1/4`, so `hD` fails even at `M = 0`. Hence the smaller `η`.

So the hypotheses hold with a genuinely nonzero bad part, and nothing forces the output's no-syndrome norm to vanish.

**Faithfulness.**
* The conclusion bounds the ℓ¹ norm, over **all** sectors, of the part orthogonal to `i₀`, by `4D` times the
  no-syndrome norm. That is stronger than the item's "accepted component", which is only the sector `w₀`.
* **Wording point.** Item 6a says "for every `M`". The hypothesis `D ≤ 1/4` and the bound `4D` both grow linearly in
  `M` (the term `M·a`, with `a = 2ν(d+4)(16η)^d`). So the result holds for `M ≲ 1/(8c₁a)`, not uniformly in `M`.
  * What is uniform is the absence of a division by the acceptance probability: the bound does not blow up as
    acceptance decays.
  * Suggested wording: "for every `M` with `D ≤ 1/4`; the bound grows linearly in `M`". The module docstring
    ("for every `M`") should say the same.

## 2a. `SweepRule.slow_threshold`

**Hypotheses:**
* `Slow ω τ`: whenever the direction changes after round `t`, the previous `τ` rounds had the same direction.
* `IsSweep (ω t) (φ t)`: at even vertices `φ` is the standard rule; at odd vertices it is arbitrary.
* `IsLocalStochastic P (fun _ => p)`: nonnegative, sums to 1, and `P(S ⊆ Φ) ≤ p^{|S|}`.
* `0 < p ≤ slowThreshold = ((126·750^2000)^28)⁻¹ > 0`.

**Instances.**
* `slow_blocks` gives `Slow (fun t => w (t/τ)) τ` for any sequence `w` of directions, which is a genuinely changing
  schedule.
* The standard rule satisfies `IsSweep`.
* `isLocalStochastic_faultWeight` makes i.i.d. noise local stochastic.

**Faithfulness.**
* Failure is `¬ ∃ C, errors … (T + L) = cubeBoundary C`, that is, the errors are not a sum of cube boundaries (a
  stabilizer).
* `Loc T L = Fin T × Bool × Cell L` puts faults only in the first `T` rounds, so the last `L` rounds are clean.
* The bound `T L³ (p/p₀)^{min(τ, L/4)/56000}` is as stated in item 10d.

## 2b. `SweepRule.Balanced.no_threshold_sublog`

**Hypotheses:**
* `0 < p ≤ 1`, `0 < ε ≤ 1`;
* `(32τ + 8) log(1/p) ≤ a log L`, which can be met for `L ≥ 2`;
* `T ≥ L^a (2 log L + log(1/ε))`.

**Conclusion.** There is a local stochastic `P` of rate `p` with no measurement errors such that, **for every** rule
`φ` with `IsSweep`, with probability at least `1 − ε` the errors at every time `T + R` are not a stabilizer.

**Instance and nonvacuity.**
* `P` is built from i.i.d. candidates (`isLocalStochastic_of_subset`).
* The bad event is a fixed complete plane, `plane 1`. `plane_one_ne_cubeBoundary` shows it is not a stabilizer, so the
  conclusion is not trivially true.
* For `ε < 1` the statement has content. The quantifier order (`∃ P, ∀ φ`) is the strong one.

**Faithfulness.**
* The statement matches item 10d.
* **Minor.** The headline of item 10d ("a period of order `log L` is necessary and sufficient") is proved on the
  necessity side for *periodic* schedules (`no_threshold_periodic`, `no_threshold_sublog`) and for *balanced* schedules
  (`Balanced.no_threshold`).
  * A schedule with short blocks in an unbalanced order, where the displacement `disp` is unbounded, is not covered by
    either.
  * The body of the item states the balance condition, but the headline does not.

## 3. `Clifford.WorstCaseNoise.thetaTilde_eq`

**Definitions:**
* `admissible U = {p ∈ [0,1] | ∃ E, IsCPTP E ∧ IsCliffordMixture (noisy U p E)}`;
* `pU = sInf (admissible U)`;
* `thetaTilde = sSup (pU '' SU(2))`.

**Degeneracy check.** Lean's `sInf ∅ = 0` and `sSup` of an unbounded set would make the definitions degenerate, so I
checked that they are well posed.
* `admissible U` is never empty: `p = 1` with `E = id`, a Clifford mixture.
* `admissible U ⊆ [0,1]`, so `pU ∈ [0,1]` and the image is bounded.
* `le_thetaTilde` uses `le_csSup` with the bound `1` (`pU_le_one`).
* `thetaTilde_le` uses `csSup_le` with `pU_le`, which comes from `pStar_mem_admissible`.

**The rest.**
* `IsCPTP` is Kraus plus trace preservation.
* `IsCliffordMixture` is an exact finite convex combination of conjugations by elements of `Clifford (Fin 1)`, the
  normalizer of the Pauli group in `U(2)`.
* The value checks out: `1 − cos⁴(π/8) = 1 − (3 + 2√2)/8 = (5 − 2√2)/8`.

**Faithfulness.** This is BCLLSU §5's `θ̃ = sup_U p_U`, with "Clifford operations" read as Clifford unitaries. Item 0a
states that scope.

## 4. `WeylDephasing.weylKernel_eq`, `bathState_eq_pairHist`

**What they are.** Both are algebraic identities. `weylKernel_eq` evaluates `ω(W(w')* W(w))` for words of Weyl
operators, using `mul_W`, `star_W` and `apply_W`. It agrees with the intermediate formula in the proof of Lemma 1 of
`noncommuting_bath_proof.md`: the word phases, the commutator phase `Im⟨ΣG, ΣF⟩/2`, and the Gaussian factor
`exp(−¼ Re⟨Δf, TΔf⟩)`. `bathState_eq_pairHist` is `gammaForm_hom` applied entrywise.

**Problems found.** Neither makes a theorem false; both limit what the theorems show.

1. **No nontrivial `WeylSystem` in the library.**
   * The structure asks for `W : H → 𝒜` with `W f W g = e^{−i Im⟨f,g⟩/2} W(f+g)`, `W(f)* = W(−f)` and `W 0 = 1`.
   * Over a complex inner product space `H ≠ 0`, `Im⟨f, if⟩ = ‖f‖² ≠ 0`. So `W f` and `W(if)` do not commute.
   * A commutator argument with determinants rules out every finite-dimensional matrix algebra, since the phases
     `e^{−i Im⟨f,g⟩}` take a continuum of values.
   * So the only instance that is cheap to build is `H = 0`, `W = 1`, which is trivial.
   * Nontrivial instances exist mathematically: the twisted group algebra of `H` with this cocycle, or the Weyl
     operators on Fock space as in the note's "Realization".
   * None is constructed in Lean. `CoherentRealization.exists_weyl_step` builds finite isometries between coherent
     vectors, not a `WeylSystem`.
   * The theorems are therefore true and not vacuous mathematically, but no nontrivial use is checked by Lean.
   * *Suggestion:* construct the twisted group algebra `AddMonoidAlgebra ℂ H` with the cocycle product. A few hundred
     lines would give an instance on which `QuasiFree` is just a linear functional defined on the basis.
2. **`QuasiFree` is not a state.**
   * The structure asks only for a linear `ω` with the Gaussian values on Weyl operators. It does not require
     positivity, and normalization holds automatically (`ω(1) = 1`).
   * `T` is any linear map, with no `T ≥ 1` or other condition that would make `ω` positive.
   * For these two identities this is harmless, and in fact more general.
   * But the docstring ("A quasi-free state") and any later step that needs positivity, such as trace-norm bounds,
     cannot draw it from this structure. Rename it, or add a positivity field when it is needed.
3. **No item of `results_by_importance.md` cites these theorems.** No other module imports `FT/Hamiltonian/BosonicBath/WeylHistory` either.
   * The non-commuting bath entry (line 1196) cites stage 1 (`traceDistance_twoSided_le`) and `CoherentRealization`.
   * So there is no claim to check against. If these theorems are meant as stage 2, the entry should say so and
     mention point 1.

## 5. `SweepRule.Dim.threshold_both`

**Hypotheses:**
* `L ≥ 8`;
* `IsEroding (φ t)` and `IsEroding (ψ t)`: flipped faces have both forward edges marked, and at even vertices with no
  backward mark every forward edge is cleared;
* `IsLocalStochastic P (fun _ => p)` on `Loc₂ = Fin T × Bool × Cell 4 L`;
* `0 < p ≤ thresholdRate 4`.

**Instances.**
* `isEroding_toomRule`. In `d = 4` a vertex with all four forward edges marked flips all six faces, and each edge
  lies in three of them, an odd number, so it is cleared.
* i.i.d. noise via `isLocalStochastic_faultWeight`.
* `threshold_toomRule` is the instantiated form.

**Faithfulness.**
* The faults have the right types:
  * `faults false 2` and `faults false 1` are `Z` errors on faces and measurement errors on edges;
  * `faults true 2` and `faults true 3` are `X` errors on faces and measurement errors on 3-cells;
  * locations on cells of other dimensions are ignored, which is harmless.
* `coboundary` is the 3-cell syndrome of `X` errors. `Success₂` asks for a coboundary of a 1-chain, which is an `X`
  stabilizer.
* `boundary_dual` is the identity that turns the second sector into the first sector of the dual lattice.
* There is one joint distribution, and a union bound gives `2 · failureBound`. This matches item 10c.
* **Minor.** A `Y` error is a `Z` fault and an `X` fault at the same place, so local stochastic noise of rate `p`
  allows a given `Y` only with probability at most `p²`.
  * Physical depolarizing noise of strength `p` therefore needs the theorem at rate about `√p`.
  * Item 10c says "`Y` errors count as two faults". Adding "so depolarizing noise of strength `p` needs `√p ≤ p_d`"
    would make the cost explicit.
* The constants are astronomically small, as item 10c says ("tiny constants"). That does not make the theorem vacuous.

## Not done

* I compiled no Lean, so the instances are sketches.
* I checked no proofs beyond their final steps (`le_antisymm`, the union bound, `refine`).

---

# Second round (2026-12-25)

Read from `claude/eager-pasteur-1slsni` at `5d12f12`. As in the first round I compiled no Lean; the instances are
sketched on paper.

## Summary of the second round

| Item | Verdict |
|---|---|
| 1. `QCode.hamming_bound_three` … `_eight`, `QCode.liXing` | **nonvacuous, faithful** for `d = 3, …, 8` (that is, `t ≤ 3`). `DistGE` is the Knill–Laflamme distance of an arbitrary subspace |
| 2. `StabCode.degenerate_hamming_two_of_card_le_59` | **nonvacuous, faithful** to Nemec–Tansuwannont's notion of degeneracy and to their eq. (18) at `t = 2` |
| 3. `SweepRule.Dim.async_threshold` | **nonvacuous, faithful**, and the constants do not depend on `q`. Three wording points |
| 4. `Clifford.BiEntanglingCNOT.noisyChoi_mem_biEnt_iff` | **nonvacuous, faithful** to VHP eqs. (1), (2) and (17) |

## 1. The quantum Hamming bounds and `liXing`

**The class of codes is not narrowed.**
* `QCode = Submodule ℂ (n → ℂ)` is an arbitrary subspace, and `finrank ℂ Q` is `K`.
* `detectable Q` is `∃ c, ∀ ψ φ ∈ Q, ⟨ψ, E φ⟩ = c ⟨ψ, φ⟩`. This is Knill–Laflamme for detection, for any subspace.
* `DistGE Q d` says that every operator supported on fewer than `d` sites is detectable. So it uses the convention
  "weight `< d` is detectable", as in Gottesman's Definition 2.3; the file states the ambiguity of that definition.
* No stabilizer or additive structure is assumed anywhere.

**`liXing`.**
* `macWilliams_dual` holds for every `Q`, with no condition `K·2^r = 2^n`.
* The conclusion `2ⁿ K ≤ λ` is the same as Zhang–Chen's `K ≤ 2^{−n} max f(x)/f_x`. Here `f` is the coefficient
  sequence, and `F j = Σ f_i K_i(j)` is the polynomial.
* `liXing` itself only needs `Q ≠ ⊥`.

**The bounds.**
* The volumes `1 + 3n + 9 C(n,2) (+ 27 C(n,3))` are `V_t(n)`, so the statements are Zhang–Chen's eq. (1), with `K ≥ 2`,
  at `d = 3, …, 8`.
* The cases `d = 4, 6, 8` follow from `d − 1` by `DistGE.mono`, as in the source.
* Short lengths are excluded without Rains's theorem: by the library's own shadow-LP certificates
  (`not_distGE_*_of_card_le_*`).
  * These go to a 2-dimensional subcode (`r = n − 1`), which is legitimate, since `DistGE.anti` keeps the distance.
  * So `K ≥ 2` is handled in general.

**Degenerate cases.**
* `n = 0` (empty `ι`): `finrank ≤ 1` contradicts `2 ≤ finrank`, and the lemmas treat this case explicitly
  (`finrank_le_one_of_card_eq_zero`).
* `K = 1` is excluded by `hK`. Its distance is `⊤` (`distance_eq_top_of_finrank_le_one`).

**Instances.** The `[[5,1,3]]`, `[[11,1,5]]` and `[[17,1,7]]` codes satisfy the hypotheses at `d = 3, 5, 7`.

**What the Lean statements cover of the source.** Only `t ≤ 3`, not all `d`. The docstrings say "at `d = …`".

## 2. `StabCode.degenerate_hamming_two_of_card_le_59`

**The source** (arXiv:2306.00048, §II): "an `[[n, k, d]]` stabilizer code … is degenerate if and only if its
stabilizer group `S` contains a non-identity element of weight less than `d`". Corollary 1 is about degenerate
`[[n, k, 2t+1]]` codes. Its eq. (18) is `k ≤ n − 1 − log₂ Σ_{i≤t} 3^i C(n − 2t, i)`.

**The Lean side.**
* `StabCode.IsDegenerateFor S 2` is `∃ P ∈ S, P ≠ 1, wt P ≤ 4`, which is "weight `< d`" at `d = 5`.
* With `DistGE 5` (distance at least 5) this is the source's notion read for `d = 5`. For a code of true distance
  `d > 5`, the source's "weight `< d`" is weaker than "weight `≤ 4`". But such a code is also an `[[n, k, 5]]` code
  in the usual "at least" sense, and the source's Lemma 1 uses generators of weight `≤ 2t`, as the Lean statement does.
* The conclusion `2^{k+1} Σ_{i≤2} 3^i C(n−4, i) ≤ 2^n` is eq. (18) at `t = 2`.

**Instance.** The `[[11,1,5]]` code together with a Bell pair on two extra qubits gives `[[13,1,5]]`. Its stabilizers
`XX` and `ZZ` have weight 2, so it is degenerate and has distance 5.

**Scope.** `n ≤ 59` only; the source proves `n ≥ 60`. The docstring says so.

## 3. `SweepRule.Dim.async_threshold`

**The quantifiers.** `∃ p₀ > 0, ∃ Δ b L₀, 0 < b ∧ ∀ L ≥ L₀, ∀ q ∈ (0, 1/2], ∀ p ∈ [0, p₀ q], …`. The constants come
before `q`, so **they do not depend on `q`**. They depend only on `d`, via `hd : 2 ≤ d`, as item 10e says.

**The activations.**
* `faultWeight (fun _ => q) Φ = ∏_{l∈Φ} q · ∏_{l∉Φ} (1 − q)` over `Act T d L = Fin T × Vertex × Finset (Fin d)`. This
  is the product measure of independent Bernoulli(`q`) activations.
* `Act` also contains cells that are not faces (`#S ≠ 2`). `asyncRule` uses only the faces, so these are idle coins
  and change nothing.
* The joint weight is `faultWeight(ω.1) · P(ω.2)`, so the activations are independent of the errors. The error
  distribution `P` is local stochastic, but it does not depend on the activations. That is what item 10e says ("every
  face is active with probability `q`, independently of everything else").

**The decoder.**
* `decoder (L/5) (boundary (asyncErrors … T))` is a function of the exact final syndrome only.
* `decoder s σ` is defined by `Classical.choice`: if some `Closing s σ D` exists, it takes a chosen one; otherwise 0.
* **Wording point:** item 10e calls it "one explicit decoder". It is a fixed, deterministic function of the syndrome,
  but it is not given explicitly. Suggested: "a fixed decoder (any choice of closing chains) of the exact final
  syndrome".

**Failure.**
* Failure is `¬ ∃ C, IsChain 3 C ∧ boundary C = E_T + decoder(∂E_T)`: after decoding, the residual is not a boundary
  of 3-cells, that is, not a `Z` stabilizer.
* This is what the docstring and item 10e say, for one sector.

**Two more points.**
* **No measurement errors.** `asyncErrors = errors (asyncRule ∘ A) N 0`, so the rule reads the exact syndrome in every
  step, and the final syndrome is exact too. This fits the Lindbladian limit, which has no measurements. But "errors
  are local stochastic" in item 10e refers only to qubit errors, and the item should say "with exact syndrome reads".
* **The order within a step.** In `errors`, the new errors `N t` are added before the rule acts. The module docstring
  says the rule acts first, "then there are new errors". This is harmless, but the text should match the definition.

**Instance.** i.i.d. errors (`isLocalStochastic_faultWeight`), any `q ∈ (0, 1/2]`, and `T = M⌈Δ/q⌉`. The bound
`M L^d 2^{−⌊L/b⌋}` is below 1 for `L` large compared with `log M`.

## 4. `Clifford.BiEntanglingCNOT.noisyChoi_mem_biEnt_iff`

Against VHP, quant-ph/0408076, which I read in the arXiv PDF.

* **Eq. (1).** `choiVec t = CNOT(out t, ref t)/2` is `(I ⊗ U)|Φ⁺⟩_{A1B1}|Φ⁺⟩_{A2B2}`, and `choiCNOT` is its projector,
  with trace 1.
* **Eq. (17).**
  * `depol j M` is `I/2 ⊗ tr_j M` on the qubit `j`.
  * `noisyChoi p` is `(1−p)² J_U + p(1−p)(D_{B1} + D_{B2}) J_U + p² D_{B1} D_{B2} J_U`.
  * The Choi state of `(D ⊗ I)∘U` is `D_{B1}` applied to `J_U`, so this is eq. (17).
* **Eq. (2).** `BiEnt` is the convex hull over ℝ of `α ⊗ β`, with `α`, `β` density matrices, across the three splits.
  * `cutX`/`cutY` give `{A1,B1}|{A2,B2}`, `{A1,B2}|{A2,B1}` and `{A1,A2}|{B1,B2}`.
  * The convex hull of products across the three splits is the convex hull of the three separable sets, which is
    eq. (2).
  * I confirm the label swap noted in `vhp04_bientangling_labels.tex`. VHP's list (a)/(c) assigns
    "separable ↔ (A1A2)-(B1B2)" and "EB ↔ (A1B1)-(A2B2)". Their own computation after eq. (19) uses the opposite: the
    separable operation `(D⊗I)U` has a state separable across (A1B1)-(A2B2). Eq. (2) does not depend on the labels.
* **The value.**
  * `tr(4W J_p) = −2(1−p)² + (3/4)p²` vanishes at `p = 1/(1 + √(3/8)) = (8 − 2√6)/5 ≈ 0.6202`.
  * That is below VHP's `2/3`, and agrees with the statement.
  * The hypothesis `p ≤ 1` is needed only for the direction "if"; for `p < p*`, including negative `p`, both sides
    are false.
* **Nonvacuous.** Both directions have content.
* **Scope.** The docstring says correctly that bi-entangling is only a sufficient condition for classical
  simulation.

---

# Third round: `SweepRule.Dim.async_threshold_both` (2026-12-25)

**Source.** `FTQCLean/FT/LocalDecoder/SweepRule/Async/Dual.lean` on `claude/eager-pasteur-1slsni`. I read it, with
`FT/Noise/Models/FaultWeightMarginal.lean`, `FT/LocalDecoder/SweepRule/HigherDimension/Model.lean` (`errors`), `FT/LocalDecoder/SweepRule/HigherDimension/Dual.lean` (`coerrors`) and item 10e. I compiled
nothing.

**Verdict: nonvacuous and faithful.** All four points check out, and nothing needs fixing.

## (1) Nonvacuous, and what the conclusion bounds

**The statement.**
* Clocks and errors are subsets of `Loc₂ T L = Fin T × Bool × Cell 4 L`. The `Bool` is the sector, so every face has
  two clocks.
* The weight is `faultWeight (fun _ => q) ω.1 · P ω.2`: a product of independent Bernoulli(`q`) clocks with an error
  law `P` that does not depend on the clocks.
* The hypotheses on `P` are `P ≥ 0` and `IsLocalStochastic (fiberWeight (restrict first) P) p`, and the same for `second`.
  Each marginal sums to 1, so `P` does too.

**Instance (depolarizing noise).**
* Per face and step, independently, apply `X`, `Y` or `Z` with probability `p_dep/3` each.
* The first (`Z`-type) sector has an error at a face when the Pauli is `Z` or `Y`, with probability `2p_dep/3`,
  independently over faces and steps. So its marginal is i.i.d. at rate `2p_dep/3`, which is local stochastic
  (`isLocalStochastic_faultWeight`). The second sector is the same, with `X` or `Y`.
* The joint law correlates the two sectors through `Y`. The hypotheses hold whenever `2p_dep/3 ≤ p₀ q`.
* So `Y` errors count at rate `p` and not `p²`, as the docstring says. This removes the `√p` cost I noted for the
  synchronous `threshold_both` in the first round.

**The conclusion** is
`Σ_{¬(Decoded₁ ∧ Decoded₂)} faultWeight · P ≤ 2 · (M L^4 (1/2)^{L/b})`. It bounds the probability that **either**
sector fails after decoding, with the factor 2 from the union. `Decoded₂` uses the decoder of the first sector on the
dual lattice, which is a fixed function of the exact final syndrome.

## (2) The proof needs only the marginals

* For `f ∈ {first, second}`, the failure event of sector `f` depends only on `restrict f ω.1` and `restrict f ω.2`
  (`decoded₁_of`, `decoded₂_of`).
* `sum_sector_eq` then rewrites the joint sum as the sum over
  `Finset (Act T 4 L) × Finset (Loc T 4 L)` of `faultWeight q ω.1 · fiberWeight (restrict f) P ω.2`. It uses
  `sum_faultWeight_comp`: the marginal of the product clock measure under an embedding is again the product measure
  at rate `q`.
* `async_threshold` is applied to that marginal law, which is local stochastic by hypothesis.
* The two sector bounds are added (`sum_not_and_le`-style).

So no independence between the sectors' errors is used. The independence of the clocks from the errors is built into
the product weight and stated in the docstring ("independent of the clocks"; Limits: "The errors are independent of
the clocks"). The independence of the clocks of the two sectors is built into `faultWeight` on `Loc₂`. The proof does
not even need it, since only the marginals enter.

## (3) The order within a step

* `errors (t+1) = errors t + N t + correction (φ t) (boundary (errors t + N t) + M t)`, in `FT/LocalDecoder/SweepRule/HigherDimension/Model.lean`.
* `coerrors (t+1) = coerrors t + N t + dual (correction (φ t) (dual (coboundary (coerrors t + N t) + M t)))`.
* `asyncErrors = errors (asyncRule ∘ A) N 0`, with no measurement errors.

So in both sectors the new errors come first, and then the rule acts on the syndrome that includes them. This
matches the docstring ("In every small step there are first new errors. Then Toom's rule …"). The module docstring of
`Async/Threshold.lean` now also says "first new errors … Then …", so the point from my second round is fixed.

## (4) Item 10e

The item is accurate:
* "every face has one clock per sector, all independent";
* "one joint error law, required to be local stochastic only on each sector separately (so `Y` errors and
  depolarizing noise are included)";
* the bound `2 M L^4 2^{−⌊L/b⌋}`, which is the Lean `(1/2)^(L/b)` with natural division;
* "a fixed decoder of the exact final syndrome (no measurement errors)";
* "depending on `d` only" (`async_threshold` has `2 ≤ d`; `_both` is `d = 4`);
* the limit `q → 0` and "six logical qubits" are marked as on paper. The 4D toric code with qubits on 2-faces has
  `C(4,2) = 6` logical qubits.

Two optional additions:
* with depolarizing noise of total rate `p_dep`, each sector's rate is `2p_dep/3`, so the condition is
  `p_dep ≤ (3/2) p₀ q`;
* "independent of the clocks" could be repeated in the sentence on the joint law.

---

# Round 4: `SweepRule.Dim.toom_memory` (2026-12-25)

**Source.** `FT/SweepRule/Async/{SmallSteps, MasterEquation, ContinuousTime, Lindblad}.lean` on
`claude/eager-pasteur-1slsni` at `0826d1b9`. Compared with Pastawski–Clemente–Cirac (PCC), arXiv:1010.2901, read in
the PDF. I compiled nothing and edited no Lean.

**Verdict: nonvacuous and faithful.** Three lemmas are missing, all true by short arguments:
* the code space is nonzero;
* `toomRecovery` is trace preserving;
* `e^{t𝓛}` is trace preserving.

PCC's printed jump operators (32), (33) and (38) pair the flip with the wrong projector relative to their own text. The
Lean follows the text.

## (1) The evolution and the generator

* **`evolve 𝓛 t ρ = NormedSpace.exp (t • 𝓛) ρ`.** This is the exponential of the generator as a linear map on all
  matrices, so it is the genuine semigroup `e^{t𝓛}`.
  * `isSolution_evolve` proves that it solves `ρ̇ = 𝓛ρ` with value `ρ` at time 0.
  * `solution_eq` proves uniqueness on code inputs: every solution from `ρ` equals the Pauli mixture
    `mix ρ (exp(t · gen) δ₀)`. That is the form the proof uses.
* **`toomLindbladian γ = generatorHom evPauli evCond (evRate γ)`**, which is
  `Σ_j r_j D[pauli(v_j) · proj(l_j)]` with `D[A]ρ = AρA† − ½{A†A, ρ}`.
  * *Clocks* `.inl (b, c)`, rate 1, for a face `c`: the Pauli is `lift b (Pi.single (side b c) 1)`. For `b = false`
    that is `Symp.mk 0 _`, a `Z` on the face; for `b = true` it is an `X` on the face, through the dual lattice. The
    projector is onto outcome 1 of the two checks at the forward edges of `side b c`.
  * *Checks.* `check (false, e) = Symp.mk u 0` are the `X`-type checks on edges, and they detect `Z` errors.
    `check (true, ·)` are the `Z`-type checks on 3-cells, the edges of the dual lattice.
  * *Noise* `.inr (c, kz, kx)`, rate `γ c (kz, kx)`: the jump is `Z^{kz} X^{kx}` on the face `c`, with `Y` when both
    are true. This is single-qubit Pauli noise with arbitrary rates, which contains depolarizing noise.
* **Against PCC.** PCC write `ρ̇ = Γ 𝓛_4DToom ρ + Γ 𝓛_dep ρ` (eq. (36)), with `L^Z_{v,p} = Z_{v,p} P^X_{v,p}` and
  `L^X_{v,p} = X_{v,p} P^Z_{v,p}` (eq. (38)).
  * Their stabilizers are `Z`-type on edges (eq. (29)) and `X`-type on cubes (eq. (30)), the reverse of the Lean's.
  * Their text: "X 'flip' a qubit if both its neighboring lower side Z edge stabilizers are not satisfied, but also …
    Z 'flip' a qubit if both its lower side X cube stabilizers are not satisfied".
  * But eq. (33) defines `P^X` from the `Z`-type edge stabilizers `E`, so eqs. (32) and (38) literally Z-flip on a
    `Z`-stabilizer condition. A `Z` error does not change those stabilizers, so the formulas are swapped relative to
    the text.
  * The Lean is PCC's **text** with the stabilizer types exchanged (`X`-type edges, `Z`-type 3-cells), with "forward"
    for "lower" (a reflection), and with rates normalized to `Γ = 1` for the clocks.
  * So "the PCC master equation up to `X ↔ Z`" is right, provided one reads PCC by their text and not by eqs. (32),
    (33) and (38). Worth a line in the docstring, or in `docs/paper-gaps/`.

## (2) Can the hypotheses be vacuous? No.

* **Non-face cells and `A = (false, false)`.**
  * A clock `.inl (b, c)` with `c` not a face: `lift b (Pi.single (side b c) 1)` vanishes, because `lift` reads only
    faces and `side` maps faces to faces and non-faces to non-faces. So the Pauli is `1`, and `evCond = []` gives
    `proj = 1`.
  * Noise with `(false, false)`, or on a non-face: the Pauli is also `1`.
  * In both cases the jump is `1`, and `D[1]ρ = ρ − ½(ρ + ρ) = 0`. They add nothing. The docstring's
    "(not a lemma)" is the only gap, and it is cosmetic.
* **Code states.** The condition `∀ z, pauli (check z) * ρ = ρ` is nontrivial only for edges `z.2`.
  * For other cells `boundary (Pi.single f 1)` vanishes there, so `check z = 0` and `pauli 0 = 1`.
  * The edge checks are the `X`-type and `Z`-type generators of the 4D toric code. They commute (`∂∂ = 0`), and
    `−1` is not in the group they generate.
  * So the code projector `Π_z (1 + pauli(check z))/2 ≠ 0`, of rank `2^6`, satisfies the hypotheses. Any code state
    does.
  * **No lemma states this.** Without it the theorem is still true, but Lean does not exhibit a nonzero `ρ`.
    Suggested: `codeProjector_ne_zero`†, or a nonzero code state, from the existing 4D toric code library.
* **Rates.** Any `γ ≥ 0` with `γ_Z + γ_Y ≤ p₀` and `γ_X + γ_Y ≤ p₀` is allowed, for example depolarizing
  `γ_X = γ_Y = γ_Z = p₀/2`. Here `p₀ > 0` comes from `async_threshold`, so nonzero rates are admissible.
* **`L₀`.** It is a fixed natural number, and every `L ≥ L₀` is admissible. For `t` beyond about `Δ 2^{L/b}/L⁴` the
  bound `1 − 2⌈t/Δ⌉L⁴2^{−⌊L/b⌋}` is negative and the conclusion is empty, as expected. For fixed `t` and large `L` it
  tends to 1, which gives the memory time exponential in `L`.
* **`c`.** In the proof, `c = Σ_{a Good} weight γ t a` is the probability of a correctable Pauli history. It is
  independent of `ρ`, as the statement requires.

## (3) The recovery and the meaning of the conclusion

* **`toomRecovery = recovery check C`**, which is `X ↦ Σ_s A_s X A_s†` with
  `A_s = pauli(C s) · proj(checks with outcomes s)`.
  * The checks commute, so the projectors proj_s are orthogonal and sum to `1`. Patterns `s` that cannot occur
    give `proj_s = 0`, and the identity checks force `s = 0` on their coordinate.
  * Hence `Σ_s A_s† A_s = Σ_s proj_s = 1`: a Kraus form with a trace-preserving sum. `R` is a genuine CPTP recovery:
    measure every check without error, then apply `C(s)`, the decoder's correction in both sectors.
  * **No lemma states trace preservation.**
* **The notion.** `R(σ) − cρ ⪰ 0` for every code state `ρ`, with `c` independent of `ρ`.
  * With `tr ρ = 1`, `R` trace preserving, and `e^{t𝓛}` trace preserving (GKLS with nonnegative rates), this gives
    `R(σ) = cρ + (1 − c)τ` with `τ ⪰ 0` of trace 1.
  * Hence `TD(R(σ), ρ) ≤ 1 − c`, and `⟨ψ|R(σ)|ψ⟩ ≥ c` for `ρ = ψψ†`. So **the logical state is recovered with
    fidelity at least `c`**.
  * The trace-preservation facts are not in Lean. Without them the statement still gives `⟨ψ|R(σ)|ψ⟩ ≥ c`.
  * The proof shows more than is stated. On code inputs `e^{t𝓛}` acts as a Pauli mixture `Σ_a μ_a P_a · P_a` that
    does not depend on `ρ`, and `R ∘ Ad(P_a)` is the identity on the code for good `a`. So the same bound holds with a
    reference system, for entanglement fidelity. That is worth stating if wanted.

## (4) The author's open points

| Point | Status |
|---|---|
| Sum over non-face cells and `(false, false)` (identity jumps) | **harmless**: `D[1] = 0`, shown above. A two-line lemma would close it |
| The code space is nonzero | **true** (rank `2^6`), **not in Lean**. Without it the universal statement over `ρ` is not shown to be nonvacuous in Lean |
| `R` preserves the trace | **true** (orthogonal projectors that sum to 1), **not in Lean**. Needed only to turn "`⪰ cρ`" into a trace-distance statement |
| `e^{t𝓛}` preserves the trace and positivity | **true** (GKLS form, rates `≥ 0`), **not in Lean**. Same use |

**Also checked.**
* The proof takes `async_threshold` (one sector, `d = 4`) twice, through `sum_fail_le` with `b ∈ {false, true}`.
  It uses `sum_split`: the clocks of the two sectors (`.inl (b, c)`, one per face and sector, rate 1) and the noise
  are independent in the small-step law.
* `isLocalStochastic_noi` gives each sector's noise rate `p ≤ p₀ q` from `γ_Z + γ_Y ≤ p₀` or `γ_X + γ_Y ≤ p₀`.
* `ite_and_le` is the union bound, which gives the factor 2.
* `weight_bound` passes to `q → 0`. That is consistent with the docstring.

# Round 5: `LocalDecoder.Sweep.Circuit.random_sign_no_memory` and `tendsto_eta_zero` (2026-12-25)

**Source.** `FT/LocalDecoder/SweepingMachine/Environment/RandomSignFailure.lean` on `claude/eager-pasteur-1slsni` at `857234e8`. Compared with
`FT/LocalDecoder/SweepingMachine/Environment/RandomSigns.lean` (`PairErrors`, `signEvolution`, `randomSignState`, `random_sign_power_law_memory`) and
`FT/LocalDecoder/SweepingMachine/Circuit/PeriodMemory.lean` (`periodRound`, `periodMemory`, `periodState`). I compiled nothing and edited no Lean.
Auditor: an independent AI session.

**Verdict: nonvacuous and correct as stated.** "Every `λ > 0`" is now genuine. The `λ ≤ π/4` gap of
`zero_mean_field.md`, which I flagged in `referee_zero_mean_field.md`, is closed: the class is an upper bound, so the
witness may use the smaller coupling `min λ ½`.

One real gap remains for the dichotomy. The converse is for one data period, not for `randomSignState`. A short
corollary closes it, and I give it in (5); it needs the trace-preservation lemma that is already on the list. The
dichotomy is asymptotic in `L`, and the converse becomes effective only at very large `L` when `α` is near 1. The table
in (4) gives the sizes.

## (1) The same class of noise

* **Terms.**
  * `zErrors` is a `PairErrors L`: `O s s' = Z_s Z_{s'}` at every pair of every period.
  * Hermiticity and commutation are proved for periods `k < 6` on the wires and for period 6 on the data.
    `random_sign_power_law_memory` quantifies over every `O : PairErrors L`, so `zErrors` is admissible.
* **Couplings.**
  * `abs_failCoupling_le` proves `|g s s'| ≤ λ(1 + d)^{−α}` for all slots, including `s = s'` and slots of every
    period. This is exactly the hypothesis of the memory theorem.
  * The metric `siteDist` is the same in both theorems.
* **Signs.**
  * `periodAverage` is the period-6 factor of `randomSignState`. It uses the same `signEvolution slotData O.label g 6 ε`,
    bath `Unit`, start `fun _ => 1`, and averages over `ε : Slot × Slot → Bool` with weight `2^{−#(Slot×Slot)}`.
  * The ordered pairs `(s, s')` and `(s', s)` carry independent signs in both theorems. So the effective coupling of a
    pair is `g(ε + ε')`, which takes the values `{−2g, 0, 0, 2g}`, in both.
  * The diagonal pairs `(s, s)` give `Z_s² = 1`, a global phase.
* **Quantifiers.** The memory theorem reads: `∃ (M, ℓ) ∀ T, A, α > 1, λ small, ∀ O, g, ∀ code ψ`. The converse
  reads: `∀ λ > 0, α, L ≥ 2`, there exists a `g` in the class, and the conclusion holds `∀ R`. These are the right
  shapes for a dichotomy:
  * memory for every noise of the class when `α > 1` and `λ` is small;
  * for `α < 1`, a noise of the class (at every `λ`) defeats every recovery.
* **The two `λ` ranges.** The memory theorem needs `512 λ² shellSum(2α) ≤ e^{−2A}` with `A ≥ 828`, so `λ` is
  astronomically small. The converse holds for every `λ > 0`, so the two meet: for every admissible small `λ`, `α > 1`
  gives memory and `α < 1` gives none.
* **Conclusion.** The exponent `2α = D = 2` is the boundary in the sense claimed, with `α = 1` open as the docstring
  says.

## (2) The states `ψ` and `φ = Z̄ψ` (`exists_logical_phase`)

* **Nonzero.** `ψ` is built from a nonzero vector of the code space by `codeSpace_ne_bot`. This is the lemma that
  round 4 found missing for the Toom code; here the toric-code version exists.
* **Code states.** `ψ` is an eigenvector of `X̄ = X^{dualLoops o (1,0)}`: either `v` itself, or `v + X̄v ≠ 0`.
  Both `X̄` and `Z̄ = Z^{loops o (1,1)}` have zero syndrome (`hX`, `hZ`), so `ψ` and `Z̄ψ` lie in the code space for
  every `L ≥ 2`.
* **Orthogonal.** `x·z = 1` (`dualLoops_dotProduct_loops`), so `Z̄ψ` is in the other `X̄`-eigenspace, and the two
  states are orthogonal. This also shows that `Z̄` is not a stabilizer, so it is a genuine logical operator.
* **Normalization.** Both states are normalized: `ψ` explicitly, `Z̄ψ` by unitarity.
* **Even weight.**
  * `Z̄` is the union of a horizontal and a vertical loop through `o`, of weight `2L`, and `hz : Σ z = 0` is proved.
  * This is the point found in `referee_zero_mean_field.md`: an odd-weight `Z̄` commutes with `Z^𝟙`, which no cut
    factor dephases. Here it is handled for every `L`, odd included.
* **The statement.** It only says `∃ ψ φ` orthonormal code states. That `φ = Z̄ψ` is in the docstring and the proof,
  not in the statement. This weakens nothing: two orthogonal code states are all that "no memory" needs.

## (3) What "fails" means

* **What the conclusion says.** For every linear `R` that is positive and trace preserving, one of
  `TD(ψψ†, R N(ψψ†))` and `TD(φφ†, R N(φφ†))` is at least `(1 − η)/2`. Here `N = periodAverage`.
* **The proof** is the triangle inequality
  `1 = TD(ψ, φ) ≤ TD(ψ, RNψ) + TD(RNψ, RNφ) + TD(RNφ, φ)`,
  with `TD(RNψ, RNφ) ≤ η` from contractivity for positive TP maps (Wolf Thm 8.16, through
  `traceNorm_map_le_of_positive_of_tracePreserving`, Hermitian inputs). Correct.
* **The class of recoveries** is wider than needed:
  * positive rather than completely positive;
  * any CPTP map with an ancilla that is traced out is included.
  * `R` cannot depend on the signs. That is the model: with known signs the period is a known unitary and can be
    undone. The memory theorem's decoder does not see the signs either, so the two theorems treat this the same way.
* **Trace distance or fidelity.**
  * The trace-distance form is the weaker of the natural readings.
  * The fidelity form holds with the same constant and is a two-line addition. Let `P_ψ`, `P_φ` be the two orthogonal
    projectors. Then `P_ψ + P_φ ≤ 1`, so
    `⟨ψ|RNψ|ψ⟩ + ⟨φ|RNφ|φ⟩ ≤ ⟨ψ|RNψ|ψ⟩ − ⟨ψ|RNφ|ψ⟩ + 1 ≤ 1 + η`.
  * Hence one of the two fidelities is at most `(1 + η)/2`. In words: the test "is the output the input?" fails with
    probability at least `(1 − η)/2` for one of the two inputs. That is the reading of the parent's phrasing.
  * Since `TD(ψψ†, σ) ≥ 1 − ⟨ψ|σ|ψ⟩`, this implies the Lean statement. It is worth adding.
* **Why `1/2` is the right scale.** The constant map `R ≡ (ψψ† + φφ†)/2` reaches `TD = 1/2` for both inputs. So the
  theorem says that no recovery beats discarding the logical bit, up to `η`.

## (4) `η → 0` for every `λ > 0` and `α < 1`: nothing hidden

* **Definition.** `η = 2((1 + q)^m − 1)`, with `m = 2L²`, `q = e^{−m c₀}`, `c₀ = sin²(a(1 + L)^{−β})`,
  `a = min λ ½` and `β = max α 0`.
* **`min λ ½`.**
  * It makes every coupling at most `1/2 < π/4`. Then `cos 2g ≥ 0` and `|cos 2g| = 1 − 2 sin²g ≤ e^{−2 sin²g}`
    (`cutFactor_le`).
  * A smaller coupling stays in the class, because `|g| ≤ λ(…)` is only an upper bound.
  * The witness is existential, so this costs nothing. "For every `λ > 0`" is literal.
* **`max α 0`.** For `α < 0` the class allows couplings that grow with distance. The witness uses the constant
  `a ≤ λ ≤ λ(1 + d)^{−α}`, which is smaller and still in the class. For `0 ≤ α < 1` it is the true power law.
* **The limit (`tendsto_eta_zero`).**
  * `sin x ≥ 2x/π` on `[0, π/2]` and `1 + L ≤ 2L` give `m c₀ ≥ κ L^{2−2β}`, with `κ = (8/π²) a² 2^{−2β} > 0`.
  * Then `η ≤ 2(e^{2L² e^{−κL^γ}} − 1) → 0`, where `γ = 2 − 2β > 0`.
  * The proof is complete. Positivity `η ≥ 0` is also shown.
* **Where it bites.** The limit is honest but very slow near `α = 1` or at small `λ`.
  * The script `scripts/audit_round5/eta_threshold.py` gives the least `L` with `η ≤ 1/2` (with `η ≤ 0.1` almost
    the same):

    | `λ` | `α ≤ 0` | `α = 0.5` | `α = 0.8` | `α = 0.9` | `α = 0.95` |
    |---|---|---|---|---|---|
    | 0.5 | 4 | 17 | 1.1·10⁴ | 8·10⁹ | 3·10²³ |
    | 0.1 | 21 | 777 | 1.8·10⁸ | 1.5·10¹⁸ | 4.5·10³⁹ |
    | 0.01 | 258 | 1.3·10⁵ | 6·10¹³ | 1.5·10²⁹ | > 10⁶⁰ |

  * At the `λ` of the memory theorem (`λ ≲ e^{−830}`) the threshold is `L ~ e^{830}` already at `α = 0`.
  * This is a fact about the regime, not an error. The dichotomy is a statement about `L → ∞`. The table shows how
    the `η` bound, and hence the theorem, depends on `L`; it says nothing about how fast a real system fails.
  * Part of the slowness may come from the `ℓ¹`-entry bound and the ordered-pair count `k(m − k)`, not from the
    physics. I did not try to sharpen it.

## (5) One data period, not the whole circuit: a real gap, closed by a short corollary

* **The circuit** (`periodRound`). In each round: prepare the ancillas; run periods `U 0…U 5` with the CNOT layers;
  read out the ancillas (`readK r`, projective; period 5 is the operator just before the readout); then the data-only
  period `D` (period 6: `stepOf (readIdle _) = stepOf (finalIdle _) = 6`).
  * After `T` rounds come a perfect syndrome measurement and a Pauli correction `correction M ℓ T rs`, computed from
    all the records. There is no mid-circuit feedback: the correction is one Pauli frame at the end.
* **Why it matters.**
  * `random_sign_power_law_memory` is about `randomSignState`. `random_sign_no_memory` is about
    `R ∘ periodAverage`.
  * The witness `failCoupling` also puts `Z Z` noise in the extraction periods `k < 6`, because it is defined on all
    slots. So `randomSignState M ℓ T zErrors failCoupling ψ` is not literally of the form `R(periodAverage … ψ)`.
  * As stated, the Lean does not exclude that the extraction rounds of the specific circuit beat the converse. The
    docstring says so honestly.
* **Can extraction plus feedback beat it? No, for this circuit.**
  * **Simplest route.** Take the witness `g' = failCoupling` on pairs inside `stepPairs L 6` and `0` elsewhere.
    * It is still in the class, and `periodAverage g' = periodAverage failCoupling`, since only period-6 pairs enter.
      So `η` is unchanged.
    * With `g' = 0` in periods `k < 6`, every `U k` is `exp 0 = 1`, so extraction is ideal.
    * Round 0 on a code state gives the zero syndrome with certainty and leaves `ψ` unchanged. Then comes exactly
      `periodAverage g' ψ`.
    * Everything after it is a sign-independent channel `R_rest` on the data: the averages over the later rounds' fresh
      signs, the later ideal extractions, the final measurement and the Pauli correction. Round 0's record is
      deterministic.
    * Hence `randomSignState M ℓ T zErrors g' ψ = R_rest(periodAverage g' ψ)` for every `T ≥ 1`, every `M` and every
      `ℓ`. `random_sign_no_memory` then applies to `R_rest`.
  * **What is needed in Lean.** `R_rest` must be positive and trace preserving. Positivity is clear from the Kraus
    form. Trace preservation is the missing lemma already on the list: `Σ_r readK_r† readK_r = 1`, unitary `U` and
    `D`, and `Σ dataOperator† dataOperator = 1`.
  * **With the full witness** (noise in the extraction periods too), the converse still holds, by covariance.
    * `Z̄` on the data commutes with every `Z Z` term.
    * Through the CNOT layers `Z̄` picks up `Z` on the ancillas, still diagonal. Each X-check ancilla meets `Z̄` an even
      number of times, so these factors cancel before the readout.
    * So round 0 maps `Z̄ρZ̄` to `Z̄ρ'Z̄`, with the same record law. Conditioned on the record, the data state `ρ'_r` is
      in general mixed and not a code state.
    * `traceDistance_periodAverage_le` needs only normalization of `ψ`, not a code state. With joint convexity, it
      gives `TD(N ρ'_r, N Z̄ρ'_rZ̄) ≤ η` for each record `r`.
    * This argument is longer to formalize than the support restriction and gains nothing.
* **The limit of the claim.**
  * The corollary concerns the library's circuit: syndrome extraction, Pauli frame, any decoder `M`, any `ℓ`, any
    `T ≥ 1`. For that circuit the dichotomy at `2α = D` is then a theorem.
  * It does not say that no fault-tolerant scheme can beat `α < 1` noise. A scheme that rotates the logical basis
    between periods is not covered.
    * The `Z̄`-eigenstates `|0̄⟩, |1̄⟩` are supported on different `x`-cosets, and diagonal noise keeps them perfectly
      distinguishable. So the converse must choose the noise type adapted to the logical frame at the data period.
    * For the toric-code circuit here the frame is fixed, so this does not arise.
  * The docstring's "the exponent `D/2 = 1` is sharp" should read: sharp for this circuit and this noise class.

## Recommended additions (none is an error in the present statement)

| Item | Status |
|---|---|
| Fidelity form of the conclusion (`⟨ψ|RNψ|ψ⟩ ≤ (1 + η)/2` or the same for `φ`) | true, two lines |
| Full-circuit corollary `randomSignState … g' ψ = R_rest(periodAverage g' ψ)` with `g'` supported on period 6 | true; needs trace preservation of the circuit (already listed) |
| Docstring: "sharp for this circuit"; mention that `η` is effective only at large `L` near `α = 1` | wording |

# Round 6: the Lean imported on 25 December (2026-12-25)

**Source.** `claude/eager-pasteur-1slsni` at `56f9cdd3`. I read the source of every item. For items (1)–(3) I
built the modules and checked the axioms (see the end). Items (4) and (5) were read by two helper agents that I
briefed. I then checked their key numbers against the source: `boxRatio = 128^20` and the `stepConst` in
`boxConst`. I edited no Lean.

Auditor: an independent AI session.

**Verdict.** No item is vacuous and none has a wrong hypothesis.
* Two docstrings understate what is proved: QHBAll, on Rains' bound.
* Three overclaim or leave out the scale of the result:
  * `results_by_importance.md` on the repetition bound;
  * the two bath-memory docstrings, which do not say that the noise must be about `exp(−10^127)`.

## (1) `QCode.hamming_bound_of_six_mul_sub_one_le'` (QHBAll and its chain)

**Statement.** Let `Q` be any subspace `Q ⊆ ℂ^{F₂^ι}`, `n = |ι|`. Assume:
* `K = finrank Q ≥ 2`;
* `DistGE Q (2t+1)`;
* `t ≥ 1` and `6t ≤ n + 1` (that is, `n ≥ 6t − 1`).

Then `K · V_t(n) ≤ 2ⁿ`, with `V_t(n) = Σ_{i≤t} 3^i C(n,i)` (`volume`, HammingSmall:399).

**Same as Zhang–Chen Theorem 1?** Yes, except for the length condition.
* `QCode` is any subspace (Basic:53), so the code may be nonadditive.
* `DistGE Q d` (Distance:64) says: every operator supported on fewer than `d` sites is detectable. Detectable
  means `⟨ψ|E|φ⟩ = c(E)⟨ψ|φ⟩` for all code vectors `ψ, φ`.
  * "Supported on `S`" (Support:75) means exactly `A_S ⊗ 1`.
  * This is the standard distance for impure and degenerate codes; no purity is assumed.
* `K` is the dimension. `t = ⌊(d − 1)/2⌋` is handled by taking `d = 2t+1`, plus the `2t+2` corollary.
* The only extra hypothesis is `n ≥ 6t − 1`, and the module docstring says so.

**The chain.**
* `t = 1, 2, 3`: `hamming_bound_three/five/seven`. These are applied without `hn`.
* `4 ≤ t ≤ 59`:
  * `hamming_bound_of_E_n0` needs `E_t(6t − 1, s) ≤ 1` for `4 ≤ s ≤ 2t`.
  * That is `Stage5`, discharged by `QHBStage5*`: `EQ_cast` (a rational `EQ` equal to the real `E`) and
    `check t = true` by `decide +kernel`.
  * The kernel decision adds no axiom; see the axioms below.
* `t ≥ 60`: `QHBStage4.E_le_one`.
* Steps used throughout:
  * `QHBStep1.E_le_E_n0` (`E` decreases in `n`);
  * `QHBStage2.volume_mul_B_le` (`R(s) ≤ E(s)`);
  * `hamming_bound_of_large_s`, with the bases `s = 1, 2, 3`.
* No intermediate theorem adds a hypothesis beyond `t ≥ 1`, `n ≥ 6t − 1`, `K ≥ 2` and `DistGE`.

**Nonvacuous.** The hypotheses hold for a genuinely impure code in the library:
* `ImpureCode.code` (ImpureCodeQuditShadow) is an `((8, 2, 3))` qubit code: `finrank_code = 2`, `distGE_three`,
  `not_isPure`.
* At `t = 1, n = 8` the conclusion reads `2 · 25 ≤ 256`.

**Docstring: understated, not overclaimed.**
* QHBAll says Rains' bound "is in the library only for `t ≤ 3`, so for `t ≥ 4` the theorem is stated with the
  hypothesis `n ≥ 6t − 1`". This is out of date.
* `QCode.six_mul_sub_one_le_card` proves `n ≥ 6t − 1` for every qubit code with `K ≥ 2` and
  `1 ≤ t ≤ 9`, impure and nonadditive codes included.
* So **Zhang–Chen Theorem 1 is already proved in full for `t ≤ 9`**, but no theorem states it. A corollary
  without `hn` for `t ≤ 9` would take about five lines.
* Recommend adding that corollary and correcting the sentence.

## (2) `QCode.not_distGE_of_lift_le`, `RainsGeneral.shadowLPWeight_lift` (RainsLift)

**`shadowLPWeight_lift`** (RainsLift:119). For `l ≤ n`, the weight of the transported certificate at length `n`
is a binomial sum of the original weights at length `n+m`:

`shadowLPWeight n r (liftB m wB) (liftS m wS) l = Σ_{k≤m} C(m,k) · shadowLPWeight (n+m) (r+m) wB wS (l+k)`

This is a pure polynomial identity, with no hypothesis beyond `l ≤ n`.

**`not_distGE_of_lift_le`** (:177).
* Assume a certificate of the general-code shadow LP at length `N` with `r = N − 1`:
  * `wB_j ≤ 0` for `d ≤ j ≤ N`;
  * `wS ≥ 0`;
  * `W_N(0) > 0`;
  * `W_N(i) ≥ 0` for `0 < i ≤ N`.
* Then no qubit code of length `1 ≤ n ≤ N` with `K ≥ 2` has `DistGE Q d`.

**The logic is right.** Each of the four conditions at length `n` follows from the identity:
* `liftB` is a nonnegative combination of `wB_{j+k}` with `d ≤ j+k ≤ N`;
* `liftS = 4^m wS_{l+m}`;
* `W_n(0)` contains the term `k = 0`, which is `W_N(0) > 0`, and every other term is `≥ 0`.

The rest is `not_distGE_of_shadowLP_le` with `r = n − 1`, which gives `K ≥ 2^{n−r} = 2`.

**Hypotheses.**
* `0 < n` is harmless: a code on zero qubits has dimension 1.
* The certificate hypotheses are satisfiable. For instance, `wB9, wS9` at `N = 22`: their `m = 0` lifts are
  checked in `RainsGeneral` by `decide +kernel`, and `liftB 0 = wB`, `liftS 0 = wS`.

**Use.** Nothing in the library uses this theorem yet. It is a tool for `t ≥ 10` and is correctly described as
one.

**Verdict:** correct and nonvacuous; the docstring is accurate.

## (3) `SweepRule.Dim.trace_evolve_toom`, `posSemidef_evolve_toom` (Async/TracePreserving), `exists_codeState` (Async/CodeSpace)

**The same Lindbladian.** `toom_memory` (Lindblad:452) uses `evolve (toomLindbladian γ) t`. So do both theorems
here. The objects are:
* `toomLindbladian γ = generatorHom evPauli evCond (evRate γ)` (Lindblad:412);
* `generator = Σ_j r_j · dissipator(jump_j)` (MasterEquation:149);
* `evolve = exp(t · 𝓛)` (Lindblad:385).

**`trace_evolve_toom`**: `tr e^{t𝓛} X = tr X` for every `X` and every `t ≥ 0`, with any real `γ`.
* Each dissipator is traceless and there is no Hamiltonian term.
* The proof differentiates `s ↦ tr e^{s𝓛}X`, finds derivative 0, and concludes the function is constant.
  Correct.

**`posSemidef_evolve_toom`**: if `γ ≥ 0`, `t > 0`, `ρ ⪰ 0` and every check fixes `ρ`, then `e^{t𝓛}ρ ⪰ 0`.
* The proof uses `evolve_eq_mix`: the evolution is a mixture of Pauli conjugations, with weights shown to be
  `≥ 0` by `weight_bound`.
* The docstring is honest: positivity is not proved for matrices that the checks do not fix.

**`exists_codeState`.** There is a density matrix (`⪰ 0`, trace 1) fixed by every check. It is the uniform
superposition over the group generated by the X-checks. So the code-state hypothesis of `toom_memory` is
nonempty.

**Effect on round 4.** These close all three lemmas found missing in round 4:
* the code space is nonzero;
* `toomRecovery` preserves the trace (`trace_toomRecovery`);
* `e^{t𝓛}` preserves the trace.

With these, `toom_memory` gives `TD(R(e^{t𝓛}ρ), ρ) ≤ 1 − c` for code states, a two-line corollary not yet
stated.

**Verdict:** faithful and nonvacuous.

## (4) `LocalDecoder.Sweep.Circuit.finite_bath_memory`, `noncommuting_bath_memory`

**Shape of both theorems.** For every `L ≥ 5000 · 128^19` there is one machine (`|B| ≤ 2^{2 log₂ L²}`, `ℓ ≤ L`).
Then, for all `T`, all constants satisfying the conditions of `field_kick_memory`, all noise of the stated form
and every normalized code state, the trace distance to `|ψ⟩⟨ψ|` is at most

`(T · |Slot L| + 18 (T+1) L²) · exp(−(A / 2β^19) · (L / (5000 · 128^20))^{log₁₂₈ β})`.

The noise is quantified after the machine (FiniteBathMemory:152–172; NoncommutingBathMemory:279–300).

**The bath class in `finite_bath_memory`.**
* Each period applies:
  * Ising phases `Jc`;
  * a kick by a classical Gaussian field, scaled by `lam`;
  * a unitary `ρ(t, k, τ)` on a bath `ℂ^d`, controlled by the Z-signs `τ` of the slots.
* The idle period is noiseless.
* `RealizesVacuum f ρ Ω` (:41) requires the bath correlations on the circuit's words to equal the Fock-vacuum
  Weyl kernel of the couplings `f_l`, with `Ω` normalized.
* So the bath is a **finite-dimensional unitary realization of zero-temperature Gaussian correlations, with
  dephasing couplings only**. No bath Hamiltonian is modelled; the bath's own evolution is absorbed into the
  letters. Temperature enters only through the classical field.

**The bath class in `noncommuting_bath_memory`.**
* It allows any `WeylSystem` and any `QuasiFree` state. Positivity of the state is not assumed.
* The thermal excess `T − 1` must have exactly the covariance of the scale field: `ExcessAsScaleField`, :126.

**Scale. Every hypothesis is satisfiable, but only for astronomically weak noise.**
* `boxRatio = 128^20`, so `N = boxRatio³ = 2^420`.
* `boxConst τ = max(4 e^{4(1+N)}/τ, 1) · N²` (BathDeclared:48, DeclaredStep:45).
* The hypothesis `4 · 2^308 · boxConst τ ≤ e^{A/2}` therefore forces `A ≳ 8 · 2^420 ≈ 2^423 ≈ 10^127`.
* The hypothesis `((1 + qv e^{qv²})(1+q)²)^N − 1 ≤ e^{−A}` then forces `q, qv ≲ e^{−A}/2^420`. The couplings
  satisfy `‖f_l‖ ≤ qv/√160`, and `lam ≤ η(1 − θ)/R ≲ q²`.
* An agent built an instance satisfying all the hypotheses. I checked the constants `boxRatio` and `boxConst`
  against the definitions, not each hypothesis:
  * `T = 1`, `H = ℂ`, one nonzero coupling `f(l₀) = qv/√160`, `qv = e^{−A}/2^421`;
  * `q = Jc = lam = 0`;
  * `β = 2^{1/20}`, `θ² = 1/128`, `τ = 1`, `A` at its minimum, `(ρ, Ω)` from `exists_realizesVacuum`.
  * The bound is then about `10^89 · exp(−3 · 10^126)`: far below 1.
* So `finite_bath_memory` has nonzero bath coupling and is **not vacuous**.
* It proves that a threshold exists; it gives no physical threshold value.

**Gap in `noncommuting_bath_memory`.** It has no instance with nonzero coupling inside the library.
* Weyl relations with `H ≠ 0` need an infinite-dimensional noncommutative algebra, and the library builds no such
  Weyl system. The source says so (:270, WeylDephasing:72).
* So every instance available in Lean has `H = 0`, hence `f = 0`.
* Mathematically, a Fock-space CCR system would make it nonvacuous, at the same scale as above.

**Docstrings.**
* Neither theorem docstring states the scale of the conditions. KickMemory.lean:40 does. Add: "`boxConst`
  contains `exp(4 · 128^60)`, so `A ≳ 2^423` and the noise strengths are `≲ exp(−10^127)`; the theorem asserts
  that a threshold exists."
* NoncommutingBathMemory's title "at positive temperature" should read: "with a thermal excess of the scale-field
  form (T)". The excess is astronomically small.
* Add to "any Weyl system": "no instance with `H ≠ 0` is constructed in the library".
* FiniteBathMemory: "arbitrary couplings `f_l`" should read "couplings with `‖f_l‖ ≤ qv/√160`". Also say that
  the bath is a unitary realization of vacuum correlations, and that no bath Hamiltonian is modelled.
* No claim of "any bath", "non-Markovian" or "all times" appears.
* No hypothesis is unused.

## (5) `RepetitionCircuit.repetition_circuit_bound`

**Model.** `d = N + 1` data qubits and checks `Z_j Z_{j+1}`. Each round (`roundCircuit`) applies:
* a gate `(1 + β_i) I + α_i X_i` on every data qubit;
* fresh ancillas in `|0⟩`, then `CNOT(j → a_j)` and `CNOT(j+1 → a_j)`;
* a gate `(1 + c_j) I + m_j X` on every ancilla (the misreport);
* projection on ancilla outcome 0 (postselection on all checks trivial).

The noise is memoryless and coherent. The gates need not be unitary or contractions. All of `|α|, |β|, |c|, |m|`
are `≤ q`, and they may vary from round to round. There is no fault on the CNOTs and no Z fault.

**Statement** (:305). Let `v` be the unnormalized accepted vector after `M` rounds from `|0…0⟩`. Assume
`2(2N + 1) q ≤ 1/128` and `D := bnd N q M ≤ 1/4`. Then

`Σ_w ‖logical-1 part of sector w‖ ≤ 4D · ‖sector-0 part‖`.

Here "logical 1" means what a minimum-weight decoder would decode as 1; for even `d`, `rep` breaks ties by a
convention. The bound:
* compares amplitude norms;
* is not a probability;
* is not a trace distance.

A bound `P(wrong decode | accepted) ≤ 16 D²` follows but is not stated.

`D = (127/126)(63/61)[M · 2(d+4) s^d + 3(τ+2) s^τ]`, with `s = 128(2N+1)q` and `τ = ⌈d/2⌉`.

**Nonvacuous.**
* The conclusion is not conditional on acceptance, so acceptance probability 0 cannot make it empty.
* `exp(−iθX)` is in the class.
* Example (an agent's, recomputed from the formula for `D`): `N = 4`, `q = 10⁻⁵`, `M = 1000`.
  * `s = 0.01152`;
  * `D ≈ 2.8 · 10⁻⁵`, so `4D ≈ 1.1 · 10⁻⁴`.
* Both hypotheses are used.

**Overclaim, outside the Lean.** `docs/research/results_by_importance.md:285` says "the accepted state … has junk
at most `4D` times its no-syndrome norm". That is not what is bounded:
* the left side is the logical-1 part in every sector, which includes `v(1…1)` in sector 0 (not junk);
* junk with logical bit 0 is not bounded.

Fix: "the part that a minimum-weight decoder decodes as logical 1 (ℓ¹ over sectors) is at most `4D` times the
no-syndrome norm".

**Theorem docstring** (:300). It describes the circuit but never states the conclusion. Add the sentence above,
and add "an amplitude ratio, not a probability; gates need not be unitary".

**Scope.** It does not contradict the no-threshold result of `coherent_postselection.md` (:208). That result uses
the data-dependent CNOT fault `exp(−iθ |0⟩⟨0|_data ⊗ Y_anc)`, which this model excludes: here the ancilla fault
does not depend on the data, and the model is symmetric under global X. A cross-reference in both places would
help.

## Axioms

`#print axioms` gives only `propext`, `Classical.choice` and `Quot.sound` for:
* `QCode.hamming_bound_of_six_mul_sub_one_le'`;
* `QCode.not_distGE_of_lift_le`;
* `QCode.RainsGeneral.shadowLPWeight_lift`;
* `SweepRule.Dim.trace_evolve_toom`;
* `SweepRule.Dim.posSemidef_evolve_toom`;
* `SweepRule.Dim.exists_codeState`.

The `decide +kernel` checks add no axiom. I did not build items (4) and (5).

## Recommended additions

| Item | Kind |
|---|---|
| Zhang–Chen Theorem 1 without `n ≥ 6t − 1` for `t ≤ 9` (from `six_mul_sub_one_le_card`); correct the QHBAll docstring | about 5 lines, wording |
| `toom_memory` in trace-distance form `TD ≤ 1 − c` | about 5 lines |
| Bath memories: state the scale `A ≳ 2^423`, noise `≲ exp(−10^127)`; no `H ≠ 0` Weyl instance; "positive temperature" | wording |
| Repetition bound: state the conclusion in the docstring; fix `results_by_importance.md:285`; cross-reference `coherent_postselection.md` | wording |

# Round 8: the code bounds, the isotropic no-threshold theorem and the sliced bounds (2026-12-25)

**Source.** `claude/eager-pasteur-1slsni` at `43c3e983`.
* I read items (1)–(4) in full, built them and checked their axioms (below).
* Items (5) and (6) were each read by a helper agent of this audit session. I then checked their central claims
  against the source myself: the statement of `no_threshold` and the zero slice in `repetition_check_bound`.
  Items (5) and (6) were not built.

No Lean was edited.

**Verdict.**
* All eight theorems are faithful and nonvacuous.
* Two docstrings mislabel which clause of Rains' Theorem 15 is proved, and one of them is now out of date.
* The repetition instance of the sliced bound uses the bound's hypotheses only in a degenerate way. Its
  docstring should say so.
* The isotropic no-threshold theorem is stated over every admissible schedule. Lean proves no such schedule
  exists; the docstring says so.

## (1) `QCode.hamming_bound_qubit`, `QCode.hamming_bound_of_distGE` (QHBEvery)

**`hamming_bound_of_distGE`.**
* Hypotheses: `t ≥ 1`, `K = finrank Q ≥ 2`, `DistGE Q (2t+1)`.
* Conclusion: `K · V_t(n) ≤ 2ⁿ`.
* Proof: `six_mul_sub_one_le_card_of_distGE` supplies `n ≥ 6t − 1` for `hamming_bound_of_six_mul_sub_one_le'`
  (round 6).

**`hamming_bound_qubit`.**
* For every `d`, with `t = (d − 1)/2` (natural-number division, which is `⌊(d − 1)/2⌋`, and `0` for `d = 0`).
* Case `t = 0`: `V_0 = 1`, so the bound is `K ≤ 2ⁿ` (`Submodule.finrank_le`). This is correct and trivially
  true.

**Definitions** (round 6).
* `QCode` is any subspace of `ℂ^{F₂ⁿ}`.
* `DistGE Q d` means every operator of the form `A_S ⊗ 1` with `|S| < d` is detectable, `⟨ψ|E|φ⟩ = c⟨ψ|φ⟩`.
  This is the standard definition for impure and nonadditive codes.
* `volume t n = Σ_{i≤t} 3^i C(n, i)`.

**Faithful to Zhang–Chen Theorem 1.**
* Hypotheses `K > 1` and "distance `d`".
* The Lean form, with "distance at least `d`", implies the source's form at the true distance.

**Docstring:** accurate.

## (2) `QCode.six_mul_sub_one_le_card_of_distGE`, `le_card_add_one_div_six_of_distGE` (RainsFinal)

**Statement.**
* `K ≥ 2`, `DistGE Q (2t+1)`, `t ≥ 1` ⇒ `n ≥ 6t − 1`.
* Equivalently, `t ≤ ⌊(n+1)/6⌋` (for `t = 0` trivially).

**Proof.**
* A single closed-form certificate `(rv t, ru t)` at length `6t − 2`, for every `t`, transported to every
  `n ≤ 6t − 2` by `not_distGE_of_lift_le` (round 6).
* The hypotheses of the lift are discharged:
  * `rv_zero` for `j ≥ 2t+1`;
  * `ru_nonneg`;
  * `weight_zero_pos` and `weight_nonneg` for `i ≤ 6t − 2`.
* `0 < n` follows from `K ≥ 2`.

**Is it Rains' last sentence?**
* Rains: "any quantum code of length `n` can correct at most `⌊(n+1)/6⌋` errors". The Lean states it for
  `K > 1`, which is the meaningful case.
* It is also equivalent to the clause "`d ≤ 2m + 2`" for every `l`:
  * write `n = 6m − 1 + l` with `0 ≤ l ≤ 5`, so `n ≤ 6m + 4`;
  * `d ≥ 2m + 3` would need `n ≥ 6m + 5`.

**Docstring: out of date.** It says "Not proved here: `d ≤ 2m + 1` for `l < 5` (the even distances
`2m + 2`)". That clause is now proved by (3). The sentence should point to
`six_mul_add_four_le_card_of_distGE_even`.

## (3) `QCode.six_mul_add_four_le_card_of_distGE_even` (RainsEvenFinal)

**Statement.** `K ≥ 2`, `DistGE Q (2t+2)` ⇒ `n ≥ 6t + 4`, for every `t ≥ 0`.

**Proof.**
* The certificate `(wB t, wS t)` at length `6t + 3`, transported down.
* `wB` vanishes above `2t + 1`, and `wS ≥ 0`.
* The weights of the shadow program are in closed form (`shadowLPWeight_eq`), nonnegative, and positive at
  `0`.

**Docstring mislabel.** The docstring calls this "Theorem 15, the case `l = 5`". It is the case `l < 5`:
* for `n = 6m − 1 + l` with `l < 5`, `n ≤ 6m + 3`, so `d = 2m + 2` is excluded, i.e. `d ≤ 2m + 1`;
* the `l = 5` clause (`d ≤ 2m + 2` at `n = 6m + 4`) is the odd theorem (2).

**So (2) and (3) together prove the whole first sentence of Theorem 15**, for every qubit code with `K > 1`.
A one-line combined corollary in Rains' `(m, l)` form would make this visible.

**Small sanity checks.**
* `t = 0`: no `((n ≤ 3, K ≥ 2, 2))` code. This is right: `[[4,2,2]]` is the smallest.

## (4) `QCode.not_distGE_of_shadowLPK`, `not_distGE_of_card_eq_six_mul_sub_one` (RainsMoreover)

**`not_distGE_of_shadowLPK`: the shadow LP for any dimension `1 ≤ K ≤ finrank Q`.**
* Weights: `w_i = Σ_j wB_j (K K_j(i) − 2ⁿ[i=j]) − K Σ_j wS_j (−1)^i K_j(i)`.
* A certificate with `wB_j ≤ 0` for `j ≥ d`, `wS ≥ 0`, `w_0 > 0` and `w_i ≥ 0` excludes distance `d`.
* The proof:
  * passes to a subcode of dimension exactly `K` (`exists_hasParams_of_le`);
  * uses the pairing identity `Σ A_i w_i = Σ wB_j 2ⁿ (B_j − A_j) − Σ wS_j 2ⁿ Sh_j`;
  * then `B_j = A_j` for `j < d`, `B_j ≥ A_j`, and shadow nonnegativity.
* This is the LP for general, not necessarily additive, codes, so `K` need not be a power of 2. **Sound.**

**`not_distGE_of_card_eq_six_mul_sub_one`.**
* For `1 ≤ t ≤ 7`, there is no `((6t − 1, K ≥ 3, 2t + 1))` code. That is the count `K ≤ 2` in Rains'
  "Moreover".
* It uses the `K = 3` certificates `k3_cert_1 … k3_cert_7`, checked by `decide +kernel`.
* `Quantum/Code/Rains/Moreover.lean` builds in about 2 minutes here.

**Docstring:** accurate. It says that the structural part ("the even subcode of a `((6m−1, 1, 2m+1))`") is not
proved, and that `t ≥ 8` is not proved.

**Nonvacuous:** both are exclusion theorems, and their certificates exist; they are checked by the kernel.

## (5) `SweepRule.Isotropic.no_threshold` (FT/LocalDecoder/SweepRule/Isotropic/NoThreshold)

Read by a helper agent. I checked the statement and the docstring at lines 420–458 myself.

**Statement.**
* For all `0 < p < 1`, `ε > 0` and windows `w`, there are `L₀` and `T₀` such that the following holds for every
  `L ≥ L₀`:
  * every schedule `F` with two properties:
    * no two cells of a step share an edge;
    * every face is updated in every window of `w` steps;
  * every `T ≥ T₀`.
* Then there is a noise `P Γ` that is `IsLocalStochastic` with the constant rate `p` for **every** value of the
  fair coins `Γ`, and under which `Fails(errors F Γ Φ T)` has probability at least `1 − ε`.
* The witness is `L₀ = R + 2` and `T₀ = w K`, which depend only on `p`, `ε` and `w`. So the range `L ≥ L₀` is
  never empty, and the failure time does not grow with `L`.

**Noise.**
* `P Γ Φ = Σ_{H : used F Γ H = Φ} faultWeight(p) H`: i.i.d. hits at rate `p` on every location, of which an
  adaptive (but causal) subset is used.
* `Balanced.isLocalStochastic_of_subset` proves `P(S ⊆ Φ) ≤ P(S ⊆ H) = p^{|S|}`, that `P ≥ 0`, and that the
  weights sum to 1.
* The library's `IsLocalStochastic` is Gottesman's Definition 14.1, so this is **genuinely local stochastic at
  rate `p`**, not at an `L`-dependent rate. It is correlated and adversarial, as the docstring says.

**`Fails`.**
* It holds when the error has weight above `L²/2` and *every* minimum-weight correction leaves a nontrivial
  cycle that covers the plane an odd number of times.
* `fails_chain` proves it is satisfiable.
* The initial state is error-free, the syndrome is exact, and the decoder is minimum-weight.
* Noise concentrated on the empty set satisfies the noise hypotheses but gives `¬Fails`. So the conclusion is
  not automatic.

**Constants.** These are the agent's checks. I did not re-derive them.
* `(1+p) l² ≤ p` and `2l + 4 log(1/l)/R ≤ δa`.
* The final bound is `4δ = ε`.
* `T₀ ~ w p^{−w R²} log(4/ε)` is astronomically large. The module docstring says so ("very bad constants").

**Strength.** The theorem holds for every schedule in the class; only the noise is existential, which is the
right form for a no-threshold result.

**Caveat.** If no admissible schedule exists for the given `w`, the statement is empty for that `w`.
* The docstring says, as a remark, that 21 classes used in turn work for every `L`: a face shares an edge with
  20 others, so a greedy 21-colouring repeated cyclically gives `w = 21`.
* This is correct on paper but not in Lean. A five-line existence lemma for `w = 21` would close it.

**Minor.**
* The module docstring's "for every rate `p > 0`" should say `0 < p < 1`, give the probability `1 − ε`, and
  state the schedule hypothesis.
* The disjointness hypothesis ranges over all cells of `F t`, not only faces. This is harmless.

## (6) `SlicedRounds.sliced_bound_code`, `RepetitionCheck.repetition_check_bound` (FT/Postselection)

Read by a helper agent. I checked `repetition_check_bound` and `checkZ` myself.

**`sliced_bound_code` (abstract).**
* Inputs:
  * graded sectors tensored with a logical index `κ`;
  * rounds `sliceR(S r) + B r`, where `S r i₀` is `IsGood`, every other slice is `Killed`, and `B r` satisfies
    `BadBound` (fault distance `d`, `ν ≤ 1`);
  * input supported on slice `i₀`.
* Conclusion, for every `M`: in sector `w₀` the norm of the wrong slices is at most
  `(256/25) ν (d+2) (16η)^d` times the norm of the whole of sector `w₀`.
* This is an **amplitude ratio** (ℓ² over the wrong slices), not a probability.
* The conclusion is not empty. The proof shows the accepted norm stays at least `(23/25)^M ‖ψ‖ > 0`.
* Example: `ν = 1`, `d = 3`, `η = 10⁻³` give a bound of about `2.1·10⁻⁴`.
* The hypotheses `coord_smul` and `norm_e₀` of `Setting` are not used. They are stronger than needed.

**Docstring.**
* "after an ideal final syndrome measurement": nothing is measured; the theorem reads off sector `w₀`.
* "`O((16η)^d)`" hides the explicit constant `(256/25) ν (d+2)`.
* The module docstring's "No instance" is out of date.

**`repetition_check_bound`.**
* Model: an `(N+1)`-qubit repetition code, `M` rounds. Each round is:
  * an ideal, noiseless decoded logical check `checkZ`, which keeps the strings with decoded logical bit 0;
  * then the coherent round of `RepetitionRound`: data `(1+β)I + αX`, check misreports, postselection of the
    `ZZ` checks.
* All parameters are at most `q`. There are no `Z` faults and no `CNOT` faults.
* Conclusion: `|v(1…1)| ≤ (256/25)(N+3)(16η)^{N+1} · ‖(v(0…0), v(1…1))‖`, with `2(2N+1)q ≤ 1/128`.
* `N = 2`, `q = 10⁻⁵` give about `1.3·10⁻⁵` (`_d3`).

**Degenerate instance, not disclosed.**
* The killed slice is *exactly zero*: `goodS (Ps r) 1 = 0` (`simp [goodS, hi]` in the proof), and `checkZ`
  projects slice 1 out before every round.
* So the wrong amplitude entering each round is 0, the bound is in effect a one-round bound, and its
  independence of `M` is automatic.
* The contraction of killed slices and the claim that the bound does not accumulate over rounds, the content
  of `sliced_bound_code`, are not exercised by this instance.
* The module calls it a "toy", which is honest, but the theorem docstring states neither the inequality nor
  this degeneracy.

**Suggested docstring:** "With an ideal decoded logical check before each noisy round (`X`-type data faults and
misreports at most `q`; no `Z` or `CNOT` faults), `|v(1…1)| ≤ (256/25)(N+3)(16η)^{N+1} ‖(v(0…0), v(1…1))‖`
for all `M`. The check resets the wrong slice to `0` before every round, so this is in effect a one-round
bound."

## Axioms

`#print axioms` gives only `propext`, `Classical.choice` and `Quot.sound` for:
* `hamming_bound_qubit`;
* `hamming_bound_of_distGE`;
* `six_mul_sub_one_le_card_of_distGE`;
* `le_card_add_one_div_six_of_distGE`;
* `six_mul_add_four_le_card_of_distGE_even`;
* `not_distGE_of_card_eq_six_mul_sub_one`;
* `not_distGE_of_shadowLPK`.

## Recommended changes

| Item | Kind |
|---|---|
| RainsEvenFinal docstring: "the case `l = 5`" → "the case `l < 5` (`d ≤ 2m + 1`)" | wording |
| RainsFinal docstring: drop "not proved here: `d ≤ 2m+1` for `l < 5`", point to (3) | wording |
| Combined corollary: Rains Theorem 15, first sentence, in the `(m, l)` form | about 10 lines |
| `no_threshold`: existence of an admissible schedule for `w = 21` | short lemma |
| `no_threshold` module docstring: `0 < p < 1`, probability `1 − ε`, schedule hypothesis | wording |
| `sliced_bound_code`: drop "final syndrome measurement"; state the constant; drop the unused `Setting` fields or say they are unused; update "No instance" | wording |
| `repetition_check_bound`: state the inequality and the degeneracy (the wrong slice is reset to 0 every round) | wording |

# Round 9: Unitary Toom thresholds, qudit Hamming/LP, Rains "Moreover", Steane check, isotropic schedules (2026-12-25)

**Source.** `claude/eager-pasteur-1slsni` at ffc2640e.
* I read and checked myself: items (3), (4) and (6), and the key step of (5).
* Helper agents of this audit session read the definitions behind (1), (2) and (5). I re-derived their central
  claims, as noted per item.
* All the modules involved are built, and every theorem listed depends only on `propext`, `Classical.choice`
  and `Quot.sound`.
* Docstrings were fixed in eight Lean files: 46 lines added, 12 removed.

**Verdict.**
* `CheckSteane.steane_check_bound`, and the general `CheckInstance.check_rounds_bound` behind it, are
  **trivially true**: the bounded quantity is identically `0`.
* The other eight theorems are faithful and nonvacuous.

## (1) `SweepRule.Unitary.circuit_threshold`, `decouples_threshold`, `memory_threshold`

**Common hypotheses.**
* `8 ≤ L`, `0 ≤ p ≤ r^7`, `0 < r ≤ 1` and `causes · r ≤ Dim.thresholdRate 4`.
* A weight `w` that is `IsLocalStochastic` at rate `p`. This includes `sum_eq_one`, so `w` is a genuine
  probability distribution with `P(S ⊆ Φ) ≤ p^{|S|}`. Independent noise is an instance:
  `isLocalStochastic_faultWeight`.
* Faults occur in the first `T` rounds, followed by `L + 1` fault-free rounds.

**The bound.** `B = 2(T+1) L⁴ ε^{⌊L/4⌋/(2 · rate 4 · placeCount 4)}` with `ε = causes · r / thresholdRate 4`.
* `rate 4 = 82`. The agent gives `placeCount 4 = 352`, which makes the exponent `⌊L/4⌋/57728`.
* `B < 1` requires `r` below an astronomically small threshold. `thresholdRate 4` is about `10^{−207216}`.
* For each such `r`, `B → 0` as `L → ∞`.
* For example, `L = 8`, `T = 0` and `r ≲ 10^{−320212}` give `B < 1`, with `p = r^7 > 0` and every hypothesis
  satisfied. So the conclusion is not trivial.

**The three statements.**
* `circuit_threshold`: `P_w(Φ not Harmless) ≤ B`.
* `decouples_threshold`: `P_w(¬Decouples Φ) ≤ B`.
  * `Decouples` allows entangling operators from `interactionsOn` the faulty qubits into any finite
    environment, with a reference system.
  * It holds for every `Harmless` `Φ` (`decouples_of_harmless`), including nonempty ones. So it is not limited
    to trivial environments.
* `memory_threshold`: for every family `U Φ` with `IsAdversary` (in `interactionsOn`, isometric, causal in the
  discarded ancillas), `TD(Σ_Φ w Φ · output, reduced Ψ) ≤ B`.
  * Instances: `E = Unit`, with an `X` on a faulty qubit; or `E = F₂`, with a controlled-`X` into `E`.
  * `sum_envCirc` shows that the operators form a channel.

**Docstrings, fixed.**
* `Mixture`:
  * the module item now states the bound;
  * the theorem docstring now lists `8 ≤ L` and `causes · r ≤ thresholdRate 4`, and says the threshold is
    astronomically small.
* `Environment`: "an *arbitrary* operator" now reads "an arbitrary operator in `interactionsOn`".

**Not checked:** that the locations of `faultyAt` cover every qubit a physical location touches. The `Dim`
combinatorics are those audited in rounds 3 and 4.

## (2) `QCode.quditLiXing`, `QCode.quditHammingBound_of_crude`

**`quditLiXing`.**
* For any `d ≥ 1`, not necessarily prime, and any certificate `f`, with
  `F j = Σ_{i≤n} f i K_i(j)` (Krawtchouk polynomials over `d²` letters).
* Hypotheses: `f ≥ 0`, `f 0 > 0`, `F j ≤ 0` for `δ ≤ j ≤ n`, and `F j ≤ λ f j` for `j < δ`.
* Conclusion: `dⁿ K ≤ λ`.
* `f` is an arbitrary linear-programming certificate, not necessarily a Lloyd polynomial. The trivial
  certificate `f ≡ 1`, `δ = 1` gives `λ = d^{2n}`, that is, `K ≤ dⁿ`.

**`quditHammingBound_of_crude`.**
* It sets `f = L_t²` and `λ = d^{2n}/V_t(n)`, and discharges the hypotheses on `f` and `F` itself.
* Its only external hypothesis is hpoly: `V_t(n) B_{d²−1}(t, n, s) ≤ L_t(s)²` for `1 ≤ s ≤ 2t`.
* **Nonvacuous**, checked by hand and in Python. For `d = 3`, `t = 1`, `n = 4`:
  * `V = 33` and `L_1(s) = 33 − 9s`;
  * at `s = 1`: `33 · 9 = 297 ≤ 576`;
  * at `s = 2`: `33 · 4 = 132 ≤ 225`;
  * the bound gives `33K ≤ 81`, so `K ≤ 2`.
* The agent's scan finds that hpoly holds from `n ≥ 4, 8, 12` for `d = 3` and `t = 1, 2, 3`, and fails below.
* Nothing in the library applies either theorem yet.

**Docstrings.** Accurate. I added that:
* hpoly is not proved in Lean for any family `(d, t, n)`, together with the `d = 3` example;
* `f` is any certificate;
* the source states the theorem for qubits only.

## (3) `QCode.not_distGE_of_card_eq_six_mul_sub_one` (now RainsMoreoverAll, every `t`)

**Statement.** For every `t ≥ 1`, no qubit code has length `6t − 1`, `K ≥ 3` and `DistGE (2t+1)`.

**Proof.**
* One closed-form certificate of the shadow program with `K = 3`, `not_distGE_of_shadowLPK`, audited in
  round 8.
* The weights are the coefficients of `(15 + 18X + 20X² + 46X³ + 29X⁴)(1−X²)^{−2t−2}` and of
  `4(7X + 9X³ + 16X⁴)(1−X²)^{−2t−2}`.
* All three hypotheses of the certificate are discharged for every `t`.

**Sharp at `t = 1`.** A `((5, 2, 3))` code exists (the five-qubit code), so the bound `K ≥ 3` cannot be
lowered there.

**Docstring.** Accurate. The structural part of "Moreover" (the code is an even subcode) is stated as not
proved. The old `t ≤ 7` version has been removed from `Quantum/Code/Rains/Moreover.lean`, so there is no clash of names.

## (4) `QCode.rains_theorem_fifteen`

**Statement.** For `m ≥ 1`, `l ≤ 5`, `n = 6m − 1 + l`, `K ≥ 2` and `DistGE Q d`:
`(l < 5 → d ≤ 2m+1) ∧ (l = 5 → d ≤ 2m+2)`. The docstring quotes Rains verbatim.

**Nonvacuous.** The five-qubit code (`m = 1`, `l = 0`, `d = 3`) satisfies the hypotheses, and the conclusion
excludes `d ≥ 4` at `n = 5`.

The hypothesis `m ≥ 1` only avoids truncated subtraction in `ℕ`.

## (5) `CheckSteane.steane_check_bound` — **trivially true**

**Statement.**
* The witnesses are chosen existentially: a least-weight frame `F`, a zero state `z`, a unitary `W` and an
  index `i₀`.
* They are constrained by `codeBlock F z U = W diag(1_{i₀}) Wᴴ`. The code block is a rank-one projector,
  so column `i₀` is forced up to a phase; the witnesses are not free.
* Then, for every round-dependent choice of coherent data faults and misreports, all of modulus `≤ q ≤
  1/4352`, and every `M`, the claim is
  `‖qv i₀ (msect W (rounds …)) 0‖ ≤ (256/5)(2176 q)³ ‖sect (rounds …) 0‖`.

**Why the left side is `0`.** I checked this from the definitions.
* In `roundDec` (CheckRound:103) the order is: data Pauli, then the ideal check, then a scalar syndrome factor
  `chi`. Nothing acts after the check.
* On the code sector the check is the code block: `csec 0 0 = rot (codeBlock) 0` (`CheckMagic.csec_zero`).
* `U` is Clifford and preserves the stabilizer group, so no junk sector feeds the code sector.
* `xsec` only multiplies by scalars.
* So after every round, the code-sector state is `W diag(1_{i₀}) Wᴴ` applied to something. In the basis `W`
  this lies in slice `i₀` alone.
* At `M = 0` the input is the magic state (`msect_magic_ne`).
* `qv i₀` removes slice `i₀`, so the left side is `0` for every `q` and every `M`.

**Consequences.**
* The bound carries no information about logical errors. In this model none can occur in the accepted code
  sector; all the error weight sits in the junk sectors, which are not bounded.
* The killed slices are again exactly `0`, as in `RepetitionCheck`.
* The same holds for the general `CheckInstance.check_rounds_bound`.
* A nontrivial statement needs faults after the check, or a faulty or circuit-level check (with hooks).

I did not prove `qv … = 0` in Lean. It is a short lemma from `csec_zero` and the hypothesis on `W`.

**Docstrings, fixed.**
* CheckSteane (module and theorem) and CheckInstance (module and `check_rounds_bound`) now state that the
  left side vanishes identically, and why.
* The out-of-date "the `[[7,1,3]]` instance … is not discharged" now points to `steane_check_bound`.
* Not fixed, because it is not Lean: `docs/research/postselection/cultivation_coherent_circuit.md` (around :425 and
  :459–495) still describes E3 as "not done". It is now done, but only in this degenerate form.

## (6) `SweepRule.Isotropic.exists_schedule`

**Statement.** For every `L ≥ 1` there is a schedule `F` such that:
* no two cells of a step share an edge;
* every face lies in `F t` for some `t ∈ [s, s+21)`, for every `s`.

These are exactly the schedule hypotheses of `no_threshold` (round 8), with `w = 21`.

**Proof.**
* A greedy colouring with 21 colours: a face meets at most `4 · 5 = 20` others in an edge, by `card_edges_le`
  and `card_cof`.
* The colour classes are used in turn: `F t` = the faces of colour `t mod 21`.

**Nonvacuous.** Every face really is updated, and the disjointness is genuine. So `no_threshold` with
`w = 21` is now nonvacuous for every `L`, which closes the caveat of round 8.

**Docstring.** Accurate.

## Recommended further work

| Item | Kind |
|---|---|
| Lemma `qv i₀ (msect W (rounds …)) 0 = 0` for `CheckInstance`, and a model with faults after the check | short lemma; new model |
| `cultivation_coherent_circuit.md` §8: E3 is now formally discharged, but in a degenerate form | doc wording |
| `no_threshold` with `w = 21`, combined with `exists_schedule` | one-line corollary |
| A Lean instance of hpoly, e.g. `d = 3`, `t = 1`, `n = 4` | short, by `norm_num` |
