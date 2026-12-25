# Audit: vacuity and faithfulness of five Lean theorems (2026-12-25)

**Auditor.** An independent auditor in another session. The model is Claude Opus 5.5 (`claude-opus-5-5`).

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
3. **No item of `results_by_importance.md` cites these theorems.** No other module imports `FT/WeylHistory` either.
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
  * I confirm the label swap noted in `vhp04_bientangling_labels.md`. VHP's list (a)/(c) assigns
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

**Source.** `FTQCLean/FT/SweepRule/Async/Dual.lean` on `claude/eager-pasteur-1slsni`. I read it, with
`FT/Noise/FaultWeightMarginal.lean`, `Dim/Model.lean` (`errors`), `Dim/Dual.lean` (`coerrors`) and item 10e. I compiled
nothing.

**Verdict: nonvacuous and faithful.** All four points check out, and nothing needs fixing.

## (1) Nonvacuous, and what the conclusion bounds

**The statement.**
* Clocks and errors are subsets of `Loc₂ T L = Fin T × Bool × Cell 4 L`. The `Bool` is the sector, so every face has
  two clocks.
* The weight is `faultWeight (fun _ => q) ω.1 · P ω.2`: a product of independent Bernoulli(`q`) clocks with an error
  law `P` that does not depend on the clocks.
* The hypotheses on `P` are `P ≥ 0` and `IsLocalStochastic (mapLaw (restrict first) P) p`, and the same for `second`.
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
  `Finset (Act T 4 L) × Finset (Loc T 4 L)` of `faultWeight q ω.1 · mapLaw (restrict f) P ω.2`. It uses
  `sum_faultWeight_comp`: the marginal of the product clock measure under an embedding is again the product measure
  at rate `q`.
* `async_threshold` is applied to that marginal law, which is local stochastic by hypothesis.
* The two sector bounds are added (`sum_not_and_le`-style).

So no independence between the sectors' errors is used. The independence of the clocks from the errors is built into
the product weight and stated in the docstring ("independent of the clocks"; Limits: "The errors are independent of
the clocks"). The independence of the clocks of the two sectors is built into `faultWeight` on `Loc₂`. The proof does
not even need it, since only the marginals enter.

## (3) The order within a step

* `errors (t+1) = errors t + N t + correction (φ t) (boundary (errors t + N t) + M t)`, in `Dim/Model.lean`.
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
    Suggested: `codeProjector_ne_zero`, or a nonzero code state, from the existing 4D toric code library.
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
  * The checks commute, so the projectors `proj_s` are orthogonal and sum to `1`. Patterns `s` that cannot occur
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

**Source.** `FT/Sweep/RandomSignFailure.lean` on `claude/eager-pasteur-1slsni` at `857234e8`. Compared with
`FT/Sweep/RandomSigns.lean` (`PairErrors`, `signEvolution`, `randomSignState`, `random_sign_power_law_memory`) and
`FT/Sweep/PeriodMemory.lean` (`periodRound`, `periodMemory`, `periodState`). I compiled nothing and edited no Lean.
Auditor: Claude Opus 5.5 (claude-opus-5-5).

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
