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
