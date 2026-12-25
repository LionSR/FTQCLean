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
