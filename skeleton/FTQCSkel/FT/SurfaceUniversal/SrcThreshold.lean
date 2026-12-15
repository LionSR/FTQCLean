/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.SurfaceUniversal.SrcFactory

/-!
# The threshold for words with the factories constructed

`Src.surface_threshold_words_realized` is the threshold statement of Section 17.3.5 (in the form
of Theorem 10.4) for the run of the compiled program of a word by the library `srcLibrary`,
whose resets to `|T⟩` and `|Y⟩` are the factories of `SrcFactory` (raw states grown to the full
patch, 15-to-1 and 7-to-1 rounds run by the gadgets of the library). There is an explicit
threshold `pthSrc`; below it there are `a`, `b` such that the distance `K + 2` and the factory
level `r` grow as `a log (N / ε) + b`.

The arithmetic is that of `surface_threshold_numbers` with thirty inputs per round instead of
fifteen: the 15-to-1 round takes fifteen `|T⟩` and fifteen `|Y⟩` inputs, so a round of the
factory of level `k + 1` fails with weight `3 (δ + C(30, 3) u³) + (δ + 30 u)³`, and the closed
form of `factoryBound_le` holds with `3 C(30, 3) + 4 · 30³ = 120180` in place of `14865`.

**Hypothesis left (the logical Hadamard):** a family `H` of one-patch Hadamard gadgets with
weight `cH · uniformBound` at every distance. Section 17.3.4 builds it as the transversal
Hadamard followed by the rotation of the patch; the rotation decoder has no instance yet
(`RotationDecoder`): its soundness asks the residual of the segments to lie in the stabilizer
group of the stage on the whole register, and the gadget reads out only the rotated patch.

**Restrictions:** phenomenological noise (data and measurement faults; noiseless Pauli
corrections and Pauli frames, applied as Pauli operators on the patches), a perfect last round
in every merge, reset, growth stage and readout, independent `X` and `Z` decoding by minimum
weight decoders, operations applied one at a time with idle patches noiseless, fresh patches in
code states, `T = m = d - 1` rounds per merge; the raw states of the factories are prepared
exactly on the distance-`2` patch (their faults are those of the growth, `SrcLeaf`), and the
grown state is normalized for each fault set.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Section 17.3.5 (eq. (17.13), Protocol 17.7) and Theorem 10.4.
-/

open Finset Matrix

namespace SurfaceComputation

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Time
  LatticeSurgery.Seam.Time.Detector

-- SKEL unit=g17.src_threshold size=M route=as factoryBound_le with 120180 = 3·4060 + 4·27000
/-- **Closed form of the factory bound with thirty inputs**: as `factoryBound_le`, with the
constant `120180 = 3 C(30, 3) + 4 · 30³`. -/
theorem factoryBound30_le {ε₀ δ : ℝ} (hε : 0 ≤ ε₀) (hδ : 0 ≤ δ)
    (hD : 32 * 120180 * (3 * δ + 4 * δ ^ 3) ^ 2 ≤ 1) :
    ∀ k, factoryBound 30 3 3 ε₀ δ k ≤
      ε₀ * (4 * 120180 * ε₀ ^ 2) ^ ((3 ^ k - 1) / 2) + 2 * (3 * δ + 4 * δ ^ 3) := by
  sorry

-- SKEL unit=g17.src_threshold size=M route=as surface_threshold_numbers; exists_distance_le_log_two
/-- **The choice of distance and level with thirty inputs per round** (as
`surface_threshold_numbers`), with distance at least two. -/
theorem surface_threshold_numbers30 {Δ : ℕ} (hΔ : 1 ≤ Δ) {c cG cR ε₀ p : ℝ} (hc : 0 ≤ c)
    (hcG : 0 ≤ cG) (hcR : 0 ≤ cR) (hp : 0 < p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1)
    (hε₀ : 0 < ε₀) (hq : 4 * 120180 * ε₀ ^ 2 < 1) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ K r : ℕ, ((K + 2 : ℕ) : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        cG * N * uniformBound c Δ p (K + 2) +
          N * factoryBound 30 3 3 ε₀ (cR * uniformBound c Δ p (K + 2)) r ≤ ε := by
  sorry

/-- **The threshold of the constructed library**: below it the cluster bounds of the library
(degree `40`), of the growth (degree `20` with margin `1 / 4`) and the factory bound with leaf
weight `injWeight 0 p` converge. -/
noncomputable def pthSrc : ℝ :=
  min ((2 * Real.exp 1 * 80) ^ 2)⁻¹ (700 * SurfaceDelivery.injWeight 0 1)⁻¹

/-- The threshold is positive. -/
theorem pthSrc_pos : 0 < pthSrc := by
  unfold pthSrc SurfaceDelivery.injWeight
  have := Real.exp_pos 1
  apply lt_min <;> positivity

-- SKEL unit=g17.src_threshold size=S route=√p < 1 / (2 e 80); injWeight 0 p = p injWeight 0 1
/-- Below the threshold: the library, the growth and the factory bound converge. -/
theorem lt_pthSrc {p : ℝ} (hp : 0 ≤ p) (h : p < pthSrc) :
    2 * Real.exp 1 * (40 : ℕ) * Real.sqrt p < 1 ∧
      2 * Real.exp 1 * 20 * Real.sqrt p ≤ 1 / 4 ∧
      4 * 120180 * SurfaceDelivery.injWeight 0 p ^ 2 < 1 := by
  sorry

/-- The 15-to-1 round chosen once and for all. -/
noncomputable def round15 : LogicalRound In15 vin15 PrepState.magicT.vec :=
  Classical.choice nonempty_round15

/-- The 7-to-1 round chosen once and for all. -/
noncomputable def round7 :
    LogicalRound (Fin 7) (fun _ => PrepState.stateY.vec) PrepState.stateY.vec :=
  Classical.choice nonempty_round7

/-- **The library with constructed sources** at distance `K + 2` and factory level `r`, for the
selection rule `alg` and the one-patch Hadamard gadgets `H`, at the constants `c = 36`,
`Δ = 40`. -/
noncomputable def srcLibrary (alg : Selection) {cH : ℝ} (hcH : 0 ≤ cH) {p : ℝ} (hp : 0 < p)
    (hpth : p < pthSrc) (H : ∀ K : ℕ, PatchHad (K + 1) p (cH * uniformBound 36 40 p (K + 2)))
    (K r : ℕ) {κ : Type} [Fintype κ] [DecidableEq κ] :
    Library κ (K + 2) 36 40 p (SrcFactory.weight round15 round7 cH
      (SurfaceDelivery.injWeight 0 p) (uniformBound 36 40 p (K + 2)) r) :=
  SrcFactory.library round15 round7
    (Classical.choice (nonempty_cliffLib alg (by omega) (by norm_num) le_rfl hp.le
      (lt_pthSrc hp.le hpth).1))
    (lt_pthSrc hp.le hpth).2.1 (H K) hcH r

open Classical in
-- SKEL unit=g17.src_threshold size=M route=surface_threshold_gadgets' proof, numbers30, weight
/-- **The threshold for surface-code computation, for words over `{H, T, T†, CNOT}`, with the
factories constructed** (Section 17.3.5, in the form of Theorem 10.4). For every selection rule
and every family `H` of one-patch Hadamard gadgets of weight `cH` uniform bounds, below the
threshold `pthSrc` there are `a`, `b` such that for every size `N` and every `ε` a distance
`K + 2` and a factory level `r` with `K + 2, 3 ^ r ≤ a log (N / ε) + b` suffice: for every word
`gl` with `6 |gl| + 2 |ι| ≤ N`, under every local stochastic noise of strength `p` on the fault
slots of the run of its compiled program by `srcLibrary` (the slots of the factories included),
the law of the output is within `ε` in statistical distance of the Born distribution of `gl`
applied to `|0…0⟩`.

**Hypothesis beyond the book:** the Hadamard gadgets `H` (see the module docstring); a
noiseless Hadamard (no fault slots) meets it, and the statement is then the threshold with a
noiseless logical Hadamard.
**Restrictions:** phenomenological noise, perfect last rounds, sequential operations with
noiseless idle patches, noiseless Pauli corrections, fresh patches in code states, raw states
prepared exactly before their growth (see the module docstring). -/
theorem Src.surface_threshold_words_realized (alg : Selection) {cH : ℝ} (hcH : 0 ≤ cH)
    {p : ℝ} (hp : 0 < p) (hpth : p < pthSrc)
    (H : ∀ K : ℕ, PatchHad (K + 1) p (cH * uniformBound 36 40 p (K + 2))) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ K r : ℕ, ((K + 2 : ℕ) : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (MagicRealize.RGate ι)),
          6 * gl.length + 2 * Fintype.card ι ≤ N →
          ∀ (ν : (Fin (LogicalCompile.prog gl).length →
              Finset (RunLoc fun t : Fin (LogicalCompile.prog gl).length =>
                (srcLibrary alg hcH hp hpth H K r).gadgetOf
                  ((LogicalCompile.prog gl).get t).instr)) → ℝ)
            (φ : (Option ι → F2) → ℂ),
            (∀ f, 0 ≤ ν f) → ∑ f, ν f = 1 → vecNormSq φ = 1 →
            IsLocalStochastic
              (pathLaw ((srcLibrary alg hcH hp hpth H K r).realization gl).path
                (((srcLibrary alg hcH hp hpth H K r).realization gl).μ ν φ)) (fun _ => p) →
            statDist (((srcLibrary alg hcH hp hpth H K r).realization gl).outputLaw ν
                (LogicalCompile.outFn gl) φ)
              (CompilingBudget.born (CompilingBudget.circuitOut
                (gl.reverse.map MagicRealize.RGate.mat).prod (EuclideanSpace.single 0 1))) ≤ ε := by
  sorry

end SurfaceComputation
