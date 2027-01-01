/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Twirl.Local
import FTQCLean.FT.Hamiltonian.NonMarkovian.CollectiveCoupling

/-!
# Continuous-time collective and power-law (AKP) twirled Hamiltonian noise (R5)

This file discharges `TwirledHamiltonian.IsLocalExpansion`, `IsLocallyBounded`, and unitarity `hU`
for continuous-time Hermitian Hamiltonians with **multi-location (`m`-body) and long-range
power-law (Aharonov–Kitaev–Preskill) couplings**, proving the positive part of rung R5 of
`docs/new-results/twirled-hamiltonian.tex` in Lean 4:

1. **Single-step collective fault-path expansion** (`TwirledHamiltonian.collectiveExpansion`):
   summing `NonMarkovianLimit.limitW HS HB h (fun _ => supp) 1 F` over all families `F` of
   coupling supports with `F.biUnion id = Φ` recovers the continuous-time step unitary
   (`sum_collectiveExpansion`, `conjTranspose_mul_sum_collectiveExpansion`), satisfies
   `IsLocalExpansion` whenever every term `h i a` acts trivially outside `supp i a`
   (`actsTriviallyAt_collectiveExpansion`, `isLocalExpansion_collectiveExpansion`), and satisfies
   `IsLocallyBounded` with rate `q` whenever `#(supp a) ≤ m` and the total coupling strength
   touching any location is at most `q ^ m` (`isLocallyBounded_collectiveExpansion`, from
   `NonMarkovianLimit.isLocallyBounded_collective_limitW`).
2. **Squared collective and pair-coupling bounds**:
   * `TwirledHamiltonian.isLocalStochastic_faultLaw_of_collectiveHamiltonian`: for `m`-body
     couplings with total strength `≤ q ^ m` per location (`0 ≤ q ≤ 1`), the twirled run has local
     stochastic fault sets with squared rate `q ^ 2`.
   * `TwirledHamiltonian.isLocalStochastic_faultLaw_of_pairHamiltonian`: for pair couplings
     (`m = 2`) with row-sum strength `≤ R ≤ 1` per location, choosing `q = √R` yields local
     stochastic fault sets with **linear rate `R`** (squaring AKP's amplitude `√R` into the
     probability `R`).
3. **Power-law AKP continuous-time Hamiltonian thresholds (`α > D`)**:
   * `TwirledHamiltonian.sum_pair_strength_le`: for a `D`-dimensional qubit geometry with
     `#{y | d x y = r} ≤ c * r ^ (D - 1)`, `α > D`, pair strengths `≤ λ₀ * d(x, y)^(-α)`
     (`≤ λ₀` on the diagonal), and at most `N` qubits per location, the total coupling strength
     touching any location is at most `2 * N * λ₀ * (1 + c * ∑' r, r ^ (D - 1 - α))` (combining
     `PowerLawThreshold.sum_str_le` with `PowerLawThreshold.sum_pairSupp_le`).
   * `TwirledHamiltonian.isLocalStochastic_faultLaw_of_powerLawHamiltonian`: when this bound `R`
     is at most `1`, the twirled fault law is local stochastic with rate `R` linear in `λ₀`.
   * `TwirledHamiltonian.steane_twirledRun_statDist_le_of_powerLawHamiltonian` and
     `TwirledHamiltonian.agp_twirledRun_statDist_le_of_powerLawHamiltonian`: end-to-end Steane
     Clifford (`R ≤ 1 / 327645`) and AGP CSS (`R ≤ 1 / 38923`) tower thresholds directly on the
     raw lab-frame continuous-time power-law Hamiltonian evolution (`labTwirledRunOp`).

Together with the R5 counterexamples `sharedBath_twirled_faultProb` and
`commonMode_twirled_prob_ge` in `FT/Hamiltonian/Twirl/Mixture.lean`, this formalizes both the
positive squared-AKP threshold and the finite-dimensional obstructions to weakening `α > D` to
`α > D / 2`.

Source: `docs/new-results/twirled-hamiltonian.tex`, Section 8 (R5);
D. Aharonov, A. Kitaev, J. Preskill, *Fault-tolerant quantum computation with long-range correlated
noise*, Phys. Rev. Lett. 96, 050504 (2006), `arXiv:quant-ph/0510231`;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.5.
-/

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator

namespace TwirledHamiltonian

open NonMarkovianModel NonMarkovianLimit

/-! ### Part 1: Single-step collective fault-path expansion -/

section Collective

variable {V n B : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] [Nonempty n]
  [Fintype B] [DecidableEq B]

/-- The single-step collective fault-path expansion for multi-location continuous-time couplings
`h a` supported on `supp a : Finset K`: the operator of fault set `Φ` sums
`limitW HS HB h (fun _ => supp) 1 F` over all sets `F` of supports with `⋃ F = Φ`. -/
noncomputable def collectiveExpansion {K : Type} [Fintype K] [DecidableEq K] {r : ℕ}
    (HS HB : ℝ → Matrix (n × B) (n × B) ℂ) (h : Fin (r + 1) → ℝ → Matrix (n × B) (n × B) ℂ)
    (supp : Fin (r + 1) → Finset K) (Φ : Finset K) : Matrix (n × B) (n × B) ℂ :=
  ∑ F : Finset (Finset K) with F.biUnion id = Φ, limitW HS HB h (fun _ => supp) 1 F

/-- Summing `collectiveExpansion` over all fault sets `Φ` recovers the single-step time-ordered
exponential. -/
theorem sum_collectiveExpansion {K : Type} [Fintype K] [DecidableEq K] {r : ℕ}
    (HS HB : ℝ → Matrix (n × B) (n × B) ℂ) (h : Fin (r + 1) → ℝ → Matrix (n × B) (n × B) ℂ)
    (supp : Fin (r + 1) → Finset K)
    (hcS : ContinuousOn HS (Set.Icc 0 1)) (hcB : ContinuousOn HB (Set.Icc 0 1))
    (hch : ∀ a, ContinuousOn (h a) (Set.Icc 0 1)) :
    ∑ Φ, collectiveExpansion HS HB h supp Φ =
      timeOrderedExp (fun s => HS s + HB s + ∑ a, h a s) 1 := by
  unfold collectiveExpansion
  rw [Finset.sum_fiberwise univ (fun F : Finset (Finset K) => F.biUnion id)
    (fun F => limitW HS HB h (fun _ => supp) 1 F)]
  exact sum_hamExpansion HS HB h supp hcS hcB hch

omit [Nonempty n] in
/-- The total single-step evolution `∑ Φ, collectiveExpansion ... Φ` is unitary (`Eᴴ * E = 1`). -/
theorem conjTranspose_mul_sum_collectiveExpansion {K : Type} [Fintype K] [DecidableEq K] {r : ℕ}
    (HS HB : ℝ → Matrix (n × B) (n × B) ℂ) (h : Fin (r + 1) → ℝ → Matrix (n × B) (n × B) ℂ)
    (supp : Fin (r + 1) → Finset K)
    (hHS : ∀ s ∈ Set.Ico (0 : ℝ) 1, IsSelfAdjoint (HS s))
    (hHB : ∀ s ∈ Set.Ico (0 : ℝ) 1, IsSelfAdjoint (HB s))
    (hh : ∀ a, ∀ s ∈ Set.Ico (0 : ℝ) 1, IsSelfAdjoint (h a s))
    (hcS : ContinuousOn HS (Set.Icc 0 1)) (hcB : ContinuousOn HB (Set.Icc 0 1))
    (hch : ∀ a, ContinuousOn (h a) (Set.Icc 0 1)) :
    (∑ Φ, collectiveExpansion HS HB h supp Φ)ᴴ * (∑ Φ, collectiveExpansion HS HB h supp Φ) = 1 := by
  have heq : ∑ Φ, collectiveExpansion HS HB h supp Φ =
      ∑ F : Finset (Finset K), hamExpansion HS HB h supp F := by
    unfold collectiveExpansion hamExpansion
    exact Finset.sum_fiberwise univ (fun F : Finset (Finset K) => F.biUnion id)
      (fun F => limitW HS HB h (fun _ => supp) 1 F)
  rw [heq]
  exact conjTranspose_mul_sum_hamExpansion HS HB h supp hHS hHB hh hcS hcB hch

omit [Nonempty n] in
/-- **Single-step collective Hamiltonian locality**: if `HS`, `HB`, and every coupling term `h a`
whose support does not contain `κ` act trivially at `κ` on `[0, 1]`, then
`collectiveExpansion HS HB h supp Φ` acts trivially at `κ` whenever `κ ∉ Φ`. -/
theorem actsTriviallyAt_collectiveExpansion (F : HermitianErrorBasis V n) {K : Type} [Fintype K]
    [DecidableEq K] (T : K → Finset V) {r : ℕ}
    (HS HB : ℝ → Matrix (n × B) (n × B) ℂ) (h : Fin (r + 1) → ℝ → Matrix (n × B) (n × B) ℂ)
    (supp : Fin (r + 1) → Finset K)
    (hcS : ContinuousOn HS (Set.Icc 0 1)) (hcB : ContinuousOn HB (Set.Icc 0 1))
    (hch : ∀ a, ContinuousOn (h a) (Set.Icc 0 1))
    {κ : K}
    (hS : ∀ s ∈ Set.Icc (0 : ℝ) 1, ActsTriviallyAt F T (HS s) κ)
    (hB : ∀ s ∈ Set.Icc (0 : ℝ) 1, ActsTriviallyAt F T (HB s) κ)
    (hsupp : ∀ a, κ ∉ supp a → ∀ s ∈ Set.Icc (0 : ℝ) 1, ActsTriviallyAt F T (h a s) κ)
    {Φ : Finset K} (hκΦ : κ ∉ Φ) :
    ActsTriviallyAt F T (collectiveExpansion HS HB h supp Φ) κ := by
  intro u hu
  unfold collectiveExpansion
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun Fset hFset => ?_
  have hU : Fset.biUnion id = Φ := (mem_filter.mp hFset).2
  refine (commute_limitW_one hcS hcB hch
    (fun s hs => hS s hs u hu)
    (fun s hs => hB s hs u hu)
    (fun a ha s hs => ?_)).eq
  have hκa : κ ∉ supp a := fun hmem =>
    hκΦ (hU ▸ mem_biUnion.mpr ⟨supp a, ha, hmem⟩)
  exact hsupp a hκa s hs u hu

omit [Nonempty n] in
/-- **Multi-step `IsLocalExpansion` for collective continuous-time Hamiltonians.** -/
theorem isLocalExpansion_collectiveExpansion (F : HermitianErrorBasis V n) {K : Type} [Fintype K]
    [DecidableEq K] (T : K → Finset V) {D : ℕ} (step : K → Fin D)
    {r : Fin D → ℕ}
    (HS HB : Fin D → ℝ → Matrix (n × B) (n × B) ℂ)
    (h : ∀ i : Fin D, Fin (r i + 1) → ℝ → Matrix (n × B) (n × B) ℂ)
    (supp : ∀ i : Fin D, Fin (r i + 1) → Finset K)
    (hcS : ∀ i, ContinuousOn (HS i) (Set.Icc 0 1))
    (hcB : ∀ i, ContinuousOn (HB i) (Set.Icc 0 1))
    (hch : ∀ i a, ContinuousOn (h i a) (Set.Icc 0 1))
    (hS : ∀ κ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ActsTriviallyAt F T (HS (step κ) s) κ)
    (hB : ∀ κ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ActsTriviallyAt F T (HB (step κ) s) κ)
    (hsupp : ∀ κ a, κ ∉ supp (step κ) a → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ActsTriviallyAt F T (h (step κ) a s) κ) :
    IsLocalExpansion F T step (fun i => collectiveExpansion (HS i) (HB i) (h i) (supp i)) :=
  fun κ _ hκΦ =>
    actsTriviallyAt_collectiveExpansion F T (HS (step κ)) (HB (step κ)) (h (step κ)) (supp (step κ))
      (hcS (step κ)) (hcB (step κ)) (hch (step κ)) (hS κ) (hB κ) (hsupp κ) hκΦ

/-- A continuous function on `[0, 1]` is stepwise continuous with one step. -/
theorem isStepwiseContinuous_one {α : Type*} [CStarAlgebra α]
    {f : ℝ → α} (hf : ContinuousOn f (Set.Icc 0 1)) :
    IsStepwiseContinuous f 1 := fun j hj => by
  have hj0 : j = 0 := by omega
  subst hj0
  exact ⟨f, hf, fun s _ => by simp⟩

/-- **Single-step `IsLocallyBounded` for collective continuous-time Hamiltonians**: if every
coupling term `h a` acts on at most `m > 0` locations, `‖h a s‖ ≤ η a` on `[0, 1]`, and the
total coupling strength touching any location is at most `q ^ m` (`0 ≤ q ≤ 1`), then
`collectiveExpansion` is locally bounded with uniform rate `q`. -/
theorem isLocallyBounded_collectiveExpansion {K : Type} [Fintype K] [DecidableEq K] {r : ℕ}
    (HS HB : ℝ → Matrix (n × B) (n × B) ℂ) (h : Fin (r + 1) → ℝ → Matrix (n × B) (n × B) ℂ)
    (supp : Fin (r + 1) → Finset K)
    (hHS : ∀ s, IsSelfAdjoint (HS s)) (hHB : ∀ s, IsSelfAdjoint (HB s))
    (hh : ∀ a s, IsSelfAdjoint (h a s))
    (hcS : ContinuousOn HS (Set.Icc 0 1)) (hcB : ContinuousOn HB (Set.Icc 0 1))
    (hch : ∀ a, ContinuousOn (h a) (Set.Icc 0 1))
    {η : Fin (r + 1) → ℝ} (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖h a s‖ ≤ η a)
    {m : ℕ} (hm0 : 0 < m) (hm : ∀ a, #(supp a) ≤ m)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hR : ∀ κ, ∑ a : Fin (r + 1) with κ ∈ supp a, η a ≤ q ^ m) :
    IsLocallyBounded (collectiveExpansion HS HB h supp) (fun _ => q) := by
  intro S
  rcases isEmpty_or_nonempty B with hB | hB
  · have hz : ∑ Ω with S ⊆ Ω, collectiveExpansion HS HB h supp Ω = 0 := Subsingleton.elim _ _
    rw [hz, norm_zero]
    exact prod_nonneg fun _ _ => hq0
  have : Nontrivial (Matrix (n × B) (n × B) ℂ) := inferInstance
  refine isLocallyBounded_collective_limitW (HS := HS) (HB := HB) (h := h) (ev := fun _ => supp)
    (D := 1) le_rfl hHS hHB hh (isStepwiseContinuous_one hcS) (isStepwiseContinuous_one hcB)
    (fun a => isStepwiseContinuous_one (hch a))
    (η := fun _ => η)
    (fun j hj a x hx => by
      have hj0 : j = 0 := by omega
      subst hj0
      simpa using hη a x (Set.Ico_subset_Icc_self hx))
    hm0 (fun _ _ a => hm a) hq0 hq1 (fun κ => ?_) S
  have hsum : ∑ p ∈ range 1 ×ˢ (univ : Finset (Fin (r + 1))) with κ ∈ supp p.2, η p.2 =
      ∑ a : Fin (r + 1) with κ ∈ supp a, η a := by
    refine Finset.sum_nbij (fun p => p.2) (fun p hp => ?_) (fun p₁ h₁ p₂ h₂ h => ?_)
      (fun a ha => ?_) (fun _ _ => rfl)
    · rw [Finset.mem_filter] at hp ⊢
      exact ⟨mem_univ _, hp.2⟩
    · rw [mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h₁ h₂
      exact Prod.ext (by omega) h
    · rw [mem_coe, Finset.mem_filter] at ha
      exact ⟨(0, a), by simp [ha.2], rfl⟩
  rw [hsum]
  exact hR κ

end Collective

/-! ### Part 2: Squared collective and pair-coupling twirled theorems -/

section CollectiveTwirled

variable {V n B : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] [Nonempty n]
  [Fintype B] [DecidableEq B]

/-- **Twirled collective continuous-time Hamiltonians (`m`-body couplings)**: if every coupling
term acts on at most `m > 0` locations and the total coupling strength touching any location at
each step is at most `q ^ m` (`0 ≤ q ≤ 1`), then the twirled fault sets are local stochastic with
squared rate `q ^ 2`. -/
theorem isLocalStochastic_faultLaw_of_collectiveHamiltonian (F : HermitianErrorBasis V n)
    {K : Type} [Fintype K] [DecidableEq K] (T : K → Finset V) {D : ℕ} (step : K → Fin D)
    {r : Fin D → ℕ}
    (HS HB : Fin D → ℝ → Matrix (n × B) (n × B) ℂ)
    (h : ∀ i : Fin D, Fin (r i + 1) → ℝ → Matrix (n × B) (n × B) ℂ)
    (supp : ∀ i : Fin D, Fin (r i + 1) → Finset K)
    (ψ : B → ℂ) (hψ : vecNormSq ψ = 1)
    (hHS : ∀ i s, IsSelfAdjoint (HS i s)) (hHB : ∀ i s, IsSelfAdjoint (HB i s))
    (hh : ∀ i a s, IsSelfAdjoint (h i a s))
    (hcS : ∀ i, ContinuousOn (HS i) (Set.Icc 0 1))
    (hcB : ∀ i, ContinuousOn (HB i) (Set.Icc 0 1))
    (hch : ∀ i a, ContinuousOn (h i a) (Set.Icc 0 1))
    (hS : ∀ κ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ActsTriviallyAt F T (HS (step κ) s) κ)
    (hB : ∀ κ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ActsTriviallyAt F T (HB (step κ) s) κ)
    (hsupp : ∀ κ a, κ ∉ supp (step κ) a → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ActsTriviallyAt F T (h (step κ) a s) κ)
    {η : ∀ i : Fin D, Fin (r i + 1) → ℝ}
    (hη : ∀ i a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖h i a s‖ ≤ η i a)
    {m : ℕ} (hm0 : 0 < m) (hm : ∀ i a, #(supp i a) ≤ m)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hR : ∀ i κ, ∑ a : Fin (r i + 1) with κ ∈ supp i a, η i a ≤ q ^ m) :
    IsLocalStochastic
      (faultLaw F T step (fun i => collectiveExpansion (HS i) (HB i) (h i) (supp i)) ψ)
      (fun _ => q ^ 2) :=
  isLocalStochastic_faultLaw F T step
    (fun i => collectiveExpansion (HS i) (HB i) (h i) (supp i)) ψ
    (isLocalExpansion_collectiveExpansion F T step HS HB h supp hcS hcB hch hS hB hsupp)
    (fun i => isLocallyBounded_collectiveExpansion (HS i) (HB i) (h i) (supp i)
      (hHS i) (hHB i) (hh i) (hcS i) (hcB i) (hch i) (hη i) hm0 (hm i) hq0 hq1 (hR i))
    (fun i => conjTranspose_mul_sum_collectiveExpansion (HS i) (HB i) (h i) (supp i)
      (fun s _ => hHS i s) (fun s _ => hHB i s) (fun a s _ => hh i a s)
      (hcS i) (hcB i) (hch i))
    hψ

/-- **Twirled pair-coupled continuous-time Hamiltonians (R5 squared AKP rate)**: if every coupling
term touches at most `2` locations and the total coupling strength touching any location at each
step is at most `R` (`0 ≤ R ≤ 1`), then the twirled fault sets are local stochastic with **linear
rate `R`** (squaring AKP's amplitude `√R` into the probability `R`). -/
theorem isLocalStochastic_faultLaw_of_pairHamiltonian (F : HermitianErrorBasis V n)
    {K : Type} [Fintype K] [DecidableEq K] (T : K → Finset V) {D : ℕ} (step : K → Fin D)
    {r : Fin D → ℕ}
    (HS HB : Fin D → ℝ → Matrix (n × B) (n × B) ℂ)
    (h : ∀ i : Fin D, Fin (r i + 1) → ℝ → Matrix (n × B) (n × B) ℂ)
    (supp : ∀ i : Fin D, Fin (r i + 1) → Finset K)
    (ψ : B → ℂ) (hψ : vecNormSq ψ = 1)
    (hHS : ∀ i s, IsSelfAdjoint (HS i s)) (hHB : ∀ i s, IsSelfAdjoint (HB i s))
    (hh : ∀ i a s, IsSelfAdjoint (h i a s))
    (hcS : ∀ i, ContinuousOn (HS i) (Set.Icc 0 1))
    (hcB : ∀ i, ContinuousOn (HB i) (Set.Icc 0 1))
    (hch : ∀ i a, ContinuousOn (h i a) (Set.Icc 0 1))
    (hS : ∀ κ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ActsTriviallyAt F T (HS (step κ) s) κ)
    (hB : ∀ κ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ActsTriviallyAt F T (HB (step κ) s) κ)
    (hsupp : ∀ κ a, κ ∉ supp (step κ) a → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ActsTriviallyAt F T (h (step κ) a s) κ)
    {η : ∀ i : Fin D, Fin (r i + 1) → ℝ}
    (hη : ∀ i a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖h i a s‖ ≤ η i a)
    (hpair : ∀ i a, #(supp i a) ≤ 2)
    {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1)
    (hR : ∀ i κ, ∑ a : Fin (r i + 1) with κ ∈ supp i a, η i a ≤ R) :
    IsLocalStochastic
      (faultLaw F T step (fun i => collectiveExpansion (HS i) (HB i) (h i) (supp i)) ψ)
      (fun _ => R) := by
  have hsq : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR0
  have hq1 : Real.sqrt R ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hR1
  simpa only [hsq] using
    isLocalStochastic_faultLaw_of_collectiveHamiltonian F T step HS HB h supp ψ hψ
      hHS hHB hh hcS hcB hch hS hB hsupp hη (m := 2) (by decide) hpair
      (Real.sqrt_nonneg R) hq1 (fun i κ => by simpa only [hsq] using hR i κ)

end CollectiveTwirled

/-! ### Part 3: Explicit `D`-dimensional power-law (AKP) continuous-time Hamiltonians (`α > D`) -/

section PowerLaw

variable {V n B : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] [Nonempty n]
  [Fintype B] [DecidableEq B]

/-- The row-sum coupling bound for a single step of pair couplings on a `D`-dimensional qubit
geometry (`α > D`): if at most `N` qubits share a location, pair couplings are injective in
`(x a, y a)`, and `str x y ≤ λ₀ * d(x, y)^(-α)` (`str x x ≤ λ₀`), then the total coupling strength
touching any location is at most `2 * N * λ₀ * (1 + c * ∑' r, r ^ (D - 1 - α))`. -/
theorem sum_pair_strength_le {Q K : Type} [Fintype Q] [DecidableEq K] {r : ℕ}
    (d : Q → Q → ℕ) (hd : ∀ x y, x ≠ y → 1 ≤ d x y)
    {c lam₀ α Ddim : ℝ} (hD : Ddim < α) (hc : 0 ≤ c) (hlam₀ : 0 ≤ lam₀)
    (hcount : ∀ x (r : ℕ), 1 ≤ r →
      (#(univ.filter fun y => d x y = r) : ℝ) ≤ c * (r : ℝ) ^ (Ddim - 1))
    (str : Q → Q → ℝ) (hstr0 : ∀ x y, 0 ≤ str x y)
    (hstr : ∀ x y, x ≠ y → str x y ≤ lam₀ * (d x y : ℝ) ^ (-α))
    (hstrT : ∀ x y, x ≠ y → str y x ≤ lam₀ * (d x y : ℝ) ^ (-α))
    (hself : ∀ x, str x x ≤ lam₀)
    (qloc : Q → K) {N : ℕ} (hN : ∀ κ, #(univ.filter fun q : Q => qloc q = κ) ≤ N)
    (x y : Fin (r + 1) → Q) (hinj : Function.Injective fun a => (x a, y a)) (κ : K) :
    ∑ a : Fin (r + 1) with κ ∈ ({qloc (x a), qloc (y a)} : Finset K), str (x a) (y a) ≤
      2 * (N : ℝ) * (lam₀ * (1 + c * ∑' r : ℕ, (r : ℝ) ^ (Ddim - 1 - α))) := by
  classical
  set Λ : ℝ := lam₀ * (1 + c * ∑' r : ℕ, (r : ℝ) ^ (Ddim - 1 - α)) with hΛdef
  have hrow : ∀ u : Q, ∑ v : Q, str u v ≤ Λ :=
    PowerLawThreshold.sum_str_le d hd hD hc hlam₀ hcount str hstr hself
  have hcol : ∀ v : Q, ∑ u : Q, str u v ≤ Λ :=
    PowerLawThreshold.sum_str_le d hd hD hc hlam₀ hcount (fun v u => str u v) hstrT hself
  have hΛ0 : 0 ≤ Λ := (sum_nonneg fun v _ => hstr0 (x 0) v).trans (hrow (x 0))
  have h1 := PowerLawThreshold.sum_pairSupp_le (J := Fin (r + 1)) (Q := Q) (Loc := K)
    (fun q _ => qloc q) (fun _ => 0) x y
    (fun a b hab => hinj (Prod.ext (congrArg (fun p : (ℕ × Q) × Q => p.1.2) hab)
      (congrArg (fun p : (ℕ × Q) × Q => p.2) hab)))
    (T := 1) (fun _ => Nat.zero_lt_one) (N := N)
    (fun l => by
      have hcard : #((range 1 ×ˢ (univ : Finset Q)).filter fun tq : ℕ × Q => qloc tq.2 = l) =
          #(univ.filter fun q : Q => qloc q = l) := by
        refine Finset.card_nbij (fun p => p.2) (fun p hp => ?_) (fun p₁ h₁ p₂ h₂ h => ?_)
          (fun q hq => ?_)
        · rw [mem_coe, Finset.mem_filter] at hp ⊢
          exact ⟨mem_univ _, hp.2⟩
        · rw [mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h₁ h₂
          exact Prod.ext (by omega) h
        · rw [mem_coe, Finset.mem_filter] at hq
          exact ⟨(0, q), by simp [hq.2], rfl⟩
      rw [hcard]
      exact hN l)
    (fun a => str (x a) (y a)) (κ := 1) zero_le_one str hstr0
    (fun a => by rw [one_mul]) (fun a => hstr0 _ _) hΛ0 hrow hcol κ
  have h1' : ∑ a : Fin (r + 1) with κ ∈ PowerLawThreshold.pairSupp (fun q _ => qloc q) (fun _ => 0)
      x y a, str (x a) (y a) ≤ 2 * (N : ℝ) * Λ := by
    simpa only [mul_one] using h1
  exact (le_of_eq (sum_congr (by ext a; simp [PowerLawThreshold.pairSupp]) fun _ _ => rfl)).trans
    h1'

/-- **R5 power-law continuous-time Hamiltonian theorem (`α > D`)**: on a `D`-dimensional qubit
geometry with `α > D`, pair couplings `h i a` between qubits `(x i a, y i a)` satisfying
`‖h i a s‖ ≤ str (x i a) (y i a)` with `str x y ≤ λ₀ * d(x, y)^(-α)` (`str x x ≤ λ₀`), and at most
`N` qubits per location, let `R = 2 N λ₀ (1 + c ∑' r, r ^ (D - 1 - α))`. Whenever `R ≤ 1`, the
twirled fault law is local stochastic with **linear rate `R`** (squaring AKP's amplitude `√R` into
the probability `R`). -/
theorem isLocalStochastic_faultLaw_of_powerLawHamiltonian (F : HermitianErrorBasis V n)
    {Q K : Type} [Fintype Q] [Fintype K] [DecidableEq K]
    (T : K → Finset V) {D : ℕ} (step : K → Fin D)
    (d : Q → Q → ℕ) (hd : ∀ x y, x ≠ y → 1 ≤ d x y)
    {c lam₀ α Ddim : ℝ} (hD : Ddim < α) (hc : 0 ≤ c) (hlam₀ : 0 ≤ lam₀)
    (hcount : ∀ x (r : ℕ), 1 ≤ r →
      (#(univ.filter fun y => d x y = r) : ℝ) ≤ c * (r : ℝ) ^ (Ddim - 1))
    (str : Q → Q → ℝ) (hstr0 : ∀ x y, 0 ≤ str x y)
    (hstr : ∀ x y, x ≠ y → str x y ≤ lam₀ * (d x y : ℝ) ^ (-α))
    (hstrT : ∀ x y, x ≠ y → str y x ≤ lam₀ * (d x y : ℝ) ^ (-α))
    (hself : ∀ x, str x x ≤ lam₀)
    (qloc : Fin D → Q → K) {N : ℕ} (hN : ∀ i κ, #(univ.filter fun q : Q => qloc i q = κ) ≤ N)
    {r : Fin D → ℕ}
    (x y : ∀ i : Fin D, Fin (r i + 1) → Q)
    (hinj : ∀ i, Function.Injective fun a => (x i a, y i a))
    (HS HB : Fin D → ℝ → Matrix (n × B) (n × B) ℂ)
    (h : ∀ i : Fin D, Fin (r i + 1) → ℝ → Matrix (n × B) (n × B) ℂ)
    (ψ : B → ℂ) (hψ : vecNormSq ψ = 1)
    (hHS : ∀ i s, IsSelfAdjoint (HS i s)) (hHB : ∀ i s, IsSelfAdjoint (HB i s))
    (hh : ∀ i a s, IsSelfAdjoint (h i a s))
    (hcS : ∀ i, ContinuousOn (HS i) (Set.Icc 0 1))
    (hcB : ∀ i, ContinuousOn (HB i) (Set.Icc 0 1))
    (hch : ∀ i a, ContinuousOn (h i a) (Set.Icc 0 1))
    (hS : ∀ κ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ActsTriviallyAt F T (HS (step κ) s) κ)
    (hB : ∀ κ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ActsTriviallyAt F T (HB (step κ) s) κ)
    (hsupp : ∀ κ a, κ ∉ ({qloc (step κ) (x (step κ) a), qloc (step κ) (y (step κ) a)} : Finset K) →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ActsTriviallyAt F T (h (step κ) a s) κ)
    (hη : ∀ i a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖h i a s‖ ≤ str (x i a) (y i a))
    (hR1 : 2 * (N : ℝ) * (lam₀ * (1 + c * ∑' r : ℕ, (r : ℝ) ^ (Ddim - 1 - α))) ≤ 1) :
    IsLocalStochastic
      (faultLaw F T step
        (fun i => collectiveExpansion (HS i) (HB i) (h i)
          (fun a => {qloc i (x i a), qloc i (y i a)})) ψ)
      (fun _ => 2 * (N : ℝ) * (lam₀ * (1 + c * ∑' r : ℕ, (r : ℝ) ^ (Ddim - 1 - α)))) := by
  have hR0 : 0 ≤ 2 * (N : ℝ) * (lam₀ * (1 + c * ∑' r : ℕ, (r : ℝ) ^ (Ddim - 1 - α))) := by
    have hts : 0 ≤ ∑' r : ℕ, (r : ℝ) ^ (Ddim - 1 - α) :=
      tsum_nonneg fun r => Real.rpow_nonneg (Nat.cast_nonneg r) _
    positivity
  exact isLocalStochastic_faultLaw_of_pairHamiltonian F T step HS HB h
    (fun i a => {qloc i (x i a), qloc i (y i a)}) ψ hψ hHS hHB hh hcS hcB hch hS hB hsupp hη
    (fun _ _ => card_le_two) hR0 hR1
    (fun i κ => sum_pair_strength_le d hd hD hc hlam₀ hcount str hstr0 hstr hstrT hself
      (qloc i) (hN i) (x i) (y i) (hinj i) κ)

/-- **End-to-end Steane Clifford tower threshold on raw lab-frame continuous-time power-law
Hamiltonians (`α > D`)**: for pair couplings with row-sum strength
`R = 2 N λ₀ (1 + c ∑' r, r ^ (D - 1 - α)) ≤ p_th = 1 / 327645`, the Born-rule outcome distribution
of `labTwirledRunOp` is within `|C.L| * p_th * (R / p_th) ^ (2 ^ l)` of the ideal one. The
threshold condition on `λ₀` is linear in `p_th`, squaring the untwirled AKP amplitude threshold. -/
theorem steane_twirledRun_statDist_le_of_powerLawHamiltonian
    {Out Q : Type} [Fintype Out] [DecidableEq Out] [Fintype Q]
    (F : HermitianErrorBasis V n)
    (C : STower.Circuit Out) (hC : HTower.PrepFirstH C.gates ∅ C.prog) (l : ℕ)
    (T : (STower.towerS C l).L → Finset V) {D : ℕ} (step : (STower.towerS C l).L → Fin D)
    (d : Q → Q → ℕ) (hd : ∀ x y, x ≠ y → 1 ≤ d x y)
    {c lam₀ α Ddim : ℝ} (hD : Ddim < α) (hc : 0 ≤ c) (hlam₀ : 0 ≤ lam₀)
    (hcount : ∀ x (r : ℕ), 1 ≤ r →
      (#(univ.filter fun y => d x y = r) : ℝ) ≤ c * (r : ℝ) ^ (Ddim - 1))
    (str : Q → Q → ℝ) (hstr0 : ∀ x y, 0 ≤ str x y)
    (hstr : ∀ x y, x ≠ y → str x y ≤ lam₀ * (d x y : ℝ) ^ (-α))
    (hstrT : ∀ x y, x ≠ y → str y x ≤ lam₀ * (d x y : ℝ) ^ (-α))
    (hself : ∀ x, str x x ≤ lam₀)
    (qloc : Fin D → Q → (STower.towerS C l).L)
    {N : ℕ} (hN : ∀ i κ, #(univ.filter fun q : Q => qloc i q = κ) ≤ N)
    {r : Fin D → ℕ}
    (x y : ∀ i : Fin D, Fin (r i + 1) → Q)
    (hinj : ∀ i, Function.Injective fun a => (x i a, y i a))
    (HS : Fin D → ℝ → Matrix n n ℂ) (HB : Fin D → ℝ → Matrix B B ℂ)
    (hSB : ∀ i : Fin D, Fin (r i + 1) → ℝ → Matrix (n × B) (n × B) ℂ)
    (ρS : Matrix n n ℂ) (M : Out → Matrix n n ℂ) (ψ : B → ℂ)
    (fault : (Fin D → V) → (STower.towerS C l).L → CSSTower.Fault)
    (hborn : ∀ σ x,
      (M x * (pathSysOp F D (fun i => timeOrderedExp (HS i) 1) σ * ρS *
        (pathSysOp F D (fun i => timeOrderedExp (HS i) 1) σ)ᴴ)).trace.re =
      (STower.towerS C l).bornLaw (fault σ) x)
    (hfault : ∀ σ L, fault σ L ≠ 0 → L ∈ faultSet F T step σ)
    (hHS : ∀ i s, IsSelfAdjoint (HS i s)) (hHB : ∀ i s, IsSelfAdjoint (HB i s))
    (hh : ∀ i a s, IsSelfAdjoint (hSB i a s))
    (hcS : ∀ i, ContinuousOn (HS i) (Set.Icc 0 1))
    (hcB : ∀ i, ContinuousOn (HB i) (Set.Icc 0 1))
    (hch : ∀ i a, ContinuousOn (hSB i a) (Set.Icc 0 1))
    (hcomm : ∀ κ a,
      κ ∉ ({qloc (step κ) (x (step κ) a), qloc (step κ) (y (step κ) a)} :
        Finset (STower.towerS C l).L) →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ T κ,
      ((dysonExp (HS (step κ)) s * F.op u * (dysonExp (HS (step κ)) s)ᴴ) ⊗ₖ
          (1 : Matrix B B ℂ)) * hSB (step κ) a s =
        hSB (step κ) a s *
          ((dysonExp (HS (step κ)) s * F.op u * (dysonExp (HS (step κ)) s)ᴴ) ⊗ₖ
            (1 : Matrix B B ℂ)))
    (hη : ∀ i a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖hSB i a s‖ ≤ str (x i a) (y i a))
    (hRth : 2 * (N : ℝ) * (lam₀ * (1 + c * ∑' r : ℕ, (r : ℝ) ^ (Ddim - 1 - α))) ≤
      CSSTower.towerThreshold)
    (hψ : vecNormSq ψ = 1) :
    statDist
        (fun out => ((Fintype.card V : ℝ) ^ D)⁻¹ *
          ∑ u : Fin D → V,
            (((M out ⊗ₖ (1 : Matrix B B ℂ)) *
              (labTwirledRunOp F D (fun i => timeOrderedExp (HS i) 1)
                (fun i => timeOrderedExp
                  (fun s => (HS i s ⊗ₖ (1 : Matrix B B ℂ)) + ((1 : Matrix n n ℂ) ⊗ₖ HB i s) +
                    ∑ a, hSB i a s) 1) u *
                (ρS ⊗ₖ Matrix.vecMulVec ψ (star ψ)) *
                (labTwirledRunOp F D (fun i => timeOrderedExp (HS i) 1)
                  (fun i => timeOrderedExp
                    (fun s => (HS i s ⊗ₖ (1 : Matrix B B ℂ)) + ((1 : Matrix n n ℂ) ⊗ₖ HB i s) +
                      ∑ a, hSB i a s) 1) u)ᴴ)).trace).re)
        (C.bornLaw 0) ≤
      Fintype.card C.L *
        (CSSTower.towerThreshold *
          ((2 * (N : ℝ) * (lam₀ * (1 + c * ∑' r : ℕ, (r : ℝ) ^ (Ddim - 1 - α)))) /
            CSSTower.towerThreshold) ^ (2 ^ l)) := by
  set R : ℝ := 2 * (N : ℝ) * (lam₀ * (1 + c * ∑' r : ℕ, (r : ℝ) ^ (Ddim - 1 - α))) with hRdef
  have hR0 : 0 ≤ R := by
    have hts : 0 ≤ ∑' r : ℕ, (r : ℝ) ^ (Ddim - 1 - α) :=
      tsum_nonneg fun r => Real.rpow_nonneg (Nat.cast_nonneg r) _
    positivity
  have hR1 : R ≤ 1 := hRth.trans (by rw [CSSTower.towerThreshold_eq]; norm_num)
  have hsq : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR0
  have hq1 : Real.sqrt R ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hR1
  have : Nontrivial (Matrix n n ℂ) := inferInstance
  let HB' : Fin D → ℝ → Matrix (n × B) (n × B) ℂ := fun i s => (1 : Matrix n n ℂ) ⊗ₖ HB i s
  have hHB'sa : ∀ i s, IsSelfAdjoint (HB' i s) := fun i s => by
    change ((1 : Matrix n n ℂ) ⊗ₖ HB i s)ᴴ = (1 : Matrix n n ℂ) ⊗ₖ HB i s
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    exact congrArg ((1 : Matrix n n ℂ) ⊗ₖ ·) (hHB i s)
  have hHB'c : ∀ i, ContinuousOn (HB' i) (Set.Icc 0 1) := fun i => by
    let L : Matrix B B ℂ →ₗ[ℂ] Matrix (n × B) (n × B) ℂ :=
      { toFun := fun X => (1 : Matrix n n ℂ) ⊗ₖ X
        map_add' := fun X Y => Matrix.kronecker_add _ _ _
        map_smul' := fun c X => Matrix.kronecker_smul _ _ _ }
    exact (LinearMap.continuous_of_finiteDimensional L).comp_continuousOn (hcB i)
  let W : Fin D → Finset (STower.towerS C l).L → Matrix (n × B) (n × B) ℂ :=
    fun i => collectiveExpansion 0 (HB' i) (fun a => interTerm (HS i) (hSB i a))
      (fun a => {qloc i (x i a), qloc i (y i a)})
  have hG : ∀ i, (timeOrderedExp (HS i) 1)ᴴ * timeOrderedExp (HS i) 1 = 1 := fun i => by
    have hmem := timeOrderedExp_mem_unitary zero_le_one (hcS i) (fun s _ => hHS i s)
    simpa only [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hmem
  have hfac : ∀ i,
      timeOrderedExp
        (fun s => (HS i s ⊗ₖ (1 : Matrix B B ℂ)) + ((1 : Matrix n n ℂ) ⊗ₖ HB i s) +
          ∑ a, hSB i a s) 1 =
      (timeOrderedExp (HS i) 1 ⊗ₖ (1 : Matrix B B ℂ)) * ∑ Φ, W i Φ := fun i => by
    have h1 := labEvol_eq_ideal_mul_error (HS i) (HB i) (hSB i)
      (fun a => qloc i (x i a)) (fun s _ => hHS i s) (hcS i) (hcB i) (hch i)
    rw [h1]
    congr 1
    rw [sum_hamExpansion 0 (HB' i) (fun a => interTerm (HS i) (hSB i a))
      (fun a => qloc i (x i a)) continuousOn_const (hHB'c i)
      (fun a => continuousOn_interTerm (hcS i) (hch i a)),
      sum_collectiveExpansion 0 (HB' i) (fun a => interTerm (HS i) (hSB i a))
      (fun a => {qloc i (x i a), qloc i (y i a)}) continuousOn_const (hHB'c i)
      (fun a => continuousOn_interTerm (hcS i) (hch i a))]
  have heq :
      (fun out => ((Fintype.card V : ℝ) ^ D)⁻¹ *
        ∑ u : Fin D → V,
          (((M out ⊗ₖ (1 : Matrix B B ℂ)) *
            (labTwirledRunOp F D (fun i => timeOrderedExp (HS i) 1)
              (fun i => timeOrderedExp
                (fun s => (HS i s ⊗ₖ (1 : Matrix B B ℂ)) + ((1 : Matrix n n ℂ) ⊗ₖ HB i s) +
                  ∑ a, hSB i a s) 1) u *
              (ρS ⊗ₖ Matrix.vecMulVec ψ (star ψ)) *
              (labTwirledRunOp F D (fun i => timeOrderedExp (HS i) 1)
                (fun i => timeOrderedExp
                  (fun s => (HS i s ⊗ₖ (1 : Matrix B B ℂ)) + ((1 : Matrix n n ℂ) ⊗ₖ HB i s) +
                    ∑ a, hSB i a s) 1) u)ᴴ)).trace).re) =
      fun out => ∑ σ, pathWeight F W ψ σ * (STower.towerS C l).bornLaw (fault σ) out := by
    funext out
    simp_rw [labTwirledRunOp_eq_twirledRunOp F D _ _ _ hG hfac]
    rw [twirledRun_bornProb_re_eq]
    exact sum_congr rfl fun σ _ => by rw [hborn]
  rw [heq]
  exact steane_statDist_le F C hC l T step W ψ fault hfault
    (isLocalExpansion_collectiveExpansion F T step 0 HB'
      (fun i a => interTerm (HS i) (hSB i a))
      (fun i a => {qloc i (x i a), qloc i (y i a)})
      (fun _ => continuousOn_const) hHB'c
      (fun i a => continuousOn_interTerm (hcS i) (hch i a))
      (fun _ _ _ _ => by simp)
      (fun κ s _ => actsTriviallyAt_one_kronecker F T (HB (step κ) s) κ)
      (fun κ a hnot s hs =>
        actsTriviallyAt_interTerm_of_conj F T (fun t _ => hHS (step κ) t) (hcS (step κ)) hs
          (hcomm κ a hnot s hs)))
    (fun i => isLocallyBounded_collectiveExpansion 0 (HB' i)
      (fun a => interTerm (HS i) (hSB i a))
      (fun a => {qloc i (x i a), qloc i (y i a)})
      (fun _ => IsSelfAdjoint.zero _) (hHB'sa i)
      (fun a s => isSelfAdjoint_interTerm (HS i) (hh i a) s)
      continuousOn_const (hHB'c i) (fun a => continuousOn_interTerm (hcS i) (hch i a))
      (fun a s hs => (norm_interTerm_le (fun t _ => hHS i t) (hcS i) hs).trans (hη i a s hs))
      (m := 2) (by decide) (fun _ => card_le_two) (Real.sqrt_nonneg R) hq1
      (fun κ => by
        rw [hsq]
        exact sum_pair_strength_le d hd hD hc hlam₀ hcount str hstr0 hstr hstrT hself
          (qloc i) (hN i) (x i) (y i) (hinj i) κ))
    (fun i => conjTranspose_mul_sum_collectiveExpansion 0 (HB' i)
      (fun a => interTerm (HS i) (hSB i a))
      (fun a => {qloc i (x i a), qloc i (y i a)})
      (fun _ _ => IsSelfAdjoint.zero _) (fun s _ => hHB'sa i s)
      (fun a s _ => isSelfAdjoint_interTerm (HS i) (hh i a) s)
      continuousOn_const (hHB'c i) (fun a => continuousOn_interTerm (hcS i) (hch i a)))
    hψ hR0 hRth (fun _ => le_of_eq hsq)

/-- **End-to-end AGP CSS tower threshold on raw lab-frame continuous-time power-law Hamiltonians
(`α > D`)**: for `R = 2 N λ₀ (1 + c ∑' r, r ^ (D - 1 - α)) ≤ 1 / 38923`, the Born-rule outcome
distribution of `labTwirledRunOp` is within `|C.L| * ((38923 * R) ^ (2 ^ k) / 38923)` of the ideal
one. -/
theorem agp_twirledRun_statDist_le_of_powerLawHamiltonian
    {Out Q : Type} [Fintype Out] [DecidableEq Out] [Fintype Q]
    (F : HermitianErrorBasis V n)
    (C : CSSTower.Circuit Out) (hC : AGP.Reset ∅ C.prog) (k : ℕ)
    (T : (AGP.tower (AGP.ofCircuit C) k).L → Finset V)
    {D : ℕ} (step : (AGP.tower (AGP.ofCircuit C) k).L → Fin D)
    (d : Q → Q → ℕ) (hd : ∀ x y, x ≠ y → 1 ≤ d x y)
    {c lam₀ α Ddim : ℝ} (hD : Ddim < α) (hc : 0 ≤ c) (hlam₀ : 0 ≤ lam₀)
    (hcount : ∀ x (r : ℕ), 1 ≤ r →
      (#(univ.filter fun y => d x y = r) : ℝ) ≤ c * (r : ℝ) ^ (Ddim - 1))
    (str : Q → Q → ℝ) (hstr0 : ∀ x y, 0 ≤ str x y)
    (hstr : ∀ x y, x ≠ y → str x y ≤ lam₀ * (d x y : ℝ) ^ (-α))
    (hstrT : ∀ x y, x ≠ y → str y x ≤ lam₀ * (d x y : ℝ) ^ (-α))
    (hself : ∀ x, str x x ≤ lam₀)
    (qloc : Fin D → Q → (AGP.tower (AGP.ofCircuit C) k).L)
    {N : ℕ} (hN : ∀ i κ, #(univ.filter fun q : Q => qloc i q = κ) ≤ N)
    {r : Fin D → ℕ}
    (x y : ∀ i : Fin D, Fin (r i + 1) → Q)
    (hinj : ∀ i, Function.Injective fun a => (x i a, y i a))
    (HS : Fin D → ℝ → Matrix n n ℂ) (HB : Fin D → ℝ → Matrix B B ℂ)
    (hSB : ∀ i : Fin D, Fin (r i + 1) → ℝ → Matrix (n × B) (n × B) ℂ)
    (ρS : Matrix n n ℂ) (M : Out → Matrix n n ℂ) (ψ : B → ℂ)
    (fault : (Fin D → V) → (AGP.tower (AGP.ofCircuit C) k).L → CSSTower.Fault)
    (hborn : ∀ σ x,
      (M x * (pathSysOp F D (fun i => timeOrderedExp (HS i) 1) σ * ρS *
        (pathSysOp F D (fun i => timeOrderedExp (HS i) 1) σ)ᴴ)).trace.re =
      CSSTower.lawOf ((AGP.tower (AGP.ofCircuit C) k).outcome (fault σ)) x)
    (hfault : ∀ σ L, fault σ L ≠ 0 → L ∈ faultSet F T step σ)
    (hHS : ∀ i s, IsSelfAdjoint (HS i s)) (hHB : ∀ i s, IsSelfAdjoint (HB i s))
    (hh : ∀ i a s, IsSelfAdjoint (hSB i a s))
    (hcS : ∀ i, ContinuousOn (HS i) (Set.Icc 0 1))
    (hcB : ∀ i, ContinuousOn (HB i) (Set.Icc 0 1))
    (hch : ∀ i a, ContinuousOn (hSB i a) (Set.Icc 0 1))
    (hcomm : ∀ κ a,
      κ ∉ ({qloc (step κ) (x (step κ) a), qloc (step κ) (y (step κ) a)} :
        Finset (AGP.tower (AGP.ofCircuit C) k).L) →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ T κ,
      ((dysonExp (HS (step κ)) s * F.op u * (dysonExp (HS (step κ)) s)ᴴ) ⊗ₖ
          (1 : Matrix B B ℂ)) * hSB (step κ) a s =
        hSB (step κ) a s *
          ((dysonExp (HS (step κ)) s * F.op u * (dysonExp (HS (step κ)) s)ᴴ) ⊗ₖ
            (1 : Matrix B B ℂ)))
    (hη : ∀ i a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖hSB i a s‖ ≤ str (x i a) (y i a))
    (hRth : 2 * (N : ℝ) * (lam₀ * (1 + c * ∑' r : ℕ, (r : ℝ) ^ (Ddim - 1 - α))) ≤ 1 / 38923)
    (hψ : vecNormSq ψ = 1) :
    statDist
        (fun out => ((Fintype.card V : ℝ) ^ D)⁻¹ *
          ∑ u : Fin D → V,
            (((M out ⊗ₖ (1 : Matrix B B ℂ)) *
              (labTwirledRunOp F D (fun i => timeOrderedExp (HS i) 1)
                (fun i => timeOrderedExp
                  (fun s => (HS i s ⊗ₖ (1 : Matrix B B ℂ)) + ((1 : Matrix n n ℂ) ⊗ₖ HB i s) +
                    ∑ a, hSB i a s) 1) u *
                (ρS ⊗ₖ Matrix.vecMulVec ψ (star ψ)) *
                (labTwirledRunOp F D (fun i => timeOrderedExp (HS i) 1)
                  (fun i => timeOrderedExp
                    (fun s => (HS i s ⊗ₖ (1 : Matrix B B ℂ)) + ((1 : Matrix n n ℂ) ⊗ₖ HB i s) +
                      ∑ a, hSB i a s) 1) u)ᴴ)).trace).re)
        (CSSTower.noisy C).ideal ≤
      Fintype.card C.L *
        ((38923 * (2 * (N : ℝ) * (lam₀ * (1 + c * ∑' r : ℕ, (r : ℝ) ^ (Ddim - 1 - α))))) ^
          (2 ^ k) / 38923) := by
  set R : ℝ := 2 * (N : ℝ) * (lam₀ * (1 + c * ∑' r : ℕ, (r : ℝ) ^ (Ddim - 1 - α))) with hRdef
  have hR0 : 0 ≤ R := by
    have hts : 0 ≤ ∑' r : ℕ, (r : ℝ) ^ (Ddim - 1 - α) :=
      tsum_nonneg fun r => Real.rpow_nonneg (Nat.cast_nonneg r) _
    positivity
  have hR1 : R ≤ 1 := hRth.trans (by norm_num)
  have hsq : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR0
  have hq1 : Real.sqrt R ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hR1
  have : Nontrivial (Matrix n n ℂ) := inferInstance
  let HB' : Fin D → ℝ → Matrix (n × B) (n × B) ℂ := fun i s => (1 : Matrix n n ℂ) ⊗ₖ HB i s
  have hHB'sa : ∀ i s, IsSelfAdjoint (HB' i s) := fun i s => by
    change ((1 : Matrix n n ℂ) ⊗ₖ HB i s)ᴴ = (1 : Matrix n n ℂ) ⊗ₖ HB i s
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    exact congrArg ((1 : Matrix n n ℂ) ⊗ₖ ·) (hHB i s)
  have hHB'c : ∀ i, ContinuousOn (HB' i) (Set.Icc 0 1) := fun i => by
    let L : Matrix B B ℂ →ₗ[ℂ] Matrix (n × B) (n × B) ℂ :=
      { toFun := fun X => (1 : Matrix n n ℂ) ⊗ₖ X
        map_add' := fun X Y => Matrix.kronecker_add _ _ _
        map_smul' := fun c X => Matrix.kronecker_smul _ _ _ }
    exact (LinearMap.continuous_of_finiteDimensional L).comp_continuousOn (hcB i)
  let W : Fin D → Finset (AGP.tower (AGP.ofCircuit C) k).L → Matrix (n × B) (n × B) ℂ :=
    fun i => collectiveExpansion 0 (HB' i) (fun a => interTerm (HS i) (hSB i a))
      (fun a => {qloc i (x i a), qloc i (y i a)})
  have hG : ∀ i, (timeOrderedExp (HS i) 1)ᴴ * timeOrderedExp (HS i) 1 = 1 := fun i => by
    have hmem := timeOrderedExp_mem_unitary zero_le_one (hcS i) (fun s _ => hHS i s)
    simpa only [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hmem
  have hfac : ∀ i,
      timeOrderedExp
        (fun s => (HS i s ⊗ₖ (1 : Matrix B B ℂ)) + ((1 : Matrix n n ℂ) ⊗ₖ HB i s) +
          ∑ a, hSB i a s) 1 =
      (timeOrderedExp (HS i) 1 ⊗ₖ (1 : Matrix B B ℂ)) * ∑ Φ, W i Φ := fun i => by
    have h1 := labEvol_eq_ideal_mul_error (HS i) (HB i) (hSB i)
      (fun a => qloc i (x i a)) (fun s _ => hHS i s) (hcS i) (hcB i) (hch i)
    rw [h1]
    congr 1
    rw [sum_hamExpansion 0 (HB' i) (fun a => interTerm (HS i) (hSB i a))
      (fun a => qloc i (x i a)) continuousOn_const (hHB'c i)
      (fun a => continuousOn_interTerm (hcS i) (hch i a)),
      sum_collectiveExpansion 0 (HB' i) (fun a => interTerm (HS i) (hSB i a))
      (fun a => {qloc i (x i a), qloc i (y i a)}) continuousOn_const (hHB'c i)
      (fun a => continuousOn_interTerm (hcS i) (hch i a))]
  have heq :
      (fun out => ((Fintype.card V : ℝ) ^ D)⁻¹ *
        ∑ u : Fin D → V,
          (((M out ⊗ₖ (1 : Matrix B B ℂ)) *
            (labTwirledRunOp F D (fun i => timeOrderedExp (HS i) 1)
              (fun i => timeOrderedExp
                (fun s => (HS i s ⊗ₖ (1 : Matrix B B ℂ)) + ((1 : Matrix n n ℂ) ⊗ₖ HB i s) +
                  ∑ a, hSB i a s) 1) u *
              (ρS ⊗ₖ Matrix.vecMulVec ψ (star ψ)) *
              (labTwirledRunOp F D (fun i => timeOrderedExp (HS i) 1)
                (fun i => timeOrderedExp
                  (fun s => (HS i s ⊗ₖ (1 : Matrix B B ℂ)) + ((1 : Matrix n n ℂ) ⊗ₖ HB i s) +
                    ∑ a, hSB i a s) 1) u)ᴴ)).trace).re) =
      fun out => ∑ σ, pathWeight F W ψ σ *
        CSSTower.lawOf ((AGP.tower (AGP.ofCircuit C) k).outcome (fault σ)) out := by
    funext out
    simp_rw [labTwirledRunOp_eq_twirledRunOp F D _ _ _ hG hfac]
    rw [twirledRun_bornProb_re_eq]
    exact sum_congr rfl fun σ _ => by rw [hborn]
  rw [heq]
  exact agp_statDist_le F C hC k T step W ψ fault hfault
    (isLocalExpansion_collectiveExpansion F T step 0 HB'
      (fun i a => interTerm (HS i) (hSB i a))
      (fun i a => {qloc i (x i a), qloc i (y i a)})
      (fun _ => continuousOn_const) hHB'c
      (fun i a => continuousOn_interTerm (hcS i) (hch i a))
      (fun _ _ _ _ => by simp)
      (fun κ s _ => actsTriviallyAt_one_kronecker F T (HB (step κ) s) κ)
      (fun κ a hnot s hs =>
        actsTriviallyAt_interTerm_of_conj F T (fun t _ => hHS (step κ) t) (hcS (step κ)) hs
          (hcomm κ a hnot s hs)))
    (fun i => isLocallyBounded_collectiveExpansion 0 (HB' i)
      (fun a => interTerm (HS i) (hSB i a))
      (fun a => {qloc i (x i a), qloc i (y i a)})
      (fun _ => IsSelfAdjoint.zero _) (hHB'sa i)
      (fun a s => isSelfAdjoint_interTerm (HS i) (hh i a) s)
      continuousOn_const (hHB'c i) (fun a => continuousOn_interTerm (hcS i) (hch i a))
      (fun a s hs => (norm_interTerm_le (fun t _ => hHS i t) (hcS i) hs).trans (hη i a s hs))
      (m := 2) (by decide) (fun _ => card_le_two) (Real.sqrt_nonneg R) hq1
      (fun κ => by
        rw [hsq]
        exact sum_pair_strength_le d hd hD hc hlam₀ hcount str hstr0 hstr hstrT hself
          (qloc i) (hN i) (x i) (y i) (hinj i) κ))
    (fun i => conjTranspose_mul_sum_collectiveExpansion 0 (HB' i)
      (fun a => interTerm (HS i) (hSB i a))
      (fun a => {qloc i (x i a), qloc i (y i a)})
      (fun _ _ => IsSelfAdjoint.zero _) (fun s _ => hHB'sa i s)
      (fun a s _ => isSelfAdjoint_interTerm (HS i) (hh i a) s)
      continuousOn_const (hHB'c i) (fun a => continuousOn_interTerm (hcS i) (hch i a)))
    hψ hR0 hRth (fun _ => le_of_eq hsq)

end PowerLaw

end TwirledHamiltonian
