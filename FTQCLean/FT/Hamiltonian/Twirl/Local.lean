/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Twirl.Mixture
import FTQCLean.FT.Hamiltonian.NonMarkovian.Limit
import FTQCLean.FT.Hamiltonian.Model.BathTensor
import FTQCLean.FT.Hamiltonian.Model.RegAllGenerator

/-!
# Continuous-time Hamiltonian locality, interaction picture, and biased twirled noise

`FTQCLean.FT.Hamiltonian.Twirl.TwirledHamiltonian`, `TwirledHamiltonianThreshold`, and
`TwirledHamiltonianMixture` take the fault-path expansion `W` of each step's error operator as an
input satisfying `IsLocalExpansion`, `IsLocallyBounded`, and unitarity `hU`. This file derives all
three properties directly from continuous-time Hermitian matrix Hamiltonians on computer and bath
via `NonMarkovianLimit.limitW`, completing the continuous-time Hamiltonian bridges of
`docs/new-results/twirled-hamiltonian.tex`:

1. **Single-step `limitW` commutation and unitarity** (`NonMarkovianLimit.commute_limitW_one`,
   `NonMarkovianLimit.sum_limitW_one_mem_unitary`): if an element `P` commutes with `HS`, `HB`, and
   every coupling term `h a` belonging to `Ω` on `[0, 1]`, then `P` commutes with the single-step
   limit operator `limitW HS HB h (fun _ => loc) 1 Ω`; if all terms are Hermitian and continuous on
   `[0, 1]`, then `∑ Ω, limitW ... 1 Ω` is unitary.
2. **Interaction-picture continuous-time Hamiltonians** (`TwirledHamiltonian.hamExpansion`,
   `isLocalExpansion_hamExpansion`, `isLocallyBounded_hamExpansion`,
   `conjTranspose_mul_sum_hamExpansion`): a step-wise continuous-time Hermitian Hamiltonian
   `HB i s + ∑ a, h i a s` whose bath term acts trivially on the computer and whose coupling terms
   `h i a` act trivially at every location `κ ≠ loc i a` produces a local, locally bounded, unitary
   fault-path expansion with rates `m κ * η` (`m κ` the number of coupling terms at `κ`). This
   discharges `IsLocalExpansion`, `IsLocallyBounded`, and `hU` in
   `isLocalStochastic_faultLaw_of_hamiltonian`, `steane_twirledRun_statDist_le_of_hamiltonian`, and
   `agp_twirledRun_statDist_le_of_hamiltonian`.
3. **Lab-frame interaction picture separating the ideal gate `G_i` from `E_i`**
   (`TwirledHamiltonian.labEvol_eq_ideal_mul_error`,
   `TwirledHamiltonian.actsTriviallyAt_interTerm_of_decomp`,
   `TwirledHamiltonian.isLocalStochastic_faultLaw_of_labHamiltonian`,
   `TwirledHamiltonian.steane_twirledRun_statDist_le_of_labHamiltonian`): for a lab-frame
   continuous-time Hamiltonian `(HS i s ⊗ 1) + (1 ⊗ HB i s) + ∑ a, hSB i a s`, the evolution over
   each step factors exactly as `(G i ⊗ 1) * E i` with `G i = timeOrderedExp (HS i) 1` and
   `E i = ∑ Ω, W_int i Ω` of identical coupling norms `‖h_int i a s‖ = ‖hSB i a s‖ ≤ η`. When `HS i`
   splits at each location `κ` into a local generator in a subalgebra `𝒮 κ` (containing the test
   Paulis `T κ`) plus a commuting generator outside `𝒮 κ`, lab-frame couplings commuting with
   `𝒮 κ ⊗ 1` stay local in the interaction picture.
4. **R4 biased continuous-time Hamiltonian expansion** (`TwirledHamiltonian.biasedStepEvol`,
   `biasedHamiltonian_phase_superset_le`, `biasedHamiltonian_nonPhase_superset_le`,
   `phaseCode_sum_isBad_le_of_biasedHamiltonian`,
   `phaseCode_sum_isBad_lt_of_biasedHamiltonian`,
   `phaseCode_sum_isBad_le_of_biasedLabHamiltonian`): for a biased continuous-time Hamiltonian
   `HB i s + ∑ a, (hZ i a s + hX i a s)` where `‖hZ i a s‖ ≤ ηZ`, `‖hX i a s‖ ≤ ηX`, and `hZ`
   commutes with all `Z`-type test operators `TZ` (even at its own location!), two distinct
   `limitW` expansions of the *same* unitary step evolution `E i` give phase superset rates
   `(m ℓ * (ηZ + ηX)) ^ 2` and non-phase superset rates `(m ℓ * ηX) ^ 2`—handling `Y` faults
   rigorously without falsely requiring a single joint local expansion on `L ⊕ L`. Applying the
   malignant family of `PhaseCodeThreshold` yields `C(|L|, t + 1) * (M * (ηZ + ηX)) ^ (2 (t + 1)) +
   |L| * (M * ηX) ^ 2` (and for `M = 1`, `aZ = ηZ + ηX`, `aX = ηX`), as well as the bias-preserving
   lab-frame version.

## Not formalized

* The per-path circuit compilation bridge (`hborn`) identifying each Pauli-path system evolution
  `pathSysOp F D G σ` with the tower's abstract Born law `bornLaw (fault σ)`.
* Continuous-time Gaussian baths (R6) and infinite-dimensional bath Hilbert spaces.

Source: `docs/new-results/twirled-hamiltonian.tex` (Sections 2.3, 4, 5, 7, 10);
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.7.2 and Lemma 15.6.
-/

open Matrix Finset MeasureTheory
open scoped Kronecker Matrix.Norms.L2Operator

/-! ### Part 1: Commutation and unitarity of single-step `NonMarkovianLimit.limitW` -/

namespace NonMarkovianLimit

open NonMarkovianModel

section SingleStep

variable {A : Type*} [CStarAlgebra A] {r : ℕ}

private theorem commute_zsmul_right {P X : A} (h : Commute P X) (k : ℤ) :
    Commute P (k • X) := by
  change P * (k • X) = (k • X) * P
  rw [mul_smul_comm, smul_mul_assoc, h.eq]

/-- **Commutation of single-step `limitW`**: if `P` commutes with `HS`, `HB`, and every coupling
term `h a` assigned to a location in `Ω` on `[0, 1]`, then `P` commutes with
`limitW HS HB h (fun _ => loc) 1 Ω`. -/
theorem commute_limitW_one {HS HB : ℝ → A} {h : Fin (r + 1) → ℝ → A}
    {Loc : Type*} [DecidableEq Loc] {loc : Fin (r + 1) → Loc}
    (hcS : ContinuousOn HS (Set.Icc 0 1)) (hcB : ContinuousOn HB (Set.Icc 0 1))
    (hch : ∀ a, ContinuousOn (h a) (Set.Icc 0 1))
    {P : A} {Ω : Finset Loc}
    (hPS : ∀ s ∈ Set.Icc (0 : ℝ) 1, Commute P (HS s))
    (hPB : ∀ s ∈ Set.Icc (0 : ℝ) 1, Commute P (HB s))
    (hPh : ∀ a, loc a ∈ Ω → ∀ s ∈ Set.Icc (0 : ℝ) 1, Commute P (h a s)) :
    Commute P (limitW HS HB h (fun _ => loc) 1 Ω) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have : NormOneClass A := ⟨CStarRing.norm_one⟩
  unfold limitW
  change P * ∑ Ξ ∈ Ω.powerset, _ = (∑ Ξ ∈ Ω.powerset, _) * P
  rw [Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun Ξ hΞ => (commute_zsmul_right ?_ _).eq
  have hΞΩ : Ξ ⊆ Ω := mem_powerset.mp hΞ
  unfold switchedEvolution
  rw [tprod_succ, NonMarkovianModel.tprod_zero, mul_one]
  have hcont : ContinuousOn (fun s => ∑ i, blockTerms HS HB h (fun _ => loc) Ξ 0 i s)
      (Set.Icc 0 1) :=
    continuousOn_finsetSum _ fun i _ =>
      continuousOn_blockTerms HS HB h (fun _ => loc) (D := 1)
        (by simpa using hcS) (by simpa using hcB) (fun a => by simpa using hch a)
        Ξ Nat.zero_lt_one i
  refine commute_timeOrderedExp_of_eqOn hcont (Set.eqOn_refl _ _) fun s hs => ?_
  have hs' : s ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self hs
  simp only [blockTerms, sum_fullTerms, Nat.cast_zero, zero_add]
  refine ((hPS s hs').add_right (hPB s hs')).add_right ?_
  change P * ∑ a, _ = (∑ a, _) * P
  rw [Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  split_ifs with ha
  · exact (hPh a (hΞΩ ha) s hs').eq
  · exact (Commute.zero_right P).eq

/-- **Unitarity of the single-step sum of `limitW`**: if `HS`, `HB`, and `h a` are self-adjoint
and continuous on `[0, 1]`, then `∑ Ω, limitW HS HB h (fun _ => loc) 1 Ω` is unitary. -/
theorem sum_limitW_one_mem_unitary {HS HB : ℝ → A} {h : Fin (r + 1) → ℝ → A}
    {Loc : Type*} [Fintype Loc] [DecidableEq Loc] {loc : Fin (r + 1) → Loc}
    (hHS : ∀ s ∈ Set.Ico (0 : ℝ) 1, IsSelfAdjoint (HS s))
    (hHB : ∀ s ∈ Set.Ico (0 : ℝ) 1, IsSelfAdjoint (HB s))
    (hh : ∀ a, ∀ s ∈ Set.Ico (0 : ℝ) 1, IsSelfAdjoint (h a s))
    (hcS : ContinuousOn HS (Set.Icc 0 1)) (hcB : ContinuousOn HB (Set.Icc 0 1))
    (hch : ∀ a, ContinuousOn (h a) (Set.Icc 0 1)) :
    ∑ Ω, limitW HS HB h (fun _ => loc) 1 Ω ∈ unitary A := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [Subsingleton.elim (∑ Ω, limitW HS HB h (fun _ => loc) 1 Ω) 1]
    exact one_mem _
  have : NormOneClass A := ⟨CStarRing.norm_one⟩
  rw [sum_limitW (D := 1) le_rfl (by simpa using hcS) (by simpa using hcB)
    (fun a => by simpa using hch a)]
  have hcont : ContinuousOn (fun s => HS s + HB s + ∑ a, h a s) (Set.Icc 0 1) :=
    (hcS.add hcB).add (continuousOn_finsetSum _ fun a _ => hch a)
  exact timeOrderedExp_mem_unitary zero_le_one (by simpa using hcont) fun s hs =>
    ((hHS s hs).add (hHB s hs)).add (isSelfAdjoint_sum _ fun a _ => hh a s hs)

/-- For a single time step `D = 1`, `locCount (fun _ => loc) 1 L` is the number of coupling terms
assigned to location `L`. -/
theorem locCount_one_eq {Loc : Type*} [DecidableEq Loc] (loc : Fin (r + 1) → Loc) (L : Loc) :
    locCount (fun _ => loc) 1 L = #(univ.filter fun a : Fin (r + 1) => loc a = L) := by
  unfold locCount
  refine card_nbij (fun p => p.2) (fun p hp => ?_) (fun p₁ h₁ p₂ h₂ h => ?_) (fun a ha => ?_)
  · rw [mem_coe, Finset.mem_filter] at hp ⊢
    exact ⟨mem_univ _, hp.2⟩
  · rw [mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h₁ h₂
    exact Prod.ext (by omega) h
  · rw [mem_coe, Finset.mem_filter] at ha
    exact ⟨(0, a), by simp [ha.2], rfl⟩

end SingleStep

end NonMarkovianLimit

/-! ### Part 2: Interaction-picture continuous-time Hamiltonian expansions -/

namespace TwirledHamiltonian

open NonMarkovianModel NonMarkovianLimit

section InteractionPicture

variable {V n B : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] [Nonempty n]
  [Fintype B] [DecidableEq B]

omit [Nonempty n] in
/-- Any pure-bath operator `1 ⊗ B₀` acts trivially at every location `κ`. -/
theorem actsTriviallyAt_one_kronecker (F : HermitianErrorBasis V n) {K : Type}
    (T : K → Finset V) (B₀ : Matrix B B ℂ) (κ : K) :
    ActsTriviallyAt F T ((1 : Matrix n n ℂ) ⊗ₖ B₀) κ := by
  intro u _
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one, Matrix.one_mul]

/-- The single-step continuous-time Hamiltonian fault-path expansion
`limitW HS HB h (fun _ => loc) 1` on `Matrix (n × B) (n × B) ℂ`. -/
noncomputable def hamExpansion {K : Type} [DecidableEq K] {r : ℕ}
    (HS HB : ℝ → Matrix (n × B) (n × B) ℂ) (h : Fin (r + 1) → ℝ → Matrix (n × B) (n × B) ℂ)
    (loc : Fin (r + 1) → K) : Finset K → Matrix (n × B) (n × B) ℂ :=
  limitW HS HB h (fun _ => loc) 1

/-- Summing `hamExpansion` over all fault paths recovers the single-step time-ordered exponential.
-/
theorem sum_hamExpansion {K : Type} [Fintype K] [DecidableEq K] {r : ℕ}
    (HS HB : ℝ → Matrix (n × B) (n × B) ℂ) (h : Fin (r + 1) → ℝ → Matrix (n × B) (n × B) ℂ)
    (loc : Fin (r + 1) → K)
    (hcS : ContinuousOn HS (Set.Icc 0 1)) (hcB : ContinuousOn HB (Set.Icc 0 1))
    (hch : ∀ a, ContinuousOn (h a) (Set.Icc 0 1)) :
    ∑ Ω, hamExpansion HS HB h loc Ω =
      timeOrderedExp (fun s => HS s + HB s + ∑ a, h a s) 1 := by
  rcases isEmpty_or_nonempty B with hB | hB
  · exact Subsingleton.elim _ _
  have : Nontrivial (Matrix (n × B) (n × B) ℂ) := inferInstance
  simpa [hamExpansion] using
    sum_limitW (HS := HS) (HB := HB) (h := h) (cloc := fun _ => loc) (D := 1) le_rfl
      (by simpa using hcS) (by simpa using hcB) (fun a => by simpa using hch a)

omit [Nonempty n] in
/-- The total single-step evolution `∑ Ω, hamExpansion ... Ω` of a Hermitian continuous-time
Hamiltonian is unitary (`Eᴴ * E = 1`). -/
theorem conjTranspose_mul_sum_hamExpansion {K : Type} [Fintype K] [DecidableEq K] {r : ℕ}
    (HS HB : ℝ → Matrix (n × B) (n × B) ℂ) (h : Fin (r + 1) → ℝ → Matrix (n × B) (n × B) ℂ)
    (loc : Fin (r + 1) → K)
    (hHS : ∀ s ∈ Set.Ico (0 : ℝ) 1, IsSelfAdjoint (HS s))
    (hHB : ∀ s ∈ Set.Ico (0 : ℝ) 1, IsSelfAdjoint (HB s))
    (hh : ∀ a, ∀ s ∈ Set.Ico (0 : ℝ) 1, IsSelfAdjoint (h a s))
    (hcS : ContinuousOn HS (Set.Icc 0 1)) (hcB : ContinuousOn HB (Set.Icc 0 1))
    (hch : ∀ a, ContinuousOn (h a) (Set.Icc 0 1)) :
    (∑ Ω, hamExpansion HS HB h loc Ω)ᴴ * (∑ Ω, hamExpansion HS HB h loc Ω) = 1 := by
  have hmem := sum_limitW_one_mem_unitary (loc := loc) hHS hHB hh hcS hcB hch
  simpa only [hamExpansion, star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hmem

omit [Nonempty n] in
/-- **Single-step Hamiltonian locality**: if `HS`, `HB`, and every coupling term `h a` assigned to
a location other than `κ` act trivially at `κ` on `[0, 1]`, then `hamExpansion ... Ω` acts
trivially at `κ` whenever `κ ∉ Ω`. -/
theorem actsTriviallyAt_hamExpansion (F : HermitianErrorBasis V n) {K : Type}
    [DecidableEq K] (T : K → Finset V) {r : ℕ}
    (HS HB : ℝ → Matrix (n × B) (n × B) ℂ) (h : Fin (r + 1) → ℝ → Matrix (n × B) (n × B) ℂ)
    (loc : Fin (r + 1) → K)
    (hcS : ContinuousOn HS (Set.Icc 0 1)) (hcB : ContinuousOn HB (Set.Icc 0 1))
    (hch : ∀ a, ContinuousOn (h a) (Set.Icc 0 1))
    {κ : K}
    (hS : ∀ s ∈ Set.Icc (0 : ℝ) 1, ActsTriviallyAt F T (HS s) κ)
    (hB : ∀ s ∈ Set.Icc (0 : ℝ) 1, ActsTriviallyAt F T (HB s) κ)
    (hloc : ∀ a, loc a ≠ κ → ∀ s ∈ Set.Icc (0 : ℝ) 1, ActsTriviallyAt F T (h a s) κ)
    {Ω : Finset K} (hκΩ : κ ∉ Ω) :
    ActsTriviallyAt F T (hamExpansion HS HB h loc Ω) κ := by
  intro u hu
  exact (commute_limitW_one hcS hcB hch
    (fun s hs => hS s hs u hu)
    (fun s hs => hB s hs u hu)
    (fun a ha s hs => hloc a (fun heq => hκΩ (heq ▸ ha)) s hs u hu)).eq

omit [Nonempty n] in
/-- **Multi-step `IsLocalExpansion` from continuous-time Hamiltonians**: discharges the
`IsLocalExpansion` hypothesis of `TwirledHamiltonian`. -/
theorem isLocalExpansion_hamExpansion (F : HermitianErrorBasis V n) {K : Type}
    [DecidableEq K] (T : K → Finset V) {D : ℕ} (step : K → Fin D)
    {r : Fin D → ℕ}
    (HS HB : Fin D → ℝ → Matrix (n × B) (n × B) ℂ)
    (h : ∀ i : Fin D, Fin (r i + 1) → ℝ → Matrix (n × B) (n × B) ℂ)
    (loc : ∀ i : Fin D, Fin (r i + 1) → K)
    (hcS : ∀ i, ContinuousOn (HS i) (Set.Icc 0 1))
    (hcB : ∀ i, ContinuousOn (HB i) (Set.Icc 0 1))
    (hch : ∀ i a, ContinuousOn (h i a) (Set.Icc 0 1))
    (hS : ∀ κ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ActsTriviallyAt F T (HS (step κ) s) κ)
    (hB : ∀ κ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ActsTriviallyAt F T (HB (step κ) s) κ)
    (hloc : ∀ κ a, loc (step κ) a ≠ κ → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ActsTriviallyAt F T (h (step κ) a s) κ) :
    IsLocalExpansion F T step (fun i => hamExpansion (HS i) (HB i) (h i) (loc i)) :=
  fun κ _ hκΩ =>
    actsTriviallyAt_hamExpansion F T (HS (step κ)) (HB (step κ)) (h (step κ)) (loc (step κ))
      (hcS (step κ)) (hcB (step κ)) (hch (step κ)) (hS κ) (hB κ) (hloc κ) hκΩ

/-- **Single-step `IsLocallyBounded` from continuous-time Hamiltonians**: if every location `κ` has
at most `m κ` coupling terms in `loc` and `‖h a s‖ ≤ η` on `[0, 1]`, then `hamExpansion` is locally
bounded with rates `m κ * η`. -/
theorem isLocallyBounded_hamExpansion {K : Type} [Fintype K] [DecidableEq K] {r : ℕ}
    (HS HB : ℝ → Matrix (n × B) (n × B) ℂ) (h : Fin (r + 1) → ℝ → Matrix (n × B) (n × B) ℂ)
    (loc : Fin (r + 1) → K)
    (hHS : ∀ s, IsSelfAdjoint (HS s)) (hHB : ∀ s, IsSelfAdjoint (HB s))
    (hh : ∀ a s, IsSelfAdjoint (h a s))
    (hcS : ContinuousOn HS (Set.Icc 0 1)) (hcB : ContinuousOn HB (Set.Icc 0 1))
    (hch : ∀ a, ContinuousOn (h a) (Set.Icc 0 1))
    {η : ℝ} (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖h a s‖ ≤ η)
    {m : K → ℝ} (hm : ∀ κ, (#(univ.filter fun a : Fin (r + 1) => loc a = κ) : ℝ) ≤ m κ) :
    IsLocallyBounded (hamExpansion HS HB h loc) (fun κ => m κ * η) := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, zero_le_one⟩)
  intro S
  rcases isEmpty_or_nonempty B with hB | hB
  · have hz : ∑ Ω with S ⊆ Ω, hamExpansion HS HB h loc Ω = 0 := Subsingleton.elim _ _
    rw [hz, norm_zero]
    exact prod_nonneg fun κ _ =>
      mul_nonneg ((Nat.cast_nonneg _).trans (hm κ)) hη0
  have : Nontrivial (Matrix (n × B) (n × B) ℂ) := inferInstance
  have hlb := isLocallyBounded_limitW (HS := HS) (HB := HB) (h := h) (cloc := fun _ => loc)
    (D := 1) le_rfl hHS hHB hh (by simpa using hcS) (by simpa using hcB)
    (fun a => by simpa using hch a) (by simpa using hη) S
  refine hlb.trans (prod_le_prod₀ (fun κ _ => mul_nonneg (Nat.cast_nonneg _) hη0) fun κ _ => ?_)
  rw [locCount_one_eq]
  exact mul_le_mul_of_nonneg_right (hm κ) hη0

/-- **Main continuous-time Hamiltonian theorem (no `IsLocalExpansion`, `IsLocallyBounded`, or `hU`
hypotheses)**: a `D`-step twirled run whose interaction-picture step error operators are generated
by continuous-time Hermitian Hamiltonians `HS i + HB i + ∑ a, h i a` with coupling norm `≤ η` and
at most `m κ` coupling terms at location `κ` has local stochastic fault sets with squared rates
`(m κ * η) ^ 2`. -/
theorem isLocalStochastic_faultLaw_of_hamiltonian (F : HermitianErrorBasis V n) {K : Type}
    [Fintype K] [DecidableEq K] (T : K → Finset V) {D : ℕ} (step : K → Fin D)
    {r : Fin D → ℕ}
    (HS HB : Fin D → ℝ → Matrix (n × B) (n × B) ℂ)
    (h : ∀ i : Fin D, Fin (r i + 1) → ℝ → Matrix (n × B) (n × B) ℂ)
    (loc : ∀ i : Fin D, Fin (r i + 1) → K)
    (ψ : B → ℂ) (hψ : vecNormSq ψ = 1)
    (hHS : ∀ i s, IsSelfAdjoint (HS i s)) (hHB : ∀ i s, IsSelfAdjoint (HB i s))
    (hh : ∀ i a s, IsSelfAdjoint (h i a s))
    (hcS : ∀ i, ContinuousOn (HS i) (Set.Icc 0 1))
    (hcB : ∀ i, ContinuousOn (HB i) (Set.Icc 0 1))
    (hch : ∀ i a, ContinuousOn (h i a) (Set.Icc 0 1))
    (hS : ∀ κ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ActsTriviallyAt F T (HS (step κ) s) κ)
    (hB : ∀ κ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ActsTriviallyAt F T (HB (step κ) s) κ)
    (hloc : ∀ κ a, loc (step κ) a ≠ κ → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ActsTriviallyAt F T (h (step κ) a s) κ)
    {η : ℝ} (hη : ∀ i a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖h i a s‖ ≤ η)
    {m : K → ℝ} (hm : ∀ i κ, (#(univ.filter fun a : Fin (r i + 1) => loc i a = κ) : ℝ) ≤ m κ) :
    IsLocalStochastic
      (faultLaw F T step (fun i => hamExpansion (HS i) (HB i) (h i) (loc i)) ψ)
      (fun κ => (m κ * η) ^ 2) :=
  isLocalStochastic_faultLaw F T step (fun i => hamExpansion (HS i) (HB i) (h i) (loc i)) ψ
    (isLocalExpansion_hamExpansion F T step HS HB h loc hcS hcB hch hS hB hloc)
    (fun i => isLocallyBounded_hamExpansion (HS i) (HB i) (h i) (loc i)
      (hHS i) (hHB i) (hh i) (hcS i) (hcB i) (hch i) (hη i) (hm i))
    (fun i => conjTranspose_mul_sum_hamExpansion (HS i) (HB i) (h i) (loc i)
      (fun s _ => hHS i s) (fun s _ => hHB i s) (fun a s _ => hh i a s)
      (hcS i) (hcB i) (hch i))
    hψ

/-- **End-to-end Steane Clifford tower threshold directly from continuous-time interaction-picture
Hamiltonians** (no `IsLocalExpansion`, `IsLocallyBounded`, or `hU` hypotheses): for pure-bath
Hamiltonians `1 ⊗ HB i` and local Hermitian couplings `h i a` with `‖h i a s‖ ≤ η`, at most `m`
coupling terms per location, and `m * η ≤ 1 / 573`, the physical twirled Born-rule outcome
distribution is within `|C.L| * p_th * ((m * η)² / p_th) ^ (2 ^ l)` of the ideal distribution. -/
theorem steane_twirledRun_statDist_le_of_hamiltonian {Out : Type} [Fintype Out] [DecidableEq Out]
    (F : HermitianErrorBasis V n)
    (C : STower.Circuit Out) (hC : HTower.PrepFirstH C.gates ∅ C.prog) (l : ℕ)
    (T : (STower.towerS C l).L → Finset V) {D : ℕ} (step : (STower.towerS C l).L → Fin D)
    (G : Fin D → Matrix n n ℂ)
    {r : Fin D → ℕ}
    (HB : Fin D → ℝ → Matrix B B ℂ)
    (h : ∀ i : Fin D, Fin (r i + 1) → ℝ → Matrix (n × B) (n × B) ℂ)
    (loc : ∀ i : Fin D, Fin (r i + 1) → (STower.towerS C l).L)
    (ρS : Matrix n n ℂ) (M : Out → Matrix n n ℂ) (ψ : B → ℂ)
    (fault : (Fin D → V) → (STower.towerS C l).L → CSSTower.Fault)
    (hborn : ∀ σ x, (M x * (pathSysOp F D G σ * ρS * (pathSysOp F D G σ)ᴴ)).trace.re =
      (STower.towerS C l).bornLaw (fault σ) x)
    (hfault : ∀ σ L, fault σ L ≠ 0 → L ∈ faultSet F T step σ)
    (hHB : ∀ i s, IsSelfAdjoint (HB i s))
    (hh : ∀ i a s, IsSelfAdjoint (h i a s))
    (hcB : ∀ i, ContinuousOn (HB i) (Set.Icc 0 1))
    (hch : ∀ i a, ContinuousOn (h i a) (Set.Icc 0 1))
    (hloc : ∀ κ a, loc (step κ) a ≠ κ → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ActsTriviallyAt F T (h (step κ) a s) κ)
    {η m : ℝ} (hη0 : 0 ≤ η) (hm0 : 0 ≤ m) (hmη : m * η ≤ 1 / 573)
    (hη : ∀ i a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖h i a s‖ ≤ η)
    (hm : ∀ i κ, (#(univ.filter fun a : Fin (r i + 1) => loc i a = κ) : ℝ) ≤ m)
    (hψ : vecNormSq ψ = 1) :
    statDist
        (fun x => ((Fintype.card V : ℝ) ^ D)⁻¹ *
          ∑ u : Fin D → V,
            (((M x ⊗ₖ (1 : Matrix B B ℂ)) *
              (twirledRunOp F D G
                (fun i => timeOrderedExp
                  (fun s => ((1 : Matrix n n ℂ) ⊗ₖ HB i s) + ∑ a, h i a s) 1) u *
                (ρS ⊗ₖ Matrix.vecMulVec ψ (star ψ)) *
                (twirledRunOp F D G
                  (fun i => timeOrderedExp
                    (fun s => ((1 : Matrix n n ℂ) ⊗ₖ HB i s) + ∑ a, h i a s) 1) u)ᴴ)).trace).re)
        (C.bornLaw 0) ≤
      Fintype.card C.L *
        (CSSTower.towerThreshold * ((m * η) ^ 2 / CSSTower.towerThreshold) ^ (2 ^ l)) := by
  let HB' : Fin D → ℝ → Matrix (n × B) (n × B) ℂ := fun i s => (1 : Matrix n n ℂ) ⊗ₖ HB i s
  let W : Fin D → Finset (STower.towerS C l).L → Matrix (n × B) (n × B) ℂ :=
    fun i => hamExpansion 0 (HB' i) (h i) (loc i)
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
  have hsum : (fun i => ∑ Ω, W i Ω) =
      fun i => timeOrderedExp (fun s => ((1 : Matrix n n ℂ) ⊗ₖ HB i s) + ∑ a, h i a s) 1 := by
    funext i
    simpa [W, HB', zero_add] using
      sum_hamExpansion (HS := 0) (HB := HB' i) (h := h i) (loc := loc i)
        continuousOn_const (hHB'c i) (hch i)
  rw [← hsum]
  exact steane_twirledRun_statDist_le_of_amp F C hC l T step G W ρS M ψ fault hborn hfault
    (isLocalExpansion_hamExpansion F T step 0 HB' h loc
      (fun _ => continuousOn_const) hHB'c hch
      (fun _ _ _ _ => by simp)
      (fun κ s _ => actsTriviallyAt_one_kronecker F T (HB (step κ) s) κ)
      hloc)
    (fun i => isLocallyBounded_hamExpansion 0 (HB' i) (h i) (loc i)
      (fun _ => IsSelfAdjoint.zero _) (hHB'sa i) (hh i)
      continuousOn_const (hHB'c i) (hch i) (hη i) (hm i))
    (fun i => conjTranspose_mul_sum_hamExpansion 0 (HB' i) (h i) (loc i)
      (fun _ _ => IsSelfAdjoint.zero _) (fun s _ => hHB'sa i s) (fun a s _ => hh i a s)
      continuousOn_const (hHB'c i) (hch i))
    hψ (mul_nonneg hm0 hη0) hmη (fun _ => by rw [abs_of_nonneg (mul_nonneg hm0 hη0)])

/-- **End-to-end AGP tower threshold directly from continuous-time interaction-picture
Hamiltonians** (no `IsLocalExpansion`, `IsLocallyBounded`, or `hU` hypotheses). -/
theorem agp_twirledRun_statDist_le_of_hamiltonian {Out : Type} [Fintype Out] [DecidableEq Out]
    (F : HermitianErrorBasis V n)
    (C : CSSTower.Circuit Out) (hC : AGP.Reset ∅ C.prog) (k : ℕ)
    (T : (AGP.tower (AGP.ofCircuit C) k).L → Finset V)
    {D : ℕ} (step : (AGP.tower (AGP.ofCircuit C) k).L → Fin D)
    (G : Fin D → Matrix n n ℂ)
    {r : Fin D → ℕ}
    (HB : Fin D → ℝ → Matrix B B ℂ)
    (h : ∀ i : Fin D, Fin (r i + 1) → ℝ → Matrix (n × B) (n × B) ℂ)
    (loc : ∀ i : Fin D, Fin (r i + 1) → (AGP.tower (AGP.ofCircuit C) k).L)
    (ρS : Matrix n n ℂ) (M : Out → Matrix n n ℂ) (ψ : B → ℂ)
    (fault : (Fin D → V) → (AGP.tower (AGP.ofCircuit C) k).L → CSSTower.Fault)
    (hborn : ∀ σ x, (M x * (pathSysOp F D G σ * ρS * (pathSysOp F D G σ)ᴴ)).trace.re =
      CSSTower.lawOf ((AGP.tower (AGP.ofCircuit C) k).outcome (fault σ)) x)
    (hfault : ∀ σ L, fault σ L ≠ 0 → L ∈ faultSet F T step σ)
    (hHB : ∀ i s, IsSelfAdjoint (HB i s))
    (hh : ∀ i a s, IsSelfAdjoint (h i a s))
    (hcB : ∀ i, ContinuousOn (HB i) (Set.Icc 0 1))
    (hch : ∀ i a, ContinuousOn (h i a) (Set.Icc 0 1))
    (hloc : ∀ κ a, loc (step κ) a ≠ κ → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ActsTriviallyAt F T (h (step κ) a s) κ)
    {η m : ℝ} (hη0 : 0 ≤ η) (hm0 : 0 ≤ m) (hmη : m * η ≤ 1 / 198)
    (hη : ∀ i a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖h i a s‖ ≤ η)
    (hm : ∀ i κ, (#(univ.filter fun a : Fin (r i + 1) => loc i a = κ) : ℝ) ≤ m)
    (hψ : vecNormSq ψ = 1) :
    statDist
        (fun x => ((Fintype.card V : ℝ) ^ D)⁻¹ *
          ∑ u : Fin D → V,
            (((M x ⊗ₖ (1 : Matrix B B ℂ)) *
              (twirledRunOp F D G
                (fun i => timeOrderedExp
                  (fun s => ((1 : Matrix n n ℂ) ⊗ₖ HB i s) + ∑ a, h i a s) 1) u *
                (ρS ⊗ₖ Matrix.vecMulVec ψ (star ψ)) *
                (twirledRunOp F D G
                  (fun i => timeOrderedExp
                    (fun s => ((1 : Matrix n n ℂ) ⊗ₖ HB i s) + ∑ a, h i a s) 1) u)ᴴ)).trace).re)
        (CSSTower.noisy C).ideal ≤
      Fintype.card C.L * ((38923 * (m * η) ^ 2) ^ (2 ^ k) / 38923) := by
  let HB' : Fin D → ℝ → Matrix (n × B) (n × B) ℂ := fun i s => (1 : Matrix n n ℂ) ⊗ₖ HB i s
  let W : Fin D → Finset (AGP.tower (AGP.ofCircuit C) k).L → Matrix (n × B) (n × B) ℂ :=
    fun i => hamExpansion 0 (HB' i) (h i) (loc i)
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
  have hsum : (fun i => ∑ Ω, W i Ω) =
      fun i => timeOrderedExp (fun s => ((1 : Matrix n n ℂ) ⊗ₖ HB i s) + ∑ a, h i a s) 1 := by
    funext i
    simpa [W, HB', zero_add] using
      sum_hamExpansion (HS := 0) (HB := HB' i) (h := h i) (loc := loc i)
        continuousOn_const (hHB'c i) (hch i)
  rw [← hsum]
  exact agp_twirledRun_statDist_le_of_amp F C hC k T step G W ρS M ψ fault hborn hfault
    (isLocalExpansion_hamExpansion F T step 0 HB' h loc
      (fun _ => continuousOn_const) hHB'c hch
      (fun _ _ _ _ => by simp)
      (fun κ s _ => actsTriviallyAt_one_kronecker F T (HB (step κ) s) κ)
      hloc)
    (fun i => isLocallyBounded_hamExpansion 0 (HB' i) (h i) (loc i)
      (fun _ => IsSelfAdjoint.zero _) (hHB'sa i) (hh i)
      continuousOn_const (hHB'c i) (hch i) (hη i) (hm i))
    (fun i => conjTranspose_mul_sum_hamExpansion 0 (HB' i) (h i) (loc i)
      (fun _ _ => IsSelfAdjoint.zero _) (fun s _ => hHB'sa i s) (fun a s _ => hh i a s)
      continuousOn_const (hHB'c i) (hch i))
    hψ (mul_nonneg hm0 hη0) hmη (fun _ => by rw [abs_of_nonneg (mul_nonneg hm0 hη0)])

end InteractionPicture

/-! ### Part 3: Lab-frame interaction picture — exact separation of ideal gate `G` from `E` -/

section LabFrame

variable {V n B : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] [Nonempty n]
  [Fintype B] [DecidableEq B]

/-- The `ℂ`-algebra homomorphism `A ↦ A ⊗ 1_B` embedding system operators into joint system–bath
operators. -/
def kronOneAlgHom : Matrix n n ℂ →ₐ[ℂ] Matrix (n × B) (n × B) ℂ where
  toFun A := A ⊗ₖ (1 : Matrix B B ℂ)
  map_one' := Matrix.one_kronecker_one
  map_mul' A C := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  map_zero' := Matrix.zero_kronecker _
  map_add' A C := Matrix.add_kronecker _ _ _
  commutes' c := by
    change (algebraMap ℂ (Matrix n n ℂ) c) ⊗ₖ (1 : Matrix B B ℂ) =
      algebraMap ℂ (Matrix (n × B) (n × B) ℂ) c
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_kronecker, Matrix.one_kronecker_one]

/-- The Dyson evolution of `HS s ⊗ 1` equals `(dysonExp HS t) ⊗ 1` for continuous `HS`. -/
theorem dysonExp_kronecker_one [Nonempty B] (HS : ℝ → Matrix n n ℂ) {t : ℝ} (ht : 0 ≤ t)
    (hHS : ContinuousOn HS (Set.Icc 0 t)) :
    dysonExp (fun s => HS s ⊗ₖ (1 : Matrix B B ℂ)) t =
      dysonExp HS t ⊗ₖ (1 : Matrix B B ℂ) := by
  have : Nontrivial (Matrix n n ℂ) := inferInstance
  have : NormOneClass (Matrix n n ℂ) := ⟨CStarRing.norm_one⟩
  have : Nontrivial (Matrix (n × B) (n × B) ℂ) := inferInstance
  have : NormOneClass (Matrix (n × B) (n × B) ℂ) := ⟨CStarRing.norm_one⟩
  have hcont : Continuous (kronOneAlgHom (n := n) (B := B)) :=
    LinearMap.continuous_of_finiteDimensional (kronOneAlgHom (n := n) (B := B)).toLinearMap
  have hHSk : ContinuousOn (fun s => HS s ⊗ₖ (1 : Matrix B B ℂ)) (Set.Icc 0 t) :=
    hcont.comp_continuousOn hHS
  rw [dysonExp_eq_timeOrderedExp ht hHSk, dysonExp_eq_timeOrderedExp ht hHS]
  exact (QHam.map_timeOrderedExp (kronOneAlgHom (n := n) (B := B)) hcont ht hHS).symm

/-- The interaction-picture coupling term
`(U_S(s)ᴴ ⊗ 1) * h(s) * (U_S(s) ⊗ 1)` where `U_S(s) = dysonExp HS s`. -/
noncomputable def interTerm (HS : ℝ → Matrix n n ℂ) (h : ℝ → Matrix (n × B) (n × B) ℂ)
    (s : ℝ) : Matrix (n × B) (n × B) ℂ :=
  ((dysonExp HS s)ᴴ ⊗ₖ (1 : Matrix B B ℂ)) * h s * (dysonExp HS s ⊗ₖ (1 : Matrix B B ℂ))

omit [Nonempty n] in
theorem isSelfAdjoint_interTerm (HS : ℝ → Matrix n n ℂ) {h : ℝ → Matrix (n × B) (n × B) ℂ}
    (hh : ∀ s, IsSelfAdjoint (h s)) (s : ℝ) :
    IsSelfAdjoint (interTerm HS h s) := by
  have hstar : ((dysonExp HS s)ᴴ ⊗ₖ (1 : Matrix B B ℂ)) =
      star (dysonExp HS s ⊗ₖ (1 : Matrix B B ℂ)) := by
    rw [star_eq_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  rw [interTerm, hstar]
  exact (hh s).conjugate' _

theorem continuousOn_interTerm {HS : ℝ → Matrix n n ℂ} {h : ℝ → Matrix (n × B) (n × B) ℂ}
    (hcS : ContinuousOn HS (Set.Icc 0 1)) (hch : ContinuousOn h (Set.Icc 0 1)) :
    ContinuousOn (interTerm HS h) (Set.Icc 0 1) := by
  have : Nontrivial (Matrix n n ℂ) := inferInstance
  have : NormOneClass (Matrix n n ℂ) := ⟨CStarRing.norm_one⟩
  have hU : ContinuousOn (dysonExp HS) (Set.Icc 0 1) :=
    continuousOn_dysonExp (hcS.intervalIntegrable_of_Icc zero_le_one)
  have hkron : Continuous (kronOneAlgHom (n := n) (B := B)) :=
    LinearMap.continuous_of_finiteDimensional (kronOneAlgHom (n := n) (B := B)).toLinearMap
  have hUk : ContinuousOn (fun s => dysonExp HS s ⊗ₖ (1 : Matrix B B ℂ)) (Set.Icc 0 1) :=
    hkron.comp_continuousOn hU
  have hUks : ContinuousOn (fun s => (dysonExp HS s)ᴴ ⊗ₖ (1 : Matrix B B ℂ)) (Set.Icc 0 1) := by
    have heq : (fun s => (dysonExp HS s)ᴴ ⊗ₖ (1 : Matrix B B ℂ)) =
        fun s => star (dysonExp HS s ⊗ₖ (1 : Matrix B B ℂ)) := by
      funext s
      rw [star_eq_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    rw [heq]
    exact continuous_star.comp_continuousOn hUk
  exact (hUks.mul hch).mul hUk

omit [Nonempty n] in
theorem kronOne_mem_unitary {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) :
    (U ⊗ₖ (1 : Matrix B B ℂ)) ∈ unitary (Matrix (n × B) (n × B) ℂ) := by
  rw [Unitary.mem_iff] at hU ⊢
  rw [star_eq_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    ← star_eq_conjTranspose, hU.1, hU.2, Matrix.one_kronecker_one]
  exact ⟨rfl, rfl⟩

/-- Passing to the interaction picture preserves operator norms on `[0, 1]`. -/
theorem norm_interTerm_le {HS : ℝ → Matrix n n ℂ} {h : ℝ → Matrix (n × B) (n × B) ℂ}
    (hHS : ∀ s ∈ Set.Ico (0 : ℝ) 1, IsSelfAdjoint (HS s))
    (hcS : ContinuousOn HS (Set.Icc 0 1)) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖interTerm HS h s‖ ≤ ‖h s‖ := by
  rcases isEmpty_or_nonempty B with hB | hB
  · rw [Subsingleton.elim (interTerm HS h s) 0, norm_zero]
    exact norm_nonneg _
  have : Nontrivial (Matrix n n ℂ) := inferInstance
  have : NormOneClass (Matrix n n ℂ) := ⟨CStarRing.norm_one⟩
  have : Nontrivial (Matrix (n × B) (n × B) ℂ) := inferInstance
  have hint : IntervalIntegrable HS volume 0 s :=
    (hcS.mono (Set.Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
  have hU : dysonExp HS s ∈ unitary (Matrix n n ℂ) :=
    dysonExp_mem_unitary_of_nonneg hs.1 hint fun u hu =>
      hHS u ⟨hu.1, hu.2.trans_le hs.2⟩
  have hUk := kronOne_mem_unitary (B := B) hU
  have hstar : ((dysonExp HS s)ᴴ ⊗ₖ (1 : Matrix B B ℂ)) =
      star (dysonExp HS s ⊗ₖ (1 : Matrix B B ℂ)) := by
    rw [star_eq_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  rw [interTerm, hstar, CStarRing.norm_mul_mem_unitary _ hUk,
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hUk)]

/-- **Exact lab-frame separation of ideal gate `G` from interaction-picture error `E`**: for a
continuous-time Hermitian lab-frame Hamiltonian
`H_lab(s) = (HS s ⊗ 1) + (1 ⊗ HB s) + ∑ a, hSB a s` on `[0, 1]`, the physical evolution factors
exactly as `(G ⊗ 1) * ∑ Ω, W_int Ω`, where `G = timeOrderedExp HS 1` is the ideal gate unitary and
`W_int = hamExpansion 0 (1 ⊗ HB) (interTerm HS ∘ hSB) loc` is the interaction-picture fault-path
expansion. -/
theorem labEvol_eq_ideal_mul_error {K : Type} [Fintype K] [DecidableEq K] {r : ℕ}
    (HS : ℝ → Matrix n n ℂ) (HB : ℝ → Matrix B B ℂ)
    (hSB : Fin (r + 1) → ℝ → Matrix (n × B) (n × B) ℂ) (loc : Fin (r + 1) → K)
    (hHS : ∀ s ∈ Set.Ico (0 : ℝ) 1, IsSelfAdjoint (HS s))
    (hcS : ContinuousOn HS (Set.Icc 0 1)) (hcB : ContinuousOn HB (Set.Icc 0 1))
    (hch : ∀ a, ContinuousOn (hSB a) (Set.Icc 0 1)) :
    timeOrderedExp
        (fun s => (HS s ⊗ₖ (1 : Matrix B B ℂ)) + ((1 : Matrix n n ℂ) ⊗ₖ HB s) +
          ∑ a, hSB a s) 1 =
      (timeOrderedExp HS 1 ⊗ₖ (1 : Matrix B B ℂ)) *
        ∑ Ω, hamExpansion 0 (fun s => (1 : Matrix n n ℂ) ⊗ₖ HB s)
          (fun a => interTerm HS (hSB a)) loc Ω := by
  rcases isEmpty_or_nonempty B with hB | hB
  · exact Subsingleton.elim _ _
  have : Nontrivial (Matrix n n ℂ) := inferInstance
  have : NormOneClass (Matrix n n ℂ) := ⟨CStarRing.norm_one⟩
  have : Nontrivial (Matrix (n × B) (n × B) ℂ) := inferInstance
  have : NormOneClass (Matrix (n × B) (n × B) ℂ) := ⟨CStarRing.norm_one⟩
  let HB' : ℝ → Matrix (n × B) (n × B) ℂ := fun s => (1 : Matrix n n ℂ) ⊗ₖ HB s
  let hInt : Fin (r + 1) → ℝ → Matrix (n × B) (n × B) ℂ := fun a => interTerm HS (hSB a)
  have hkronL : Continuous (kronOneAlgHom (n := n) (B := B)) :=
    LinearMap.continuous_of_finiteDimensional (kronOneAlgHom (n := n) (B := B)).toLinearMap
  have hkronR : Continuous (fun X : Matrix B B ℂ => (1 : Matrix n n ℂ) ⊗ₖ X) := by
    let L : Matrix B B ℂ →ₗ[ℂ] Matrix (n × B) (n × B) ℂ :=
      { toFun := fun X => (1 : Matrix n n ℂ) ⊗ₖ X
        map_add' := fun X Y => Matrix.kronecker_add _ _ _
        map_smul' := fun c X => Matrix.kronecker_smul _ _ _ }
    exact LinearMap.continuous_of_finiteDimensional L
  have hcHS' : ContinuousOn (fun s => HS s ⊗ₖ (1 : Matrix B B ℂ)) (Set.Icc 0 1) :=
    hkronL.comp_continuousOn hcS
  have hcHB' : ContinuousOn HB' (Set.Icc 0 1) := hkronR.comp_continuousOn hcB
  have hchInt : ∀ a, ContinuousOn (hInt a) (Set.Icc 0 1) := fun a =>
    continuousOn_interTerm hcS (hch a)
  rw [sum_hamExpansion 0 HB' hInt loc continuousOn_const hcHB' hchInt]
  have hGcont : ContinuousOn (fun s => HB' s + ∑ a, hInt a s) (Set.Icc 0 1) :=
    hcHB'.add (continuousOn_finsetSum _ fun a _ => hchInt a)
  have hLcont : ContinuousOn
      (fun s => (HS s ⊗ₖ (1 : Matrix B B ℂ)) + HB' s + ∑ a, hSB a s) (Set.Icc 0 1) :=
    (hcHS'.add hcHB').add (continuousOn_finsetSum _ fun a _ => hch a)
  have hHSsa' : ∀ s ∈ Set.Ico (0 : ℝ) 1, IsSelfAdjoint (HS s ⊗ₖ (1 : Matrix B B ℂ)) :=
    fun s hs => by
      change (HS s ⊗ₖ (1 : Matrix B B ℂ))ᴴ = HS s ⊗ₖ (1 : Matrix B B ℂ)
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      exact congrArg (· ⊗ₖ (1 : Matrix B B ℂ)) (hHS s hs)
  have hzero : (fun s => (0 : ℝ → Matrix (n × B) (n × B) ℂ) s + HB' s + ∑ a, hInt a s) =
      fun s => HB' s + ∑ a, hInt a s := by
    funext s
    simp only [Pi.zero_apply, zero_add]
  rw [hzero, ← dysonExp_eq_timeOrderedExp zero_le_one hLcont,
    ← dysonExp_eq_timeOrderedExp zero_le_one hcS,
    ← dysonExp_eq_timeOrderedExp zero_le_one hGcont,
    ← dysonExp_kronecker_one HS zero_le_one hcS,
    ← dysonExp_add_conj zero_le_one (hcHS'.intervalIntegrable_of_Icc zero_le_one) hHSsa'
      (hGcont.intervalIntegrable_of_Icc zero_le_one)]
  refine dysonExp_congr_Ico zero_le_one fun s hs => ?_
  have hsIcc : s ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self hs
  have hP : dysonExp (fun t => HS t ⊗ₖ (1 : Matrix B B ℂ)) s =
      dysonExp HS s ⊗ₖ (1 : Matrix B B ℂ) :=
    dysonExp_kronecker_one HS hsIcc.1 (hcS.mono (Set.Icc_subset_Icc_right hsIcc.2))
  have hintS : IntervalIntegrable HS volume 0 s :=
    (hcS.mono (Set.Icc_subset_Icc_right hsIcc.2)).intervalIntegrable_of_Icc hsIcc.1
  have hU : dysonExp HS s ∈ unitary (Matrix n n ℂ) :=
    dysonExp_mem_unitary_of_nonneg hsIcc.1 hintS fun u hu =>
      hHS u ⟨hu.1, hu.2.trans_le hsIcc.2⟩
  have hUUh : dysonExp HS s * (dysonExp HS s)ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU
  have hstarP : star (dysonExp HS s ⊗ₖ (1 : Matrix B B ℂ)) =
      (dysonExp HS s)ᴴ ⊗ₖ (1 : Matrix B B ℂ) := by
    rw [star_eq_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  have hUk := kronOne_mem_unitary (B := B) hU
  have hUk_mul : (dysonExp HS s ⊗ₖ (1 : Matrix B B ℂ)) *
      ((dysonExp HS s)ᴴ ⊗ₖ (1 : Matrix B B ℂ)) = 1 := by
    rw [← hstarP]
    exact Unitary.mul_star_self_of_mem hUk
  rw [hP, hstarP, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul, add_assoc]
  congr 1
  congr 1
  · simp only [HB']
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, hUUh]
  · refine sum_congr rfl fun a _ => ?_
    simp only [hInt, interTerm]
    symm
    calc (dysonExp HS s ⊗ₖ (1 : Matrix B B ℂ)) *
            (((dysonExp HS s)ᴴ ⊗ₖ (1 : Matrix B B ℂ)) * hSB a s *
              (dysonExp HS s ⊗ₖ (1 : Matrix B B ℂ))) *
            ((dysonExp HS s)ᴴ ⊗ₖ (1 : Matrix B B ℂ))
        = ((dysonExp HS s ⊗ₖ (1 : Matrix B B ℂ)) *
            ((dysonExp HS s)ᴴ ⊗ₖ (1 : Matrix B B ℂ))) * hSB a s *
            ((dysonExp HS s ⊗ₖ (1 : Matrix B B ℂ)) *
              ((dysonExp HS s)ᴴ ⊗ₖ (1 : Matrix B B ℂ))) := by
          simp only [Matrix.mul_assoc]
      _ = hSB a s := by rw [hUk_mul, Matrix.one_mul, Matrix.mul_one]

/-- **Locality criterion for interaction-picture couplings**: if a lab-frame coupling `h s`
commutes with `(U_S(s) * F.op u * U_S(s)ᴴ) ⊗ 1` for every `u ∈ T κ`, then `interTerm HS h s` acts
trivially at `κ`. -/
theorem actsTriviallyAt_interTerm_of_conj (F : HermitianErrorBasis V n) {K : Type}
    (T : K → Finset V) {HS : ℝ → Matrix n n ℂ} {h : ℝ → Matrix (n × B) (n × B) ℂ}
    (hHS : ∀ s ∈ Set.Ico (0 : ℝ) 1, IsSelfAdjoint (HS s))
    (hcS : ContinuousOn HS (Set.Icc 0 1))
    {κ : K} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hcomm : ∀ u ∈ T κ,
      ((dysonExp HS s * F.op u * (dysonExp HS s)ᴴ) ⊗ₖ (1 : Matrix B B ℂ)) * h s =
        h s * ((dysonExp HS s * F.op u * (dysonExp HS s)ᴴ) ⊗ₖ (1 : Matrix B B ℂ))) :
    ActsTriviallyAt F T (interTerm HS h s) κ := by
  have : Nontrivial (Matrix n n ℂ) := inferInstance
  have : NormOneClass (Matrix n n ℂ) := ⟨CStarRing.norm_one⟩
  have hint : IntervalIntegrable HS volume 0 s :=
    (hcS.mono (Set.Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
  have hU : dysonExp HS s ∈ unitary (Matrix n n ℂ) :=
    dysonExp_mem_unitary_of_nonneg hs.1 hint fun u hu =>
      hHS u ⟨hu.1, hu.2.trans_le hs.2⟩
  have hUhU : (dysonExp HS s)ᴴ * dysonExp HS s = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU
  intro u hu
  have hL : (F.op u ⊗ₖ (1 : Matrix B B ℂ)) * ((dysonExp HS s)ᴴ ⊗ₖ (1 : Matrix B B ℂ)) =
      ((dysonExp HS s)ᴴ ⊗ₖ (1 : Matrix B B ℂ)) *
        ((dysonExp HS s * F.op u * (dysonExp HS s)ᴴ) ⊗ₖ (1 : Matrix B B ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    congr 1
    calc F.op u * (dysonExp HS s)ᴴ
        = 1 * F.op u * (dysonExp HS s)ᴴ := by rw [Matrix.one_mul]
      _ = ((dysonExp HS s)ᴴ * dysonExp HS s) * F.op u * (dysonExp HS s)ᴴ := by rw [hUhU]
      _ = (dysonExp HS s)ᴴ * (dysonExp HS s * F.op u * (dysonExp HS s)ᴴ) := by
          simp only [Matrix.mul_assoc]
  have hR : ((dysonExp HS s * F.op u * (dysonExp HS s)ᴴ) ⊗ₖ (1 : Matrix B B ℂ)) *
        (dysonExp HS s ⊗ₖ (1 : Matrix B B ℂ)) =
      (dysonExp HS s ⊗ₖ (1 : Matrix B B ℂ)) * (F.op u ⊗ₖ (1 : Matrix B B ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    congr 1
    rw [Matrix.mul_assoc (dysonExp HS s * F.op u), hUhU, Matrix.mul_one]
  unfold interTerm
  calc (F.op u ⊗ₖ (1 : Matrix B B ℂ)) *
          (((dysonExp HS s)ᴴ ⊗ₖ (1 : Matrix B B ℂ)) * h s * (dysonExp HS s ⊗ₖ (1 : Matrix B B ℂ)))
      = ((F.op u ⊗ₖ (1 : Matrix B B ℂ)) * ((dysonExp HS s)ᴴ ⊗ₖ (1 : Matrix B B ℂ))) *
          h s * (dysonExp HS s ⊗ₖ (1 : Matrix B B ℂ)) := by simp only [Matrix.mul_assoc]
    _ = ((dysonExp HS s)ᴴ ⊗ₖ (1 : Matrix B B ℂ)) *
          (((dysonExp HS s * F.op u * (dysonExp HS s)ᴴ) ⊗ₖ (1 : Matrix B B ℂ)) * h s) *
          (dysonExp HS s ⊗ₖ (1 : Matrix B B ℂ)) := by rw [hL]; simp only [Matrix.mul_assoc]
    _ = ((dysonExp HS s)ᴴ ⊗ₖ (1 : Matrix B B ℂ)) * h s *
          (((dysonExp HS s * F.op u * (dysonExp HS s)ᴴ) ⊗ₖ (1 : Matrix B B ℂ)) *
            (dysonExp HS s ⊗ₖ (1 : Matrix B B ℂ))) := by
        rw [hcomm u hu]; simp only [Matrix.mul_assoc]
    _ = ((dysonExp HS s)ᴴ ⊗ₖ (1 : Matrix B B ℂ)) * h s *
          (dysonExp HS s ⊗ₖ (1 : Matrix B B ℂ)) * (F.op u ⊗ₖ (1 : Matrix B B ℂ)) := by
        rw [hR]; simp only [Matrix.mul_assoc]

/-- **Subalgebra locality for parallel ideal gates**: if at location `κ` the ideal step generator
decomposes as `HS = H_on + H_off` where `H_on` takes values in a `*-subalgebra` `𝒮` (e.g. operators
supported on the qubits of `κ`) containing `F.op u` (`u ∈ T κ`), `H_off` commutes with `H_on` and
with every element of `𝒮`, and a lab-frame coupling `h s` commutes with `A ⊗ 1` for all `A ∈ 𝒮`,
then `interTerm HS h s` acts trivially at `κ`. -/
theorem actsTriviallyAt_interTerm_of_decomp (F : HermitianErrorBasis V n) {K : Type}
    (T : K → Finset V)
    {HS H_on H_off : ℝ → Matrix n n ℂ} {h : ℝ → Matrix (n × B) (n × B) ℂ}
    (𝒮 : StarSubalgebra ℂ (Matrix n n ℂ)) {κ : K}
    (hsplit : ∀ s ∈ Set.Icc (0 : ℝ) 1, HS s = H_on s + H_off s)
    (hcOn : ContinuousOn H_on (Set.Icc 0 1)) (hcOff : ContinuousOn H_off (Set.Icc 0 1))
    (hOnSa : ∀ s ∈ Set.Ico (0 : ℝ) 1, IsSelfAdjoint (H_on s))
    (hOffSa : ∀ s ∈ Set.Ico (0 : ℝ) 1, IsSelfAdjoint (H_off s))
    (hOnMem : ∀ s ∈ Set.Ico (0 : ℝ) 1, H_on s ∈ 𝒮)
    (hOffComm : ∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ A ∈ 𝒮, Commute (H_off s) A)
    (hTmem : ∀ u ∈ T κ, F.op u ∈ 𝒮)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hhComm : ∀ A ∈ 𝒮, (A ⊗ₖ (1 : Matrix B B ℂ)) * h s = h s * (A ⊗ₖ (1 : Matrix B B ℂ))) :
    ActsTriviallyAt F T (interTerm HS h s) κ := by
  have : Nontrivial (Matrix n n ℂ) := inferInstance
  have : NormOneClass (Matrix n n ℂ) := ⟨CStarRing.norm_one⟩
  have hcS : ContinuousOn HS (Set.Icc 0 1) := (hcOn.add hcOff).congr hsplit
  have hHSsa : ∀ t ∈ Set.Ico (0 : ℝ) 1, IsSelfAdjoint (HS t) := fun t ht => by
    rw [hsplit t (Set.Ico_subset_Icc_self ht)]
    exact (hOnSa t ht).add (hOffSa t ht)
  refine actsTriviallyAt_interTerm_of_conj F T hHSsa hcS hs fun u hu => ?_
  refine hhComm _ ?_
  have hsub : Set.Icc 0 s ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_right hs.2
  have hcOn_s : ContinuousOn H_on (Set.Icc 0 s) := hcOn.mono hsub
  have hcOff_s : ContinuousOn H_off (Set.Icc 0 s) := hcOff.mono hsub
  have hcAdd_s : ContinuousOn (fun t => H_on t + H_off t) (Set.Icc 0 s) := hcOn_s.add hcOff_s
  have hcomm_on_off : ∀ t ∈ Set.Ico 0 s, ∀ t' ∈ Set.Ico 0 s, Commute (H_on t) (H_off t') :=
    fun t ht t' ht' =>
      (hOffComm t' ⟨ht'.1, ht'.2.trans_le hs.2⟩ (H_on t)
        (hOnMem t ⟨ht.1, ht.2.trans_le hs.2⟩)).symm
  have hfac : dysonExp HS s = timeOrderedExp H_on s * timeOrderedExp H_off s := by
    rw [← timeOrderedExp_add_of_commute hs.1 hcOn_s hcOff_s hcomm_on_off,
      ← dysonExp_eq_timeOrderedExp hs.1 hcAdd_s]
    exact dysonExp_congr_Ico hs.1 fun t ht =>
      hsplit t (hsub (Set.Ico_subset_Icc_self ht))
  have hClosed : IsClosed (𝒮.toSubalgebra : Set (Matrix n n ℂ)) :=
    Submodule.isClosed_of_finiteDimensional (𝒮.toSubalgebra.toSubmodule)
  have hUonMem : timeOrderedExp H_on s ∈ 𝒮 :=
    timeOrderedExp_mem (S := 𝒮.toSubalgebra) hClosed hs.1 hcOn_s fun t ht =>
      hOnMem t ⟨ht.1, ht.2.trans_le hs.2⟩
  have hUoffU : timeOrderedExp H_off s ∈ unitary (Matrix n n ℂ) :=
    timeOrderedExp_mem_unitary hs.1 hcOff_s fun t ht =>
      hOffSa t ⟨ht.1, ht.2.trans_le hs.2⟩
  have hUoffComm : Commute (timeOrderedExp H_off s) (F.op u) := by
    have hmem := timeOrderedExp_mem (S := Subalgebra.centralizer ℂ {F.op u})
      (Set.isClosed_centralizer _) hs.1 hcOff_s fun t ht => by
        rw [Subalgebra.mem_centralizer_iff]
        rintro b rfl
        exact (hOffComm t ⟨ht.1, ht.2.trans_le hs.2⟩ (F.op u) (hTmem u hu)).symm.eq
    exact ((Subalgebra.mem_centralizer_iff ℂ).1 hmem (F.op u) rfl).symm
  have hUoffMul : timeOrderedExp H_off s * (timeOrderedExp H_off s)ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hUoffU
  rw [hfac, Matrix.conjTranspose_mul]
  have hsimp : timeOrderedExp H_on s * timeOrderedExp H_off s * F.op u *
        ((timeOrderedExp H_off s)ᴴ * (timeOrderedExp H_on s)ᴴ) =
      timeOrderedExp H_on s * F.op u * (timeOrderedExp H_on s)ᴴ := by
    calc timeOrderedExp H_on s * timeOrderedExp H_off s * F.op u *
            ((timeOrderedExp H_off s)ᴴ * (timeOrderedExp H_on s)ᴴ)
        = timeOrderedExp H_on s * (timeOrderedExp H_off s * F.op u) *
            (timeOrderedExp H_off s)ᴴ * (timeOrderedExp H_on s)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = timeOrderedExp H_on s * (F.op u * timeOrderedExp H_off s) *
            (timeOrderedExp H_off s)ᴴ * (timeOrderedExp H_on s)ᴴ := by
          rw [hUoffComm.eq]
      _ = timeOrderedExp H_on s * F.op u *
            (timeOrderedExp H_off s * (timeOrderedExp H_off s)ᴴ) *
            (timeOrderedExp H_on s)ᴴ := by simp only [Matrix.mul_assoc]
      _ = timeOrderedExp H_on s * F.op u * (timeOrderedExp H_on s)ᴴ := by
          rw [hUoffMul, Matrix.mul_one]
  rw [hsimp]
  exact 𝒮.mul_mem (𝒮.mul_mem hUonMem (hTmem u hu)) (star_mem (s := 𝒮) hUonMem)

/-- **Lab-frame continuous-time Hamiltonian theorem**: for a `D`-step circuit whose physical
lab-frame step Hamiltonians are `(HS i s ⊗ 1) + (1 ⊗ HB i s) + ∑ a, hSB i a s`, the evolution of
each step factors as `(G i ⊗ 1) * E i` with `G i = timeOrderedExp (HS i) 1`, and the
interaction-picture fault sets of the twirled run are local stochastic with squared rates
`(m κ * η) ^ 2`. -/
theorem isLocalStochastic_faultLaw_of_labHamiltonian (F : HermitianErrorBasis V n) {K : Type}
    [Fintype K] [DecidableEq K] (T : K → Finset V) {D : ℕ} (step : K → Fin D)
    {r : Fin D → ℕ}
    (HS : Fin D → ℝ → Matrix n n ℂ)
    (HB : Fin D → ℝ → Matrix B B ℂ)
    (hSB : ∀ i : Fin D, Fin (r i + 1) → ℝ → Matrix (n × B) (n × B) ℂ)
    (loc : ∀ i : Fin D, Fin (r i + 1) → K)
    (ψ : B → ℂ) (hψ : vecNormSq ψ = 1)
    (hHS : ∀ i s, IsSelfAdjoint (HS i s)) (hHB : ∀ i s, IsSelfAdjoint (HB i s))
    (hh : ∀ i a s, IsSelfAdjoint (hSB i a s))
    (hcS : ∀ i, ContinuousOn (HS i) (Set.Icc 0 1))
    (hcB : ∀ i, ContinuousOn (HB i) (Set.Icc 0 1))
    (hch : ∀ i a, ContinuousOn (hSB i a) (Set.Icc 0 1))
    (hcomm : ∀ κ a, loc (step κ) a ≠ κ → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ T κ,
      ((dysonExp (HS (step κ)) s * F.op u * (dysonExp (HS (step κ)) s)ᴴ) ⊗ₖ
          (1 : Matrix B B ℂ)) * hSB (step κ) a s =
        hSB (step κ) a s *
          ((dysonExp (HS (step κ)) s * F.op u * (dysonExp (HS (step κ)) s)ᴴ) ⊗ₖ
            (1 : Matrix B B ℂ)))
    {η : ℝ} (hη : ∀ i a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖hSB i a s‖ ≤ η)
    {m : K → ℝ} (hm : ∀ i κ, (#(univ.filter fun a : Fin (r i + 1) => loc i a = κ) : ℝ) ≤ m κ) :
    (∀ i, timeOrderedExp
        (fun s => (HS i s ⊗ₖ (1 : Matrix B B ℂ)) + ((1 : Matrix n n ℂ) ⊗ₖ HB i s) +
          ∑ a, hSB i a s) 1 =
      (timeOrderedExp (HS i) 1 ⊗ₖ (1 : Matrix B B ℂ)) *
        ∑ Ω, hamExpansion 0 (fun s => (1 : Matrix n n ℂ) ⊗ₖ HB i s)
          (fun a => interTerm (HS i) (hSB i a)) (loc i) Ω) ∧
    IsLocalStochastic
      (faultLaw F T step
        (fun i => hamExpansion 0 (fun s => (1 : Matrix n n ℂ) ⊗ₖ HB i s)
          (fun a => interTerm (HS i) (hSB i a)) (loc i)) ψ)
      (fun κ => (m κ * η) ^ 2) := by
  refine ⟨fun i => labEvol_eq_ideal_mul_error (HS i) (HB i) (hSB i) (loc i)
      (fun s _ => hHS i s) (hcS i) (hcB i) (hch i), ?_⟩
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
  exact isLocalStochastic_faultLaw_of_hamiltonian F T step 0 HB'
    (fun i a => interTerm (HS i) (hSB i a)) loc ψ hψ
    (fun _ _ => IsSelfAdjoint.zero _) hHB'sa
    (fun i a s => isSelfAdjoint_interTerm (HS i) (hh i a) s)
    (fun _ => continuousOn_const) hHB'c
    (fun i a => continuousOn_interTerm (hcS i) (hch i a))
    (fun _ _ _ _ => by simp)
    (fun κ s _ => actsTriviallyAt_one_kronecker F T (HB (step κ) s) κ)
    (fun κ a hne s hs =>
      actsTriviallyAt_interTerm_of_conj F T (fun t _ => hHS (step κ) t) (hcS (step κ)) hs
        (hcomm κ a hne s hs))
    (fun i a s hs =>
      (norm_interTerm_le (fun t _ => hHS i t) (hcS i) hs).trans (hη i a s hs))
    hm

/-- One lab-frame twirled step: apply opening Pauli `σ_u ⊗ 1`, then the raw physical evolution
`U_lab`, then the closing Pauli `(G σ_u Gᴴ) ⊗ 1`. -/
def labTwirlStepOp (F : HermitianErrorBasis V n) (G : Matrix n n ℂ)
    (U_lab : Matrix (n × B) (n × B) ℂ) (u : V) : Matrix (n × B) (n × B) ℂ :=
  ((G * F.op u * Gᴴ) ⊗ₖ (1 : Matrix B B ℂ)) * U_lab * (F.op u ⊗ₖ (1 : Matrix B B ℂ))

/-- The `D`-step lab-frame twirled evolution operator for raw physical step evolutions `U_lab` and
ideal step gates `G` (step `0` first). -/
def labTwirledRunOp (F : HermitianErrorBasis V n) : (D : ℕ) → (Fin D → Matrix n n ℂ) →
    (Fin D → Matrix (n × B) (n × B) ℂ) → (Fin D → V) → Matrix (n × B) (n × B) ℂ
  | 0, _, _, _ => 1
  | D + 1, G, U_lab, u =>
      labTwirledRunOp F D (fun i => G i.succ) (fun i => U_lab i.succ) (fun i => u i.succ) *
        labTwirlStepOp F (G 0) (U_lab 0) (u 0)

omit [Nonempty n] in
/-- Whenever each ideal gate `G i` is unitary and `U_lab i = (G i ⊗ 1) * E i`, the lab-frame
twirled evolution equals `twirledRunOp F D G E u`. -/
theorem labTwirledRunOp_eq_twirledRunOp (F : HermitianErrorBasis V n) :
    ∀ (D : ℕ) (G : Fin D → Matrix n n ℂ)
      (U_lab E : Fin D → Matrix (n × B) (n × B) ℂ)
      (_hG : ∀ i, (G i)ᴴ * G i = 1)
      (_hfac : ∀ i, U_lab i = (G i ⊗ₖ (1 : Matrix B B ℂ)) * E i)
      (u : Fin D → V),
      labTwirledRunOp F D G U_lab u = twirledRunOp F D G E u
  | 0, _, _, _, _, _, _ => rfl
  | D + 1, G, U_lab, E, hG, hfac, u => by
      simp only [labTwirledRunOp, twirledRunOp]
      rw [labTwirledRunOp_eq_twirledRunOp F D (fun i => G i.succ) (fun i => U_lab i.succ)
        (fun i => E i.succ) (fun i => hG i.succ) (fun i => hfac i.succ) (fun i => u i.succ)]
      congr 1
      rw [labTwirlStepOp, hfac 0, ← Matrix.mul_assoc,
        twirlStepOp_eq_closing F (hG 0) (E 0) (u 0)]

/-- **End-to-end Steane Clifford tower threshold directly on the raw lab-frame continuous-time
Hamiltonian twirled evolution**: each physical step is the raw time-ordered exponential `U_lab i`
of `(HS i s ⊗ 1) + (1 ⊗ HB i s) + ∑ a, hSB i a s`, sandwiched between opening Pauli `σ_{u_i} ⊗ 1`
and closing Pauli `(G_i σ_{u_i} G_iᴴ) ⊗ 1` (`labTwirledRunOp`) with `G_i = timeOrderedExp (HS i) 1`.
With coupling norm `≤ η`, at most `m` terms per location, and `m * η ≤ 1 / 573`, the Born-rule
outcome distribution is within `|C.L| * p_th * ((m * η)² / p_th) ^ (2 ^ l)` of the ideal one. -/
theorem steane_twirledRun_statDist_le_of_labHamiltonian {Out : Type} [Fintype Out] [DecidableEq Out]
    (F : HermitianErrorBasis V n)
    (C : STower.Circuit Out) (hC : HTower.PrepFirstH C.gates ∅ C.prog) (l : ℕ)
    (T : (STower.towerS C l).L → Finset V) {D : ℕ} (step : (STower.towerS C l).L → Fin D)
    {r : Fin D → ℕ}
    (HS : Fin D → ℝ → Matrix n n ℂ)
    (HB : Fin D → ℝ → Matrix B B ℂ)
    (hSB : ∀ i : Fin D, Fin (r i + 1) → ℝ → Matrix (n × B) (n × B) ℂ)
    (loc : ∀ i : Fin D, Fin (r i + 1) → (STower.towerS C l).L)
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
    (hcomm : ∀ κ a, loc (step κ) a ≠ κ → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ T κ,
      ((dysonExp (HS (step κ)) s * F.op u * (dysonExp (HS (step κ)) s)ᴴ) ⊗ₖ
          (1 : Matrix B B ℂ)) * hSB (step κ) a s =
        hSB (step κ) a s *
          ((dysonExp (HS (step κ)) s * F.op u * (dysonExp (HS (step κ)) s)ᴴ) ⊗ₖ
            (1 : Matrix B B ℂ)))
    {η m : ℝ} (hη0 : 0 ≤ η) (hm0 : 0 ≤ m) (hmη : m * η ≤ 1 / 573)
    (hη : ∀ i a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖hSB i a s‖ ≤ η)
    (hm : ∀ i κ, (#(univ.filter fun a : Fin (r i + 1) => loc i a = κ) : ℝ) ≤ m)
    (hψ : vecNormSq ψ = 1) :
    statDist
        (fun x => ((Fintype.card V : ℝ) ^ D)⁻¹ *
          ∑ u : Fin D → V,
            (((M x ⊗ₖ (1 : Matrix B B ℂ)) *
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
        (CSSTower.towerThreshold * ((m * η) ^ 2 / CSSTower.towerThreshold) ^ (2 ^ l)) := by
  have : Nontrivial (Matrix n n ℂ) := inferInstance
  have hG : ∀ i, (timeOrderedExp (HS i) 1)ᴴ * timeOrderedExp (HS i) 1 = 1 := fun i => by
    have hmem := timeOrderedExp_mem_unitary zero_le_one (hcS i) (fun s _ => hHS i s)
    simpa only [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hmem
  have hfac : ∀ i,
      timeOrderedExp
        (fun s => (HS i s ⊗ₖ (1 : Matrix B B ℂ)) + ((1 : Matrix n n ℂ) ⊗ₖ HB i s) +
          ∑ a, hSB i a s) 1 =
      (timeOrderedExp (HS i) 1 ⊗ₖ (1 : Matrix B B ℂ)) *
        timeOrderedExp
          (fun s => ((1 : Matrix n n ℂ) ⊗ₖ HB i s) + ∑ a, interTerm (HS i) (hSB i a) s) 1 := by
    intro i
    have hHB'c : ContinuousOn (fun s => (1 : Matrix n n ℂ) ⊗ₖ HB i s) (Set.Icc 0 1) := by
      let L : Matrix B B ℂ →ₗ[ℂ] Matrix (n × B) (n × B) ℂ :=
        { toFun := fun X => (1 : Matrix n n ℂ) ⊗ₖ X
          map_add' := fun X Y => Matrix.kronecker_add _ _ _
          map_smul' := fun c X => Matrix.kronecker_smul _ _ _ }
      exact (LinearMap.continuous_of_finiteDimensional L).comp_continuousOn (hcB i)
    rw [labEvol_eq_ideal_mul_error (HS i) (HB i) (hSB i) (loc i)
      (fun s _ => hHS i s) (hcS i) (hcB i) (hch i),
      sum_hamExpansion 0 (fun s => (1 : Matrix n n ℂ) ⊗ₖ HB i s)
        (fun a => interTerm (HS i) (hSB i a)) (loc i)
        continuousOn_const hHB'c (fun a => continuousOn_interTerm (hcS i) (hch i a))]
    congr 2
    funext s
    simp only [Pi.zero_apply, zero_add]
  have heq : ∀ u,
      labTwirledRunOp F D (fun i => timeOrderedExp (HS i) 1)
        (fun i => timeOrderedExp
          (fun s => (HS i s ⊗ₖ (1 : Matrix B B ℂ)) + ((1 : Matrix n n ℂ) ⊗ₖ HB i s) +
            ∑ a, hSB i a s) 1) u =
      twirledRunOp F D (fun i => timeOrderedExp (HS i) 1)
        (fun i => timeOrderedExp
          (fun s => ((1 : Matrix n n ℂ) ⊗ₖ HB i s) + ∑ a, interTerm (HS i) (hSB i a) s) 1) u :=
    labTwirledRunOp_eq_twirledRunOp F D _ _ _ hG hfac
  simp_rw [heq]
  exact steane_twirledRun_statDist_le_of_hamiltonian F C hC l T step
    (fun i => timeOrderedExp (HS i) 1) HB (fun i a => interTerm (HS i) (hSB i a)) loc
    ρS M ψ fault hborn hfault hHB
    (fun i a s => isSelfAdjoint_interTerm (HS i) (hh i a) s) hcB
    (fun i a => continuousOn_interTerm (hcS i) (hch i a))
    (fun κ a hne s hs =>
      actsTriviallyAt_interTerm_of_conj F T (fun t _ => hHS (step κ) t) (hcS (step κ)) hs
        (hcomm κ a hne s hs))
    hη0 hm0 hmη
    (fun i a s hs =>
      (norm_interTerm_le (fun t _ => hHS i t) (hcS i) hs).trans (hη i a s hs))
    hm hψ

/-- **End-to-end AGP tower threshold directly on the raw lab-frame continuous-time Hamiltonian
twirled evolution** (`labTwirledRunOp`), with squared amplitude threshold `m * η ≤ 1 / 198`. -/
theorem agp_twirledRun_statDist_le_of_labHamiltonian {Out : Type} [Fintype Out] [DecidableEq Out]
    (F : HermitianErrorBasis V n)
    (C : CSSTower.Circuit Out) (hC : AGP.Reset ∅ C.prog) (k : ℕ)
    (T : (AGP.tower (AGP.ofCircuit C) k).L → Finset V)
    {D : ℕ} (step : (AGP.tower (AGP.ofCircuit C) k).L → Fin D)
    {r : Fin D → ℕ}
    (HS : Fin D → ℝ → Matrix n n ℂ)
    (HB : Fin D → ℝ → Matrix B B ℂ)
    (hSB : ∀ i : Fin D, Fin (r i + 1) → ℝ → Matrix (n × B) (n × B) ℂ)
    (loc : ∀ i : Fin D, Fin (r i + 1) → (AGP.tower (AGP.ofCircuit C) k).L)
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
    (hcomm : ∀ κ a, loc (step κ) a ≠ κ → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ T κ,
      ((dysonExp (HS (step κ)) s * F.op u * (dysonExp (HS (step κ)) s)ᴴ) ⊗ₖ
          (1 : Matrix B B ℂ)) * hSB (step κ) a s =
        hSB (step κ) a s *
          ((dysonExp (HS (step κ)) s * F.op u * (dysonExp (HS (step κ)) s)ᴴ) ⊗ₖ
            (1 : Matrix B B ℂ)))
    {η m : ℝ} (hη0 : 0 ≤ η) (hm0 : 0 ≤ m) (hmη : m * η ≤ 1 / 198)
    (hη : ∀ i a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖hSB i a s‖ ≤ η)
    (hm : ∀ i κ, (#(univ.filter fun a : Fin (r i + 1) => loc i a = κ) : ℝ) ≤ m)
    (hψ : vecNormSq ψ = 1) :
    statDist
        (fun x => ((Fintype.card V : ℝ) ^ D)⁻¹ *
          ∑ u : Fin D → V,
            (((M x ⊗ₖ (1 : Matrix B B ℂ)) *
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
      Fintype.card C.L * ((38923 * (m * η) ^ 2) ^ (2 ^ k) / 38923) := by
  have : Nontrivial (Matrix n n ℂ) := inferInstance
  have hG : ∀ i, (timeOrderedExp (HS i) 1)ᴴ * timeOrderedExp (HS i) 1 = 1 := fun i => by
    have hmem := timeOrderedExp_mem_unitary zero_le_one (hcS i) (fun s _ => hHS i s)
    simpa only [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hmem
  have hfac : ∀ i,
      timeOrderedExp
        (fun s => (HS i s ⊗ₖ (1 : Matrix B B ℂ)) + ((1 : Matrix n n ℂ) ⊗ₖ HB i s) +
          ∑ a, hSB i a s) 1 =
      (timeOrderedExp (HS i) 1 ⊗ₖ (1 : Matrix B B ℂ)) *
        timeOrderedExp
          (fun s => ((1 : Matrix n n ℂ) ⊗ₖ HB i s) + ∑ a, interTerm (HS i) (hSB i a) s) 1 := by
    intro i
    have hHB'c : ContinuousOn (fun s => (1 : Matrix n n ℂ) ⊗ₖ HB i s) (Set.Icc 0 1) := by
      let L : Matrix B B ℂ →ₗ[ℂ] Matrix (n × B) (n × B) ℂ :=
        { toFun := fun X => (1 : Matrix n n ℂ) ⊗ₖ X
          map_add' := fun X Y => Matrix.kronecker_add _ _ _
          map_smul' := fun c X => Matrix.kronecker_smul _ _ _ }
      exact (LinearMap.continuous_of_finiteDimensional L).comp_continuousOn (hcB i)
    rw [labEvol_eq_ideal_mul_error (HS i) (HB i) (hSB i) (loc i)
      (fun s _ => hHS i s) (hcS i) (hcB i) (hch i),
      sum_hamExpansion 0 (fun s => (1 : Matrix n n ℂ) ⊗ₖ HB i s)
        (fun a => interTerm (HS i) (hSB i a)) (loc i)
        continuousOn_const hHB'c (fun a => continuousOn_interTerm (hcS i) (hch i a))]
    congr 2
    funext s
    simp only [Pi.zero_apply, zero_add]
  have heq : ∀ u,
      labTwirledRunOp F D (fun i => timeOrderedExp (HS i) 1)
        (fun i => timeOrderedExp
          (fun s => (HS i s ⊗ₖ (1 : Matrix B B ℂ)) + ((1 : Matrix n n ℂ) ⊗ₖ HB i s) +
            ∑ a, hSB i a s) 1) u =
      twirledRunOp F D (fun i => timeOrderedExp (HS i) 1)
        (fun i => timeOrderedExp
          (fun s => ((1 : Matrix n n ℂ) ⊗ₖ HB i s) + ∑ a, interTerm (HS i) (hSB i a) s) 1) u :=
    labTwirledRunOp_eq_twirledRunOp F D _ _ _ hG hfac
  simp_rw [heq]
  exact agp_twirledRun_statDist_le_of_hamiltonian F C hC k T step
    (fun i => timeOrderedExp (HS i) 1) HB (fun i a => interTerm (HS i) (hSB i a)) loc
    ρS M ψ fault hborn hfault hHB
    (fun i a s => isSelfAdjoint_interTerm (HS i) (hh i a) s) hcB
    (fun i a => continuousOn_interTerm (hcS i) (hch i a))
    (fun κ a hne s hs =>
      actsTriviallyAt_interTerm_of_conj F T (fun t _ => hHS (step κ) t) (hcS (step κ)) hs
        (hcomm κ a hne s hs))
    hη0 hm0 hmη
    (fun i a s hs =>
      (norm_interTerm_le (fun t _ => hHS i t) (hcS i) hs).trans (hη i a s hs))
    hm hψ

end LabFrame

/-! ### Part 4: R4 biased continuous-time Hamiltonian expansion (`aZ = ηZ + ηX`, `aX = ηX`) -/

section BiasedHamiltonian

open PhaseCodeThreshold

variable {V n B L : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] [Nonempty n]
  [Fintype B] [DecidableEq B] [Fintype L] [DecidableEq L]

/-- The path weight of a twirled run expressed directly in terms of the step error operators
`E : Fin D → Matrix (n × B) (n × B) ℂ` (independent of how each `E i` is expanded into fault-path
operators `W i`). -/
noncomputable def pathWeightOp (F : HermitianErrorBasis V n) {D : ℕ}
    (E : Fin D → Matrix (n × B) (n × B) ℂ) (ψ : B → ℂ) (σ : Fin D → V) : ℝ :=
  vecNormSq (pathVec D (fun i v => bathCoeff F (E i) v) σ ψ)

open scoped Classical in
/-- The law of the fault set `faultSet F T step σ` expressed directly in terms of the step error
operators `E`. -/
noncomputable def faultLawOp (F : HermitianErrorBasis V n) {K : Type} [Fintype K] [DecidableEq K]
    (T : K → Finset V) {D : ℕ} (step : K → Fin D)
    (E : Fin D → Matrix (n × B) (n × B) ℂ) (ψ : B → ℂ) (Φ : Finset K) : ℝ :=
  ∑ σ with faultSet F T step σ = Φ, pathWeightOp F E ψ σ

omit [Nonempty n] [DecidableEq B] in
theorem pathWeightOp_nonneg (F : HermitianErrorBasis V n) {D : ℕ}
    (E : Fin D → Matrix (n × B) (n × B) ℂ) (ψ : B → ℂ) (σ : Fin D → V) :
    0 ≤ pathWeightOp F E ψ σ :=
  vecNormSq_nonneg _

omit [Nonempty n] [DecidableEq B] in
open scoped Classical in
theorem faultLawOp_nonneg (F : HermitianErrorBasis V n) {K : Type} [Fintype K] [DecidableEq K]
    (T : K → Finset V) {D : ℕ} (step : K → Fin D)
    (E : Fin D → Matrix (n × B) (n × B) ℂ) (ψ : B → ℂ) (Φ : Finset K) :
    0 ≤ faultLawOp F T step E ψ Φ :=
  sum_nonneg fun σ _ => pathWeightOp_nonneg F E ψ σ

omit [Nonempty n] [DecidableEq B] in
theorem pathWeight_eq_pathWeightOp (F : HermitianErrorBasis V n) {K : Type} [Fintype K]
    {D : ℕ} (W : Fin D → Finset K → Matrix (n × B) (n × B) ℂ)
    (E : Fin D → Matrix (n × B) (n × B) ℂ) (hWE : ∀ i, ∑ Ω, W i Ω = E i) (ψ : B → ℂ)
    (σ : Fin D → V) :
    pathWeight F W ψ σ = pathWeightOp F E ψ σ := by
  unfold pathWeight pathWeightOp
  simp only [hWE]

omit [Nonempty n] [DecidableEq B] in
open scoped Classical in
theorem sum_faultLawOp_superset (F : HermitianErrorBasis V n) {K : Type} [Fintype K] [DecidableEq K]
    (T : K → Finset V) {D : ℕ} (step : K → Fin D)
    (E : Fin D → Matrix (n × B) (n × B) ℂ) (ψ : B → ℂ) (M : Finset K) :
    ∑ Φ with M ⊆ Φ, faultLawOp F T step E ψ Φ =
      ∑ σ with M ⊆ faultSet F T step σ, pathWeightOp F E ψ σ := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := univ.filter fun Φ => M ⊆ Φ)
    (g := faultSet F T step) (fun σ hσ => by simpa using hσ)]
  refine sum_congr rfl fun Φ hΦ => ?_
  unfold faultLawOp
  rw [Finset.filter_filter]
  refine sum_congr (Finset.filter_congr fun σ _ => ?_) fun _ _ => rfl
  exact ⟨fun h => ⟨h ▸ (mem_filter.mp hΦ).2, h⟩, fun h => h.2⟩

/-- The single-step error unitary generated by a biased continuous-time Hamiltonian
`HB s + ∑ a, (hZ a s + hX a s)`. -/
noncomputable def biasedStepEvol {r : ℕ} (HB : ℝ → Matrix (n × B) (n × B) ℂ)
    (hZ hX : Fin (r + 1) → ℝ → Matrix (n × B) (n × B) ℂ) : Matrix (n × B) (n × B) ℂ :=
  timeOrderedExp (fun s => HB s + ∑ a, (hZ a s + hX a s)) 1

open scoped Classical in
/-- **R4 phase-fault superset bound (Expansion 1)**: treating `hZ i a + hX i a` as one coupling
term per slot with norm `≤ ηZ + ηX`, the probability that every location in `S : Finset L` suffers
a phase fault (detected by `TX`) is at most `(∏ ℓ ∈ S, (m ℓ * (ηZ + ηX)) ^ 2) * vecNormSq ψ`. -/
theorem biasedHamiltonian_phase_superset_le (F : HermitianErrorBasis V n)
    (TX TZ : L → Finset V) {D : ℕ} (stepL : L → Fin D)
    {r : Fin D → ℕ}
    (HB : Fin D → ℝ → Matrix (n × B) (n × B) ℂ)
    (hZ hX : ∀ i : Fin D, Fin (r i + 1) → ℝ → Matrix (n × B) (n × B) ℂ)
    (loc : ∀ i : Fin D, Fin (r i + 1) → L)
    (ψ : B → ℂ)
    (hHB : ∀ i s, IsSelfAdjoint (HB i s))
    (hhZ : ∀ i a s, IsSelfAdjoint (hZ i a s))
    (hhX : ∀ i a s, IsSelfAdjoint (hX i a s))
    (hcB : ∀ i, ContinuousOn (HB i) (Set.Icc 0 1))
    (hchZ : ∀ i a, ContinuousOn (hZ i a) (Set.Icc 0 1))
    (hchX : ∀ i a, ContinuousOn (hX i a) (Set.Icc 0 1))
    (hBX : ∀ ℓ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ActsTriviallyAt F TX (HB (stepL ℓ) s) ℓ)
    (hZX : ∀ ℓ a, loc (stepL ℓ) a ≠ ℓ → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ActsTriviallyAt F TX (hZ (stepL ℓ) a s) ℓ)
    (hXX : ∀ ℓ a, loc (stepL ℓ) a ≠ ℓ → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ActsTriviallyAt F TX (hX (stepL ℓ) a s) ℓ)
    {ηZ ηX : ℝ}
    (hηZ : ∀ i a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖hZ i a s‖ ≤ ηZ)
    (hηX : ∀ i a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖hX i a s‖ ≤ ηX)
    {m : L → ℝ} (hm : ∀ i ℓ, (#(univ.filter fun a : Fin (r i + 1) => loc i a = ℓ) : ℝ) ≤ m ℓ)
    (S : Finset L) :
    ∑ Φ with S.map Function.Embedding.inl ⊆ Φ,
        faultLawOp F (Sum.elim TX TZ) (Sum.elim stepL stepL)
          (fun i => biasedStepEvol (HB i) (hZ i) (hX i)) ψ Φ ≤
      (∏ ℓ ∈ S, (m ℓ * (ηZ + ηX)) ^ 2) * vecNormSq ψ := by
  let WZ : Fin D → Finset L → Matrix (n × B) (n × B) ℂ :=
    fun i => hamExpansion 0 (HB i) (fun a s => hZ i a s + hX i a s) (loc i)
  have hsum : ∀ i, ∑ Ω, WZ i Ω = biasedStepEvol (HB i) (hZ i) (hX i) := fun i => by
    simpa [WZ, biasedStepEvol, zero_add] using
      sum_hamExpansion (HS := 0) (HB := HB i) (h := fun a s => hZ i a s + hX i a s)
        (loc := loc i) continuousOn_const (hcB i) (fun a => (hchZ i a).add (hchX i a))
  have hlocZ : IsLocalExpansion F TX stepL WZ :=
    isLocalExpansion_hamExpansion F TX stepL 0 HB (fun i a s => hZ i a s + hX i a s) loc
      (fun _ => continuousOn_const) hcB (fun i a => (hchZ i a).add (hchX i a))
      (fun _ _ _ _ => by simp) hBX
      (fun ℓ a hne s hs u hu => by
        rw [Matrix.mul_add, Matrix.add_mul, hZX ℓ a hne s hs u hu, hXX ℓ a hne s hs u hu])
  have hlbZ : ∀ i, IsLocallyBounded (WZ i) (fun ℓ => m ℓ * (ηZ + ηX)) := fun i =>
    isLocallyBounded_hamExpansion 0 (HB i) (fun a s => hZ i a s + hX i a s) (loc i)
      (fun _ => IsSelfAdjoint.zero _) (hHB i) (fun a s => (hhZ i a s).add (hhX i a s))
      continuousOn_const (hcB i) (fun a => (hchZ i a).add (hchX i a))
      (fun a s hs => (norm_add_le _ _).trans (add_le_add (hηZ i a s hs) (hηX i a s hs)))
      (hm i)
  rw [sum_faultLawOp_superset]
  have hiff : ∀ σ : Fin D → V,
      S.map Function.Embedding.inl ⊆ faultSet F (Sum.elim TX TZ) (Sum.elim stepL stepL) σ ↔
        S ⊆ faultSet F TX stepL σ := fun σ => by
    simp only [faultSet, subset_iff, mem_map, mem_filter, mem_univ, true_and,
      Function.Embedding.inl_apply]
    constructor
    · intro h ℓ hℓ
      exact h ⟨ℓ, hℓ, rfl⟩
    · rintro h _ ⟨ℓ, hℓ, rfl⟩
      exact h hℓ
  rw [Finset.filter_congr fun σ _ => hiff σ]
  simp_rw [← pathWeight_eq_pathWeightOp F WZ _ hsum ψ]
  exact sum_pathWeight_le F TX stepL WZ ψ hlocZ hlbZ S

open scoped Classical in
/-- **R4 non-phase-fault superset bound (Expansion 2)**: moving `∑ a, hZ i a s` into the
unperturbed generator `HS` (since every `hZ` commutes with every `Z`-type test operator `TZ`,
even at its own location!) and expanding only `hX i a` (with norm `≤ ηX`) gives a second expansion
of the *exact same* unitary `biasedStepEvol`, proving that the probability that every location in
`U : Finset L` suffers a non-phase fault (detected by `TZ`) is at most
`(∏ ℓ ∈ U, (m ℓ * ηX) ^ 2) * vecNormSq ψ`. -/
theorem biasedHamiltonian_nonPhase_superset_le (F : HermitianErrorBasis V n)
    (TX TZ : L → Finset V) {D : ℕ} (stepL : L → Fin D)
    {r : Fin D → ℕ}
    (HB : Fin D → ℝ → Matrix (n × B) (n × B) ℂ)
    (hZ hX : ∀ i : Fin D, Fin (r i + 1) → ℝ → Matrix (n × B) (n × B) ℂ)
    (loc : ∀ i : Fin D, Fin (r i + 1) → L)
    (ψ : B → ℂ)
    (hHB : ∀ i s, IsSelfAdjoint (HB i s))
    (hhZ : ∀ i a s, IsSelfAdjoint (hZ i a s))
    (hhX : ∀ i a s, IsSelfAdjoint (hX i a s))
    (hcB : ∀ i, ContinuousOn (HB i) (Set.Icc 0 1))
    (hchZ : ∀ i a, ContinuousOn (hZ i a) (Set.Icc 0 1))
    (hchX : ∀ i a, ContinuousOn (hX i a) (Set.Icc 0 1))
    (hBZ : ∀ ℓ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ActsTriviallyAt F TZ (HB (stepL ℓ) s) ℓ)
    (hZZ : ∀ ℓ a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ActsTriviallyAt F TZ (hZ (stepL ℓ) a s) ℓ)
    (hXZ : ∀ ℓ a, loc (stepL ℓ) a ≠ ℓ → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ActsTriviallyAt F TZ (hX (stepL ℓ) a s) ℓ)
    {ηX : ℝ} (hηX : ∀ i a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖hX i a s‖ ≤ ηX)
    {m : L → ℝ} (hm : ∀ i ℓ, (#(univ.filter fun a : Fin (r i + 1) => loc i a = ℓ) : ℝ) ≤ m ℓ)
    (U : Finset L) :
    ∑ Φ with U.map Function.Embedding.inr ⊆ Φ,
        faultLawOp F (Sum.elim TX TZ) (Sum.elim stepL stepL)
          (fun i => biasedStepEvol (HB i) (hZ i) (hX i)) ψ Φ ≤
      (∏ ℓ ∈ U, (m ℓ * ηX) ^ 2) * vecNormSq ψ := by
  let HS_Z : Fin D → ℝ → Matrix (n × B) (n × B) ℂ := fun i s => ∑ a, hZ i a s
  let WX : Fin D → Finset L → Matrix (n × B) (n × B) ℂ :=
    fun i => hamExpansion (HS_Z i) (HB i) (hX i) (loc i)
  have hcZ : ∀ i, ContinuousOn (HS_Z i) (Set.Icc 0 1) := fun i =>
    continuousOn_finsetSum _ fun a _ => hchZ i a
  have hsum : ∀ i, ∑ Ω, WX i Ω = biasedStepEvol (HB i) (hZ i) (hX i) := fun i => by
    rw [sum_hamExpansion (HS_Z i) (HB i) (hX i) (loc i) (hcZ i) (hcB i) (hchX i)]
    unfold biasedStepEvol
    congr 1
    funext s
    simp only [HS_Z, Finset.sum_add_distrib]
    abel
  have hlocX : IsLocalExpansion F TZ stepL WX :=
    isLocalExpansion_hamExpansion F TZ stepL HS_Z HB hX loc hcZ hcB hchX
      (fun ℓ s hs u hu => by
        simp only [HS_Z, Matrix.mul_sum, Matrix.sum_mul]
        exact sum_congr rfl fun a _ => hZZ ℓ a s hs u hu)
      hBZ hXZ
  have hlbX : ∀ i, IsLocallyBounded (WX i) (fun ℓ => m ℓ * ηX) := fun i =>
    isLocallyBounded_hamExpansion (HS_Z i) (HB i) (hX i) (loc i)
      (fun s => isSelfAdjoint_sum _ fun a _ => hhZ i a s) (hHB i) (hhX i)
      (hcZ i) (hcB i) (hchX i) (hηX i) (hm i)
  rw [sum_faultLawOp_superset]
  have hiff : ∀ σ : Fin D → V,
      U.map Function.Embedding.inr ⊆ faultSet F (Sum.elim TX TZ) (Sum.elim stepL stepL) σ ↔
        U ⊆ faultSet F TZ stepL σ := fun σ => by
    simp only [faultSet, subset_iff, mem_map, mem_filter, mem_univ, true_and,
      Function.Embedding.inr_apply]
    constructor
    · intro h ℓ hℓ
      exact h ⟨ℓ, hℓ, rfl⟩
    · rintro h _ ⟨ℓ, hℓ, rfl⟩
      exact h hℓ
  rw [Finset.filter_congr fun σ _ => hiff σ]
  simp_rw [← pathWeight_eq_pathWeightOp F WX _ hsum ψ]
  exact sum_pathWeight_le F TZ stepL WX ψ hlocX hlbX U

open scoped Classical in
/-- **R4 biased continuous-time Hamiltonian bound for the phase-code protocol** (discharging the
abstract `IsLocalExpansion` and `IsLocallyBounded` hypotheses of
`TwirledHamiltonian.phaseCode_sum_isBad_le` from a continuous-time biased Hamiltonian
`HB + hZ + hX`, including `Y` faults): if every location has at most `M` coupling terms,
`‖hZ‖ ≤ ηZ`, `‖hX‖ ≤ ηX`,
and `hZ` commutes with all `Z`-type tests `TZ`, then an extended rectangle tolerating `t` phase
faults is bad with probability at most
`C(|L|, t + 1) * ((M * (ηZ + ηX)) ^ 2) ^ (t + 1) + |L| * (M * ηX) ^ 2`. For `M = 1`, this gives
exact amplitudes `aZ = ηZ + ηX` and `aX = ηX`. -/
theorem phaseCode_sum_isBad_le_of_biasedHamiltonian (F : HermitianErrorBasis V n)
    (TX TZ : L → Finset V) {D : ℕ} (stepL : L → Fin D)
    {r : Fin D → ℕ}
    (HB : Fin D → ℝ → Matrix (n × B) (n × B) ℂ)
    (hZ hX : ∀ i : Fin D, Fin (r i + 1) → ℝ → Matrix (n × B) (n × B) ℂ)
    (loc : ∀ i : Fin D, Fin (r i + 1) → L)
    (ψ : B → ℂ) (hψ : vecNormSq ψ = 1)
    (hHB : ∀ i s, IsSelfAdjoint (HB i s))
    (hhZ : ∀ i a s, IsSelfAdjoint (hZ i a s))
    (hhX : ∀ i a s, IsSelfAdjoint (hX i a s))
    (hcB : ∀ i, ContinuousOn (HB i) (Set.Icc 0 1))
    (hchZ : ∀ i a, ContinuousOn (hZ i a) (Set.Icc 0 1))
    (hchX : ∀ i a, ContinuousOn (hX i a) (Set.Icc 0 1))
    (hBX : ∀ ℓ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ActsTriviallyAt F TX (HB (stepL ℓ) s) ℓ)
    (hBZ : ∀ ℓ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ActsTriviallyAt F TZ (HB (stepL ℓ) s) ℓ)
    (hZX : ∀ ℓ a, loc (stepL ℓ) a ≠ ℓ → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ActsTriviallyAt F TX (hZ (stepL ℓ) a s) ℓ)
    (hZZ : ∀ ℓ a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ActsTriviallyAt F TZ (hZ (stepL ℓ) a s) ℓ)
    (hXX : ∀ ℓ a, loc (stepL ℓ) a ≠ ℓ → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ActsTriviallyAt F TX (hX (stepL ℓ) a s) ℓ)
    (hXZ : ∀ ℓ a, loc (stepL ℓ) a ≠ ℓ → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ActsTriviallyAt F TZ (hX (stepL ℓ) a s) ℓ)
    {ηZ ηX M : ℝ}
    (hηZ : ∀ i a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖hZ i a s‖ ≤ ηZ)
    (hηX : ∀ i a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖hX i a s‖ ≤ ηX)
    (hM : ∀ i ℓ, (#(univ.filter fun a : Fin (r i + 1) => loc i a = ℓ) : ℝ) ≤ M)
    {Good : (L → Pat) → Prop} {t : ℕ} (hG : ∀ ρ, count ρ ≤ t → Good ρ) :
    ∑ Φ with IsBad Good Φ,
        faultLawOp F (Sum.elim TX TZ) (Sum.elim stepL stepL)
          (fun i => biasedStepEvol (HB i) (hZ i) (hX i)) ψ Φ ≤
      ((Fintype.card L).choose (t + 1) : ℝ) * ((M * (ηZ + ηX)) ^ 2) ^ (t + 1) +
        Fintype.card L * (M * ηX) ^ 2 := by
  let w : Finset (L ⊕ L) → ℝ :=
    faultLawOp F (Sum.elim TX TZ) (Sum.elim stepL stepL)
      (fun i => biasedStepEvol (HB i) (hZ i) (hX i)) ψ
  have hw0 : ∀ Φ, 0 ≤ w Φ := faultLawOp_nonneg F _ _ _ ψ
  have hcov : ∑ Φ with IsBad Good Φ, w Φ ≤
      ∑ S ∈ malFamily (L := L) t, ∑ Φ with S ⊆ Φ, w Φ := by
    calc ∑ Φ with IsBad Good Φ, w Φ
        ≤ ∑ Φ with IsBad Good Φ, ∑ S ∈ malFamily (L := L) t with S ⊆ Φ, w Φ := by
          refine sum_le_sum fun Φ hΦ => ?_
          obtain ⟨S, hSm, hSΦ⟩ := exists_malFamily_subset hG (mem_filter.mp hΦ).2
          exact single_le_sum (fun _ _ => hw0 Φ) (mem_filter.mpr ⟨hSm, hSΦ⟩)
      _ = ∑ Φ with IsBad Good Φ, ∑ S ∈ malFamily (L := L) t, if S ⊆ Φ then w Φ else 0 := by
          refine sum_congr rfl fun Φ _ => sum_filter _ _
      _ = ∑ S ∈ malFamily (L := L) t, ∑ Φ with IsBad Good Φ, if S ⊆ Φ then w Φ else 0 :=
          Finset.sum_comm
      _ ≤ ∑ S ∈ malFamily (L := L) t, ∑ Φ : Finset (L ⊕ L), if S ⊆ Φ then w Φ else 0 := by
          refine sum_le_sum fun S _ =>
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun Φ _ _ => by
              split_ifs
              · exact hw0 Φ
              · exact le_rfl
      _ = ∑ S ∈ malFamily (L := L) t, ∑ Φ with S ⊆ Φ, w Φ := by
          refine sum_congr rfl fun S _ => (sum_filter _ _).symm
  have hnn : ∀ S : Finset (L ⊕ L), 0 ≤ ∑ Φ with S ⊆ Φ, w Φ := fun S =>
    sum_nonneg fun Φ _ => hw0 Φ
  have hU : ∑ S ∈ malFamily (L := L) t, ∑ Φ with S ⊆ Φ, w Φ ≤
      (∑ S ∈ (univ.powersetCard (t + 1)).image (fun S : Finset L => S.map Function.Embedding.inl),
        ∑ Φ with S ⊆ Φ, w Φ) +
      (∑ S ∈ univ.image (fun ℓ : L => ({Sum.inr ℓ} : Finset (L ⊕ L))),
        ∑ Φ with S ⊆ Φ, w Φ) :=
    (le_add_of_nonneg_right (sum_nonneg fun S _ => hnn S)).trans_eq sum_union_inter
  refine (hcov.trans hU).trans (add_le_add ?_ ?_)
  · refine (sum_image_le_sum_of_nonneg _ _ _ hnn).trans ?_
    have hterm : ∀ S ∈ (univ : Finset L).powersetCard (t + 1),
        ∑ Φ with S.map Function.Embedding.inl ⊆ Φ, w Φ ≤ ((M * (ηZ + ηX)) ^ 2) ^ (t + 1) := by
      intro S hS
      have hbd := biasedHamiltonian_phase_superset_le F TX TZ stepL HB hZ hX loc ψ
        hHB hhZ hhX hcB hchZ hchX hBX hZX hXX hηZ hηX hM S
      rw [hψ, mul_one, Finset.prod_const, (mem_powersetCard.mp hS).2] at hbd
      exact hbd
    calc ∑ S ∈ (univ : Finset L).powersetCard (t + 1),
            ∑ Φ with S.map Function.Embedding.inl ⊆ Φ, w Φ
        ≤ ∑ _S ∈ (univ : Finset L).powersetCard (t + 1), ((M * (ηZ + ηX)) ^ 2) ^ (t + 1) :=
          sum_le_sum hterm
      _ = ((Fintype.card L).choose (t + 1) : ℝ) * ((M * (ηZ + ηX)) ^ 2) ^ (t + 1) := by
          rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
  · refine (sum_image_le_sum_of_nonneg _ _ _ hnn).trans ?_
    have hterm : ∀ ℓ ∈ (univ : Finset L),
        ∑ Φ with ({Sum.inr ℓ} : Finset (L ⊕ L)) ⊆ Φ, w Φ ≤ (M * ηX) ^ 2 := by
      intro ℓ _
      have hsing : ({Sum.inr ℓ} : Finset (L ⊕ L)) =
          ({ℓ} : Finset L).map Function.Embedding.inr := by
        simp
      rw [hsing]
      have hbd := biasedHamiltonian_nonPhase_superset_le F TX TZ stepL HB hZ hX loc ψ
        hHB hhZ hhX hcB hchZ hchX hBZ hZZ hXZ hηX hM {ℓ}
      simpa [hψ] using hbd
    calc ∑ ℓ : L, ∑ Φ with ({Sum.inr ℓ} : Finset (L ⊕ L)) ⊆ Φ, w Φ
        ≤ ∑ _ℓ : L, (M * ηX) ^ 2 := sum_le_sum hterm
      _ = Fintype.card L * (M * ηX) ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul]

open scoped Classical in
/-- Specialization of `phaseCode_sum_isBad_le_of_biasedHamiltonian` to `M = 1` (at most one
coupling slot per location): exact amplitudes `aZ = ηZ + ηX` and `aX = ηX`. -/
theorem phaseCode_sum_isBad_le_of_biasedHamiltonian_one (F : HermitianErrorBasis V n)
    (TX TZ : L → Finset V) {D : ℕ} (stepL : L → Fin D)
    {r : Fin D → ℕ}
    (HB : Fin D → ℝ → Matrix (n × B) (n × B) ℂ)
    (hZ hX : ∀ i : Fin D, Fin (r i + 1) → ℝ → Matrix (n × B) (n × B) ℂ)
    (loc : ∀ i : Fin D, Fin (r i + 1) → L)
    (ψ : B → ℂ) (hψ : vecNormSq ψ = 1)
    (hHB : ∀ i s, IsSelfAdjoint (HB i s))
    (hhZ : ∀ i a s, IsSelfAdjoint (hZ i a s))
    (hhX : ∀ i a s, IsSelfAdjoint (hX i a s))
    (hcB : ∀ i, ContinuousOn (HB i) (Set.Icc 0 1))
    (hchZ : ∀ i a, ContinuousOn (hZ i a) (Set.Icc 0 1))
    (hchX : ∀ i a, ContinuousOn (hX i a) (Set.Icc 0 1))
    (hBX : ∀ ℓ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ActsTriviallyAt F TX (HB (stepL ℓ) s) ℓ)
    (hBZ : ∀ ℓ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ActsTriviallyAt F TZ (HB (stepL ℓ) s) ℓ)
    (hZX : ∀ ℓ a, loc (stepL ℓ) a ≠ ℓ → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ActsTriviallyAt F TX (hZ (stepL ℓ) a s) ℓ)
    (hZZ : ∀ ℓ a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ActsTriviallyAt F TZ (hZ (stepL ℓ) a s) ℓ)
    (hXX : ∀ ℓ a, loc (stepL ℓ) a ≠ ℓ → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ActsTriviallyAt F TX (hX (stepL ℓ) a s) ℓ)
    (hXZ : ∀ ℓ a, loc (stepL ℓ) a ≠ ℓ → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ActsTriviallyAt F TZ (hX (stepL ℓ) a s) ℓ)
    {ηZ ηX : ℝ}
    (hηZ : ∀ i a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖hZ i a s‖ ≤ ηZ)
    (hηX : ∀ i a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖hX i a s‖ ≤ ηX)
    (hM : ∀ i ℓ, #(univ.filter fun a : Fin (r i + 1) => loc i a = ℓ) ≤ 1)
    {Good : (L → Pat) → Prop} {t : ℕ} (hG : ∀ ρ, count ρ ≤ t → Good ρ) :
    ∑ Φ with IsBad Good Φ,
        faultLawOp F (Sum.elim TX TZ) (Sum.elim stepL stepL)
          (fun i => biasedStepEvol (HB i) (hZ i) (hX i)) ψ Φ ≤
      ((Fintype.card L).choose (t + 1) : ℝ) * ((ηZ + ηX) ^ 2) ^ (t + 1) +
        Fintype.card L * ηX ^ 2 := by
  simpa using phaseCode_sum_isBad_le_of_biasedHamiltonian F TX TZ stepL HB hZ hX loc ψ hψ
    hHB hhZ hhX hcB hchZ hchX hBX hBZ hZX hZZ hXX hXZ hηZ hηX
    (M := 1) (fun i ℓ => by exact_mod_cast hM i ℓ) hG

open scoped Classical in
/-- **R4 biased continuous-time Hamiltonian below the derived threshold surface**: if
`((M * (ηZ + ηX)) ^ 2, (M * ηX) ^ 2)` lies in `PhaseCodeThreshold.InDerivedRegion bp pT`, then
there is a phase-code length `2 t + 1` such that every extended rectangle `E ∈ ExRec.gateSet bp t`
tolerates `t` phase faults and has bad-rectangle probability strictly below `pT` for every biased
continuous-time Hamiltonian with parameters `(ηZ, ηX, M)`. -/
theorem phaseCode_sum_isBad_lt_of_biasedHamiltonian (F : HermitianErrorBasis V n)
    {bp : Bool} {pT ηZ ηX M : ℝ}
    (hreg : InDerivedRegion bp pT ((M * (ηZ + ηX)) ^ 2) ((M * ηX) ^ 2)) :
    ∃ t, ∀ E ∈ ExRec.gateSet bp t, E.IsFT t ∧
      ∀ (TX TZ : E.Loc → Finset V) {D : ℕ} (stepL : E.Loc → Fin D)
        {r : Fin D → ℕ}
        (HB : Fin D → ℝ → Matrix (n × B) (n × B) ℂ)
        (hZ hX : ∀ i : Fin D, Fin (r i + 1) → ℝ → Matrix (n × B) (n × B) ℂ)
        (loc : ∀ i : Fin D, Fin (r i + 1) → E.Loc)
        (ψ : B → ℂ),
        vecNormSq ψ = 1 →
        (∀ i s, IsSelfAdjoint (HB i s)) →
        (∀ i a s, IsSelfAdjoint (hZ i a s)) →
        (∀ i a s, IsSelfAdjoint (hX i a s)) →
        (∀ i, ContinuousOn (HB i) (Set.Icc 0 1)) →
        (∀ i a, ContinuousOn (hZ i a) (Set.Icc 0 1)) →
        (∀ i a, ContinuousOn (hX i a) (Set.Icc 0 1)) →
        (∀ ℓ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ActsTriviallyAt F TX (HB (stepL ℓ) s) ℓ) →
        (∀ ℓ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ActsTriviallyAt F TZ (HB (stepL ℓ) s) ℓ) →
        (∀ ℓ a, loc (stepL ℓ) a ≠ ℓ → ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ActsTriviallyAt F TX (hZ (stepL ℓ) a s) ℓ) →
        (∀ ℓ a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ActsTriviallyAt F TZ (hZ (stepL ℓ) a s) ℓ) →
        (∀ ℓ a, loc (stepL ℓ) a ≠ ℓ → ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ActsTriviallyAt F TX (hX (stepL ℓ) a s) ℓ) →
        (∀ ℓ a, loc (stepL ℓ) a ≠ ℓ → ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ActsTriviallyAt F TZ (hX (stepL ℓ) a s) ℓ) →
        (∀ i a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖hZ i a s‖ ≤ ηZ) →
        (∀ i a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖hX i a s‖ ≤ ηX) →
        (∀ i ℓ, (#(univ.filter fun a : Fin (r i + 1) => loc i a = ℓ) : ℝ) ≤ M) →
        ∑ Φ with IsBad E.Good Φ,
          faultLawOp F (Sum.elim TX TZ) (Sum.elim stepL stepL)
            (fun i => biasedStepEvol (HB i) (hZ i) (hX i)) ψ Φ < pT := by
  obtain ⟨t, ht⟩ := hreg
  refine ⟨t, fun E hE => ⟨ExRec.isFT_of_mem_gateSet hE,
    fun TX TZ D stepL r HB hZ hX loc ψ hψ hHB hhZ hhX hcB hchZ hchX hBX hBZ hZX hZZ hXX hXZ
      hηZ hηX hM => ?_⟩⟩
  have h1 := phaseCode_sum_isBad_le_of_biasedHamiltonian F TX TZ stepL HB hZ hX loc ψ hψ
    hHB hhZ hhX hcB hchZ hchX hBX hBZ hZX hZZ hXX hXZ hηZ hηX hM
    (ExRec.isFT_of_mem_gateSet hE)
  exact (h1.trans (failBound_mono (card_le_exRecSize hE) (sq_nonneg _) (sq_nonneg _))).trans_lt ht

open scoped Classical in
/-- **R4 bias-preserving lab-frame Hamiltonian theorem**: for a lab-frame biased continuous-time
Hamiltonian `(HS i s ⊗ 1) + (1 ⊗ HB i s) + ∑ a, (hZ i a s + hX i a s)` whose ideal gate
evolution `U_S(s) = dysonExp (HS i) s` is local for `TX`/`TZ` and **bias-preserving** (the
conjugated `Z`-type test operators `(U_S(s) σ_u U_S(s)ᴴ) ⊗ 1`, `u ∈ TZ ℓ`, commute with every `hZ`
term, even at `loc = ℓ`), the physical step evolution factors as `(G i ⊗ 1) * E i` and the bad
extended-rectangle probability is at most
`C(|L|, t + 1) * ((M * (ηZ + ηX)) ^ 2) ^ (t + 1) + |L| * (M * ηX) ^ 2`. -/
theorem phaseCode_sum_isBad_le_of_biasedLabHamiltonian (F : HermitianErrorBasis V n)
    (TX TZ : L → Finset V) {D : ℕ} (stepL : L → Fin D)
    {r : Fin D → ℕ}
    (HS : Fin D → ℝ → Matrix n n ℂ)
    (HB : Fin D → ℝ → Matrix B B ℂ)
    (hZ hX : ∀ i : Fin D, Fin (r i + 1) → ℝ → Matrix (n × B) (n × B) ℂ)
    (loc : ∀ i : Fin D, Fin (r i + 1) → L)
    (ψ : B → ℂ) (hψ : vecNormSq ψ = 1)
    (hHS : ∀ i s, IsSelfAdjoint (HS i s)) (hHB : ∀ i s, IsSelfAdjoint (HB i s))
    (hhZ : ∀ i a s, IsSelfAdjoint (hZ i a s)) (hhX : ∀ i a s, IsSelfAdjoint (hX i a s))
    (hcS : ∀ i, ContinuousOn (HS i) (Set.Icc 0 1))
    (hcB : ∀ i, ContinuousOn (HB i) (Set.Icc 0 1))
    (hchZ : ∀ i a, ContinuousOn (hZ i a) (Set.Icc 0 1))
    (hchX : ∀ i a, ContinuousOn (hX i a) (Set.Icc 0 1))
    (hZX : ∀ ℓ a, loc (stepL ℓ) a ≠ ℓ → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ TX ℓ,
      ((dysonExp (HS (stepL ℓ)) s * F.op u * (dysonExp (HS (stepL ℓ)) s)ᴴ) ⊗ₖ
          (1 : Matrix B B ℂ)) * hZ (stepL ℓ) a s =
        hZ (stepL ℓ) a s *
          ((dysonExp (HS (stepL ℓ)) s * F.op u * (dysonExp (HS (stepL ℓ)) s)ᴴ) ⊗ₖ
            (1 : Matrix B B ℂ)))
    (hZZ : ∀ ℓ a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ TZ ℓ,
      ((dysonExp (HS (stepL ℓ)) s * F.op u * (dysonExp (HS (stepL ℓ)) s)ᴴ) ⊗ₖ
          (1 : Matrix B B ℂ)) * hZ (stepL ℓ) a s =
        hZ (stepL ℓ) a s *
          ((dysonExp (HS (stepL ℓ)) s * F.op u * (dysonExp (HS (stepL ℓ)) s)ᴴ) ⊗ₖ
            (1 : Matrix B B ℂ)))
    (hXX : ∀ ℓ a, loc (stepL ℓ) a ≠ ℓ → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ TX ℓ,
      ((dysonExp (HS (stepL ℓ)) s * F.op u * (dysonExp (HS (stepL ℓ)) s)ᴴ) ⊗ₖ
          (1 : Matrix B B ℂ)) * hX (stepL ℓ) a s =
        hX (stepL ℓ) a s *
          ((dysonExp (HS (stepL ℓ)) s * F.op u * (dysonExp (HS (stepL ℓ)) s)ᴴ) ⊗ₖ
            (1 : Matrix B B ℂ)))
    (hXZ : ∀ ℓ a, loc (stepL ℓ) a ≠ ℓ → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ TZ ℓ,
      ((dysonExp (HS (stepL ℓ)) s * F.op u * (dysonExp (HS (stepL ℓ)) s)ᴴ) ⊗ₖ
          (1 : Matrix B B ℂ)) * hX (stepL ℓ) a s =
        hX (stepL ℓ) a s *
          ((dysonExp (HS (stepL ℓ)) s * F.op u * (dysonExp (HS (stepL ℓ)) s)ᴴ) ⊗ₖ
            (1 : Matrix B B ℂ)))
    {ηZ ηX M : ℝ}
    (hηZ : ∀ i a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖hZ i a s‖ ≤ ηZ)
    (hηX : ∀ i a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖hX i a s‖ ≤ ηX)
    (hM : ∀ i ℓ, (#(univ.filter fun a : Fin (r i + 1) => loc i a = ℓ) : ℝ) ≤ M)
    {Good : (L → Pat) → Prop} {t : ℕ} (hG : ∀ ρ, count ρ ≤ t → Good ρ) :
    (∀ i, timeOrderedExp
        (fun s => (HS i s ⊗ₖ (1 : Matrix B B ℂ)) + ((1 : Matrix n n ℂ) ⊗ₖ HB i s) +
          ∑ a, (hZ i a s + hX i a s)) 1 =
      (timeOrderedExp (HS i) 1 ⊗ₖ (1 : Matrix B B ℂ)) *
        biasedStepEvol (fun s => (1 : Matrix n n ℂ) ⊗ₖ HB i s)
          (fun a => interTerm (HS i) (hZ i a))
          (fun a => interTerm (HS i) (hX i a))) ∧
    ∑ Φ with IsBad Good Φ,
        faultLawOp F (Sum.elim TX TZ) (Sum.elim stepL stepL)
          (fun i => biasedStepEvol (fun s => (1 : Matrix n n ℂ) ⊗ₖ HB i s)
            (fun a => interTerm (HS i) (hZ i a))
            (fun a => interTerm (HS i) (hX i a))) ψ Φ ≤
      ((Fintype.card L).choose (t + 1) : ℝ) * ((M * (ηZ + ηX)) ^ 2) ^ (t + 1) +
        Fintype.card L * (M * ηX) ^ 2 := by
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
  refine ⟨fun i => ?_, ?_⟩
  · have hfac := labEvol_eq_ideal_mul_error (HS i) (HB i)
      (fun a s => hZ i a s + hX i a s) (loc i)
      (fun s _ => hHS i s) (hcS i) (hcB i) (fun a => (hchZ i a).add (hchX i a))
    rw [hfac]
    congr 1
    rw [sum_hamExpansion 0 (HB' i) (fun a => interTerm (HS i) (fun s => hZ i a s + hX i a s))
      (loc i) continuousOn_const (hHB'c i)
      (fun a => continuousOn_interTerm (hcS i) ((hchZ i a).add (hchX i a)))]
    unfold biasedStepEvol
    congr 1
    funext s
    simp only [Pi.zero_apply, zero_add]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    simp only [interTerm, Matrix.mul_add, Matrix.add_mul]
  · exact phaseCode_sum_isBad_le_of_biasedHamiltonian F TX TZ stepL HB'
      (fun i a => interTerm (HS i) (hZ i a))
      (fun i a => interTerm (HS i) (hX i a)) loc ψ hψ
      hHB'sa
      (fun i a s => isSelfAdjoint_interTerm (HS i) (hhZ i a) s)
      (fun i a s => isSelfAdjoint_interTerm (HS i) (hhX i a) s)
      hHB'c
      (fun i a => continuousOn_interTerm (hcS i) (hchZ i a))
      (fun i a => continuousOn_interTerm (hcS i) (hchX i a))
      (fun ℓ s _ => actsTriviallyAt_one_kronecker F TX (HB (stepL ℓ) s) ℓ)
      (fun ℓ s _ => actsTriviallyAt_one_kronecker F TZ (HB (stepL ℓ) s) ℓ)
      (fun ℓ a hne s hs =>
        actsTriviallyAt_interTerm_of_conj F TX (fun t _ => hHS (stepL ℓ) t) (hcS (stepL ℓ)) hs
          (hZX ℓ a hne s hs))
      (fun ℓ a s hs =>
        actsTriviallyAt_interTerm_of_conj F TZ (fun t _ => hHS (stepL ℓ) t) (hcS (stepL ℓ)) hs
          (hZZ ℓ a s hs))
      (fun ℓ a hne s hs =>
        actsTriviallyAt_interTerm_of_conj F TX (fun t _ => hHS (stepL ℓ) t) (hcS (stepL ℓ)) hs
          (hXX ℓ a hne s hs))
      (fun ℓ a hne s hs =>
        actsTriviallyAt_interTerm_of_conj F TZ (fun t _ => hHS (stepL ℓ) t) (hcS (stepL ℓ)) hs
          (hXZ ℓ a hne s hs))
      (fun i a s hs =>
        (norm_interTerm_le (fun t _ => hHS i t) (hcS i) hs).trans (hηZ i a s hs))
      (fun i a s hs =>
        (norm_interTerm_le (fun t _ => hHS i t) (hcS i) hs).trans (hηX i a s hs))
      hM hG

end BiasedHamiltonian

end TwirledHamiltonian
