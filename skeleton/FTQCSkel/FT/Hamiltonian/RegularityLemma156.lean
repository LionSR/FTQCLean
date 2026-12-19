/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.RegularityTimeOrdered

/-!
# Lemma 15.6 for Hamiltonians with no regularity in time

Definition 15.2 lets all terms of the Hamiltonian `H = H_S + H_B + ∑_a H_a` vary in time and
assumes nothing on the time dependence. This file proves Lemma 15.6 under the hypotheses that
make the evolution exist: the terms are Bochner integrable on `[0, D]` (strongly measurable,
`H_S` and `H_B` of integrable norm, the coupling terms of norm at most `η`). The evolution is the
Dyson series `NonMarkovianModel.dysonExp`.

The fault-path operators are defined directly in the limit: `U^Ξ` is the evolution of the
Hamiltonian with the coupling terms switched off at the (time step, term) pairs whose location
is outside `Ξ` (`NonMarkovianLimit.regEvolution`), and
`W_Ω = ∑_{Ξ ⊆ Ω} (-1) ^ (|Ω| - |Ξ|) U^Ξ` (`NonMarkovianLimit.regW`). For terms continuous on each
time step these are the limits `Δ → 0` of the operators `W_{Ω,Δ}` of the book
(`NonMarkovianLimit.regW_eq_limitW`, `NonMarkovianLimit.tendsto_fineW_of_stepwise`). For
integrable terms the products of eq. (15.43), which sample the terms at the times `j Δ`, need
not converge; the bounds are obtained from the continuous case by approximation in `L¹`.

## Main definitions

* `NonMarkovianLimit.regEvolution`: the evolution with ideal locations outside `Ξ`.
* `NonMarkovianLimit.regW`: the fault-path operators `W_Ω`.

## Main statements

* `NonMarkovianLimit.sum_regW`: eq. (15.39).
* `NonMarkovianLimit.sum_subset_regW`, `NonMarkovianLimit.regW_congr`: `W_Ω` performs the ideal
  operation at the locations outside `Ω`.
* `NonMarkovianLimit.norm_regW_le`: eq. (15.40).
* `NonMarkovianLimit.isLocallyBounded_regW`: eq. (15.42).
* `NonMarkovianLimit.regW_eq_limitW`: agreement with the limit operators for terms continuous on
  each time step.
* `NonMarkovianLimit.Model.faultPathExpansion_of_integrable`: Lemma 15.6 for the `1`-local error
  models of Definition 15.2 with integrable terms.

**Scope restriction (bounded bath Hamiltonian):** `H_B(s)` is an element of the algebra, a
bounded operator. Definition 15.2 allows any bath, whose Hamiltonian may be unbounded.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Lemma 15.6, eqs. (15.39)-(15.42) (p. 309), and the
remark after eq. (15.43) (p. 310).
-/

open Finset MeasureTheory

namespace NonMarkovianLimit

open NonMarkovianModel FaultPathExpansion

section Hamiltonian

variable {A : Type*} [CStarAlgebra A] {r : ℕ} (HS HB : ℝ → A) (h : Fin (r + 1) → ℝ → A)
  {Loc : Type*} [DecidableEq Loc] (cloc : ℕ → Fin (r + 1) → Loc)

/-- **The evolution with the interaction switched off outside `Ξ`**, for integrable terms: the
evolution over `[0, D]` of `H_S + H_B + ∑_a H_a`, the term `a` being kept at the times of the
steps `j` with `cloc j a ∈ Ξ` only. The locations outside `Ξ` evolve ideally. -/
noncomputable def regEvolution (D : ℕ) (Ξ : Finset Loc) : A :=
  dysonExp (fun s => HS s + HB s + ∑ a, switchOff h cloc Ξ a s) D

/-- **The fault-path operators** `W_Ω = ∑_{Ξ ⊆ Ω} (-1) ^ (|Ω| - |Ξ|) U^Ξ` of Lemma 15.6, for
integrable terms. -/
noncomputable def regW (D : ℕ) (Ω : Finset Loc) : A :=
  ∑ Ξ ∈ Ω.powerset, (-1 : ℤ) ^ (#Ω - #Ξ) • regEvolution HS HB h cloc D Ξ

-- SKEL unit=g15.rg_lemma156 size=S route=Möbius inversion on the powerset
/-- **`W_Ω` performs the ideal operation outside `Ω`** (Lemma 15.6): `∑_{Ξ ⊆ Ω} W_Ξ = U^Ω`, the
evolution with the interaction switched off outside `Ω`. No hypothesis is needed. -/
theorem sum_subset_regW (D : ℕ) (Ω : Finset Loc) :
    ∑ Ξ ∈ Ω.powerset, regW HS HB h cloc D Ξ = regEvolution HS HB h cloc D Ω := by
  sorry

-- SKEL unit=g15.rg_lemma156 size=S route=sum_subset_regW at univ; switchOff at univ is h
/-- **Eq. (15.39)**: `∑_Ω W_Ω` is the evolution `𝒯 exp (-i ∫₀ᴰ (H_S + H_B + ∑_a H_a))` of the
model. No hypothesis is needed. -/
theorem sum_regW [Fintype Loc] (D : ℕ) :
    ∑ Ω, regW HS HB h cloc D Ω = dysonExp (fun s => HS s + HB s + ∑ a, h a s) D := by
  sorry

variable {HS HB h cloc}

-- SKEL unit=g15.rg_lemma156 size=S route=dysonExp_congr_Ico for every Ξ ⊆ Ω
/-- **`W_Ω` depends only on the interaction at the locations of `Ω`** (Lemma 15.6, "performs the
correct ideal operation at locations `L ∉ Ω`"): two models whose interaction terms agree at all
the (time step, term) pairs belonging to locations of `Ω` have the same operator `W_Ω`. -/
theorem regW_congr {h' : Fin (r + 1) → ℝ → A} {D : ℕ} {Ω : Finset Loc}
    (hh : ∀ j < D, ∀ a, cloc j a ∈ Ω → ∀ s ∈ Set.Ico (0 : ℝ) 1, h a (j + s) = h' a (j + s)) :
    regW HS HB h cloc D Ω = regW HS HB h' cloc D Ω := by
  sorry

variable [Nontrivial A]

-- SKEL unit=g15.rg_lemma156 size=M route=dysonExp_eq_tprod_timeOrderedExp, exists_blockTerms_eqOn
/-- **For terms continuous on each time step the operators `W_Ω` are the limits `Δ → 0` of the
fault-path operators of the book** (`NonMarkovianLimit.limitW`,
`NonMarkovianLimit.tendsto_fineW_of_stepwise`). -/
theorem regW_eq_limitW {D : ℕ} (hcS : IsStepwiseContinuous HS D)
    (hcB : IsStepwiseContinuous HB D) (hch : ∀ a, IsStepwiseContinuous (h a) D)
    (Ω : Finset Loc) : regW HS HB h cloc D Ω = limitW HS HB h cloc D Ω := by
  sorry

-- SKEL unit=g15.rg_lemma156 size=M route=stepAverage of all terms; regW_eq_limitW; L¹ stability
/-- **The operators `W_Ω` of integrable terms are limits of those of terms continuous on each
time step** with the same self-adjointness and the same bound on the coupling: there are
`H_S^n`, `H_B^n`, `H_a^n`, continuous on each time step, self-adjoint, with `‖H_a^n‖ ≤ η`, such
that `U^Ξ_n → U^Ξ` for every `Ξ`. -/
theorem exists_tendsto_regEvolution {D : ℕ}
    (hHS : ∀ s, IsSelfAdjoint (HS s)) (hHB : ∀ s, IsSelfAdjoint (HB s))
    (hh : ∀ a s, IsSelfAdjoint (h a s)) (hiS : IntegrableOn HS (Set.Icc 0 (D : ℝ)))
    (hiB : IntegrableOn HB (Set.Icc 0 (D : ℝ)))
    (hmh : ∀ a, AEStronglyMeasurable (h a) (volume.restrict (Set.Icc 0 (D : ℝ))))
    {η : ℝ} (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) D, ‖h a s‖ ≤ η) :
    ∃ (HSn HBn : ℕ → ℝ → A) (hn : ℕ → Fin (r + 1) → ℝ → A),
      (∀ n, (∀ s, IsSelfAdjoint (HSn n s)) ∧ (∀ s, IsSelfAdjoint (HBn n s)) ∧
        (∀ a s, IsSelfAdjoint (hn n a s)) ∧ IsStepwiseContinuous (HSn n) D ∧
        IsStepwiseContinuous (HBn n) D ∧ (∀ a, IsStepwiseContinuous (hn n a) D) ∧
        ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) D, ‖hn n a s‖ ≤ η) ∧
      ∀ Ξ : Finset Loc, Filter.Tendsto
        (fun n => regEvolution (HSn n) (HBn n) (hn n) cloc D Ξ) Filter.atTop
        (nhds (regEvolution HS HB h cloc D Ξ)) := by
  sorry

-- SKEL unit=g15.rg_lemma156 size=S route=exists_tendsto_regEvolution, norm_limitW_le_of_stepwise
/-- **Eq. (15.40) for integrable terms**: `‖W_Ω‖ ≤ ∏_{L ∈ Ω} m_L η`, `m_L` the number of
(time step, term) pairs of the location `L`; this is `(m p) ^ |Ω|` for locations of at most `m`
pairs and noise strength `p`. The terms are self-adjoint, `H_S` and `H_B` are integrable on
`[0, D]` and the coupling terms are strongly measurable of norm at most `η`. -/
theorem norm_regW_le [Finite Loc] {D : ℕ} (hD : 1 ≤ D)
    (hHS : ∀ s, IsSelfAdjoint (HS s)) (hHB : ∀ s, IsSelfAdjoint (HB s))
    (hh : ∀ a s, IsSelfAdjoint (h a s)) (hiS : IntegrableOn HS (Set.Icc 0 (D : ℝ)))
    (hiB : IntegrableOn HB (Set.Icc 0 (D : ℝ)))
    (hmh : ∀ a, AEStronglyMeasurable (h a) (volume.restrict (Set.Icc 0 (D : ℝ))))
    {η : ℝ} (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) D, ‖h a s‖ ≤ η) (Ω : Finset Loc) :
    ‖regW HS HB h cloc D Ω‖ ≤ ∏ L ∈ Ω, locCount cloc D L * η := by
  sorry

-- SKEL unit=g15.rg_lemma156 size=S route=as norm_regW_le with isLocallyBounded_limitW_of_stepwise
/-- **Eq. (15.42) for integrable terms**: the `W_Ω` are locally bounded with the rate `m_L η` at
the location `L`: `‖∑_{Ξ ⊇ S} W_Ξ‖ ≤ ∏_{L ∈ S} m_L η`. -/
theorem isLocallyBounded_regW [Fintype Loc] {D : ℕ} (hD : 1 ≤ D)
    (hHS : ∀ s, IsSelfAdjoint (HS s)) (hHB : ∀ s, IsSelfAdjoint (HB s))
    (hh : ∀ a s, IsSelfAdjoint (h a s)) (hiS : IntegrableOn HS (Set.Icc 0 (D : ℝ)))
    (hiB : IntegrableOn HB (Set.Icc 0 (D : ℝ)))
    (hmh : ∀ a, AEStronglyMeasurable (h a) (volume.restrict (Set.Icc 0 (D : ℝ))))
    {η : ℝ} (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) D, ‖h a s‖ ≤ η) :
    IsLocallyBounded (regW HS HB h cloc D) fun L => locCount cloc D L * η := by
  sorry

end Hamiltonian

/-! ### Lemma 15.6 for the error models of Definition 15.2 with integrable terms -/

section ModelReg

open scoped Matrix.Norms.L2Operator

variable {Q B : Type*} [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B] [Nonempty B]

-- SKEL unit=g15.rg_lemma156 size=S route=as Model.tendsto_faultPathExpansion from the regW lemmas
/-- **Lemma 15.6 for a `1`-local non-Markovian error model with no regularity in time**
(Definition 15.2, eqs. (15.39)-(15.42)). Let the terms of the Hamiltonian be integrable on
`[0, D]`, `D ≥ 1`, the noise strength at most `η` during the `D` time steps, and `cloc τ q` the
location containing the qubit `q` at the time step `τ`; let `e` enumerate the qubits. Then the
operators `W_Ω` satisfy
* `∑_Ω W_Ω = 𝒯 exp (-i ∫₀ᴰ H)` (eq. (15.39));
* for every `Ω`, `∑_{Ξ ⊆ Ω} W_Ξ` is the evolution with the system-bath interaction switched off
  at the locations outside `Ω`: `W_Ω` performs the ideal operation outside `Ω`;
* `‖W_Ω‖ ≤ ∏_{L ∈ Ω} m_L η` (eq. (15.40)) and `‖∑_{Ξ ⊇ S} W_Ξ‖ ≤ ∏_{L ∈ S} m_L η`
  (eq. (15.42)), `m_L` the number of (time step, qubit) pairs of `L`.

**Scope restriction (finite-dimensional bath):** `NonMarkovianModel.Model` has a bath with a
finite basis; `NonMarkovianLimit.norm_regW_le` and `NonMarkovianLimit.isLocallyBounded_regW`
hold in every C⋆-algebra. -/
theorem Model.faultPathExpansion_of_integrable (M : Model Q B) (hM : M.IsLocal 1) {D : ℕ}
    (hD : 1 ≤ D) (hiS : IntegrableOn M.HS (Set.Icc 0 (D : ℝ)))
    (hiB : IntegrableOn M.HB (Set.Icc 0 (D : ℝ)))
    (hmT : ∀ T, AEStronglyMeasurable (M.HT T) (volume.restrict (Set.Icc 0 (D : ℝ)))) {η : ℝ}
    (hη : ∀ s ∈ Set.Icc (0 : ℝ) D, M.strengthAt s ≤ η) {Loc : Type*} [Fintype Loc]
    [DecidableEq Loc] (cloc : ℕ → Q → Loc) {r : ℕ} (e : Q ≃ Fin (r + 1)) :
    let h : Fin (r + 1) → ℝ → Matrix (Idx Q B) (Idx Q B) ℂ := fun a => M.HT {e.symm a}
    let cl : ℕ → Fin (r + 1) → Loc := fun τ a => cloc τ (e.symm a)
    ∑ Ω, regW M.HS M.HB h cl D Ω = dysonExp M.H D ∧
      (∀ Ω, ∑ Ξ ∈ Ω.powerset, regW M.HS M.HB h cl D Ξ = regEvolution M.HS M.HB h cl D Ω) ∧
      (∀ Ω, ‖regW M.HS M.HB h cl D Ω‖ ≤
        ∏ L ∈ Ω, #((range D ×ˢ (univ : Finset Q)).filter fun p => cloc p.1 p.2 = L) * η) ∧
      IsLocallyBounded (regW M.HS M.HB h cl D) fun L =>
        #((range D ×ˢ (univ : Finset Q)).filter fun p => cloc p.1 p.2 = L) * η := by
  sorry

end ModelReg

end NonMarkovianLimit
