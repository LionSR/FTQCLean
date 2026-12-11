/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.NonMarkovianLimit

/-!
# Lemma 15.6 for Hamiltonians continuous on each time step

`FTQCLean.FT.Assumptions.NonMarkovianLimit` proves Lemma 15.6 (Definition 15.2, eqs.
(15.39)-(15.42)) in the limit `Δ → 0` for Hamiltonian terms continuous on the whole interval
`[0, D]`. A system Hamiltonian that implements a different gate in each time step is not of this
kind: it jumps at the integer times. This file proves the same statements for terms that are
continuous on each time step: on `[j, j + 1)` each term agrees with a function continuous on the
closed step (`IsStepwiseContinuous`). A value exactly at an integer time belongs to the following
step.

The Riemann products over one step sample the times `k / K`, `k < K`, so only the values on
`[0, 1)` enter (`riemann_congr_Ico`, `splitRiemann_congr_Ico`, `timeOrderedExp_congr_Ico`), and
the Lie-Trotter formula holds for terms that agree on `[0, 1)` with continuous ones
(`tendsto_splitRiemann_of_eqOn`). The proofs of the limit statements then go through step by
step.

## Main definitions

* `NonMarkovianLimit.IsStepwiseContinuous`: continuity on each time step.

## Main statements

* `NonMarkovianLimit.IsStepwiseContinuous.of_continuousOn`: continuity on `[0, D]` implies it.
* `NonMarkovianLimit.tendsto_fineW_of_stepwise`: the limit `W_Ω` of the fault-path operators
  exists along the full sequence of fine steps.
* `NonMarkovianLimit.sum_subset_limitW_of_stepwise`: `W_Ω` performs the ideal operation outside
  `Ω`.
* `NonMarkovianLimit.sum_limitW_of_stepwise`: eq. (15.39), `∑_Ω W_Ω` is the time-ordered product
  of the evolutions of the time steps.
* `NonMarkovianLimit.norm_limitW_le_of_stepwise`: eq. (15.40).
* `NonMarkovianLimit.isLocallyBounded_limitW_of_stepwise`: eq. (15.42).

All of these are restricted to terms continuous on each time step; the book assumes no
regularity of the time dependence.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 and Lemma 15.6 (pp. 308-309).
-/

open Finset

namespace NonMarkovianLimit

open NonMarkovianModel FaultPathExpansion

section OneStep

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A]

omit [NormOneClass A] [CompleteSpace A] in
/-- The sample `k / N`, `k < N`, of a Riemann product over one step lies in `[0, 1)`. -/
theorem mul_one_div_mem_Ico {k N : ℕ} (hk : k < N) : (k : ℝ) * (1 / N) ∈ Set.Ico (0 : ℝ) 1 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine ⟨by positivity, ?_⟩
  rw [mul_one_div, div_lt_one hN]
  exact_mod_cast hk

omit [NormOneClass A] [CompleteSpace A] in
/-- A Riemann product over one step depends only on the generator on `[0, 1)`. -/
theorem riemann_congr_Ico {H G : ℝ → A} (hHG : Set.EqOn H G (Set.Ico 0 1)) (N : ℕ) :
    riemann H 1 N = riemann G 1 N := by
  unfold riemann
  exact tprod_congr fun k hk => by rw [hHG (mul_one_div_mem_Ico hk)]

omit [NormOneClass A] [CompleteSpace A] in
/-- The time-ordered exponential over one step depends only on the generator on `[0, 1)`. -/
theorem timeOrderedExp_congr_Ico {H G : ℝ → A} (hHG : Set.EqOn H G (Set.Ico 0 1)) :
    timeOrderedExp H 1 = timeOrderedExp G 1 := by
  unfold timeOrderedExp
  congr 1
  funext N
  exact riemann_congr_Ico hHG N

omit [NormOneClass A] [CompleteSpace A] in
/-- A split Riemann product over one step depends only on the terms on `[0, 1)`. -/
theorem splitRiemann_congr_Ico {n : ℕ} {F G : Fin n → ℝ → A}
    (hFG : ∀ i, Set.EqOn (F i) (G i) (Set.Ico 0 1)) (N : ℕ) :
    splitRiemann F 1 N = splitRiemann G 1 N := by
  unfold splitRiemann splitStep
  refine tprod_congr fun k hk => ?_
  congr 1
  exact List.ofFn_inj.mpr (funext fun i => by rw [hFG i (mul_one_div_mem_Ico hk)])

/-- **The Lie-Trotter formula over one step for terms agreeing on `[0, 1)` with continuous
ones** (eq. (15.43)). -/
theorem tendsto_splitRiemann_of_eqOn {n : ℕ} {F G : Fin n → ℝ → A}
    (hG : ∀ i, ContinuousOn (G i) (Set.Icc 0 1)) (hFG : ∀ i, Set.EqOn (F i) (G i) (Set.Ico 0 1)) :
    Filter.Tendsto (splitRiemann F 1) Filter.atTop
      (nhds (timeOrderedExp (fun s => ∑ i, F i s) 1)) := by
  have hsum : Set.EqOn (fun s => ∑ i, F i s) (fun s => ∑ i, G i s) (Set.Ico 0 1) :=
    fun s hs => sum_congr rfl fun i _ => hFG i hs
  rw [timeOrderedExp_congr_Ico hsum, show splitRiemann F 1 = splitRiemann G 1 from
    funext (splitRiemann_congr_Ico hFG)]
  exact tendsto_splitRiemann zero_le_one hG

end OneStep

section Hamiltonian

variable {A : Type*} [CStarAlgebra A] {r : ℕ} {HS HB : ℝ → A} {h : Fin (r + 1) → ℝ → A}
  {Loc : Type*} [DecidableEq Loc] {cloc : ℕ → Fin (r + 1) → Loc}

/-- **A function continuous on each time step**: on each step `[j, j + 1)`, `j < D`, it agrees
with a function continuous on the closed step `[j, j + 1]` (written in the time `s ∈ [0, 1]`
elapsed in the step). The value at the integer time `j` belongs to the step `j`; jumps at the
integer times are allowed. -/
def IsStepwiseContinuous (X : ℝ → A) (D : ℕ) : Prop :=
  ∀ j < D, ∃ g : ℝ → A, ContinuousOn g (Set.Icc 0 1) ∧ Set.EqOn (fun s => X (j + s)) g (Set.Ico 0 1)

/-- A function continuous on `[0, D]` is continuous on each time step. -/
theorem IsStepwiseContinuous.of_continuousOn {X : ℝ → A} {D : ℕ}
    (hX : ContinuousOn X (Set.Icc 0 (D : ℝ))) : IsStepwiseContinuous X D := by
  intro j hj
  have hjD : (j : ℝ) + 1 ≤ D := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  refine ⟨fun s => X (j + s), hX.comp (continuous_const.add continuous_id).continuousOn
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩, fun _ _ => rfl⟩

/-- In each time step, the terms of the model with the interaction switched off outside `Ξ`
agree on `[0, 1)` with continuous functions. -/
theorem exists_blockTerms_eqOn {D : ℕ} (hcS : IsStepwiseContinuous HS D)
    (hcB : IsStepwiseContinuous HB D) (hch : ∀ a, IsStepwiseContinuous (h a) D)
    (Ξ : Finset Loc) {j : ℕ} (hj : j < D) :
    ∃ G : Fin (r + 3) → ℝ → A, (∀ i, ContinuousOn (G i) (Set.Icc 0 1)) ∧
      ∀ i, Set.EqOn (blockTerms HS HB h cloc Ξ j i) (G i) (Set.Ico 0 1) := by
  obtain ⟨gS, hgS, hS⟩ := hcS j hj
  obtain ⟨gB, hgB, hB⟩ := hcB j hj
  choose g hg hgh using fun a => hch a j hj
  let g' : Fin (r + 1) → ℝ → A := fun a s => if cloc j a ∈ Ξ then g a s else 0
  refine ⟨fullTerms gS gB g', continuousOn_fullTerms gS gB g' hgS hgB fun a => ?_,
    fun i s hs => ?_⟩
  · by_cases ha : cloc j a ∈ Ξ
    · simpa [g', ha] using hg a
    · simpa [g', ha] using continuousOn_const
  · unfold blockTerms
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun a => ?_) i) i
    · exact hS hs
    · exact hB hs
    · simp only [fullTerms, Fin.cons_succ, g']
      split_ifs
      · exact hgh a hs
      · rfl

variable [Nontrivial A]

/-- **The operators of the fault paths inside `Ω` converge to the evolution with the interaction
switched off outside `Ω`**, along the full sequence of fine steps `1 / K`, for terms continuous on
each time step. -/
theorem tendsto_sum_subset_fineW_of_stepwise [Finite Loc] {D : ℕ} (hD : 1 ≤ D)
    (hcS : IsStepwiseContinuous HS D) (hcB : IsStepwiseContinuous HB D)
    (hch : ∀ a, IsStepwiseContinuous (h a) D) (Ω : Finset Loc) :
    Filter.Tendsto (fun K => ∑ Ξ ∈ Ω.powerset, fineW HS HB h cloc D K Ξ) Filter.atTop
      (nhds (switchedEvolution HS HB h cloc D Ω)) := by
  have heq : (fun K => ∑ Ξ ∈ Ω.powerset, fineW HS HB h cloc D K Ξ) = fun K =>
      tprod (fun j => splitRiemann (blockTerms HS HB h cloc Ω j) 1 K) D := by
    funext K
    rw [sum_subset_fineW HS HB h cloc hD, splitRiemann_mul_eq_tprod _ hD]
    exact tprod_congr fun j _ => splitRiemann_switchOff_block HS HB h cloc Ω j K
  rw [heq]
  refine tendsto_tprod D fun j hj => ?_
  obtain ⟨G, hG, hFG⟩ := exists_blockTerms_eqOn (cloc := cloc) hcS hcB hch Ω hj
  exact tendsto_splitRiemann_of_eqOn hG hFG

/-- **Lemma 15.6: the limit `Δ → 0` of the fault-path operators exists** (eqs. (15.39),
(15.49)), for terms continuous on each time step: along the full sequence of fine steps `1 / K`,
`W_{Ω,1/K} → W_Ω = limitW`.

**Scope restriction:** the terms of the Hamiltonian are continuous on each time step; the book
assumes no regularity of their time dependence. -/
theorem tendsto_fineW_of_stepwise [Finite Loc] {D : ℕ} (hD : 1 ≤ D)
    (hcS : IsStepwiseContinuous HS D) (hcB : IsStepwiseContinuous HB D)
    (hch : ∀ a, IsStepwiseContinuous (h a) D) (Ω : Finset Loc) :
    Filter.Tendsto (fun K => fineW HS HB h cloc D K Ω) Filter.atTop
      (nhds (limitW HS HB h cloc D Ω)) := by
  have heq : (fun K => fineW HS HB h cloc D K Ω) = fun K => ∑ Ξ ∈ Ω.powerset,
      (-1 : ℤ) ^ (#Ω - #Ξ) • ∑ Ξ' ∈ Ξ.powerset, fineW HS HB h cloc D K Ξ' := by
    funext K
    exact (sum_powerset_neg_one_pow_smul_sum _ Ω).symm
  rw [heq]
  exact tendsto_finsetSum _ fun Ξ _ =>
    (tendsto_sum_subset_fineW_of_stepwise hD hcS hcB hch Ξ).const_smul _

/-- **`W_Ω` performs the ideal operation outside `Ω`** (Lemma 15.6), for terms continuous on each
time step: `∑_{Ξ ⊆ Ω} W_Ξ = U^Ω`, the evolution with the interaction switched off outside `Ω`.

**Scope restriction:** the terms of the Hamiltonian are continuous on each time step; the book
assumes no regularity of their time dependence. -/
theorem sum_subset_limitW_of_stepwise [Finite Loc] {D : ℕ} (hD : 1 ≤ D)
    (hcS : IsStepwiseContinuous HS D) (hcB : IsStepwiseContinuous HB D)
    (hch : ∀ a, IsStepwiseContinuous (h a) D) (Ω : Finset Loc) :
    ∑ Ξ ∈ Ω.powerset, limitW HS HB h cloc D Ξ = switchedEvolution HS HB h cloc D Ω :=
  tendsto_nhds_unique (tendsto_finsetSum _ fun Ξ _ => tendsto_fineW_of_stepwise hD hcS hcB hch Ξ)
    (tendsto_sum_subset_fineW_of_stepwise hD hcS hcB hch Ω)

/-- **Eq. (15.39) in the limit**, for terms continuous on each time step: `∑_Ω W_Ω` is the
evolution of the model, the time-ordered product over the `D` time steps of
`𝒯 exp (-i ∫ (H_S + H_B + ∑_a H_a))` over each step.

**Scope restriction:** the terms of the Hamiltonian are continuous on each time step; the book
assumes no regularity of their time dependence. -/
theorem sum_limitW_of_stepwise [Fintype Loc] {D : ℕ} (hD : 1 ≤ D)
    (hcS : IsStepwiseContinuous HS D) (hcB : IsStepwiseContinuous HB D)
    (hch : ∀ a, IsStepwiseContinuous (h a) D) :
    ∑ Ω, limitW HS HB h cloc D Ω =
      tprod (fun j => timeOrderedExp
        (fun s => HS (j + s) + HB (j + s) + ∑ a, h a (j + s)) 1) D := by
  have h1 := sum_subset_limitW_of_stepwise (cloc := cloc) hD hcS hcB hch univ
  rw [powerset_univ] at h1
  rw [h1, switchedEvolution]
  refine tprod_congr fun j _ => ?_
  congr 1
  funext s
  simp only [blockTerms, mem_univ, ite_true]
  exact sum_fullTerms HS HB h (j + s)

/-- **Eq. (15.42) for the limit operators**, for terms continuous on each time step: the `W_Ω`
are locally bounded with the rate `m_L η` at the location `L`, `m_L` its number of (time step,
term) pairs.

**Scope restriction:** the terms of the Hamiltonian are continuous on each time step; the book
assumes no regularity of their time dependence. -/
theorem isLocallyBounded_limitW_of_stepwise [Fintype Loc] {D : ℕ} (hD : 1 ≤ D)
    (hHS : ∀ s, IsSelfAdjoint (HS s)) (hHB : ∀ s, IsSelfAdjoint (HB s))
    (hh : ∀ a s, IsSelfAdjoint (h a s)) (hcS : IsStepwiseContinuous HS D)
    (hcB : IsStepwiseContinuous HB D) (hch : ∀ a, IsStepwiseContinuous (h a) D)
    {η : ℝ} (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) D, ‖h a s‖ ≤ η) :
    IsLocallyBounded (limitW HS HB h cloc D) fun L => locCount cloc D L * η := by
  intro S
  have hf : Filter.Tendsto (fun K : ℕ => ‖∑ Ω with S ⊆ Ω, fineW HS HB h cloc D (K + 1) Ω‖)
      Filter.atTop (nhds ‖∑ Ω with S ⊆ Ω, limitW HS HB h cloc D Ω‖) :=
    ((tendsto_finsetSum _ fun Ω _ => tendsto_fineW_of_stepwise hD hcS hcB hch Ω).comp
      (Filter.tendsto_add_atTop_nat 1)).norm
  refine le_of_tendsto_of_tendsto' hf (tendsto_prod_rate S _ η) fun K => ?_
  exact (isLocallyBounded_fineW HS HB h cloc hD (Nat.succ_pos K) hHS hHB hh hη).2 S

/-- **Eq. (15.40) for the limit operators**, for terms continuous on each time step:
`‖W_Ω‖ ≤ ∏_{L ∈ Ω} m_L η`.

**Scope restriction:** the terms of the Hamiltonian are continuous on each time step; the book
assumes no regularity of their time dependence. -/
theorem norm_limitW_le_of_stepwise [Finite Loc] {D : ℕ} (hD : 1 ≤ D)
    (hHS : ∀ s, IsSelfAdjoint (HS s)) (hHB : ∀ s, IsSelfAdjoint (HB s))
    (hh : ∀ a s, IsSelfAdjoint (h a s)) (hcS : IsStepwiseContinuous HS D)
    (hcB : IsStepwiseContinuous HB D) (hch : ∀ a, IsStepwiseContinuous (h a) D)
    {η : ℝ} (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) D, ‖h a s‖ ≤ η) (Ω : Finset Loc) :
    ‖limitW HS HB h cloc D Ω‖ ≤ ∏ L ∈ Ω, locCount cloc D L * η := by
  have hf : Filter.Tendsto (fun K : ℕ => ‖fineW HS HB h cloc D (K + 1) Ω‖) Filter.atTop
      (nhds ‖limitW HS HB h cloc D Ω‖) :=
    ((tendsto_fineW_of_stepwise hD hcS hcB hch Ω).comp (Filter.tendsto_add_atTop_nat 1)).norm
  refine le_of_tendsto_of_tendsto' hf (tendsto_prod_rate Ω _ η) fun K => ?_
  have hM : ∀ y, ‖fineEvolution (r := r) HS HB D (K + 1) y‖ ≤ ∏ k, ‖y k‖ :=
    norm_interleavedProduct_le fun k => norm_fineG_le HS HB hHS hHB k
  refine (norm_fineWeight_le _ hM _ _ (fun k => norm_stepExp_le_one (hh _ _) _) Ω).trans
    (prod_le_prod₀ (fun L _ => sum_nonneg fun _ _ => norm_nonneg _) fun L _ => ?_)
  exact sum_fineX_sub_one_le h cloc hD (Nat.succ_pos K) hη L

end Hamiltonian

end NonMarkovianLimit
