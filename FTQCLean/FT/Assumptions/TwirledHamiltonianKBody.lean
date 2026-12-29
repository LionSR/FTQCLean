/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.TwirledHamiltonianPowerLaw
import FTQCLean.FT.Assumptions.KBodyContinuumLimit

/-!
# Squared Preskill `k`-body continuous-time twirled Hamiltonian thresholds

This file combines the continuous-time `k`-body continuum limit
(`FTQCLean/FT/Assumptions/KBodyContinuumLimit.lean`) with the Pauli-twirled collective Hamiltonian
framework (`FTQCLean/FT/Assumptions/TwirledHamiltonianPowerLaw.lean`), proving that ideal Pauli
twirls turn Preskill's `k`-body continuous-time Hamiltonian amplitude rates (`arXiv:1207.6131`)
into **squared local stochastic probability rates** for arbitrary finite baths with arbitrary
memory:

1. **Single-step `IsLocallyBounded` for `collectiveExpansion` under `k`-body couplings**:
   * `TwirledHamiltonian.isLocallyBounded_collectiveExpansion_kbody_gen`: weighted `k`-body rate
     `ε > 0` for `collectiveExpansion HS HB h supp`.
   * `TwirledHamiltonian.isLocallyBounded_collectiveExpansion_preskill`: Preskill's Theorem 1
     amplitude rate `preskillEps m α f Kmax`.
   * `TwirledHamiltonian.isLocallyBounded_collectiveExpansion_kbody_two_m_alpha`: sharper amplitude
     rate `2 m α` for `f_k = 1` (`η_i ≤ α^{i+1}`, `2 m α ≤ 1`).
   * `TwirledHamiltonian.isLocallyBounded_collectiveExpansion_kbody_four_m_alpha`: sharper
     amplitude rate `4 m α` for `f_k = k!` (`η_i ≤ (i+1)! α^{i+1}`, `4 m α ≤ 1`).
2. **Squared local stochastic fault laws under Pauli twirling**:
   * `TwirledHamiltonian.isLocalStochastic_faultLaw_of_kbodyHamiltonian_preskill`: squared rate
     `(preskillEps m α f Kmax) ^ 2`.
   * `TwirledHamiltonian.isLocalStochastic_faultLaw_of_kbodyHamiltonian_two_m_alpha`: squared rate
     `(2 m α) ^ 2` uniformly in `Kmax`.
   * `TwirledHamiltonian.isLocalStochastic_faultLaw_of_kbodyHamiltonian_four_m_alpha`: squared
     rate `(4 m α) ^ 2` uniformly in `Kmax`.
3. **End-to-end lab-frame Steane and AGP tower thresholds under continuous-time `k`-body
   Hamiltonians**:
   * `TwirledHamiltonian.steane_twirledRun_statDist_le_of_kbodyHamiltonian` (`2 m α ≤ 1 / 573`,
     squared rate `(2 m α) ^ 2 ≤ 1 / 327645`, uniformly in `Kmax`);
   * `TwirledHamiltonian.steane_twirledRun_statDist_le_of_kbodyFactorialHamiltonian`
     (`4 m α ≤ 1 / 573`, squared rate `(4 m α) ^ 2 ≤ 1 / 327645`, uniformly in `Kmax`);
   * `TwirledHamiltonian.agp_twirledRun_statDist_le_of_kbodyHamiltonian` (`2 m α ≤ 1 / 198`,
     squared rate `(2 m α) ^ 2 ≤ 1 / 38923`, uniformly in `Kmax`);
   * `TwirledHamiltonian.agp_twirledRun_statDist_le_of_kbodyFactorialHamiltonian`
     (`4 m α ≤ 1 / 198`, squared rate `(4 m α) ^ 2 ≤ 1 / 38923`, uniformly in `Kmax`).

Sources:
* J. Preskill, *Sufficient condition on noise correlations for scalable quantum computing*,
  Quantum Inf. Comput. 13, 181–194 (2013), `arXiv:1207.6131`, Theorem 1, Corollaries 1–2;
* `docs/new-results/twirled-hamiltonian.tex` (R5).
-/

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator

namespace TwirledHamiltonian

open NonMarkovianModel NonMarkovianLimit KBodyThreshold

private theorem isStepwiseContinuous_one' {α : Type*} [CStarAlgebra α]
    {f : ℝ → α} (hf : ContinuousOn f (Set.Icc 0 1)) :
    IsStepwiseContinuous f 1 := fun j hj => by
  have hj0 : j = 0 := by omega
  subst hj0
  exact ⟨f, hf, fun s _ => by simp⟩

private theorem sum_range_one_prod_filter {ι : Type*} [Fintype ι]
    (P : ι → Prop) [DecidablePred P] (f : ι → ℝ) :
    ∑ p ∈ range 1 ×ˢ (univ : Finset ι) with P p.2, f p.2 =
      ∑ a : ι with P a, f a := by
  refine Finset.sum_nbij (fun p => p.2) (fun p hp => ?_) (fun p₁ h₁ p₂ h₂ h => ?_)
    (fun a ha => ?_) (fun _ _ => rfl)
  · rw [Finset.mem_filter] at hp ⊢
    exact ⟨mem_univ _, hp.2⟩
  · rw [mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h₁ h₂
    exact Prod.ext (by omega) h
  · rw [mem_coe, Finset.mem_filter] at ha
    exact ⟨(0, a), by simp [ha.2], rfl⟩

/-! ### Part 1: Single-step `IsLocallyBounded` for `collectiveExpansion` under `k`-body noise -/

section SingleStepKBody

variable {n B : Type} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype B] [DecidableEq B]

/-- **Single-step weighted `k`-body local boundedness for `collectiveExpansion`**. -/
theorem isLocallyBounded_collectiveExpansion_kbody_gen {K : Type} [Fintype K] [DecidableEq K]
    {r : ℕ} (HS HB : ℝ → Matrix (n × B) (n × B) ℂ)
    (h : Fin (r + 1) → ℝ → Matrix (n × B) (n × B) ℂ) (supp : Fin (r + 1) → Finset K)
    (hHS : ∀ s, IsSelfAdjoint (HS s)) (hHB : ∀ s, IsSelfAdjoint (HB s))
    (hh : ∀ a s, IsSelfAdjoint (h a s))
    (hcS : ContinuousOn HS (Set.Icc 0 1)) (hcB : ContinuousOn HB (Set.Icc 0 1))
    (hch : ∀ a, ContinuousOn (h a) (Set.Icc 0 1))
    {str : Fin (r + 1) → ℝ} (hstr : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖h a s‖ ≤ str a)
    {κ : Fin (r + 1) → ℕ} {Kmax : ℕ} (hκ : ∀ a, 1 ≤ κ a ∧ κ a ≤ Kmax)
    (hsupp : ∀ a, #(supp a) ≤ κ a) {m : ℝ} {η : ℕ → ℝ}
    (hη : ∀ l, ∀ i < Kmax,
      ∑ a : Fin (r + 1) with l ∈ supp a ∧ κ a = i + 1, str a ≤ m * η i / i.factorial)
    {ε : ℝ} (hε : 0 < ε) (W : ℕ → ℝ) (hW0 : ∀ k, 0 ≤ W k)
    (hW : ∀ s k, 1 ≤ s → s ≤ k → wt ε s ≤ W k)
    (hsum : ∑ i ∈ range Kmax, m * η i / i.factorial * W (i + 1) ≤ 1) :
    IsLocallyBounded (collectiveExpansion HS HB h supp) (fun _ => ε) := by
  intro S
  rcases isEmpty_or_nonempty B with hB | hB
  · have hz : ∑ Ω with S ⊆ Ω, collectiveExpansion HS HB h supp Ω = 0 := Subsingleton.elim _ _
    rw [hz, norm_zero]
    exact prod_nonneg fun _ _ => hε.le
  have : Nontrivial (Matrix (n × B) (n × B) ℂ) := inferInstance
  refine isLocallyBounded_kbody_limitW_gen (HS := HS) (HB := HB) (h := h) (ev := fun _ => supp)
    (D := 1) le_rfl hHS hHB hh (isStepwiseContinuous_one' hcS) (isStepwiseContinuous_one' hcB)
    (fun a => isStepwiseContinuous_one' (hch a))
    (str := fun _ => str)
    (fun j hj a x hx => by
      have hj0 : j = 0 := by omega
      subst hj0
      simpa using hstr a x (Set.Ico_subset_Icc_self hx))
    (κ := fun _ => κ) (fun _ _ a => hκ a) (fun _ _ a => hsupp a)
    (fun l i hi => by
      rw [sum_range_one_prod_filter (fun a => l ∈ supp a ∧ κ a = i + 1) str]
      exact hη l i hi)
    hε W hW0 hW hsum S

/-- Single-step Preskill Theorem 1 amplitude bound `preskillEps m α f Kmax` for
`collectiveExpansion`. -/
theorem isLocallyBounded_collectiveExpansion_preskill {K : Type} [Fintype K] [DecidableEq K]
    {r : ℕ} (HS HB : ℝ → Matrix (n × B) (n × B) ℂ)
    (h : Fin (r + 1) → ℝ → Matrix (n × B) (n × B) ℂ) (supp : Fin (r + 1) → Finset K)
    (hHS : ∀ s, IsSelfAdjoint (HS s)) (hHB : ∀ s, IsSelfAdjoint (HB s))
    (hh : ∀ a s, IsSelfAdjoint (h a s))
    (hcS : ContinuousOn HS (Set.Icc 0 1)) (hcB : ContinuousOn HB (Set.Icc 0 1))
    (hch : ∀ a, ContinuousOn (h a) (Set.Icc 0 1))
    {str : Fin (r + 1) → ℝ} (hstr : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖h a s‖ ≤ str a)
    {κ : Fin (r + 1) → ℕ} {Kmax : ℕ} (hκ : ∀ a, 1 ≤ κ a ∧ κ a ≤ Kmax)
    (hsupp : ∀ a, #(supp a) ≤ κ a) {m : ℝ} (hm : 1 ≤ m) {η : ℕ → ℝ}
    (hη : ∀ l, ∀ i < Kmax,
      ∑ a : Fin (r + 1) with l ∈ supp a ∧ κ a = i + 1, str a ≤ m * η i / i.factorial)
    {α : ℝ} (hα : 0 < α) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hηf : ∀ i, η i ≤ f i * α ^ (i + 1)) :
    IsLocallyBounded (collectiveExpansion HS HB h supp) (fun _ => preskillEps m α f Kmax) := by
  have hε : 0 < preskillEps m α f Kmax := by
    unfold preskillEps
    have := Real.exp_pos (∑ i ∈ range Kmax, preskillG α f Kmax i / (2 * (i + 1).factorial))
    positivity
  have hi0 : 0 ≤ (preskillEps m α f Kmax)⁻¹ := inv_nonneg.mpr hε.le
  refine isLocallyBounded_collectiveExpansion_kbody_gen HS HB h supp hHS hHB hh hcS hcB hch hstr
    hκ hsupp hη hε (fun k => (preskillEps m α f Kmax)⁻¹ + (preskillEps m α f Kmax)⁻¹ ^ k)
    (fun k => add_nonneg hi0 (pow_nonneg hi0 k)) ?_ ?_
  · intro s k h1 hsk
    refine max_le (le_add_of_nonneg_right (pow_nonneg hi0 _)) ?_
    rcases le_total (preskillEps m α f Kmax) 1 with hle | hge
    · exact (pow_le_pow_right₀ ((one_le_inv₀ hε).mpr hle) hsk).trans (le_add_of_nonneg_left hi0)
    · refine le_add_of_le_of_nonneg ?_ (pow_nonneg hi0 _)
      calc (preskillEps m α f Kmax)⁻¹ ^ s ≤ (preskillEps m α f Kmax)⁻¹ ^ 1 :=
            pow_le_pow_of_le_one hi0 (inv_le_one_of_one_le₀ hge) h1
        _ = (preskillEps m α f Kmax)⁻¹ := pow_one _
  · refine le_trans (sum_le_sum fun i _ => ?_) (preskill_sum_le hm hα hf Kmax)
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hηf i) (by linarith)) (by positivity))
      (add_nonneg hi0 (pow_nonneg hi0 _))

/-- Single-step `2 m α` amplitude bound (`f_k = 1`, `2 m α ≤ 1`) for `collectiveExpansion`. -/
theorem isLocallyBounded_collectiveExpansion_kbody_two_m_alpha {K : Type} [Fintype K]
    [DecidableEq K] {r : ℕ} (HS HB : ℝ → Matrix (n × B) (n × B) ℂ)
    (h : Fin (r + 1) → ℝ → Matrix (n × B) (n × B) ℂ) (supp : Fin (r + 1) → Finset K)
    (hHS : ∀ s, IsSelfAdjoint (HS s)) (hHB : ∀ s, IsSelfAdjoint (HB s))
    (hh : ∀ a s, IsSelfAdjoint (h a s))
    (hcS : ContinuousOn HS (Set.Icc 0 1)) (hcB : ContinuousOn HB (Set.Icc 0 1))
    (hch : ∀ a, ContinuousOn (h a) (Set.Icc 0 1))
    {str : Fin (r + 1) → ℝ} (hstr : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖h a s‖ ≤ str a)
    {κ : Fin (r + 1) → ℕ} {Kmax : ℕ} (hκ : ∀ a, 1 ≤ κ a ∧ κ a ≤ Kmax)
    (hsupp : ∀ a, #(supp a) ≤ κ a) {m : ℝ} (hm : 1 ≤ m) {η : ℕ → ℝ} (hη0 : ∀ i, 0 ≤ η i)
    (hη : ∀ l, ∀ i < Kmax,
      ∑ a : Fin (r + 1) with l ∈ supp a ∧ κ a = i + 1, str a ≤ m * η i / i.factorial)
    {α : ℝ} (hα : 0 < α) (hηα : ∀ i, η i ≤ α ^ (i + 1)) (hmα : 2 * m * α ≤ 1) :
    IsLocallyBounded (collectiveExpansion HS HB h supp) (fun _ => 2 * m * α) := by
  have hε : 0 < 2 * m * α := by positivity
  have h1 : 1 ≤ (2 * m * α)⁻¹ := (one_le_inv₀ hε).mpr hmα
  refine isLocallyBounded_collectiveExpansion_kbody_gen HS HB h supp hHS hHB hh hcS hcB hch hstr
    hκ hsupp hη hε (fun k => (2 * m * α)⁻¹ ^ k) (fun k => pow_nonneg (by linarith) k)
    (fun s k hs hsk => max_le (by
      calc (2 * m * α)⁻¹ = (2 * m * α)⁻¹ ^ 1 := (pow_one _).symm
        _ ≤ (2 * m * α)⁻¹ ^ k := pow_le_pow_right₀ h1 (by omega))
      (pow_le_pow_right₀ h1 hsk)) ?_
  have hterm : ∀ i ∈ range Kmax, m * η i / i.factorial * (2 * m * α)⁻¹ ^ (i + 1) ≤
      m * (1 / (2 * m)) ^ (i + 1) := by
    intro i _
    have hfac : (1 : ℝ) ≤ i.factorial := Nat.one_le_cast.mpr (Nat.factorial_pos i)
    have hx : (2 * m * α)⁻¹ ^ (i + 1) * α ^ (i + 1) = (1 / (2 * m)) ^ (i + 1) := by
      rw [← mul_pow]; congr 1; field_simp
    have hpos : 0 ≤ (2 * m * α)⁻¹ ^ (i + 1) := pow_nonneg (by positivity) _
    calc m * η i / i.factorial * (2 * m * α)⁻¹ ^ (i + 1)
        ≤ m * η i * (2 * m * α)⁻¹ ^ (i + 1) :=
          mul_le_mul_of_nonneg_right (div_le_self (mul_nonneg (by linarith) (hη0 i)) hfac) hpos
      _ ≤ m * α ^ (i + 1) * (2 * m * α)⁻¹ ^ (i + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hηα i) (by linarith)) hpos
      _ = m * (1 / (2 * m)) ^ (i + 1) := by rw [← hx]; ring
  calc _ ≤ ∑ i ∈ range Kmax, m * (1 / (2 * m)) ^ (i + 1) := sum_le_sum hterm
    _ = m * ∑ i ∈ range Kmax, (1 / (2 * m)) ^ (i + 1) := by rw [mul_sum]
    _ ≤ m * (2 * (1 / (2 * m))) :=
        mul_le_mul_of_nonneg_left (sum_pow_succ_le (by positivity)
          (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith) Kmax) (by linarith)
    _ = 1 := by field_simp

/-- Single-step `4 m α` amplitude bound (`f_k = k!`, `4 m α ≤ 1`) for `collectiveExpansion`. -/
theorem isLocallyBounded_collectiveExpansion_kbody_four_m_alpha {K : Type} [Fintype K]
    [DecidableEq K] {r : ℕ} (HS HB : ℝ → Matrix (n × B) (n × B) ℂ)
    (h : Fin (r + 1) → ℝ → Matrix (n × B) (n × B) ℂ) (supp : Fin (r + 1) → Finset K)
    (hHS : ∀ s, IsSelfAdjoint (HS s)) (hHB : ∀ s, IsSelfAdjoint (HB s))
    (hh : ∀ a s, IsSelfAdjoint (h a s))
    (hcS : ContinuousOn HS (Set.Icc 0 1)) (hcB : ContinuousOn HB (Set.Icc 0 1))
    (hch : ∀ a, ContinuousOn (h a) (Set.Icc 0 1))
    {str : Fin (r + 1) → ℝ} (hstr : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖h a s‖ ≤ str a)
    {κ : Fin (r + 1) → ℕ} {Kmax : ℕ} (hκ : ∀ a, 1 ≤ κ a ∧ κ a ≤ Kmax)
    (hsupp : ∀ a, #(supp a) ≤ κ a) {m : ℝ} (hm : 1 ≤ m) {η : ℕ → ℝ}
    (hη : ∀ l, ∀ i < Kmax,
      ∑ a : Fin (r + 1) with l ∈ supp a ∧ κ a = i + 1, str a ≤ m * η i / i.factorial)
    {α : ℝ} (hα : 0 < α) (hηα : ∀ i, η i ≤ (i + 1).factorial * α ^ (i + 1))
    (hmα : 4 * m * α ≤ 1) :
    IsLocallyBounded (collectiveExpansion HS HB h supp) (fun _ => 4 * m * α) := by
  have hε : 0 < 4 * m * α := by positivity
  have h1 : 1 ≤ (4 * m * α)⁻¹ := (one_le_inv₀ hε).mpr hmα
  refine isLocallyBounded_collectiveExpansion_kbody_gen HS HB h supp hHS hHB hh hcS hcB hch hstr
    hκ hsupp hη hε (fun k => (4 * m * α)⁻¹ ^ k) (fun k => pow_nonneg (by linarith) k)
    (fun s k hs hsk => max_le (by
      calc (4 * m * α)⁻¹ = (4 * m * α)⁻¹ ^ 1 := (pow_one _).symm
        _ ≤ (4 * m * α)⁻¹ ^ k := pow_le_pow_right₀ h1 (by omega))
      (pow_le_pow_right₀ h1 hsk)) ?_
  have hterm : ∀ i ∈ range Kmax, m * η i / i.factorial * (4 * m * α)⁻¹ ^ (i + 1) ≤
      m * (1 / (2 * m)) ^ (i + 1) := by
    intro i _
    have hfac : (0 : ℝ) < i.factorial := by positivity
    have hpos : 0 ≤ (4 * m * α)⁻¹ ^ (i + 1) := pow_nonneg (by positivity) _
    have h2 : ((i : ℝ) + 1) ≤ 2 ^ (i + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := i + 1)).le
    have hx : (4 * m * α)⁻¹ ^ (i + 1) * α ^ (i + 1) = (1 / (2 * m)) ^ (i + 1) / 2 ^ (i + 1) := by
      rw [← mul_pow, ← div_pow]; congr 1; field_simp; ring
    calc m * η i / i.factorial * (4 * m * α)⁻¹ ^ (i + 1)
        ≤ m * ((i + 1).factorial * α ^ (i + 1)) / i.factorial * (4 * m * α)⁻¹ ^ (i + 1) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hηα i) (by linarith)) hfac.le) hpos
      _ = m * ((i : ℝ) + 1) * ((4 * m * α)⁻¹ ^ (i + 1) * α ^ (i + 1)) := by
          rw [Nat.factorial_succ]; push_cast; field_simp
      _ = m * (((i : ℝ) + 1) / 2 ^ (i + 1)) * (1 / (2 * m)) ^ (i + 1) := by rw [hx]; ring
      _ ≤ m * 1 * (1 / (2 * m)) ^ (i + 1) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith))
            (by positivity)
          rw [div_le_one (by positivity)]; exact h2
      _ = m * (1 / (2 * m)) ^ (i + 1) := by ring
  calc _ ≤ ∑ i ∈ range Kmax, m * (1 / (2 * m)) ^ (i + 1) := sum_le_sum hterm
    _ = m * ∑ i ∈ range Kmax, (1 / (2 * m)) ^ (i + 1) := by rw [mul_sum]
    _ ≤ m * (2 * (1 / (2 * m))) :=
        mul_le_mul_of_nonneg_left (sum_pow_succ_le (by positivity)
          (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith) Kmax) (by linarith)
    _ = 1 := by field_simp

end SingleStepKBody

/-! ### Part 2: Squared local stochastic fault laws under `k`-body continuous-time Hamiltonians -/

section SquaredKBody

variable {V n B : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] [Nonempty n]
  [Fintype B] [DecidableEq B]

/-- **Squared Preskill Theorem 1 for Pauli-twirled `k`-body continuous-time Hamiltonians**:
the twirled fault sets are local stochastic with squared rate `(preskillEps m α f Kmax) ^ 2`. -/
theorem isLocalStochastic_faultLaw_of_kbodyHamiltonian_preskill (F : HermitianErrorBasis V n)
    {K : Type} [Fintype K] [DecidableEq K] (T : K → Finset V) {D : ℕ} (step : K → Fin D)
    {r : Fin D → ℕ}
    (HS HB : Fin D → ℝ → Matrix (n × B) (n × B) ℂ)
    (h : ∀ i : Fin D, Fin (r i + 1) → ℝ → Matrix (n × B) (n × B) ℂ)
    (supp : ∀ i : Fin D, Fin (r i + 1) → Finset K)
    (ψ : B → ℂ) (hψ : sumSq ψ = 1)
    (hHS : ∀ i s, IsSelfAdjoint (HS i s)) (hHB : ∀ i s, IsSelfAdjoint (HB i s))
    (hh : ∀ i a s, IsSelfAdjoint (h i a s))
    (hcS : ∀ i, ContinuousOn (HS i) (Set.Icc 0 1))
    (hcB : ∀ i, ContinuousOn (HB i) (Set.Icc 0 1))
    (hch : ∀ i a, ContinuousOn (h i a) (Set.Icc 0 1))
    (hS : ∀ κ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ActsTriviallyAt F T (HS (step κ) s) κ)
    (hB : ∀ κ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ActsTriviallyAt F T (HB (step κ) s) κ)
    (hsupp_triv : ∀ κ a, κ ∉ supp (step κ) a → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ActsTriviallyAt F T (h (step κ) a s) κ)
    {str : ∀ i : Fin D, Fin (r i + 1) → ℝ}
    (hstr : ∀ i a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖h i a s‖ ≤ str i a)
    {κ : ∀ i : Fin D, Fin (r i + 1) → ℕ} {Kmax : ℕ}
    (hκ : ∀ i a, 1 ≤ κ i a ∧ κ i a ≤ Kmax) (hsupp : ∀ i a, #(supp i a) ≤ κ i a)
    {m : ℝ} (hm : 1 ≤ m) {η : ℕ → ℝ}
    (hη : ∀ d l, ∀ i < Kmax,
      ∑ a : Fin (r d + 1) with l ∈ supp d a ∧ κ d a = i + 1, str d a ≤ m * η i / i.factorial)
    {α : ℝ} (hα : 0 < α) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hηf : ∀ i, η i ≤ f i * α ^ (i + 1)) :
    IsLocalStochastic
      (faultLaw F T step (fun i => collectiveExpansion (HS i) (HB i) (h i) (supp i)) ψ)
      (fun _ => preskillEps m α f Kmax ^ 2) :=
  isLocalStochastic_faultLaw F T step
    (fun i => collectiveExpansion (HS i) (HB i) (h i) (supp i)) ψ
    (isLocalExpansion_collectiveExpansion F T step HS HB h supp hcS hcB hch hS hB hsupp_triv)
    (fun i => isLocallyBounded_collectiveExpansion_preskill (HS i) (HB i) (h i) (supp i)
      (hHS i) (hHB i) (hh i) (hcS i) (hcB i) (hch i) (hstr i) (hκ i) (hsupp i) hm (hη i)
      hα f hf hηf)
    (fun i => conjTranspose_mul_sum_collectiveExpansion (HS i) (HB i) (h i) (supp i)
      (fun s _ => hHS i s) (fun s _ => hHB i s) (fun a s _ => hh i a s)
      (hcS i) (hcB i) (hch i))
    hψ

/-- **Squared strengthening (a) for Pauli-twirled `k`-body continuous-time Hamiltonians**:
`η̃^{(k)}₁ ≤ α^k` (`f_k = 1`, `2 m α ≤ 1`) gives local stochastic fault sets with squared rate
`(2 m α) ^ 2`, uniformly in `Kmax`. -/
theorem isLocalStochastic_faultLaw_of_kbodyHamiltonian_two_m_alpha (F : HermitianErrorBasis V n)
    {K : Type} [Fintype K] [DecidableEq K] (T : K → Finset V) {D : ℕ} (step : K → Fin D)
    {r : Fin D → ℕ}
    (HS HB : Fin D → ℝ → Matrix (n × B) (n × B) ℂ)
    (h : ∀ i : Fin D, Fin (r i + 1) → ℝ → Matrix (n × B) (n × B) ℂ)
    (supp : ∀ i : Fin D, Fin (r i + 1) → Finset K)
    (ψ : B → ℂ) (hψ : sumSq ψ = 1)
    (hHS : ∀ i s, IsSelfAdjoint (HS i s)) (hHB : ∀ i s, IsSelfAdjoint (HB i s))
    (hh : ∀ i a s, IsSelfAdjoint (h i a s))
    (hcS : ∀ i, ContinuousOn (HS i) (Set.Icc 0 1))
    (hcB : ∀ i, ContinuousOn (HB i) (Set.Icc 0 1))
    (hch : ∀ i a, ContinuousOn (h i a) (Set.Icc 0 1))
    (hS : ∀ κ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ActsTriviallyAt F T (HS (step κ) s) κ)
    (hB : ∀ κ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ActsTriviallyAt F T (HB (step κ) s) κ)
    (hsupp_triv : ∀ κ a, κ ∉ supp (step κ) a → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ActsTriviallyAt F T (h (step κ) a s) κ)
    {str : ∀ i : Fin D, Fin (r i + 1) → ℝ}
    (hstr : ∀ i a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖h i a s‖ ≤ str i a)
    {κ : ∀ i : Fin D, Fin (r i + 1) → ℕ} {Kmax : ℕ}
    (hκ : ∀ i a, 1 ≤ κ i a ∧ κ i a ≤ Kmax) (hsupp : ∀ i a, #(supp i a) ≤ κ i a)
    {m : ℝ} (hm : 1 ≤ m) {η : ℕ → ℝ} (hη0 : ∀ i, 0 ≤ η i)
    (hη : ∀ d l, ∀ i < Kmax,
      ∑ a : Fin (r d + 1) with l ∈ supp d a ∧ κ d a = i + 1, str d a ≤ m * η i / i.factorial)
    {α : ℝ} (hα : 0 < α) (hηα : ∀ i, η i ≤ α ^ (i + 1)) (hmα : 2 * m * α ≤ 1) :
    IsLocalStochastic
      (faultLaw F T step (fun i => collectiveExpansion (HS i) (HB i) (h i) (supp i)) ψ)
      (fun _ => (2 * m * α) ^ 2) :=
  isLocalStochastic_faultLaw F T step
    (fun i => collectiveExpansion (HS i) (HB i) (h i) (supp i)) ψ
    (isLocalExpansion_collectiveExpansion F T step HS HB h supp hcS hcB hch hS hB hsupp_triv)
    (fun i => isLocallyBounded_collectiveExpansion_kbody_two_m_alpha (HS i) (HB i) (h i) (supp i)
      (hHS i) (hHB i) (hh i) (hcS i) (hcB i) (hch i) (hstr i) (hκ i) (hsupp i) hm hη0 (hη i)
      hα hηα hmα)
    (fun i => conjTranspose_mul_sum_collectiveExpansion (HS i) (HB i) (h i) (supp i)
      (fun s _ => hHS i s) (fun s _ => hHB i s) (fun a s _ => hh i a s)
      (hcS i) (hcB i) (hch i))
    hψ

/-- **Squared strengthening (b) for Pauli-twirled `k`-body continuous-time Hamiltonians**:
`η̃^{(k)}₁ ≤ k! α^k` (`f_k = k!`, `p = 0`, `4 m α ≤ 1`) gives local stochastic fault sets with
squared rate `(4 m α) ^ 2`, uniformly in `Kmax`. -/
theorem isLocalStochastic_faultLaw_of_kbodyHamiltonian_four_m_alpha (F : HermitianErrorBasis V n)
    {K : Type} [Fintype K] [DecidableEq K] (T : K → Finset V) {D : ℕ} (step : K → Fin D)
    {r : Fin D → ℕ}
    (HS HB : Fin D → ℝ → Matrix (n × B) (n × B) ℂ)
    (h : ∀ i : Fin D, Fin (r i + 1) → ℝ → Matrix (n × B) (n × B) ℂ)
    (supp : ∀ i : Fin D, Fin (r i + 1) → Finset K)
    (ψ : B → ℂ) (hψ : sumSq ψ = 1)
    (hHS : ∀ i s, IsSelfAdjoint (HS i s)) (hHB : ∀ i s, IsSelfAdjoint (HB i s))
    (hh : ∀ i a s, IsSelfAdjoint (h i a s))
    (hcS : ∀ i, ContinuousOn (HS i) (Set.Icc 0 1))
    (hcB : ∀ i, ContinuousOn (HB i) (Set.Icc 0 1))
    (hch : ∀ i a, ContinuousOn (h i a) (Set.Icc 0 1))
    (hS : ∀ κ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ActsTriviallyAt F T (HS (step κ) s) κ)
    (hB : ∀ κ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ActsTriviallyAt F T (HB (step κ) s) κ)
    (hsupp_triv : ∀ κ a, κ ∉ supp (step κ) a → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ActsTriviallyAt F T (h (step κ) a s) κ)
    {str : ∀ i : Fin D, Fin (r i + 1) → ℝ}
    (hstr : ∀ i a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖h i a s‖ ≤ str i a)
    {κ : ∀ i : Fin D, Fin (r i + 1) → ℕ} {Kmax : ℕ}
    (hκ : ∀ i a, 1 ≤ κ i a ∧ κ i a ≤ Kmax) (hsupp : ∀ i a, #(supp i a) ≤ κ i a)
    {m : ℝ} (hm : 1 ≤ m) {η : ℕ → ℝ}
    (hη : ∀ d l, ∀ i < Kmax,
      ∑ a : Fin (r d + 1) with l ∈ supp d a ∧ κ d a = i + 1, str d a ≤ m * η i / i.factorial)
    {α : ℝ} (hα : 0 < α) (hηα : ∀ i, η i ≤ (i + 1).factorial * α ^ (i + 1))
    (hmα : 4 * m * α ≤ 1) :
    IsLocalStochastic
      (faultLaw F T step (fun i => collectiveExpansion (HS i) (HB i) (h i) (supp i)) ψ)
      (fun _ => (4 * m * α) ^ 2) :=
  isLocalStochastic_faultLaw F T step
    (fun i => collectiveExpansion (HS i) (HB i) (h i) (supp i)) ψ
    (isLocalExpansion_collectiveExpansion F T step HS HB h supp hcS hcB hch hS hB hsupp_triv)
    (fun i => isLocallyBounded_collectiveExpansion_kbody_four_m_alpha (HS i) (HB i) (h i) (supp i)
      (hHS i) (hHB i) (hh i) (hcS i) (hcB i) (hch i) (hstr i) (hκ i) (hsupp i) hm (hη i)
      hα hηα hmα)
    (fun i => conjTranspose_mul_sum_collectiveExpansion (HS i) (HB i) (h i) (supp i)
      (fun s _ => hHS i s) (fun s _ => hHB i s) (fun a s _ => hh i a s)
      (hcS i) (hcB i) (hch i))
    hψ

end SquaredKBody

/-! ### Part 3: Lab-frame Steane and AGP tower thresholds under `k`-body Hamiltonians -/

section LabFrameKBody

variable {V n B : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] [Nonempty n]
  [Fintype B] [DecidableEq B]

private theorem labEvol_eq_ideal_mul_collective {K : Type} [Fintype K] [DecidableEq K]
    [Nonempty K] {r : ℕ}
    (HS : ℝ → Matrix n n ℂ) (HB : ℝ → Matrix B B ℂ)
    (hSB : Fin (r + 1) → ℝ → Matrix (n × B) (n × B) ℂ)
    (supp : Fin (r + 1) → Finset K)
    (hHS : ∀ s ∈ Set.Ico (0 : ℝ) 1, IsSelfAdjoint (HS s))
    (hcS : ContinuousOn HS (Set.Icc 0 1)) (hcB : ContinuousOn HB (Set.Icc 0 1))
    (hch : ∀ a, ContinuousOn (hSB a) (Set.Icc 0 1)) :
    timeOrderedExp
      (fun s => (HS s ⊗ₖ (1 : Matrix B B ℂ)) + ((1 : Matrix n n ℂ) ⊗ₖ HB s) +
        ∑ a, hSB a s) 1 =
    (timeOrderedExp HS 1 ⊗ₖ (1 : Matrix B B ℂ)) *
      ∑ Φ, collectiveExpansion 0 (fun s => (1 : Matrix n n ℂ) ⊗ₖ HB s)
        (fun a => interTerm HS (hSB a)) supp Φ := by
  let k₀ : K := Classical.arbitrary K
  let HB' : ℝ → Matrix (n × B) (n × B) ℂ := fun s => (1 : Matrix n n ℂ) ⊗ₖ HB s
  have hHB'c : ContinuousOn HB' (Set.Icc 0 1) := by
    let L : Matrix B B ℂ →ₗ[ℂ] Matrix (n × B) (n × B) ℂ :=
      { toFun := fun X => (1 : Matrix n n ℂ) ⊗ₖ X
        map_add' := fun X Y => Matrix.kronecker_add _ _ _
        map_smul' := fun c X => Matrix.kronecker_smul _ _ _ }
    exact (LinearMap.continuous_of_finiteDimensional L).comp_continuousOn hcB
  have h1 := labEvol_eq_ideal_mul_error HS HB hSB (fun _ => k₀) hHS hcS hcB hch
  rw [h1]
  congr 1
  rw [sum_hamExpansion 0 HB' (fun a => interTerm HS (hSB a)) (fun _ => k₀)
    continuousOn_const hHB'c (fun a => continuousOn_interTerm hcS (hch a)),
    sum_collectiveExpansion 0 HB' (fun a => interTerm HS (hSB a)) supp
    continuousOn_const hHB'c (fun a => continuousOn_interTerm hcS (hch a))]

/-- **End-to-end Steane Clifford tower threshold on raw lab-frame continuous-time `k`-body
Hamiltonians (`f_k = 1`, `2 m α ≤ 1 / 573`)**: the squared rate `(2 m α) ^ 2 ≤ 1 / 327645` gives
doubly exponential suppression uniformly in `Kmax`. -/
theorem steane_twirledRun_statDist_le_of_kbodyHamiltonian
    {Out : Type} [Fintype Out] [DecidableEq Out]
    (F : HermitianErrorBasis V n)
    (C : STower.Circuit Out) (hC : HTower.PrepFirstH C.gates ∅ C.prog) (l : ℕ)
    [Nonempty (STower.towerS C l).L]
    (T : (STower.towerS C l).L → Finset V)
    {D : ℕ} (step : (STower.towerS C l).L → Fin D)
    {r : Fin D → ℕ}
    (supp : ∀ i : Fin D, Fin (r i + 1) → Finset (STower.towerS C l).L)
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
    (hcomm : ∀ κ a, κ ∉ supp (step κ) a → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ T κ,
      ((dysonExp (HS (step κ)) s * F.op u * (dysonExp (HS (step κ)) s)ᴴ) ⊗ₖ
          (1 : Matrix B B ℂ)) * hSB (step κ) a s =
        hSB (step κ) a s *
          ((dysonExp (HS (step κ)) s * F.op u * (dysonExp (HS (step κ)) s)ᴴ) ⊗ₖ
            (1 : Matrix B B ℂ)))
    {str : ∀ i : Fin D, Fin (r i + 1) → ℝ}
    (hstr : ∀ i a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖hSB i a s‖ ≤ str i a)
    {κ : ∀ i : Fin D, Fin (r i + 1) → ℕ} {Kmax : ℕ}
    (hκ : ∀ i a, 1 ≤ κ i a ∧ κ i a ≤ Kmax) (hsupp : ∀ i a, #(supp i a) ≤ κ i a)
    {m : ℝ} (hm : 1 ≤ m) {η : ℕ → ℝ} (hη0 : ∀ i, 0 ≤ η i)
    (hη : ∀ d loc, ∀ i < Kmax,
      ∑ a : Fin (r d + 1) with loc ∈ supp d a ∧ κ d a = i + 1, str d a ≤ m * η i / i.factorial)
    {α : ℝ} (hα : 0 < α) (hηα : ∀ i, η i ≤ α ^ (i + 1)) (hαth : 2 * m * α ≤ 1 / 573)
    (hψ : sumSq ψ = 1) :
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
        (CSSTower.towerThreshold * ((2 * m * α) ^ 2 / CSSTower.towerThreshold) ^ (2 ^ l)) := by
  have hmα1 : 2 * m * α ≤ 1 := hαth.trans (by norm_num)
  have hsq_le : (2 * m * α) ^ 2 ≤ CSSTower.towerThreshold := by
    rw [CSSTower.towerThreshold_eq]
    have hnn : 0 ≤ 2 * m * α := by positivity
    nlinarith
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
    fun i => collectiveExpansion 0 (HB' i) (fun a => interTerm (HS i) (hSB i a)) (supp i)
  have hG : ∀ i, (timeOrderedExp (HS i) 1)ᴴ * timeOrderedExp (HS i) 1 = 1 := fun i => by
    have hmem := timeOrderedExp_mem_unitary zero_le_one (hcS i) (fun s _ => hHS i s)
    simpa only [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hmem
  have hfac : ∀ i,
      timeOrderedExp
        (fun s => (HS i s ⊗ₖ (1 : Matrix B B ℂ)) + ((1 : Matrix n n ℂ) ⊗ₖ HB i s) +
          ∑ a, hSB i a s) 1 =
      (timeOrderedExp (HS i) 1 ⊗ₖ (1 : Matrix B B ℂ)) * ∑ Φ, W i Φ := fun i =>
    labEvol_eq_ideal_mul_collective (HS i) (HB i) (hSB i) (supp i)
      (fun s _ => hHS i s) (hcS i) (hcB i) (hch i)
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
      (fun i a => interTerm (HS i) (hSB i a)) supp
      (fun _ => continuousOn_const) hHB'c
      (fun i a => continuousOn_interTerm (hcS i) (hch i a))
      (fun _ _ _ _ => by simp)
      (fun κ s _ => actsTriviallyAt_one_kronecker F T (HB (step κ) s) κ)
      (fun κ a hnot s hs =>
        actsTriviallyAt_interTerm_of_conj F T (fun t _ => hHS (step κ) t) (hcS (step κ)) hs
          (hcomm κ a hnot s hs)))
    (fun i => isLocallyBounded_collectiveExpansion_kbody_two_m_alpha 0 (HB' i)
      (fun a => interTerm (HS i) (hSB i a)) (supp i)
      (fun _ => IsSelfAdjoint.zero _) (hHB'sa i)
      (fun a s => isSelfAdjoint_interTerm (HS i) (hh i a) s)
      continuousOn_const (hHB'c i) (fun a => continuousOn_interTerm (hcS i) (hch i a))
      (fun a s hs => (norm_interTerm_le (fun t _ => hHS i t) (hcS i) hs).trans (hstr i a s hs))
      (hκ i) (hsupp i) hm hη0 (hη i) hα hηα hmα1)
    (fun i => conjTranspose_mul_sum_collectiveExpansion 0 (HB' i)
      (fun a => interTerm (HS i) (hSB i a)) (supp i)
      (fun _ _ => IsSelfAdjoint.zero _) (fun s _ => hHB'sa i s)
      (fun a s _ => isSelfAdjoint_interTerm (HS i) (hh i a) s)
      continuousOn_const (hHB'c i) (fun a => continuousOn_interTerm (hcS i) (hch i a)))
    hψ (sq_nonneg _) hsq_le (fun _ => le_rfl)

/-- **End-to-end AGP CSS tower threshold on raw lab-frame continuous-time `k`-body Hamiltonians
(`f_k = 1`, `2 m α ≤ 1 / 198`)**: the squared rate `(2 m α) ^ 2 ≤ 1 / 38923` gives doubly
exponential suppression uniformly in `Kmax`. -/
theorem agp_twirledRun_statDist_le_of_kbodyHamiltonian
    {Out : Type} [Fintype Out] [DecidableEq Out]
    (F : HermitianErrorBasis V n)
    (C : CSSTower.Circuit Out) (hC : AGP.Reset ∅ C.prog) (k : ℕ)
    [Nonempty (AGP.tower (AGP.ofCircuit C) k).L]
    (T : (AGP.tower (AGP.ofCircuit C) k).L → Finset V)
    {D : ℕ} (step : (AGP.tower (AGP.ofCircuit C) k).L → Fin D)
    {r : Fin D → ℕ}
    (supp : ∀ i : Fin D, Fin (r i + 1) → Finset (AGP.tower (AGP.ofCircuit C) k).L)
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
    (hcomm : ∀ κ a, κ ∉ supp (step κ) a → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ T κ,
      ((dysonExp (HS (step κ)) s * F.op u * (dysonExp (HS (step κ)) s)ᴴ) ⊗ₖ
          (1 : Matrix B B ℂ)) * hSB (step κ) a s =
        hSB (step κ) a s *
          ((dysonExp (HS (step κ)) s * F.op u * (dysonExp (HS (step κ)) s)ᴴ) ⊗ₖ
            (1 : Matrix B B ℂ)))
    {str : ∀ i : Fin D, Fin (r i + 1) → ℝ}
    (hstr : ∀ i a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖hSB i a s‖ ≤ str i a)
    {κ : ∀ i : Fin D, Fin (r i + 1) → ℕ} {Kmax : ℕ}
    (hκ : ∀ i a, 1 ≤ κ i a ∧ κ i a ≤ Kmax) (hsupp : ∀ i a, #(supp i a) ≤ κ i a)
    {m : ℝ} (hm : 1 ≤ m) {η : ℕ → ℝ} (hη0 : ∀ i, 0 ≤ η i)
    (hη : ∀ d loc, ∀ i < Kmax,
      ∑ a : Fin (r d + 1) with loc ∈ supp d a ∧ κ d a = i + 1, str d a ≤ m * η i / i.factorial)
    {α : ℝ} (hα : 0 < α) (hηα : ∀ i, η i ≤ α ^ (i + 1)) (hαth : 2 * m * α ≤ 1 / 198)
    (hψ : sumSq ψ = 1) :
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
      Fintype.card C.L * ((38923 * (2 * m * α) ^ 2) ^ (2 ^ k) / 38923) := by
  have hmα1 : 2 * m * α ≤ 1 := hαth.trans (by norm_num)
  have hsq_le : (2 * m * α) ^ 2 ≤ 1 / 38923 := by
    have hnn : 0 ≤ 2 * m * α := by positivity
    nlinarith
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
    fun i => collectiveExpansion 0 (HB' i) (fun a => interTerm (HS i) (hSB i a)) (supp i)
  have hG : ∀ i, (timeOrderedExp (HS i) 1)ᴴ * timeOrderedExp (HS i) 1 = 1 := fun i => by
    have hmem := timeOrderedExp_mem_unitary zero_le_one (hcS i) (fun s _ => hHS i s)
    simpa only [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hmem
  have hfac : ∀ i,
      timeOrderedExp
        (fun s => (HS i s ⊗ₖ (1 : Matrix B B ℂ)) + ((1 : Matrix n n ℂ) ⊗ₖ HB i s) +
          ∑ a, hSB i a s) 1 =
      (timeOrderedExp (HS i) 1 ⊗ₖ (1 : Matrix B B ℂ)) * ∑ Φ, W i Φ := fun i =>
    labEvol_eq_ideal_mul_collective (HS i) (HB i) (hSB i) (supp i)
      (fun s _ => hHS i s) (hcS i) (hcB i) (hch i)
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
      (fun i a => interTerm (HS i) (hSB i a)) supp
      (fun _ => continuousOn_const) hHB'c
      (fun i a => continuousOn_interTerm (hcS i) (hch i a))
      (fun _ _ _ _ => by simp)
      (fun κ s _ => actsTriviallyAt_one_kronecker F T (HB (step κ) s) κ)
      (fun κ a hnot s hs =>
        actsTriviallyAt_interTerm_of_conj F T (fun t _ => hHS (step κ) t) (hcS (step κ)) hs
          (hcomm κ a hnot s hs)))
    (fun i => isLocallyBounded_collectiveExpansion_kbody_two_m_alpha 0 (HB' i)
      (fun a => interTerm (HS i) (hSB i a)) (supp i)
      (fun _ => IsSelfAdjoint.zero _) (hHB'sa i)
      (fun a s => isSelfAdjoint_interTerm (HS i) (hh i a) s)
      continuousOn_const (hHB'c i) (fun a => continuousOn_interTerm (hcS i) (hch i a))
      (fun a s hs => (norm_interTerm_le (fun t _ => hHS i t) (hcS i) hs).trans (hstr i a s hs))
      (hκ i) (hsupp i) hm hη0 (hη i) hα hηα hmα1)
    (fun i => conjTranspose_mul_sum_collectiveExpansion 0 (HB' i)
      (fun a => interTerm (HS i) (hSB i a)) (supp i)
      (fun _ _ => IsSelfAdjoint.zero _) (fun s _ => hHB'sa i s)
      (fun a s _ => isSelfAdjoint_interTerm (HS i) (hh i a) s)
      continuousOn_const (hHB'c i) (fun a => continuousOn_interTerm (hcS i) (hch i a)))
    hψ (sq_nonneg _) hsq_le (fun _ => le_rfl)

/-- **End-to-end Steane Clifford tower threshold on raw lab-frame continuous-time `k`-body
Hamiltonians with factorial growth (`f_k = k!`, `4 m α ≤ 1 / 573`)**: squared rate
`(4 m α) ^ 2 ≤ 1 / 327645`, uniformly in `Kmax`. -/
theorem steane_twirledRun_statDist_le_of_kbodyFactorialHamiltonian
    {Out : Type} [Fintype Out] [DecidableEq Out]
    (F : HermitianErrorBasis V n)
    (C : STower.Circuit Out) (hC : HTower.PrepFirstH C.gates ∅ C.prog) (l : ℕ)
    [Nonempty (STower.towerS C l).L]
    (T : (STower.towerS C l).L → Finset V)
    {D : ℕ} (step : (STower.towerS C l).L → Fin D)
    {r : Fin D → ℕ}
    (supp : ∀ i : Fin D, Fin (r i + 1) → Finset (STower.towerS C l).L)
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
    (hcomm : ∀ κ a, κ ∉ supp (step κ) a → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ T κ,
      ((dysonExp (HS (step κ)) s * F.op u * (dysonExp (HS (step κ)) s)ᴴ) ⊗ₖ
          (1 : Matrix B B ℂ)) * hSB (step κ) a s =
        hSB (step κ) a s *
          ((dysonExp (HS (step κ)) s * F.op u * (dysonExp (HS (step κ)) s)ᴴ) ⊗ₖ
            (1 : Matrix B B ℂ)))
    {str : ∀ i : Fin D, Fin (r i + 1) → ℝ}
    (hstr : ∀ i a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖hSB i a s‖ ≤ str i a)
    {κ : ∀ i : Fin D, Fin (r i + 1) → ℕ} {Kmax : ℕ}
    (hκ : ∀ i a, 1 ≤ κ i a ∧ κ i a ≤ Kmax) (hsupp : ∀ i a, #(supp i a) ≤ κ i a)
    {m : ℝ} (hm : 1 ≤ m) {η : ℕ → ℝ}
    (hη : ∀ d loc, ∀ i < Kmax,
      ∑ a : Fin (r d + 1) with loc ∈ supp d a ∧ κ d a = i + 1, str d a ≤ m * η i / i.factorial)
    {α : ℝ} (hα : 0 < α) (hηα : ∀ i, η i ≤ (i + 1).factorial * α ^ (i + 1))
    (hαth : 4 * m * α ≤ 1 / 573) (hψ : sumSq ψ = 1) :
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
        (CSSTower.towerThreshold * ((4 * m * α) ^ 2 / CSSTower.towerThreshold) ^ (2 ^ l)) := by
  have hmα1 : 4 * m * α ≤ 1 := hαth.trans (by norm_num)
  have hsq_le : (4 * m * α) ^ 2 ≤ CSSTower.towerThreshold := by
    rw [CSSTower.towerThreshold_eq]
    have hnn : 0 ≤ 4 * m * α := by positivity
    nlinarith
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
    fun i => collectiveExpansion 0 (HB' i) (fun a => interTerm (HS i) (hSB i a)) (supp i)
  have hG : ∀ i, (timeOrderedExp (HS i) 1)ᴴ * timeOrderedExp (HS i) 1 = 1 := fun i => by
    have hmem := timeOrderedExp_mem_unitary zero_le_one (hcS i) (fun s _ => hHS i s)
    simpa only [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hmem
  have hfac : ∀ i,
      timeOrderedExp
        (fun s => (HS i s ⊗ₖ (1 : Matrix B B ℂ)) + ((1 : Matrix n n ℂ) ⊗ₖ HB i s) +
          ∑ a, hSB i a s) 1 =
      (timeOrderedExp (HS i) 1 ⊗ₖ (1 : Matrix B B ℂ)) * ∑ Φ, W i Φ := fun i =>
    labEvol_eq_ideal_mul_collective (HS i) (HB i) (hSB i) (supp i)
      (fun s _ => hHS i s) (hcS i) (hcB i) (hch i)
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
      (fun i a => interTerm (HS i) (hSB i a)) supp
      (fun _ => continuousOn_const) hHB'c
      (fun i a => continuousOn_interTerm (hcS i) (hch i a))
      (fun _ _ _ _ => by simp)
      (fun κ s _ => actsTriviallyAt_one_kronecker F T (HB (step κ) s) κ)
      (fun κ a hnot s hs =>
        actsTriviallyAt_interTerm_of_conj F T (fun t _ => hHS (step κ) t) (hcS (step κ)) hs
          (hcomm κ a hnot s hs)))
    (fun i => isLocallyBounded_collectiveExpansion_kbody_four_m_alpha 0 (HB' i)
      (fun a => interTerm (HS i) (hSB i a)) (supp i)
      (fun _ => IsSelfAdjoint.zero _) (hHB'sa i)
      (fun a s => isSelfAdjoint_interTerm (HS i) (hh i a) s)
      continuousOn_const (hHB'c i) (fun a => continuousOn_interTerm (hcS i) (hch i a))
      (fun a s hs => (norm_interTerm_le (fun t _ => hHS i t) (hcS i) hs).trans (hstr i a s hs))
      (hκ i) (hsupp i) hm (hη i) hα hηα hmα1)
    (fun i => conjTranspose_mul_sum_collectiveExpansion 0 (HB' i)
      (fun a => interTerm (HS i) (hSB i a)) (supp i)
      (fun _ _ => IsSelfAdjoint.zero _) (fun s _ => hHB'sa i s)
      (fun a s _ => isSelfAdjoint_interTerm (HS i) (hh i a) s)
      continuousOn_const (hHB'c i) (fun a => continuousOn_interTerm (hcS i) (hch i a)))
    hψ (sq_nonneg _) hsq_le (fun _ => le_rfl)

/-- **End-to-end AGP CSS tower threshold on raw lab-frame continuous-time `k`-body Hamiltonians
with factorial growth (`f_k = k!`, `4 m α ≤ 1 / 198`)**: squared rate
`(4 m α) ^ 2 ≤ 1 / 38923`, uniformly in `Kmax`. -/
theorem agp_twirledRun_statDist_le_of_kbodyFactorialHamiltonian
    {Out : Type} [Fintype Out] [DecidableEq Out]
    (F : HermitianErrorBasis V n)
    (C : CSSTower.Circuit Out) (hC : AGP.Reset ∅ C.prog) (k : ℕ)
    [Nonempty (AGP.tower (AGP.ofCircuit C) k).L]
    (T : (AGP.tower (AGP.ofCircuit C) k).L → Finset V)
    {D : ℕ} (step : (AGP.tower (AGP.ofCircuit C) k).L → Fin D)
    {r : Fin D → ℕ}
    (supp : ∀ i : Fin D, Fin (r i + 1) → Finset (AGP.tower (AGP.ofCircuit C) k).L)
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
    (hcomm : ∀ κ a, κ ∉ supp (step κ) a → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ T κ,
      ((dysonExp (HS (step κ)) s * F.op u * (dysonExp (HS (step κ)) s)ᴴ) ⊗ₖ
          (1 : Matrix B B ℂ)) * hSB (step κ) a s =
        hSB (step κ) a s *
          ((dysonExp (HS (step κ)) s * F.op u * (dysonExp (HS (step κ)) s)ᴴ) ⊗ₖ
            (1 : Matrix B B ℂ)))
    {str : ∀ i : Fin D, Fin (r i + 1) → ℝ}
    (hstr : ∀ i a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖hSB i a s‖ ≤ str i a)
    {κ : ∀ i : Fin D, Fin (r i + 1) → ℕ} {Kmax : ℕ}
    (hκ : ∀ i a, 1 ≤ κ i a ∧ κ i a ≤ Kmax) (hsupp : ∀ i a, #(supp i a) ≤ κ i a)
    {m : ℝ} (hm : 1 ≤ m) {η : ℕ → ℝ}
    (hη : ∀ d loc, ∀ i < Kmax,
      ∑ a : Fin (r d + 1) with loc ∈ supp d a ∧ κ d a = i + 1, str d a ≤ m * η i / i.factorial)
    {α : ℝ} (hα : 0 < α) (hηα : ∀ i, η i ≤ (i + 1).factorial * α ^ (i + 1))
    (hαth : 4 * m * α ≤ 1 / 198) (hψ : sumSq ψ = 1) :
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
      Fintype.card C.L * ((38923 * (4 * m * α) ^ 2) ^ (2 ^ k) / 38923) := by
  have hmα1 : 4 * m * α ≤ 1 := hαth.trans (by norm_num)
  have hsq_le : (4 * m * α) ^ 2 ≤ 1 / 38923 := by
    have hnn : 0 ≤ 4 * m * α := by positivity
    nlinarith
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
    fun i => collectiveExpansion 0 (HB' i) (fun a => interTerm (HS i) (hSB i a)) (supp i)
  have hG : ∀ i, (timeOrderedExp (HS i) 1)ᴴ * timeOrderedExp (HS i) 1 = 1 := fun i => by
    have hmem := timeOrderedExp_mem_unitary zero_le_one (hcS i) (fun s _ => hHS i s)
    simpa only [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hmem
  have hfac : ∀ i,
      timeOrderedExp
        (fun s => (HS i s ⊗ₖ (1 : Matrix B B ℂ)) + ((1 : Matrix n n ℂ) ⊗ₖ HB i s) +
          ∑ a, hSB i a s) 1 =
      (timeOrderedExp (HS i) 1 ⊗ₖ (1 : Matrix B B ℂ)) * ∑ Φ, W i Φ := fun i =>
    labEvol_eq_ideal_mul_collective (HS i) (HB i) (hSB i) (supp i)
      (fun s _ => hHS i s) (hcS i) (hcB i) (hch i)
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
      (fun i a => interTerm (HS i) (hSB i a)) supp
      (fun _ => continuousOn_const) hHB'c
      (fun i a => continuousOn_interTerm (hcS i) (hch i a))
      (fun _ _ _ _ => by simp)
      (fun κ s _ => actsTriviallyAt_one_kronecker F T (HB (step κ) s) κ)
      (fun κ a hnot s hs =>
        actsTriviallyAt_interTerm_of_conj F T (fun t _ => hHS (step κ) t) (hcS (step κ)) hs
          (hcomm κ a hnot s hs)))
    (fun i => isLocallyBounded_collectiveExpansion_kbody_four_m_alpha 0 (HB' i)
      (fun a => interTerm (HS i) (hSB i a)) (supp i)
      (fun _ => IsSelfAdjoint.zero _) (hHB'sa i)
      (fun a s => isSelfAdjoint_interTerm (HS i) (hh i a) s)
      continuousOn_const (hHB'c i) (fun a => continuousOn_interTerm (hcS i) (hch i a))
      (fun a s hs => (norm_interTerm_le (fun t _ => hHS i t) (hcS i) hs).trans (hstr i a s hs))
      (hκ i) (hsupp i) hm (hη i) hα hηα hmα1)
    (fun i => conjTranspose_mul_sum_collectiveExpansion 0 (HB' i)
      (fun a => interTerm (HS i) (hSB i a)) (supp i)
      (fun _ _ => IsSelfAdjoint.zero _) (fun s _ => hHB'sa i s)
      (fun a s _ => isSelfAdjoint_interTerm (HS i) (hh i a) s)
      continuousOn_const (hHB'c i) (fun a => continuousOn_interTerm (hcS i) (hch i a)))
    hψ (sq_nonneg _) hsq_le (fun _ => le_rfl)

end LabFrameKBody

end TwirledHamiltonian
