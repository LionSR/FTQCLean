/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Foundation.PhysicalAccuracy
import FTQCLean.FT.AharonovBenOr.Network.Response.Independent

/-!
# Adjoining auxiliary coins to a recorded physical fault path

Take the product only with the compiler's coins. The physical law can
have arbitrary correlations satisfying the local stochastic bound.
The classical record is retained.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.Draw

noncomputable section

variable {I J K Ω O : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] [Fintype Ω] [Fintype O]
    {m k r s : ℕ} {η δ q : ℝ}

open PhysicalClock

omit [DecidableEq I] [DecidableEq J] in
theorem sum_split (f : Finset (I ⊕ J) → ℝ) :
    ∑ F, f F = ∑ S : Finset I, ∑ T : Finset J, f (S.disjSum T) := by
  rw [← Fintype.sum_prod_type' (fun (S : Finset I) (T : Finset J) => f (S.disjSum T))]
  exact (Fintype.sum_equiv Finset.sumEquiv.toEquiv.symm _ _ (fun _ => rfl)).symm

theorem sum_cover (f : Finset I → ℝ) (g : Finset J → ℝ) (U : Finset (I ⊕ J)) :
    (∑ F : Finset (I ⊕ J) with U ⊆ F, f F.toLeft * g F.toRight) =
      (∑ S with U.toLeft ⊆ S, f S) * ∑ T with U.toRight ⊆ T, g T := by
  rw [sum_filter, sum_split, sum_filter, sum_filter, sum_mul]
  refine sum_congr rfl fun S _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun T _ => ?_
  simp only [subset_disjSum, toLeft_disjSum, toRight_disjSum]
  split_ifs <;> simp_all

theorem product {f : Finset I → ℝ} {g : Finset J → ℝ} {p : I → ℝ} {r : J → ℝ}
    (hf : IsLocalStochastic f p) (hg : IsLocalStochastic g r) :
    IsLocalStochastic (fun F : Finset (I ⊕ J) => f F.toLeft * g F.toRight)
      (Sum.elim p r) where
  nonneg _ := mul_nonneg (hf.nonneg _) (hg.nonneg _)
  sum_eq_one := by
    rw [sum_split]
    simp only [toLeft_disjSum, toRight_disjSum, ← mul_sum, hg.sum_eq_one, mul_one,
      hf.sum_eq_one]
  sum_superset_le U := by
    rw [sum_cover, prod_sum_eq_prod_toLeft_mul_prod_toRight]
    exact mul_le_mul (hf.sum_superset_le _) (hg.sum_superset_le _)
      (sum_nonneg fun _ _ => hg.nonneg _) (prod_nonneg fun i _ => hf.rate_nonneg i)

def withCoins (p : FaultRecordLaw I Ω) (J : Type) [Fintype J] [DecidableEq J]
    (δ : ℝ) (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1) : FaultRecordLaw (I ⊕ J) Ω where
  rates := Sum.elim p.rates (fun _ => δ)
  joint F o := p.joint F.toLeft o * faultWeight (fun _ => δ) F.toRight
  joint_nonneg F o :=
    mul_nonneg (p.joint_nonneg _ _) (faultWeight_nonneg (fun _ => h₀) (fun _ => h₁) _)
  stochastic := by
    simp only [← sum_mul]
    exact product p.stochastic
      (isLocalStochastic_faultWeight (p := fun _ => δ) (fun _ => h₀) (fun _ => h₁))

omit [Fintype O] in
theorem withCoins_mix (p : FaultRecordLaw I Ω) (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1)
    (out : Finset I × Ω → Finset J → O → ℝ) :
    mix (withCoins p J δ h₀ h₁) (fun x => out (x.1.toLeft, x.2) x.1.toRight) =
      mix p (fun x o => ∑ F, faultWeight (fun _ => δ) F * out x F o) := by
  funext o
  rw [mix, mix, Fintype.sum_prod_type, sum_split, Fintype.sum_prod_type]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_comm]
  simp only [withCoins, toLeft_disjSum, toRight_disjSum, mul_sum, mul_assoc]

end

end FTQCLean.AharonovBenOr.LevelReduction.Draw
