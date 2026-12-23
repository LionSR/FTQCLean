/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.LocalizedFactors

/-!
# Orthogonality of different logical letters after correctable errors
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable {c : Code Q S} {u : Script G S S}

theorem Corrects.cross (hc : Corrects c q u)
    {X Y : Act Q S one} (hx : X ∈ sector c q) (hy : Y ∈ sector c q)
    {i j : Wire one Q} (hij : i ≠ j) : (Xᴴ * Y) i j = 0 := by
  have he : Xᴴ * Y = ∑ a, (u.ideal.op a * X)ᴴ * (u.ideal.op a * Y) := by
    simp only [Matrix.conjTranspose_mul]
    rw [show Xᴴ * Y = Xᴴ * u.ideal.effect * Y by
      rw [KrausFamily.isTP_iff_effect_eq_one.mp u.ideal_tp, Matrix.mul_one]]
    rw [KrausFamily.effect, Matrix.mul_sum, Matrix.sum_mul]
    simp only [Matrix.mul_assoc]
  rw [he, Matrix.sum_apply]
  refine sum_eq_zero fun a _ => ?_
  obtain ⟨x, ha⟩ := hc.restored le_rfl (ideal_branch u a) hx
  obtain ⟨y, hb⟩ := hc.restored le_rfl (ideal_branch u a) hy
  rw [ha, hb, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, c.gram]
  simp [hij]

def portion (s : Finset S) (x y : Wire S Q) :=
  factors s (fun i => x i.val) (fun i => y i.val)

theorem split_single (s : Finset S) (x y : Wire S Q) :
    (bank (portion s y x))ᴴ * bank (portion sᶜ x y) = Matrix.single x y 1 := by
  rw [← bank_single]
  unfold bank
  rw [Matrix.piKron_conjTranspose, Matrix.piKron_mul]
  congr 1
  funext i
  by_cases hi : i ∈ s <;> simp [portion, factors, hi]

theorem portion_mem (c : Code Q S) {s : Finset S} (hs : s.card ≤ q) (x y : Wire S Q) :
    bank (portion s x y) * c.embed ∈ sector c q := by
  unfold portion
  rw [← patch_factor]
  exact patch_mem c hs _ _

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
