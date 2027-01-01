/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Dephasing.Pinching
import FTQCLean.Machine.Transport.Network.NetworkLaw

/-!
# The physical channel behind the flags

Forget the extra information about which sites lost phase and the
results of measuring those sites. The resulting linear map on every
input is the tensor product of ordinary dephasing channels with the
specified site-dependent visibilities.
-/

open Matrix Finset KrausFamily

namespace AtomArray.Transport.PhaseNoise

variable {A : Type} [Fintype A] [DecidableEq A]

local notation "Bits" => A → F2
local notation "Mat" => Matrix (A → F2) (A → F2) ℂ

/-- Conditional instrument on a phase-noise mask. -/
noncomputable def resolve (j : Bits) : KrausFamily (A → F2) (A → F2) :=
  pinch (univ.filter fun i => j i ≠ 0)

theorem resolve_tp (j : Bits) : (resolve j).IsTP := pinch.tp _

theorem resolve_step (j : Bits) (b : (resolve j).Index) (ψ : Bits → ℂ) :
    SiteStep j ψ ((resolve j).op b *ᵥ ψ) :=
  pinch.breaks _ b ψ j fun i hi => mem_filter.mpr ⟨mem_univ i, hi⟩

private theorem resolve_entry (j : Bits) (ρ : Mat) (x y : Bits) :
    (resolve j).map ρ x y =
      ((∏ i, if j i = 0 ∨ x i = y i then 1 else 0 : ℝ) : ℂ) * ρ x y := by
  let S := univ.filter fun i => j i ≠ 0
  have he : ((fun i : S => x i) = (fun i : S => y i)) ↔
      ∀ i ∈ univ, j i = 0 ∨ x i = y i := by
    constructor
    · exact fun h i _ => or_iff_not_imp_left.mpr fun hi =>
        congrFun h ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    intro h
    exact funext fun i => (h _ (mem_univ _)).resolve_left (mem_filter.mp i.property).2
  rw [resolve, pinch.map_apply, prod_boole]
  change (if (fun i : S => x i) = (fun i : S => y i) then ρ x y else 0) = _
  simp [he]
  split <;> simp

namespace SiteLaw

/-- A matrix entry survives exactly the product of visibilities on
the sites where its two configurations differ. -/
theorem resolve_sum (κ : SiteLaw A) (c : Conf A) (o : Op A) (ρ : Mat) (x y : Bits) :
    ∑ j, (κ.masks c o j : ℂ) * (resolve j).map ρ x y =
      ((∏ i, if x i = y i then 1 else κ.keep c o i : ℝ) : ℂ) * ρ x y := by
  let f (i : A) (a : F2) : ℝ := if a = 0 ∨ x i = y i then 1 else 0
  have he : ∑ j, κ.masks c o j * ∏ i, f i (j i) =
      ∏ i, if x i = y i then 1 else κ.keep c o i := by
    rw [masks, visibility_prod]
    exact prod_congr rfl fun i _ => by by_cases h : x i = y i <;> simp [h, f]
  rw [← he, Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [resolve_entry, Complex.ofReal_mul, mul_assoc]

/-- **Operational identification.** Flag resolution extends the
usual dephasing model by giving the controller more information.
Ignoring it gives exactly the original channel, on entangled inputs
as well as product inputs. -/
theorem resolve_eq_dephasing (κ : SiteLaw A) (c : Conf A) (o : Op A) :
    ∑ j, (κ.masks c o j : ℂ) • (resolve j).map =
      (KrausFamily.pi fun i => dephasingChannel ((1 - κ.keep c o i) / 2)).map := by
  apply IndependentNoise.linearMap_ext_single
  intro u v
  rw [Matrix.single_one_eq_piKron, KrausFamily.map_pi_piKron]
  ext x y
  rw [LinearMap.sum_apply, Matrix.sum_apply]
  simp only [LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul]
  rw [resolve_sum, Complex.ofReal_prod, Matrix.piKron_apply, Matrix.piKron_apply,
    ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [map_dephasingChannel_apply
    (by linarith only [κ.le_one c o i]) (by linarith only [κ.nonneg c o i])]
  rw [show 1 - 2 * ((1 - κ.keep c o i) / 2) = κ.keep c o i by ring]
  by_cases h : x i = y i <;> simp [h]

end SiteLaw

end AtomArray.Transport.PhaseNoise
