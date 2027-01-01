/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Dephasing.JointLaw

/-!
# Realizing and reading out a correlated dephasing channel

Any certified mask distribution defines a trace-preserving channel.
The multiplier of a coherence between two basis strings is exactly
the probability of preserving their difference set. Hence every joint
survival probability is encoded in the channel itself.
-/

open Matrix Finset KrausFamily

namespace AtomArray.Transport.PhaseNoise.JointLaw

variable {A : Type} [Fintype A] [DecidableEq A]

local notation "Bits" => A → F2

/-- Construct a concrete hidden quantum channel from the mask law. -/
noncomputable def ofMasks (κ : SiteLaw A) (μ : Conf A → Op A → Bits → ℝ)
    (hn : ∀ c o j, 0 ≤ μ c o j) (ht : ∀ c o, ∑ j, μ c o j = 1)
    (hs : ∀ c o, JointSurvival (μ c o) (κ.keep c o)) : JointLaw A where
  toSiteLaw := κ
  masks := μ
  masks_nonneg := hn
  masks_total := ht
  survival := hs
  channel c o := mixture (fun z : Σ j : Bits, (resolve j).Index => μ c o z.1)
    (fun z => (resolve z.1).op z.2)
  resolve_eq_dephasing c o := by
    refine LinearMap.ext fun ρ => ?_
    rw [LinearMap.sum_apply, map_mixture (fun z : Σ j : Bits, (resolve j).Index =>
      hn c o z.1), Fintype.sum_sigma]
    refine sum_congr rfl fun j _ => ?_
    rw [LinearMap.smul_apply, KrausFamily.map_apply, Finset.smul_sum]

theorem channel_tp (κ : JointLaw A) (c : Conf A) (o : Op A) : (κ.channel c o).IsTP := by
  rw [isTP_iff_forall_trace_map]
  intro ρ
  rw [← κ.resolve_eq_dephasing, LinearMap.sum_apply, trace_sum]
  simp only [LinearMap.smul_apply, trace_smul, trace_map (resolve_tp _) ρ,
    ← Finset.sum_smul, ← Complex.ofReal_sum, κ.masks_total, Complex.ofReal_one, one_smul]

/-- **Coherence identity.** The off-diagonal entry sees the full
survival probability of the sites on which the strings differ. -/
theorem channel_entry (κ : JointLaw A) (c : Conf A) (o : Op A)
    (ρ : Matrix Bits Bits ℂ) (x y : Bits) :
    (κ.channel c o).map ρ x y =
      (intactMass (κ.masks c o) (univ.filter fun i => x i ≠ y i) : ℂ) * ρ x y := by
  rw [← κ.resolve_eq_dephasing, LinearMap.sum_apply, Matrix.sum_apply,
    intactMass, Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  let S := univ.filter fun i => j i ≠ 0
  have he : ((fun i : S => x i) = fun i : S => y i) ↔
      ∀ i ∈ univ.filter (fun i => x i ≠ y i), j i = 0 := by
    constructor
    · intro h i hi
      by_contra hx
      exact (mem_filter.mp hi).2 (congrFun h ⟨i, mem_filter.mpr ⟨mem_univ _, hx⟩⟩)
    intro h
    refine funext fun i => ?_
    by_contra hx
    exact (mem_filter.mp i.property).2 (h i (mem_filter.mpr ⟨mem_univ _, hx⟩))
  rw [LinearMap.smul_apply, Matrix.smul_apply, resolve, pinch.map_apply]
  by_cases h : (fun i : S => x i) = fun i : S => y i
  · rw [ite_eq_left h, ite_eq_left (he.mp h)]
    rfl
  rw [ite_eq_right h, ite_eq_right (mt he.mpr h)]
  simp

end AtomArray.Transport.PhaseNoise.JointLaw
