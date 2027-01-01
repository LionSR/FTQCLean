/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Dephasing.MaskLaw

/-!
# Spatially inhomogeneous phase noise

A site may see a different visibility at each point of a trajectory.
The actual phase kicks may be correlated within a layer. What matters
for the spatial bound is the presence of an independent dephasing
mask, with a valid conditional law in every mask sector.
-/

open Finset Real KrausFamily

namespace AtomArray.Transport.PhaseNoise

variable {A : Type} [Fintype A] [DecidableEq A] {params : Params}

/-- Average over independent layers, with the phase law chosen at the
current configuration. The statistic includes all visible measurements. -/
noncomputable def evolve (ν : Conf A → PhaseNoise A) (params : Params) (c : Conf A) :
    List (Op A) → (FlatCircuit A → ℝ) → ℝ
  | [], F => F []
  | o :: r, F =>
    let E : FlatCircuit A := (Machine params A).emit c o
    ∑ x, (ν c).weight o x * evolve ν params ((Machine params A).next c o) r
      (fun n => F (E ++ kick x :: n))

@[simp] theorem evolve_const (ν : PhaseNoise A) (params : Params) (c : Conf A)
    (σ : List (Op A)) (F : FlatCircuit A → ℝ) :
    evolve (fun _ => ν) params c σ F = ν.average params c σ F := by
  induction σ generalizing c F with
  | nil => rfl
  | cons o r ih =>
    rw [evolve, average]
    exact sum_congr rfl fun x _ => congrArg (ν.weight o x * ·) (ih _ _)

/-- Probability of an open wire under a single noise layer. -/
structure SiteLaw (A : Type) [Fintype A] [DecidableEq A] where
  keep : Conf A → Op A → A → ℝ
  nonneg (c o i) : 0 ≤ keep c o i
  le_one (c o i) : keep c o i ≤ 1

namespace SiteLaw

local notation "Bits" => A → F2

/-- Independent mask probabilities at individual sites. -/
noncomputable def masks (q : SiteLaw A) (c : Conf A) (o : Op A) : Bits → ℝ :=
  phaseLaw (fun i => 1 - q.keep c o i)

theorem masks_nonneg (q : SiteLaw A) (c : Conf A) (o : Op A) (j : Bits) :
    0 ≤ q.masks c o j := phaseLaw_nonneg (fun _ => sub_nonneg.mpr (q.le_one _ _ _))
      (fun _ => sub_le_self _ (q.nonneg _ _ _)) _

/-- The measured phase law is the stated mixture of conditional layers.
The conditional law may include further correlated phase faults. -/
structure Split (q : SiteLaw A) (ν : Conf A → PhaseNoise A) (params : Params) where
  layer : Conf A → Op A → Bits → MaskedLayer A
  emits (c o j) : (layer c o j).gates = (Machine params A).emit c o
  mask_eq (c o j) : (layer c o j).mask = j
  marginal (c o x) :
    ∑ j, q.masks c o j * (layer c o j).weight x = (ν c).weight o x

/-- Independent single-site phase flips, zero when visibility is one. -/
noncomputable def independent (q : SiteLaw A) (c : Conf A) : PhaseNoise A where
  weight o := phaseLaw (fun i => (1 - q.keep c o i) / 2)
  nonneg o := phaseLaw_nonneg
    (fun i => div_nonneg (sub_nonneg.mpr (q.le_one _ _ _)) (by norm_num))
    (fun i => by linarith only [q.nonneg c o i])
  total _ := sum_phaseLaw _

/-- Every visibility profile admits a concrete phase-noise realization. -/
noncomputable def independentSplit (q : SiteLaw A) (params : Params) :
    q.Split q.independent params where
  layer c o j := (q.independent c).conditioned params c (fun _ => 1) o j
  emits _ _ _ := rfl
  mask_eq _ _ _ := rfl
  marginal c o x := conditioned_product (q.independent c) params c o (q.keep c o) x

/-- The homogeneous clock used by storage bounds. -/
noncomputable def uniform (A : Type) [Fintype A] [DecidableEq A] {T₂ : ℝ}
    (hT : 0 < T₂) (τ : Op A → ℕ) : SiteLaw A where
  keep _ o _ := exp (-(τ o / T₂))
  nonneg _ _ _ := (exp_pos _).le
  le_one _ _ _ := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

end SiteLaw

/-- Uniform exposure on charged layers, arbitrary kicks otherwise. -/
noncomputable def DephasesFor.split {ν : PhaseNoise A} {T₂ : ℝ} {τ : Op A → ℕ}
    (hν : ν.DephasesFor T₂ τ) (hT : 0 < T₂) (params : Params) :
    (SiteLaw.uniform A hT τ).Split (fun _ => ν) params where
  layer c := ν.conditioned params c τ
  emits _ _ _ := rfl
  mask_eq _ _ _ := rfl
  marginal c o x := hν.marginal params c o x

end AtomArray.Transport.PhaseNoise
