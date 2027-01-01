/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Dephasing.MaskSample

/-!
# A readout budget on any interval

Each recorded bit pays for at most one additional dimension.
Forgetting a random set of Z outcomes contracts the exponential
moment of the remaining dimensions on the event that enough
noncommuting pairs survive. The two effects compose in time.
-/

open Finset FlatCircuit Real Symp AtomArray.Transport.MaskedLayer

namespace AtomArray.Transport

variable {A : Type} [Fintype A] [DecidableEq A] {ν : PhaseNoise A}
  {τ : Op A → ℕ} {T₂ b : ℝ} {params : Params} {c : Conf A} {σ : List (Op A)}
  {tr : Trace (Machine params A)}

local notation "Space" => Submodule F2 (Symp A F2)

/-- Number of recorded bits in a schedule, independent of positions. -/
def readouts (params : Params) (c : Conf A) (σ : List (Op A)) : ℕ :=
  (σ.map fun o => numMeas ((Machine params A).emit c o)).sum

theorem readouts_eq (hr : Schedule.run (Machine params A) c σ = some tr) :
    readouts params c σ = tr.moments.flatten.numMeas := by
  induction σ generalizing c tr with
  | nil =>
    simp only [Schedule.run, Option.some.injEq] at hr
    subst tr
    rfl
  | cons o σ ih =>
    obtain ⟨_, tr', hr', rfl⟩ := Schedule.run_cons_eq_some hr
    rw [flatten_step, numMeas_append, ← ih hr']
    rfl

namespace PhaseNoise

private theorem weight_gates (hb : 1 ≤ b) (g : ℕ) (E : FlatCircuit A) (V : Space) :
    pairWeight b g (E.labelsBack V) ≤ b ^ E.numMeas * pairWeight b g V := by
  have hb' := zero_lt_one.trans_le hb
  obtain ⟨hd, hp⟩ := labelsBack_size E V
  by_cases h : g ≤ pairCount (E.labelsBack V)
  · rw [pairWeight, ite_eq_left h, pairWeight, ite_eq_left (h.trans hp),
      mul_comm, ← pow_add]
    exact pow_le_pow_right₀ hb hd
  rw [pairWeight, ite_eq_right h]
  exact mul_nonneg (by positivity) (pairWeight_nonneg hb g V)

/-- A lower bound on the exponential contraction rate at each exposure time. -/
def MaskRate (A : Type) [Fintype A] [DecidableEq A] (T₂ b : ℝ) (g : ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ (t : ℕ) (V : Submodule F2 (Symp A F2)),
    ∑ j, maskLaw A T₂ t j * pairWeight b g (dephase j V) ≤ exp (-w t) * pairWeight b g V

variable {g : ℕ} {w : ℕ → ℝ}

private theorem weight_step (ν : PhaseNoise A) (hT : 0 < T₂) (hb : 1 ≤ b)
    (hw : MaskRate A T₂ b g w) (params : Params) (c : Conf A) (τ : Op A → ℕ) (o : Op A)
    (L : List (MaskedLayer A)) (V : Space) :
    (∑ j, maskLaw A T₂ (τ o) j *
      pairWeight b g (back (ν.conditioned params c τ o j :: L) V)) ≤
      (b ^ numMeas ((Machine params A).emit c o) *
        exp (-w (τ o))) * pairWeight b g (back L V) := by
  have hb' := zero_lt_one.trans_le hb
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hw (τ o) (back L V)) (by positivity))
  rw [Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (weight_gates hb g ((Machine params A).emit c o) (dephase j (back L V)))
    (mask_nonneg hT _ _)

/-- Exponential moment after a window with a prescribed space at its end. -/
theorem sample_weight (ν : PhaseNoise A) (hT : 0 < T₂) (hb : 1 ≤ b)
    (hw : MaskRate A T₂ b g w) (params : Params) (c : Conf A) (τ : Op A → ℕ)
    (σ : List (Op A)) (V : Space) :
    ν.sample params c T₂ τ σ (fun L => pairWeight b g (back L V)) ≤
      b ^ readouts params c σ * exp (-((σ.map τ).map w).sum) *
        pairWeight b g V := by
  have hb' := zero_lt_one.trans_le hb
  induction σ with
  | nil =>
    simp only [sample, back, List.foldr_nil, show readouts params c [] = 0 from rfl,
      List.map_nil, List.sum_nil, pow_zero,
      neg_zero, exp_zero, one_mul, le_refl]
  | cons o σ ih =>
    rw [sample]
    refine (ν.sample_le params c σ hT _ _
      (fun L => weight_step ν hT hb hw params c τ o L V)).trans ?_
    have h := ν.sample_affine params c T₂ τ σ 0
      (b ^ numMeas ((Machine params A).emit c o) * exp (-w (τ o)))
      (fun L => pairWeight b g (back L V))
    simp only [zero_add] at h
    rw [h]
    refine (mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq ?_
    rw [show readouts params c (o :: σ) = numMeas ((Machine params A).emit c o) +
      readouts params c σ from rfl, pow_add, List.map_cons,
      List.map_cons, List.sum_cons, neg_add, exp_add]
    ring

end PhaseNoise

end AtomArray.Transport
