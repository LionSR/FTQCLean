/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Lifetime
import FTQCLean.Quantum.Channel.PhasePeak

/-!
# Coherence time versus the number of Hadamards

A strong converse for a fixed, nonadaptive array schedule with arbitrary
classical syndrome processing and final Pauli frame. The charge `τ` may
cover just motion, all idle periods, or the full duration of every layer.
The bound applies separately to every contiguous window, with success
measured at the end of the entire schedule.
-/

open Finset Real KrausFamily

namespace AtomArray.Transport.PhaseNoise

variable {A δ B : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {l σ r : List (Op A)} {ν : PhaseNoise A}
  {M : B → Pauli δ} {C : StabCode δ} {T₂ η : ℝ} {τ : Op A → ℕ}
  {g f : δ ↪ A} {a : A → F2}
  {s : List F2 → Outside f → B → F2} {F : List F2 → Outside f → Pauli δ}

/-- Any additive information bound for the hidden phase-word test gives
an integrated circuit bound. The affine majorant can trade a charge per
interval `K` against a charge per unit of time `b`. -/
theorem DephasesFor.integrate (hν : ν.DephasesFor T₂ τ) (hT : 0 < T₂)
    (hM : C.IsGeneratedBy M)
    (hs : η ≤ ν.average params c (l ++ σ ++ r) (wordScore M g f a s F))
    (w : ℝ → ℝ) {D K b : ℝ}
    (hcut : ∀ (d : A → ℕ) (G : (A → F2) → ℝ),
      HasTestBudget (2 ^ C.numLogical) (2 ^ Fintype.card A) G →
      η ≤ clockAvg T₂ d G → D ≤ ∑ i, w (d i / T₂))
    (hcap : ∀ x : ℝ, 0 ≤ x → x * w x ≤ K + x * b) :
    ((σ.map τ).sum : ℝ) * (D - Fintype.card A * b) ≤
      (Fintype.card A + (basisChanges σ : ℝ)) * (T₂ * K) := by
  refine basis_budget τ (fun t => w (t / T₂) - b) ?_ l σ r ?_
  · intro t
    have ht := mul_le_mul_of_nonneg_left (hcap (t / T₂) (by positivity)) hT.le
    have he : T₂ * (t / T₂) = t := mul_div_cancel₀ _ hT.ne'
    rw [mul_add, ← mul_assoc, he, ← mul_assoc, he] at ht
    linarith only [ht]
  intro u v he
  rw [he] at hs
  obtain ⟨m, n, hm, hn, hu⟩ := hν.cut hT params c u v
    (F := wordScore M g f a s F) (fun _ _ h => h.score M g f a s F)
  have hh := hcut _ _ (phase_interruption hm hn hM g f a s F) (hs.trans hu)
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  exact sub_le_sub hh le_rfl

/-- Each atom supplies the ordinary Shannon capacity of the dephasing
channel covering its entire interval between adjacent basis changes. -/
theorem clock_capacity {D : ℝ} (hd : 0 < D) (hT : 0 < T₂) (hη : 0 < η)
    (d : A → ℕ) (G : (A → F2) → ℝ)
    (h : HasTestBudget D (2 ^ Fintype.card A) G) (hs : η ≤ clockAvg T₂ d G) :
    shannonDemand D η ≤ ∑ i, phaseCapacity (d i / T₂) := by
  let p := fun i => t2DephasingParam T₂ (d i)
  have hp (i : A) : p i ≤ 1 / 2 := by
    unfold p t2DephasingParam
    linarith only [exp_pos (-(d i : ℝ) / T₂)]
  refine (h.shannon hd p (fun i => t2DephasingParam_nonneg hT (by positivity))
    hp hη hs).trans_eq (sum_congr rfl fun i _ => ?_)
  simp only [phaseCapacity, p, t2DephasingParam, neg_div]

/-- **Hadamard volume converse.** In every window with charged duration
`T`, the number of atoms plus the number of individual Hadamards must
cover `T * shannonDemand / (phasePeak * T₂)`. The peak is less than
`log 2 / 7`. No decoding complexity or readout restriction is imposed. -/
theorem DephasesFor.duty (hν : ν.DephasesFor T₂ τ) (hT : 0 < T₂)
    (hM : C.IsGeneratedBy M) (hη : 0 < η)
    (hs : η ≤ ν.average params c (l ++ σ ++ r) (wordScore M g f a s F)) :
    ((σ.map τ).sum : ℝ) * shannonDemand (2 ^ C.numLogical) η ≤
      (Fintype.card A + (basisChanges σ : ℝ)) * (T₂ * phasePeak) := by
  simpa only [mul_zero, sub_zero] using hν.integrate hT hM hs phaseCapacity
    (b := 0) (K := phasePeak) (clock_capacity (by positivity) hT hη)
    (fun _ hx => by simpa only [mul_zero, add_zero] using interval_le_peak hx)

/-- The full family of supporting lines. A positive slope improves
the bound at high rates, where the mean interval is short. -/
theorem DephasesFor.tangent (hν : ν.DephasesFor T₂ τ) (hT : 0 < T₂)
    (hM : C.IsGeneratedBy M) (hη : 0 < η)
    (hs : η ≤ ν.average params c (l ++ σ ++ r) (wordScore M g f a s F))
    {u : ℝ} (hu : u ∈ Set.Ioc 0 (3 / 4)) (hm : 0 ≤ intervalSlope u) :
    ((σ.map τ).sum : ℝ) * (shannonDemand (2 ^ C.numLogical) η -
        Fintype.card A * intervalSlope u) ≤
      (Fintype.card A + (basisChanges σ : ℝ)) * (T₂ * (u ^ 2 * decayRate u)) := by
  refine hν.integrate hT hM hs phaseCapacity (clock_capacity (by positivity) hT hη) ?_
  intro x hx
  refine (interval_tangent hu hx).trans ?_
  have h := mul_le_mul_of_nonneg_right (min_le_left x (3 / 4)) hm
  unfold intervalSlope at h ⊢
  linarith only [h]

end AtomArray.Transport.PhaseNoise
