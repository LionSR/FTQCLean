/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Pricing.FaultCost
import FTQCLean.Codes.Quantum.ExtractionLimits.EnergyRank

/-!
# Observing residual faults one check at a time

A score is linear in the terminal test, even when the test depends
on a random choice of output qubits or on the classical record. In
particular a Hamming penalty on the joint syndrome is exactly the sum
of the individual check failure probabilities.
-/

open Matrix Finset Pauli
open scoped Matrix.Norms.Frobenius

namespace AtomArray.Transport.PhaseNoise

open InstrumentTree

variable {A Ω δ I J : Type} [Fintype A] [DecidableEq A] [Fintype δ] [Fintype I] [Fintype J]
  {params : Params} {c : Conf A} {r u : ℕ} {H : ℕ → ℕ} {C : StabCode δ} {G : J → Pauli δ}

theorem Protocol.score_linear (p : Protocol params Ω r u H c) (κ : JointLaw A)
    (f : Ω → δ ↪ A) (T U : Result f I → ℝ) (X : Matrix (A → F2) I ℂ) (a b : ℝ) :
    p.score κ f (fun t => a * T t + b * U t) X =
      a * p.score κ f T X + b * p.score κ f U X := by
  unfold score
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  refine congrArg (· / _) ?_
  suffices ∀ s, mass κ f (fun _ t => a * T t + b * U t) p s X =
      a * mass κ f (fun _ => T) p s X + b * mass κ f (fun _ => U) p s X from this []
  induction p generalizing X with
  | stop ω => simp only [mass, sum_add_distrib, Finset.mul_sum, implies_true]
  | act o K _ _ _ _ ih => simp only [mass, ih, Finset.mul_sum, sum_add_distrib, implies_true]

theorem Protocol.score_sum (p : Protocol params Ω r u H c) (κ : JointLaw A)
    (f : Ω → δ ↪ A) (T : J → Result f I → ℝ) (X : Matrix (A → F2) I ℂ) :
    p.score κ f (fun t => ∑ j, T j t) X = ∑ j, p.score κ f (T j) X := by
  unfold score
  rw [← Finset.sum_div]
  refine congrArg (· / _) ?_
  suffices ∀ s, mass κ f (fun _ t => ∑ j, T j t) p s X =
      ∑ j, mass κ f (fun _ => T j) p s X from this []
  induction p generalizing X with
  | stop ω =>
    intro s
    simp only [mass]
    exact sum_comm
  | act o K _ _ _ _ ih =>
    intro s
    simp only [mass, ih]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm

variable [DecidableEq δ] [DecidableEq J]

theorem Protocol.faultCost_linear (p : Protocol params Ω r u H c) (κ : JointLaw A)
    (G : J → Pauli δ) (f : Ω → δ ↪ A)
    (T U : ∀ ω, Outside (f ω) → (J → F2) → ℝ) (X : Matrix (A → F2) I ℂ) (a b : ℝ) :
    p.score κ f (faultCost G f (fun ω i t => a * T ω i t + b * U ω i t)) X =
      a * p.score κ f (faultCost G f T) X + b * p.score κ f (faultCost G f U) X := by
  rw [← p.score_linear]
  refine congrArg (fun W => p.score κ f W X) ?_
  funext z
  simp only [faultCost, syndromeCost, add_mul, mul_assoc, sum_add_distrib, Finset.mul_sum]

section MeanFaults

open Real

variable {v e β w d : ℕ} {T₂ η α γ : ℝ} {X : Matrix (A → F2) I ℂ}
  {B L : List (Op A) → ℝ}

/-- Separate mean data and readout counts for an arbitrary assignment
of faults explaining the residual syndrome. Counts need not be unique
or independent and may be assigned after observing the syndrome. -/
theorem Protocol.mean_faults (p : Protocol params Ω r u (fun t => v * t ^ e) c)
    (κ : JointLaw A) (hτ : 0 < T₂) (hk : κ.marginal.OnMovers T₂)
    (hu : 0 < u) (he : 0 < e) (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hr : 1 ≤ r) (hd : C.DistGE d) (hd' : 2 ≤ d) (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w + 1) (hX : Seed β X) (hX' : X ≠ 0)
    (f : Ω → δ ↪ A) (s : ∀ ω, Outside (f ω) → J → F2)
    (D R : ∀ ω, Outside (f ω) → (J → F2) → ℕ)
    (hc : ∀ ω i t, t ∈ faultWindow G (s ω i) (D ω i t) (R ω i t))
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hη : 0 ≤ η)
    (hdisc : exp η * (1 + 3 * exp (-α)) ^ (2 * (w + 1)) * (1 + exp (-γ)) ^ 2 ≤ 2)
    (hres : Resources params c B L) {a : ℕ} (ha : 0 < a) :
    ((a : ℝ) - 2 * w) * C.numLogical * η / a ≤
      log 2 * marginalLimit params u v e r (Fintype.card δ) d T₂
        (p.expected κ X B) (p.expected κ X L) +
      a * (β * log 2 + (α * p.score κ f (faultCost G f (fun ω i t => D ω i t)) X +
        γ * p.score κ f (faultCost G f (fun ω i t => R ω i t)) X)) := by
  rw [← p.faultCost_linear]
  refine p.fault_cost κ hτ hk hu he hp hsep hr hd hd' hG hw hX hX' f s _
    (fun ω i t => ⟨D ω i t, R ω i t, hc ω i t, ?_⟩) (exp_pos _).le
    (exp_le_one_iff.mpr (neg_nonpos.mpr hα)) (exp_pos _).le
    (exp_le_one_iff.mpr (neg_nonpos.mpr hγ)) hη hdisc hres ha
  rw [← exp_natCast_mul, ← exp_natCast_mul, ← exp_add]
  exact le_of_eq (congrArg exp (by ring))

end MeanFaults

/-- The score of this test counts all discrepancies with the report,
with no postselection. -/
noncomputable def wrongChecks (G : J → Pauli δ) (f : Ω → δ ↪ A)
    (s : ∀ ω, Outside (f ω) → J → F2) (z : Result f I) : ℝ :=
  faultCost G f (fun ω a t => hammingDist (s ω a) t) z

/-- Only one check has to be measured in each run to estimate the
total by sampling the index and rescaling. -/
theorem Protocol.wrongChecks_eq_sum (p : Protocol params Ω r u H c) (κ : JointLaw A)
    (hG : C.IsGeneratedBy G) (f : Ω → δ ↪ A) (s : ∀ ω, Outside (f ω) → J → F2)
    (X : Matrix (A → F2) I ℂ) :
    p.score κ f (wrongChecks G f s) X =
      ∑ j, p.score κ f (fun z =>
        ‖measProj (G j) (s z.out z.bits j + 1) * z.amplitude‖ ^ 2) X := by
  rw [← p.score_sum]
  refine congrArg (fun T => p.score κ f T X) ?_
  funext z
  exact syndromeCost_hamming hG (s z.out z.bits) z.amplitude

end AtomArray.Transport.PhaseNoise
