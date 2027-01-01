/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Adaptive.Protocol
import FTQCLean.Machine.Transport.Adaptive.InstrumentTime

/-!
# Hiding the dephasing environment on every trajectory

Replace the ordinary phase channel by its resolved flags and local
basis outcomes, and keep all classical decisions the same. The total
mass of any quadratic test is unchanged. This remains exact for tests
that depend on the whole executed schedule, including stopping events.
-/

open Finset Matrix
open scoped Matrix.Norms.Frobenius

namespace AtomArray.Transport.PhaseNoise.Protocol

open InstrumentTree (Result record integrate)

variable {A Ω δ I : Type} [Fintype A] [DecidableEq A] [Fintype δ]
  {params : Params} {c : Conf A} {r u : ℕ} {H : ℕ → ℕ} {f : Ω → δ ↪ A}

/-- Pass the executed schedule as a classical argument of the test. -/
noncomputable def logged (T : List (Op A) → Result f I → ℝ)
    (y : Result (fun z : List (Op A) × Ω => f z.2) I) : ℝ :=
  T y.out.1 ⟨y.out.2, y.bits, y.amplitude⟩

variable [Fintype I] [DecidableEq δ]

/-- **Refinement identity** with arbitrary classical control and an
arbitrary finite reference. The two sides use different Kraus
decompositions after each command, including after measurements. -/
theorem mass_eq (p : Protocol params Ω r u H c) (κ : JointLaw A)
    {T : List (Op A) → Result f I → ℝ} (ht : ∀ s ω a, BornTest (fun Y => T s ⟨ω, a, Y⟩))
    (s : List (Op A)) (X : Matrix (A → F2) I ℂ) :
    mass κ f T p s X =
      integrate κ params (fun z : List (Op A) × Ω => f z.2) (logged T)
        (record p.refineFlags s) c X := by
  induction p generalizing s X with
  | stop ω =>
    rw [mass, refineFlags, record, integrate]
    rfl
  | @act c o K hv hm hk next ih =>
    rw [mass, refineFlags, InstrumentTree.perform, record, integrate]
    have he (j : A → F2) :
        ∑ z : ((resolve j).comp K).Index,
          integrate κ params (fun z : List (Op A) × Ω => f z.2) (logged T)
            (record (refineFlags (next z.2)) (s ++ [o])) ((Machine params A).next c o)
            (((resolve j).comp K).op z * X) =
        ∑ i, ∑ b, mass κ f T (next i) (s ++ [o])
          ((resolve j).op b * (K.op i * X)) := by
      change (∑ z : (resolve j).Index × K.Index, _) = _
      rw [Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
      rw [KrausFamily.comp_op, Matrix.mul_assoc]
      exact (ih i _ _).symm
    conv_rhs =>
      arg 2
      ext j
      rw [he, Finset.mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    exact (((next i).born κ ht _).mixture (κ.resolve_eq_dephasing c o) _).symm

/-- Normalization for the ordinary noisy protocol, including its
measurements, adaptive locations and final discard. -/
theorem total (p : Protocol params Ω r u H c) (κ : JointLaw A) (f : Ω → δ ↪ A)
    (s : List (Op A)) (X : Matrix (A → F2) I ℂ) :
    mass κ f (fun _ y => ‖y.amplitude‖ ^ 2) p s X = ‖X‖ ^ 2 := by
  rw [p.mass_eq κ (fun _ _ _ => BornTest.frobenius)]
  exact (p.valid.recorded s).total κ _ _

/-- Joint mass of the requested outcome before the deadline, normalized
by the input. No postselection denominator is used. -/
noncomputable def byCost (p : Protocol params Ω r u H c) (cost : Op A → ℕ)
    (κ : JointLaw A) (f : Ω → δ ↪ A) (T : Result f I → ℝ) (L : ℕ)
    (X : Matrix (A → F2) I ℂ) : ℝ :=
  mass κ f (fun s y => if (s.map cost).sum ≤ L then T y else 0) p [] X / ‖X‖ ^ 2

/-- Transfer any cost bound for the enhanced controller to
the standard noise model. -/
theorem byCost_eq (p : Protocol params Ω r u H c) (cost : Op A → ℕ) (κ : JointLaw A)
    {T : Result f I → ℝ} (ht : ∀ ω a, BornTest (fun Y => T ⟨ω, a, Y⟩))
    (L : ℕ) (X : Matrix (A → F2) I ℂ) :
    p.byCost cost κ f T L X = InstrumentTree.byCost cost κ params f T L p.refineFlags c X := by
  refine congrArg (· / ‖X‖ ^ 2) (mass_eq p κ
    (T := fun s y => if (s.map cost).sum ≤ L then T y else 0) ?_ [] X)
  intro s ω a
  by_cases h : (s.map cost).sum ≤ L
  · simpa only [h, ↓reduceIte] using ht ω a
  simp only [h, ↓reduceIte]
  exact .zero

/-- Joint mass of the requested outcome before the deadline, normalized
by the input. No postselection denominator is used. -/
noncomputable def byPulse (p : Protocol params Ω r u H c)
    (κ : JointLaw A) (f : Ω → δ ↪ A) (T : Result f I → ℝ) (L : ℕ)
    (X : Matrix (A → F2) I ℂ) : ℝ :=
  p.byCost pulsing κ f T L X

/-- Transfer any early-time bound for the enhanced controller to
the standard noise model. -/
theorem byPulse_eq (p : Protocol params Ω r u H c) (κ : JointLaw A)
    {T : Result f I → ℝ} (ht : ∀ ω a, BornTest (fun Y => T ⟨ω, a, Y⟩))
    (L : ℕ) (X : Matrix (A → F2) I ℂ) :
    p.byPulse κ f T L X = InstrumentTree.byPulse κ params f T L p.refineFlags c X := by
  exact p.byCost_eq pulsing κ ht L X

end AtomArray.Transport.PhaseNoise.Protocol
