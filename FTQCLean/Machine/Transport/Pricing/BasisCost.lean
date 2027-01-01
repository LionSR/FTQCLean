/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Adaptive.ProtocolCost
import FTQCLean.Machine.Transport.Adaptive.InstrumentExtraction

/-!
# Measuring the cost of the reference experiment without a reference

The frame test uses a Bell input. Measuring resources alone is
simpler. One can instead draw a uniform computational-basis string
and run the identical controller. This covers every function of the
classical command log, including joint events and tail probabilities.
-/

open Finset Matrix
open scoped Matrix.Norms.Frobenius

namespace AtomArray.Transport.PhaseNoise.Protocol

variable {A Ω δ I : Type} [Fintype A] [DecidableEq A] [Fintype I] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {r u : ℕ} {H : ℕ → ℕ}

private theorem columns (p : Protocol params Ω r u H c) (κ : JointLaw A)
    (X : Matrix (A → F2) I ℂ) (g : List (Op A) → ℝ) (s : List (Op A)) :
    let f := fun _ : Ω => Function.Embedding.refl A
    mass κ f (fun σ y => g σ * ‖y.amplitude‖ ^ 2) p s X =
      ∑ i, mass κ f (fun σ y => g σ * ‖y.amplitude‖ ^ 2) p s
        (X.submatrix id (fun _ : Unit => i)) := by
  intro f
  have hm (K : Matrix (A → F2) (A → F2) ℂ) (U : Matrix (A → F2) I ℂ) (i : I) :
      (K * U).submatrix id (fun _ : Unit => i) =
        K * U.submatrix id (fun _ : Unit => i) := by
    simpa only [submatrix_id_id] using
      submatrix_mul K U id id (fun _ : Unit => i) Function.bijective_id
  induction p generalizing X s with
  | stop ω =>
    simp only [mass, ← mul_sum]
    congr 1
    rw [sum_comm]
    simp only [← hm, frobenius_sq_cols, Fintype.sum_unique]
    rfl
  | act o K _ _ _ _ ih =>
    simp only [mass]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [ih i]
    simp only [hm]

/-- **Exact sampling identity for ordinary costs.** There is no
assertion that a reference-preserving quantum fidelity can itself
be estimated with these classical inputs. -/
theorem expected_basis (p : Protocol params Ω r u H c) (κ : JointLaw A)
    (g : δ ↪ A) (a : A → F2) (cost : List (Op A) → ℝ) :
    p.expected κ (initAncilla g a) cost =
      (∑ x : δ → F2, p.expected κ (single (fill g a x) () 1) cost) /
        (Fintype.card (δ → F2) : ℝ) := by
  rw [expected, InstrumentTree.norm_bell, p.columns]
  refine congrArg (· / _) (sum_congr rfl fun x _ => ?_)
  have he : (initAncilla g a).submatrix id (fun _ : Unit => x) =
      single (fill g a x) () 1 := by
    ext i j
    simp [initAncilla, Matrix.one_apply, single_apply, eq_comm]
  have hn : ‖single (fill g a x) () (1 : ℂ)‖ ^ 2 = (1 : ℝ) := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    simp [single_apply, apply_ite (‖·‖), ite_pow]
  rw [he, expected, hn, div_one]

end AtomArray.Transport.PhaseNoise.Protocol
