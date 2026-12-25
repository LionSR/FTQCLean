/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SweepRule.Async.Lindblad

/-!
# The time evolution of `toom_memory` maps code states to states

* `trace_evolve_toom`: `exp(t 𝓛)` preserves the trace of every matrix.
* `posSemidef_evolve_toom`: `exp(t 𝓛) ρ` is positive for every positive `ρ` that all checks fix, and
  for all noise rates `γ ≥ 0`. Positivity for other matrices `ρ` is not proved here.
-/

open Finset SweepRule.SmallSteps SweepRule.MasterEquation BoundMagic
open scoped Matrix ComplexOrder

namespace SweepRule.Dim

variable {L : ℕ} [NeZero L] {γ : Cell 4 L → Bool × Bool → ℝ} {t : ℝ}

theorem trace_dissipator {ι : Type} [Fintype ι] [DecidableEq ι] (A X : Op ι) :
    (dissipator A X).trace = 0 := by
  rw [dissipator, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_mul_cycle,
    Matrix.trace_mul_comm X, smul_eq_mul]
  ring

/-- **The evolution preserves the trace.** -/
theorem trace_evolve_toom (ht : 0 ≤ t) (X : Op (Face L)) :
    (evolve (toomLindbladian γ) t X).trace = X.trace := by
  have h3 : ∀ Y, (toomLindbladian γ Y).trace = 0 := fun Y => by
    change (generator evPauli evCond (evRate γ) Y).trace = 0
    simp [generator, Matrix.trace_sum, trace_dissipator]
  have h4 : ∀ s ≥ 0, HasDerivWithinAt (fun s => (evolve (toomLindbladian γ) s X).trace) 0
      (Set.Ici 0) s := fun s hs => by
    rw [← h3 (evolve (toomLindbladian γ) s X)]
    exact HasDerivWithinAt.fun_sum fun x _ => (isSolution_evolve _ X).1 s hs x x
  have h5 := constant_of_has_deriv_right_zero (a := 0) (b := t)
    (fun s hs => (h4 s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self)
    (fun s hs => (h4 s hs.1).mono (Set.Ici_subset_Ici.2 hs.1)) t (Set.right_mem_Icc.2 ht)
  rw [h5, (isSolution_evolve _ X).2]

/-- **Code states evolve to positive matrices.** From `weight_bound` with the bound `1`. -/
theorem posSemidef_evolve_toom (hγ : ∀ f A, 0 ≤ γ f A) (ht : 0 < t) {ρ : Op (Face L)}
    (hρ : ρ.PosSemidef) (hfix : ∀ z, pauli (check z) * ρ = ρ) :
    (evolve (toomLindbladian γ) t ρ).PosSemidef := by
  classical
  have h1 := (weight_bound hγ (p₀ := ∑ c, ∑ k, γ c k) (β := 1) (Δ := 1) (M := ⌈t⌉₊)
    (fun b c => (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ => hγ c k).trans
      (single_le_sum (f := fun c => ∑ k, γ c k) (fun c _ => sum_nonneg fun k _ => hγ c k)
        (mem_univ c))) ht (by simpa using Nat.le_ceil t) fun q hq hq1 P hP => by
      refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ => mul_nonneg
        (faultWeight_nonneg (fun _ => hq.le) (fun _ => by linarith) _) (hP.nonneg _)).trans ?_
      rw [Fintype.sum_prod_type, ← sum_mul_sum, sum_faultWeight, hP.sum_eq_one, one_mul]).1
  rw [evolve_eq_mix γ ht.le hρ.isHermitian.eq hfix]
  refine Matrix.posSemidef_sum _ fun a _ => Matrix.PosSemidef.smul ?_ (by exact_mod_cast h1 a)
  simpa only [err, conjTranspose_pauli] using hρ.mul_mul_conjTranspose_same (pauli a)

end SweepRule.Dim
