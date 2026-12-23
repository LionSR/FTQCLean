/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.CleanRawSyndromeInstrument
import Mathlib.Analysis.Matrix.Order

/-!
# Joint output of a clean accept-or-swap stage

The accepted action translates the data and leaves the reserve untouched.
The rejected action swaps the data into the outgoing garbage register,
leaving the reserve in the output. The reference is never acted on.
-/

namespace FTQCLean.AharonovBenOr.CleanReserveOutput

open scoped BigOperators Matrix ComplexOrder

variable {W R : Type*} [AddCommGroup W]

/-- The selected data shift or reserve swap. The second returned word is
retained here; discarding it is a separate operation at the output cut. -/
def wireAction (reject : Bool) (leader : W) : W × W ≃ W × W :=
  if reject then Equiv.prodComm W W else (Equiv.subRight leader).prodCongr (Equiv.refl W)

@[simp] theorem wireAction_accept (l : W) (x b : W) :
    wireAction false l (x, b) = (x - l, b) := rfl

@[simp] theorem wireAction_reject (l : W) (x b : W) :
    wireAction true l (x, b) = (b, x) := rfl

@[simp] theorem wireAction_inv_accept (l : W) (x b : W) :
    (wireAction false l).symm (x, b) = (x + l, b) := rfl

@[simp] theorem wireAction_inv_reject (l : W) (x b : W) :
    (wireAction true l).symm (x, b) = (b, x) := rfl

variable [Fintype W]

/-- The original reserve density may have coherence between codewords. -/
def reserveDensity (v : W → ℂ) : Matrix W W ℂ :=
  fun i j => v i * star (v j)

/-- Discard the second physical word *after* applying the reversible action.
Indices of the input operator are (data, reference). -/
noncomputable def output (reject : Bool) (l : W) (v : W → ℂ)
    (ρ : Matrix (W × R) (W × R) ℂ) : Matrix (W × R) (W × R) ℂ :=
  fun i j => ∑ z : W,
    let a := (wireAction reject l).symm (i.1, z)
    let b := (wireAction reject l).symm (j.1, z)
    reserveDensity v a.2 b.2 * ρ (a.1, i.2) (b.1, j.2)

/-- Reduced reference matrix before the swap; no reference dephasing. -/
noncomputable def referenceMarginal
    (ρ : Matrix (W × R) (W × R) ℂ) : Matrix R R ℂ :=
  fun i j => ∑ z : W, ρ (z, i) (z, j)

/-- Acceptance preserves data-reference coherences up to a single translation. -/
theorem output_accept (l : W) (v : W → ℂ) (ρ : Matrix (W × R) (W × R) ℂ)
    (hv : ∑ z : W, v z * star (v z) = 1) (i j : W × R) :
    output false l v ρ i j = ρ (i.1 + l, i.2) (j.1 + l, j.2) := by
  simp only [output, wireAction_inv_accept, reserveDensity, ← Finset.sum_mul, hv, one_mul]

/-- Rejection outputs the reserve, tensored with the entire reference marginal.
The old input is discarded through the other output of the swap. -/
theorem output_reject (l : W) (v : W → ℂ) (ρ : Matrix (W × R) (W × R) ℂ)
    (i j : W × R) :
    output true l v ρ i j = reserveDensity v i.1 j.1 * referenceMarginal ρ i.2 j.2 := by
  simp only [output, wireAction_inv_reject, referenceMarginal, Finset.mul_sum]

omit [Fintype W] [AddCommGroup W] in
theorem reserveDensity_posSemidef [Finite W] (v : W → ℂ) :
    (reserveDensity v).PosSemidef := by
  exact Matrix.posSemidef_vecMulVec_self_star v

omit [AddCommGroup W] in
theorem referenceMarginal_posSemidef {ρ : Matrix (W × R) (W × R) ℂ}
    (hρ : ρ.PosSemidef) : (referenceMarginal ρ).PosSemidef := by
  have he : referenceMarginal ρ = ∑ z : W, ρ.submatrix (fun i : R => (z, i)) (fun j => (z, j)) := by
    ext i j
    simp [referenceMarginal, Matrix.sum_apply]
  rw [he]
  exact Matrix.posSemidef_sum _ (fun z _ => hρ.submatrix _)

omit [AddCommGroup W] in
theorem trace_referenceMarginal [Fintype R] (ρ : Matrix (W × R) (W × R) ℂ) :
    (referenceMarginal ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag, referenceMarginal, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- Each deterministic report decision preserves that branch's trace, including
the rejected branch. No extra postselection is taken at the swap. -/
theorem trace_output [Fintype R] (reject : Bool) (l : W) (v : W → ℂ)
    (hv : ∑ z : W, v z * star (v z) = 1) (ρ : Matrix (W × R) (W × R) ℂ) :
    (output reject l v ρ).trace = ρ.trace := by
  classical
  cases reject
  · simp only [Matrix.trace, Matrix.diag, output_accept l v ρ hv]
    exact Fintype.sum_equiv ((Equiv.addRight l).prodCongr (Equiv.refl R)) _ _ (fun _ => rfl)
  · calc
      _ = ∑ i : W, ∑ r : R, (v i * star (v i)) * referenceMarginal ρ r r := by
        simp only [Matrix.trace, Matrix.diag, output_reject, reserveDensity, Fintype.sum_prod_type]
      _ = (referenceMarginal ρ).trace := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul, hv, one_mul, Matrix.trace, Matrix.diag]
      _ = _ := trace_referenceMarginal ρ

/-- Accept and reject preserve positivity without any product assumption on
the incoming data and reference. Only the newly supplied reserve is separate. -/
theorem output_posSemidef (reject : Bool) (l : W) (v : W → ℂ)
    (hv : ∑ z : W, v z * star (v z) = 1) {ρ : Matrix (W × R) (W × R) ℂ}
    (hρ : ρ.PosSemidef) [Finite R] : (output reject l v ρ).PosSemidef := by
  cases reject
  · convert hρ.submatrix (fun i : W × R => (i.1 + l, i.2)) using 1
    ext i j
    exact output_accept l v ρ hv i j
  · have hh := Matrix.PosSemidef.kronecker (reserveDensity_posSemidef v)
      (referenceMarginal_posSemidef hρ)
    convert hh using 1
    ext i j
    exact output_reject l v ρ i j

section Reports

open CleanRawSyndromeInstrument

variable {S B : Type*} [AddCommGroup S] [Fintype B]
variable (check : W →+ S)

/-- Acceptance on a compatible raw branch returns both indices to the zero
syndrome when the chosen leader has the reported syndrome. Rejection uses
a coded reserve. Incompatible branches already have zero weight. -/
theorem corrected_support (r : Bool) (l : W) (v : W → ℂ)
    (hv : ∑ z : W, v z * star (v z) = 1)
    (hcode : ∀ w, check w ≠ 0 → v w = 0)
    (c : ℂ) (raw : B → W) (ρ : Matrix (W × R) (W × R) ℂ)
    (b : B) (hl : check l = check (raw b)) {i j : W × R}
    (h : check i.1 ≠ 0 ∨ check j.1 ≠ 0) :
    output r l v (branch check c raw ρ) i j = 0 := by
  cases r
  · rw [output_accept l v _ hv]
    apply branch_support check c raw ρ b
    simpa [map_add, ← hl, eq_comm (a := check l), add_eq_right] using h
  · rw [output_reject]
    rcases h with hi | hj
    · simp [reserveDensity, hcode _ hi]
    · simp [reserveDensity, hcode _ hj]

/-- Each observed branch gives a positive joint operator after correction. -/
theorem corrected_posSemidef [Finite R] (reject : Bool) (l : W) (v : W → ℂ)
    (hv : ∑ z : W, v z * star (v z) = 1) (c : ℂ) (raw : B → W)
    {ρ : Matrix (W × R) (W × R) ℂ} (hρ : ρ.PosSemidef) :
    (output reject l v (branch check c raw ρ)).PosSemidef :=
  output_posSemidef reject l v hv (branch_posSemidef check hρ)

/-- Correct every raw branch and sum its weight, accepting or swapping
according to any deterministic decision on the raw record. -/
theorem sum_corrected_trace [DecidableEq B] [Fintype R]
    (decision : (B → W) → Bool) (leader : (B → W) → W) (v : W → ℂ)
    (hv : ∑ z : W, v z * star (v z) = 1)
    (c : ℂ) (hc : ∑ z : W, target check c z * star (target check c z) = 1)
    (ρ : Matrix (W × R) (W × R) ℂ) :
    ∑ raw : B → W, (output (decision raw) (leader raw) v (branch check c raw ρ)).trace =
      ρ.trace := by
  simp only [trace_output _ _ _ hv]
  exact sum_branch_trace check c ρ hc

end Reports
end FTQCLean.AharonovBenOr.CleanReserveOutput
