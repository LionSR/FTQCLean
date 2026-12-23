/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Foundation.SupportedChannel
import FTQCLean.ForMathlib.Probability.StatDist
import QICLean.Channel.KrausMap.KrausFamilyProd

/-!
# Measured outputs of a supported circuit, including an untouched reference

A support calculation on individual basis entries lifts to equality of
the *entire* classical/quantum output for any input operator. This uses
Kraus completeness, including cancellation of off-diagonal terms. Squared
amplitudes of intermediate computational paths are never used as weights.
-/

open Matrix Finset
open scoped Kronecker ComplexOrder

namespace FTQCLean.AharonovBenOr.SupportedChannel

noncomputable section

variable {X Y O E : Type} [Fintype X] [DecidableEq X] [Fintype Y]
  [DecidableEq O] [Fintype E] [DecidableEq E] {R : X → Y → Prop}

/-- Unnormalized mass of one coarse-grained measurement result. -/
def mass (read : X → O) (ρ : Matrix X X ℂ) (o : O) : ℂ :=
  ∑ x with read x = o, ρ x x

def born (read : X → O) (ρ : Matrix X X ℂ) (o : O) : ℝ := (mass read ρ o).re

omit [DecidableEq X] in
theorem born_dist [Fintype O] (read : X → O) {ρ : Matrix X X ℂ}
    (hρ : ρ.PosSemidef) (ht : ρ.trace.re = 1) : IsProbDist (born read ρ) := by
  constructor
  · intro o
    rw [born, mass, Complex.re_sum]
    exact sum_nonneg fun x _ => hρ.diag_nonneg.1
  · unfold born mass
    rw [← Complex.re_sum, sum_fiberwise_of_maps_to (g := read) (fun _ _ => mem_univ _)]
    exact ht

theorem output_dist [Fintype O] (K : SupportedChannel R) (read : Y → O)
    {ρ : Matrix X X ℂ} (hρ : ρ.PosSemidef) (ht : ρ.trace.re = 1) :
    IsProbDist (born read (K.channel.map ρ)) :=
  born_dist _ (K.channel.map_posSemidef hρ) (by rw [KrausFamily.trace_map K.tp, ht])

def test (read : X → O) (o : O) : Matrix X X ℂ :=
  Matrix.diagonal fun x => if read x = o then 1 else 0

theorem trace_test (read : X → O) (ρ : Matrix X X ℂ) (o : O) :
    (test read o * ρ).trace = mass read ρ o := by
  simp [test, trace, Matrix.diag, mass, sum_filter]

/-- Pull a decoded event through each individual Kraus operator. -/
theorem intertwines [DecidableEq Y] (K : SupportedChannel R) (f : X → O) (g : Y → O)
    (h : ∀ x y, R x y → g y = f x) (a : K.channel.Index) (o : O) :
    test g o * K.channel.op a = K.channel.op a * test f o := by
  ext y x
  rw [test, test, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hz : K.channel.op a y x = 0
  · simp [hz]
  · rw [h x y (K.support a x y hz), mul_comm]

/-- Completeness, not an independence or a classical path assumption,
transfers the decoded outcome law from computational basis inputs. -/
theorem mass_map (K : SupportedChannel R) (f : X → O) (g : Y → O)
    (h : ∀ x y, R x y → g y = f x) (ρ : Matrix X X ℂ) :
    mass g (K.channel.map ρ) = mass f ρ := by
  classical
  funext o
  have he : test g o * K.channel.map ρ = K.channel.map (test f o * ρ) := by
    rw [KrausFamily.map_apply, KrausFamily.map_apply, Matrix.mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, K.intertwines f g h]
    simp only [Matrix.mul_assoc]
  rw [← trace_test, he, KrausFamily.trace_map K.tp, trace_test]

theorem born_map (K : SupportedChannel R) (f : X → O) (g : Y → O)
    (h : ∀ x y, R x y → g y = f x) (ρ : Matrix X X ℂ) :
    born g (K.channel.map ρ) = born f ρ := by
  funext o
  rw [born, K.mass_map f g h, born]

/-- An arbitrary block, including off-diagonal reference coordinates. -/
def block (ρ : Matrix (X × E) (X × E) ℂ) (i j : E) : Matrix X X ℂ :=
  ρ.submatrix (·, i) (·, j)

omit [Fintype Y] [DecidableEq X] in
theorem tensor_block (K : KrausFamily X Y) (ρ : Matrix (X × E) (X × E) ℂ) (i j : E) :
    block ((K.tensorRight E).map ρ) i j = K.map (block ρ i j) := by
  ext y z
  simp only [block, KrausFamily.map_apply, Matrix.submatrix_apply, Matrix.sum_apply]
  refine Fintype.sum_equiv
    (⟨Prod.fst, fun a => (a, ()), fun _ => rfl, fun _ => rfl⟩ : K.Index × Unit ≃ K.Index)
    _ _ fun a => ?_
  simp [KrausFamily.tensorRight, KrausFamily.prod, KrausFamily.single,
    apply_ite (starRingEnd ℂ), Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]

/-- The subnormalized residual reference in each classical outcome. -/
def cq (read : X → O) (ρ : Matrix (X × E) (X × E) ℂ) (o : O) : Matrix E E ℂ :=
  Matrix.of fun i j => mass read (block ρ i j) o

/-- Equality of the physical and ideal classical/quantum instruments.
The input can be entangled with the reference. -/
theorem cq_map (K : SupportedChannel R) (f : X → O) (g : Y → O)
    (h : ∀ x y, R x y → g y = f x) (ρ : Matrix (X × E) (X × E) ℂ) :
    cq g ((K.channel.tensorRight E).map ρ) = cq f ρ := by
  funext o
  ext i j
  simp only [cq, Matrix.of_apply, tensor_block, K.mass_map f g h]

end

end FTQCLean.AharonovBenOr.SupportedChannel
