/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.FourthBlock
/-!
# Coherent fourth-preparation factory regressions over F₇
-/

open Matrix
open FTQCLean.AharonovBenOr
open FTQCLean.AharonovBenOr.PreparedFactory

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private abbrev Site := Fin 4
private abbrev W := DitWord Site 7
private abbrev Gate := FeedbackGate Site 7

private def α : W := fun i => ((i.val + 1 : ℕ) : ZMod 7)
private theorem hα : Function.Injective α := by decide
private theorem hα₀ : ∀ i, α i ≠ 0 := by decide
private theorem hlength : Fintype.card Site = 3 * 1 + 1 := rfl

private def info : Fin 1 ↪ Site :=
  ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩

private noncomputable def C := (zeroLabelCode α hα₀ 1).toAddSubgroup
private noncomputable def D := (reedSolomon α 3).toAddSubgroup
private noncomputable def weights := polynomialFourierWeights 7 α hα hα₀
private def phase : W := Pi.single 0 1

-- Its negative exponent goes to the third block during SUM propagation.
-- The physical weighted Fourier produces the positive inverse-weighted shift.
example (w : W) :
    rotatedThirdSlice 7 α hα hα₀ 1 (syndromePhaseError 7 phase *ᵥ syndromeTarget C) w =
      (syndromeTarget C w * ∏ i, QuditPauli.phaseChar 7 (phase i * w i)) •
        FactoryProbes.shifted 7 D (fun i => phase i / (weights i : ZMod 7)) := by
  have hs : weightedFourierPhaseShift 7 weights (-phase) =
      fun i => phase i / (weights i : ZMod 7) := by
    funext i
    change -(-phase i) / (weights i : ZMod 7) = phase i / (weights i : ZMod 7)
    rw [neg_neg]
  rw [← hs]
  exact rotatedThirdSlice_phase 7 α hα hα₀ hlength phase w

private def fanout : Gate := .sum 0 1 (by decide)
private abbrev P := Ports 7 fanout.ports

private noncomputable def localPhase : Matrix P P ℂ :=
  Matrix.diagonal (fun x => QuditPauli.phaseChar 7 (∑ i, x i))

-- The local phase acts after the actual gate. Both records and all
-- off-diagonal entries of an arbitrary Boolean reference remain live.
example (before after : List Gate) (ρ : Matrix Bool Bool ℂ) (f : W)
    (x y : TailInput Bool Site 7) :
    ∃ K : Matrix P P ℂ,
      Matrix.placeOn fanout.ports localPhase * fanout.addressed.op =
        Matrix.placeOn fanout.ports K ∧
      let B := replacementBranchLinear 7 Bool α hα hα₀ info before after fanout f
      let A := coherentOutputCoefficient 7 α hα hα₀ 1
        (fourthReplacement 7 info before after fanout K) f
      let J := coherentImage (R := Bool) 7 (C : Set W) (D : Set W)
      (KrausFamily.single (B K)).map ρ (J x) (J y) =
        A x * ρ x.1.1.1.1.1 y.1.1.1.1.1 * star (A y) := by
  obtain ⟨K, hK⟩ := afterLocation_as_replacement 7 fanout _
    (fourthReplacement_supported 7 fanout localPhase)
  refine ⟨K, hK, ?_⟩
  exact replacementBranch_map_on_image 7 α hα hα₀ info hlength before after fanout K ρ f x y

-- This replacement coherently adds two distinct local units. Each
-- contributes to both sides of the unnormalized output density matrix.
example (before after : List Gate) (ρ : Matrix Bool Bool ℂ) (f : W) :
    let B := replacementBranchLinear 7 Bool α hα hα₀ info before after fanout f
    let K₀ := Matrix.single (0 : P) 0 (1 : ℂ)
    let K₁ := Matrix.single (1 : P) 1 Complex.I
    let A₀ := B K₀
    let A₁ := B K₁
    (KrausFamily.single (B (K₀ + K₁))).map ρ =
      A₀ * ρ * A₀ᴴ + A₀ * ρ * A₁ᴴ + (A₁ * ρ * A₀ᴴ + A₁ * ρ * A₁ᴴ) := by
  dsimp only
  rw [KrausFamily.map_single, map_add, Matrix.conjTranspose_add, Matrix.add_mul,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]

-- A supplied native cut witnesses exactly which scheduled SUM was
-- replaced, with no promise about the values of its local entries.
example (before after : List Gate) (g : Gate) (K : Matrix (Ports 7 g.ports) (Ports 7 g.ports) ℂ)
    (cut : ZeroLabelEncoder.schedule info (ZeroLabelEncoder.encode α hα hα₀ info) =
      before ++ g :: after) :
    ∃ E ∈ ManyBody.supportedOperators (fun _ : Site => ZMod 7)
        (FTQCLean.AddressedFaultSupport.forward (after.map FeedbackGate.addressed) g.ports),
      fourthReplacement 7 info before after g K =
        E *ᵥ (fun x => FifthPreparation.preparationOp 7 α hα hα₀ info x 0) :=
  fourthReplacement_boundary 7 α hα hα₀ info before after g cut K

example (before after : List Gate) (g : Gate) (K : Matrix (Ports 7 g.ports) (Ports 7 g.ports) ℂ)
    (ψ : Bool → ℂ) (f : W) (o : TailOutput Bool Site 7)
    (ho : o.1.1.1.1.2 ∉ zeroLabelCode α hα₀ 1) :
    (replacementBranchLinear 7 Bool α hα hα₀ info before after g f K *ᵥ ψ) o = 0 := by
  rw [replacementBranchLinear_apply]
  exact factoryWithFourth_zero_of_first_notMem 7 α hα hα₀ info hlength
    (fourthReplacement 7 info before after g K) ψ f o ho
