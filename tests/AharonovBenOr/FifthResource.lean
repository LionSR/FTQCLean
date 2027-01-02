/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.HeadPreparation
/-!
# Fifth-block systematic preparation and accepted fault isolation

Four evaluation sites and degree one give the paper's length relation.
The faulty-preparation cases inspect the actual elementary swap branch.
-/

open Matrix Polynomial
open FTQCLean.AharonovBenOr

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private abbrev I := Fin 4
private abbrev W := DitWord I 7

private def α : I → ZMod 7 := fun i => ((i.val + 1 : ℕ) : ZMod 7)
private theorem hα : Function.Injective α := by decide
private theorem hα₀ : ∀ i, α i ≠ 0 := by decide

private def info : Fin 1 ↪ I :=
  ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩

private def source : W := ![2, 0, 0, 0]
private def encoded : W := fun i => 2 * α i

private theorem source_supported (i : I) (hi : i ∉ Set.range info) : source i = 0 := by
  have hn : i ≠ 0 := fun h => hi ⟨0, h.symm⟩
  fin_cases i <;> simp_all [source]

private theorem encoded_mem : encoded ∈ zeroLabelCode α hα₀ 1 := by
  apply (mem_zeroLabelCode α hα₀).mpr
  exact ⟨C (2 : ZMod 7) * X, natDegree_mul_le.trans (by simp), by simp,
    fun i => by simp [encoded]⟩

-- The actual native SUM schedule fills all three nonseed coordinates.
example :
    FeedbackGate.schedulePerm
      (ZeroLabelEncoder.schedule info (ZeroLabelEncoder.encode α hα hα₀ info)) source =
        encoded := by
  rw [ZeroLabelEncoder.schedule_on_seeds α hα hα₀ info source source_supported]
  have h : ZeroLabelEncoder.readSeeds info source = ZeroLabelEncoder.readSeeds info encoded := by
    decide
  rw [h, ZeroLabelEncoder.encode_readSeeds α hα hα₀ info encoded_mem]

-- The support theorem is supplemented by the exact physical amplitude.
example :
    FifthPreparation.preparationOp 7 α hα hα₀ info encoded 0 = ((Real.sqrt 7 : ℝ) : ℂ)⁻¹ := by
  rw [FifthPreparation.preparationOp_zero, polynomialLabelKet,
    show (fun _ : I => (0 : ZMod 7)) = (0 : W) from rfl, sub_zero, syndromeTarget]
  have hmem : encoded ∈ (zeroLabelCode α hα₀ 1).toAddSubgroup := encoded_mem
  rw [ite_eq_left hmem]
  have hcard : Nat.card (zeroLabelCode α hα₀ 1) = 7 := by
    rw [← Nat.card_congr (ZeroLabelEncoder.encodeEquiv α hα hα₀ info).toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_one]
  simp [syndromeAmplitude, hcard, Complex.ofReal_inv]

private noncomputable def C₂ : Set W := zeroLabelCode α hα₀ 1
private noncomputable def D : Set W := reedSolomon α 3

private abbrev A := FifthAcceptance.RetainedInput Bool I 7
local instance : DecidableEq W := inferInstance
local instance : DecidableEq (PairedReplacement.Probe I 7) := inferInstance
local instance : DecidableEq (PairedReplacement.Bank I 7) := inferInstance
local instance : DecidableEq A := inferInstance
local instance : DecidableEq (FifthAcceptance.RetainedOutput Bool I 7) := inferInstance
private def a : A := ((false, 0), PairedReplacement.packProbe 7 0 0)
private def b : A := ((true, 0), PairedReplacement.packProbe 7 0 0)

private theorem accept_zero : PairedReplacement.reject 7 C₂ D a.2 = 0 := by
  apply (PairedReplacement.reject_pack 7 C₂ D 0 0).mpr
  refine ⟨PairedProbe.zip (0 : W) (0 : W), ?_, by simp⟩
  exact ⟨(zeroLabelCode α hα₀ 1).zero_mem, (reedSolomon α 3).zero_mem⟩

-- Both zero probes give the physical keep branch. The actual first block
-- is retained even with an arbitrary all-one spare input.
example :
    FifthAcceptance.accepted 7 Bool C₂ D
      (FifthAcceptance.kept 7 C₂ D a, (1 : W)) (a, 1) = 1 := by
  rw [FifthAcceptance.accepted_eq, Matrix.kronecker_apply, FifthAcceptance.keepBranch,
    Matrix.mul_diagonal, Matrix.basisInclusion, Matrix.submatrix_apply]
  simp [Matrix.one_apply, accept_zero, Pi.zero_def]

-- A single bad fifth preparation can be a replacement by an arbitrary
-- word. The retained matrix may include coherences of the reference.
example (bad : W) (ρ : Matrix (A × Unit) (A × Unit) ℂ) :
    Matrix.partialTraceRight ((KrausFamily.single (FifthAcceptance.accepted 7 Bool C₂ D)).map
      (((KrausFamily.single (1 : Matrix A A ℂ)).prod (KrausFamily.prepare bad)).map ρ))
      (FifthAcceptance.kept 7 C₂ D a) (FifthAcceptance.kept 7 C₂ D b) =
    (KrausFamily.single (FifthAcceptance.keepBranch 7 Bool C₂ D)).map
      (Matrix.partialTraceRight ρ) (FifthAcceptance.kept 7 C₂ D a)
      (FifthAcceptance.kept 7 C₂ D b) := by
  rw [FifthAcceptance.accepted_after_fifth_channel 7 C₂ D _ (KrausFamily.isTP_prepare bad)]

example (ρ : Matrix A A ℂ) :
    Matrix.partialTraceRight ((KrausFamily.single (FifthAcceptance.accepted 7 Bool C₂ D)).map
      ((FifthPreparation.prepare 7 A α hα hα₀ info).map ρ)) =
      (KrausFamily.single (FifthAcceptance.keepBranch 7 Bool C₂ D)).map ρ :=
  FifthAcceptance.accepted_with_prepared_fifth 7 α hα hα₀ info ρ
