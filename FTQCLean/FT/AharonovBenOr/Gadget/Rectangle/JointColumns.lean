/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.ResetGuard

/-!
# Two independent incoming decoder factors

The logical labels are kept as a joint reference, so all equalities
of columns are matrix identities. The two physical word registers
are in the address order used by the native transversal SUM.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open RecoveryFaultSets RecoveryLaneFault

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

local notation "W" => JointExtractionFault.Word I p
local notation "Q" => ZMod p
local notation "Pair" => WordPair I p
local notation "Log" => (ZMod p × ZMod p)
local notation "Op" => Matrix W Q ℂ
local notation "Rows" => Matrix Q W ℂ
local notation "Cols" => Matrix Pair Log ℂ
local notation "Both" => Matrix Pair Pair ℂ
local notation "Gate" => Matrix Log Log ℂ

def outputPair (L R : Op) : Cols := Matrix.of fun y q =>
  L (fun i => y (none, i)) q.1 * R (fun i => y (some (), i)) q.2

def inputPair (L R : Rows) : Matrix Log Pair ℂ := Matrix.of fun q y =>
  L q.1 (fun i => y (none, i)) * R q.2 (fun i => y (some (), i))

omit [Fintype I] [DecidableEq I] in
theorem output_input (L R : Op) (A B : Rows) :
    outputPair L R * inputPair A B = coupled (L * A) (R * B) := by
  ext y x
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, inputPair, outputPair, coupled,
    Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def asColumns : (Log × Pair → ℂ) →ₗ[ℂ] Cols where
  toFun v := Matrix.of fun x q => v (q, x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def asState : Cols →ₗ[ℂ] (Log × Pair → ℂ) where
  toFun E x := E x.2 x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem asState_mul (A : Both) (E : Cols) :
    asState (A * E) = onPair A (asState E) := rfl

theorem asColumns_on (A : Both) (v : Log × Pair → ℂ) :
    asColumns (onPair A v) = A * asColumns v := rfl

def logicalSUM (q : ℕ) : Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ :=
  Matrix.of fun y x =>
  if (y.1, y.2 - y.1) = x then 1 else 0

def labelColumns (q : ℕ) (x : (ZMod q × ZMod q) × (ZMod q × ZMod q)) : ℂ :=
  (1 : Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ) x.2 x.1

omit [DecidableEq I] in
theorem code_columns :
    f.code (labelColumns p) = asState (outputPair f.encodeWord f.encodeWord) := by
  funext x
  change (∑ q : Log, (1 : Gate) q x.1 * outputPair f.encodeWord f.encodeWord x.2 q) = _
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq',
    mem_univ, ite_true]
  rfl

omit [DecidableEq I] in
theorem sum_columns :
    asColumns (f.code (sumLabels (labelColumns p))) =
      outputPair f.encodeWord f.encodeWord * logicalSUM p := by
  ext x q
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun a _ => ?_
  change (1 : Gate) (a.1, a.2 - a.1) q * _ = _
  rw [Matrix.one_apply, mul_comm]
  rfl

theorem perturbed_columns (a z b t : W) :
    asState (outputPair (f.disturbed a z) (f.disturbed b t)) =
      onPair (QuditPauli.toMatrix (pairWeyl a z b t)) (f.code (labelColumns p)) := by
  funext ⟨q, v⟩
  obtain ⟨x, y, rfl⟩ := wireWords_surjective v
  rw [onPair_pairWeyl, code_columns]
  change f.disturbed a z x q.1 * f.disturbed b t y q.2 =
    (_ * _) * (f.encodeWord (x - a) q.1 * f.encodeWord (y - b) q.2)
  rw [disturbed_apply, disturbed_apply]
  exact mul_mul_mul_comm _ _ _ _

def outputLeft (R : Op) : Op →ₗ[ℂ] Cols where
  toFun L := outputPair L R
  map_add' _ _ := by ext; exact add_mul _ _ _
  map_smul' _ _ := by ext; exact mul_assoc _ _ _

def outputRight (L : Op) : Op →ₗ[ℂ] Cols where
  toFun R := outputPair L R
  map_add' _ _ := by ext; exact mul_add _ _ _
  map_smul' _ _ := by ext; exact mul_left_comm _ _ _

theorem state_mem {L R : Op} {a b : ℕ} (hl : L ∈ f.sector a) (hr : R ∈ f.sector b) :
    asState (outputPair L R) ∈ tier (a + b) (f.code (labelColumns p)) := by
  let V := tier (a + b) (f.code (labelColumns p))
  change L ∈ V.comap (asState.comp (outputLeft R))
  refine (Submodule.span_le.mpr ?_) hl
  rintro _ ⟨S, e, z, hs, he, hz, rfl⟩
  change R ∈ V.comap (asState.comp (outputRight (f.disturbed e z)))
  refine (Submodule.span_le.mpr ?_) hr
  rintro _ ⟨T, u, v, ht, hu, hv, rfl⟩
  change asState (outputPair (f.disturbed e z) (f.disturbed u v)) ∈ V
  rw [perturbed_columns]
  exact mem_tier ((card_union_le _ _).trans (Nat.add_le_add hs ht))
    (Submodule.subset_span ⟨_, pairWeyl_support he hz hu hv, rfl⟩)

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
