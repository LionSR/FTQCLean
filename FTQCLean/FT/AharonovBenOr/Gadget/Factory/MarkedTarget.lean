/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.RecoveryMarkedTarget
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.InitializerInstrument

/-!
# Using a recorded native factory word as a syndrome target

The complementary-degree factory output is rotated on the actual
selected word with the reference untouched. The supplied data are an
additional live input, not a replacement for either of those registers.
-/

open Matrix
open scoped Matrix Kronecker

namespace FTQCLean.AharonovBenOr.FactoryMarkedTarget

open JointExtractionFault FactoryInitialization FactoryInstrumentBoundary
open PreparedFactory RecoveryMarkedTarget
open RecoveryFaultLocations (Schedule)
open FactoryScratchInstrument (fourierWithReference fourierWithReference_isometry)
open FTQCLean.CircuitGram FTQCLean.RecordedKraus

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "D" => ZMod p
local notation "Payload" => (R × W) × W
local notation "Physical" => R × JointExtractionFault.Output I p
local notation "Work" => TailOutput R I p
local notation "readFactory" => FactoryInstrumentBoundary.terminal (I := I) (R := R) p
local notation "rpt" => FactoryInstrumentBoundary.report (I := I) (R := R) p

/-- Reorder the real selected-word/reference and data inputs. -/
def supplyLayout : Payload ≃ (W × R) × W where
  toFun y := ((y.2, y.1.1), y.1.2)
  invFun z := ((z.1.2, z.2), z.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Apply the factory instrument on its reference input while the
data input is the exact identity, even on off-diagonal input entries. -/
noncomputable abbrev supply (K : KrausFamily R (W × R)) : KrausFamily (R × W) Payload :=
  ⟨K.Index, fun j => (K.op j ⊗ₖ (1 : Matrix W W ℂ)).submatrix (supplyLayout p) id⟩

omit [DecidableEq R] in
theorem supply_gram (K : KrausFamily R (W × R)) (j : K.Index) :
    ((supply p K).op j)ᴴ * (supply p K).op j =
      ((K.op j)ᴴ * K.op j) ⊗ₖ (1 : Matrix W W ℂ) := by
  exact (gram_reindex_rows (K.op j ⊗ₖ (1 : Matrix W W ℂ)) (supplyLayout p)).trans
    (gram_tensorIdentity (K.op j))

variable {F : Type} [DecidableEq F]

omit [DecidableEq R] in
/-- The actual source report effect acts on the factory input tensor
the data identity. The result does not assume independence of inputs. -/
theorem supply_reportEffect (K : KrausFamily R (W × R)) (report₀ : K.Index → F) (f : F) :
    reportEffect (supply p K) report₀ f =
      reportEffect K report₀ f ⊗ₖ (1 : Matrix W W ℂ) := by
  ext ⟨r, x⟩ ⟨r', x'⟩
  simp only [reportEffect, Matrix.sum_apply, Matrix.kronecker_apply]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (fun M : Matrix (R × W) (R × W) ℂ => M (r, x) (r', x'))
    (supply_gram p K k)

/-- The exact rotated source family. Rotation preserves the effect
of each source alternative separately. -/
noncomputable abbrev rotateSource (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (K : KrausFamily R (W × R)) : KrausFamily R (W × R) :=
  replaceOps K (fun j => fourierWithReference (R := R) p α ha h₀ * K.op j)

theorem rotateSource_reportEffect (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (K : KrausFamily R (W × R)) (report₀ : K.Index → F) (f : F) :
    reportEffect (rotateSource p α ha h₀ K) report₀ f = reportEffect K report₀ f := by
  apply reportEffect_of_gram
  intro j _
  rw [gram_mul, fourierWithReference_isometry p α ha h₀, Matrix.mul_one]

/-- Feed the rotated native word into the actual named target copy
of the addressed dit correction. Keep the original and later records
as separate alternatives. -/
noncomputable abbrev ditFromFactory (s : Schedule I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin (2 * d) ↪ I) (l : Initializer p e)
    (K : KrausFamily PUnit D) (b : W) (j : I) : KrausFamily (R × W) Physical :=
  let P : KrausFamily R Work := FactoryInitializerInstrument.initializerPrefix p α ha h₀ e l K
  append s (reedSolomon α (d + 1)) d b j (supply p (rotateSource p α ha h₀ (readFactory P)))
    (rpt P)

/-- Taking the trace over all later raw sectors preserves the first
physical factory report, with no normalization or substitution by
the expected clean resource ket. -/
theorem ditFromFactory_reportEffect (s : Schedule I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin (2 * d) ↪ I) (l : Initializer p e)
    (K : KrausFamily PUnit D) (b : W) (j : I) (f : W) :
    let P : KrausFamily R Work := FactoryInitializerInstrument.initializerPrefix p α ha h₀ e l K
    reportEffect (ditFromFactory (R := R) p s α ha h₀ e l K b j) (fun i => rpt P i.1) f =
      reportEffect (readFactory P) (rpt P) f ⊗ₖ (1 : Matrix W W ℂ) := by
  intro P
  let T := readFactory P
  let V := rotateSource p α ha h₀ T
  have h := append_reportEffect s (reedSolomon α (d + 1)) d b j (supply p V) (rpt P) f
  exact h.trans ((supply_reportEffect p V (rpt P) f).trans
    (congrArg (fun E : Matrix R R ℂ => E ⊗ₖ (1 : Matrix W W ℂ))
      (rotateSource_reportEffect p α ha h₀ T (rpt P) f)))

/-- Before the addressed round, every actual Kraus column of the
complementary factory has the one-site target support after the real
weighted Fourier. The data register is untouched on these columns;
this is not a claim that the joint output state factors. -/
theorem ditFromFactory_input_slice (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 1 ≤ d)
    (e : Fin (2 * d) ↪ I) (l : Initializer p e) (K : KrausFamily PUnit D) :
    let P : KrausFamily R Work := FactoryInitializerInstrument.initializerPrefix p α ha h₀ e l K
    let V := rotateSource p α ha h₀ (readFactory P)
    ∀ (k : V.Index) (a r : R) (x y : W),
      SelectedSupport p (syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup)
        (fun w => (supply p V).op k ((r, y), w) (a, x)) := by
  intro P V k a r x y
  change SelectedSupport p (syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup)
    (fun w => (V.op k (w, r) a) * (1 : Matrix W W ℂ) y x)
  by_cases he : y = x
  · simp only [Matrix.one_apply, he, ite_true, mul_one]
    exact FactoryInitializerInstrument.dit_slice_support p α ha h₀ hm hd e l K k a r
  · simp only [Matrix.one_apply, he, ite_false, mul_zero]
    exact SelectedSupport.zero p _

end FTQCLean.AharonovBenOr.FactoryMarkedTarget
