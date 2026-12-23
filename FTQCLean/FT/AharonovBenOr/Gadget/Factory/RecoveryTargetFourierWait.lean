/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.RecoveryComplementaryFactory

/-!
# Selected-word waits during the appended Fourier layer

An idle on a selected coordinate is charged at the exact tick of the
serial Fourier schedule. Depending on the local gate position, its
replacement composes the idle on the input or output side of that gate.
The physical wait and the gate representative are not the same fault
location. The reduction is an operator identity, before choosing the
reference vector or any raw factory record.
-/

open Matrix

namespace FTQCLean.AharonovBenOr.RecoveryTargetFourierWait

open RecoveryFaultLocations
open ElementaryReplacement (coordinates)
open PreparedFactory FactoryProbes FactoryOutputRecovery

variable {I : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ

/-- An untouched selected coordinate at one actual local Fourier tick. -/
abbrev Slot (I : Type) [Fintype I] := FactoryInverseClock.FirstSlot I

private noncomputable def part (dir : FourierDirection) (w : I → (ZMod p)ˣ)
    (xs : List I) : Matrix W W ℂ :=
  AddressedOnsiteClock.run (fun j => dir.factor (w j)) xs

/-- The gate-completed prefix and suffix of the serial word layer. -/
noncomputable def before (dir : FourierDirection) (w : I → (ZMod p)ˣ)
    (j : Fin (coordinates I).length) : Matrix W W ℂ :=
  part p dir w ((coordinates I).take (j.val + 1))

noncomputable def after (dir : FourierDirection) (w : I → (ZMod p)ˣ)
    (j : Fin (coordinates I).length) : Matrix W W ℂ :=
  part p dir w ((coordinates I).drop (j.val + 1))

/-- The same serial decomposition induces the intended operator on
every selected input, with no change of the joint register layout. -/
theorem serial_split (dir : FourierDirection) (w : I → (ZMod p)ˣ)
    (j : Fin (coordinates I).length) :
    after p dir w j * before p dir w j = fourierLayer dir w := by
  apply AddressedOnsiteClock.run_split
  · rw [List.take_append_drop]
    exact Finset.nodup_toList _
  · intro l
    rw [List.take_append_drop]
    simp [coordinates]

/-- The selected-word matrix includes the active gate and then the idle
before proceeding to the remainder of the serial layer. -/
noncomputable def run (dir : FourierDirection) (w : I → (ZMod p)ˣ)
    (s : Slot I) (K : DitOp) : Matrix W W ℂ :=
  after p dir w s.tick * ManyBody.placeAt (X := fun _ : I => ZMod p) s.coordinate K *
    before p dir w s.tick

/-- The corrected physical Fourier gate at the waiting coordinate. -/
noncomputable def replacement (dir : FourierDirection) (w : I → (ZMod p)ˣ)
    (s : Slot I) (K : DitOp) : DitOp :=
  if s.coordinate ∈ (coordinates I).take (s.tick.val + 1) then
    K * dir.factor (w s.coordinate)
  else dir.factor (w s.coordinate) * K

theorem run_eq (dir : FourierDirection) (w : I → (ZMod p)ˣ) (s : Slot I) (K : DitOp) :
    run p dir w s K = fourierReplacement dir w s.coordinate (replacement p dir w s K) := by
  unfold run after before part fourierReplacement replacement
  apply AddressedOnsiteClock.run_cut
  · rw [List.take_append_drop]
    exact Finset.nodup_toList _
  · intro j
    rw [List.take_append_drop]
    simp [coordinates]

variable {R : Type} [Fintype R] [DecidableEq R]

/-- Waits on other selected coordinates during the appended layer that
supplies the dit-half target, with the original factory records retained. -/
theorem dit_support {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin (2 * d) ↪ I)
    (s : Slot I) (K : DitOp) (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup)
      (run p .forward (polynomialFourierWeights p α ha h₀) s K *ᵥ
        branchSlice p (RecoveryComplementaryFactory.cleanBranch (R := R) p α ha h₀ e) ψ t) := by
  rw [run_eq]
  exact RecoveryComplementaryFactory.dit_rotation_fault_support p hm
    (e := e) s.coordinate _ ψ t

/-- The same serial clock applies to the degree-d source of the phase
half, with its distinct degree-2d Fourier target. -/
theorem phase_support {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (s : Slot I) (K : DitOp) (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (reedSolomon α (2 * d + 1)).toAddSubgroup)
      (run p .forward (polynomialFourierWeights p α ha h₀) s K *ᵥ
        RecoveryVerifiedTarget.cleanSlice p α ha h₀ e ψ t) := by
  rw [run_eq]
  obtain ⟨a, h⟩ := RecoveryVerifiedTarget.clean_rotation p α ha h₀ e hm ψ t
  exact RecoveryVerifiedTarget.faulty_rotation_of_clean p _ s.coordinate _ a h

end FTQCLean.AharonovBenOr.RecoveryTargetFourierWait
