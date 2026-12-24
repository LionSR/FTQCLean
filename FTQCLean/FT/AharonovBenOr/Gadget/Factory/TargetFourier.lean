/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.ComplementaryFactory
import FTQCLean.Circuit.ProjectiveRecord
import FTQCLean.Circuit.RecordedContinuation

/-!
# Waits during the Fourier layer of the target

Quantum registers held during the target Fourier layer, their partition, and the waits of a selected
word.
-/

section

open Matrix

/-!
## Selected-word waits during the appended Fourier layer

An idle on a selected coordinate is charged at the exact tick of the
serial Fourier schedule. Depending on the local gate position, its
replacement composes the idle on the input or output side of that gate.
The physical wait and the gate representative are not the same fault
location. The reduction is an operator identity, before choosing the
reference vector or any raw factory record.
-/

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

/-!
## Held quantum registers during the target Fourier layer

Separate the selected word from the actual output complement. After
the flag readout, this complement contains already recorded flags as
well as live registers, so a held fault is restricted to the live
factor. The one-fault statement is about full unnormalized branches;
no trace or normalization is used to commute the physical wait.
-/

section

open scoped Kronecker

namespace FTQCLean.AharonovBenOr.RecoveryTargetHeldFourier

open PreparedFactory FactoryProbes FactoryOutputRecovery RecoveryFaultLocations
open RecoveryTargetFourierWait (serial_split)

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R]

variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "Ref" => TailReference R I p
local notation "Out" => TailOutput R I p
local notation "Held" => PairedReplacement.Spectator Ref I p
local notation "Residue" => (W × W) × W
local notation "OnHold" => (W × W) × Held
local notation "Complement" => W × OnHold

abbrev Tick (I : Type) [Fintype I] := Fin (ElementaryReplacement.coordinates I).length

local instance : Fintype (PreBank I p) := inferInstance
local instance : Fintype Ref := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype (PairedReplacement.Output Ref I p) := inferInstance
local instance : Fintype Out := inferInstance
local instance : Fintype (PairedReplacement.LaneSite I p) := inferInstance

local instance : Fintype {s : PairedReplacement.LaneSite I p //
    s ≠ PrivateRejectionFlags.flagSite p} := inferInstance

local instance : Fintype (PairedReplacement.SpareBank I p) := inferInstance
local instance : Fintype Held := inferInstance

noncomputable local instance : DecidableEq Held := Classical.decEq _

local instance : Fintype Complement := inferInstance

noncomputable local instance : DecidableEq Complement := Classical.decEq _

/-- Reassociate the output wires as selected word, fixed flag record,
and the remaining live registers. -/
private def regroup : ((W × Residue) × Held) ≃ W × Complement where
  toFun x := (x.1.1, x.1.2.1.1, (x.1.2.1.2, x.1.2.2), x.2)
  invFun x := ((x.1, ((x.2.1, x.2.2.1.1), x.2.2.1.2)), x.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Selected word versus all output records, including the spare and scratch. -/
def layout : Out ≃ W × Complement :=
  (FinalFactoryFault.registers p).trans (regroup p)

private def record (t : FactoryOutputRecord R I p) : Complement :=
  (PairedReplacement.flags p t.bank, (t.other, t.scratch),
    ((t.reference, t.probes), (PairedReplacement.splitFlags p t.bank).1))

private def withRecord (f : W) (x : Complement) : FactoryOutputRecord R I p :=
  ⟨f, x.2.2.1.1, x.2.1.1, x.2.2.1.2,
    (PairedReplacement.splitFlags p).symm (x.2.2.2, x.1), x.2.1.2⟩

omit [Fintype R] in
private theorem row_eq (t : FactoryOutputRecord R I p) (x : W) :
    (layout p).symm (x, record p t) =
      selectedOutputRow p t.reference t.other t.probes t.bank t.scratch x := by
  change selectedOutputRow p t.reference t.other t.probes
    ((PairedReplacement.splitFlags p).symm (PairedReplacement.splitFlags p t.bank))
    t.scratch x = _
  rw [Equiv.symm_apply_apply]

omit [Fintype R] in
private theorem record_withRecord (f : W) (x : Complement) :
    record p (withRecord p f x) = x := by
  change (((PairedReplacement.splitFlags p)
      ((PairedReplacement.splitFlags p).symm (x.2.2.2, x.1))).2, x.2.1, x.2.2.1,
    ((PairedReplacement.splitFlags p) ((PairedReplacement.splitFlags p).symm
      (x.2.2.2, x.1))).1) = x
  rw [Equiv.apply_symm_apply]

/-- Matrix on the selected word, keeping the raw records in place. -/
noncomputable def selectedOp (A : Matrix W W ℂ) : Matrix Out Out ℂ :=
  lift A (layout p) (layout p)

/-- The nonflag operation is embedded without modifying the measured
flag record. -/
noncomputable def withFlag (E : Matrix OnHold OnHold ℂ) : Matrix Complement Complement ℂ :=
  lift E (Equiv.prodComm W OnHold) (Equiv.prodComm W OnHold)

/-- Matrix on only the still-live complement; the outcome flags are
not quantum locations after their own measurements. -/
noncomputable def heldOp (E : Matrix OnHold OnHold ℂ) : Matrix Out Out ℂ :=
  ((1 : Matrix W W ℂ) ⊗ₖ withFlag p E).submatrix (layout p) (layout p)

theorem selected_held_commute (A : Matrix W W ℂ) (E : Matrix OnHold OnHold ℂ) :
    Commute (selectedOp p A) (heldOp p E) := by
  change selectedOp p A * heldOp p E = heldOp p E * selectedOp p A
  simp only [selectedOp, heldOp, lift, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

theorem selectedOp_mul (A B : Matrix W W ℂ) :
    selectedOp p (A * B) = selectedOp p A * selectedOp (R := R) p B :=
  lift_mul A B (layout p)

/-- At the exact serial tick, the untouched quantum factors carry the
same operator before or after rotating the selected word. -/
noncomputable def run (dir : FourierDirection) (w : I → (ZMod p)ˣ)
    (j : Tick I) (E : Matrix OnHold OnHold ℂ) : Matrix Out Out ℂ :=
  selectedOp p (RecoveryTargetFourierWait.after p dir w j) * heldOp p E *
    selectedOp p (RecoveryTargetFourierWait.before p dir w j)

theorem run_eq (dir : FourierDirection) (w : I → (ZMod p)ˣ)
    (j : Tick I) (E : Matrix OnHold OnHold ℂ) :
    run p dir w j E = selectedOp p (fourierLayer dir w) * heldOp p E := by
  unfold run
  rw [Matrix.mul_assoc, (selected_held_commute p _ E).eq.symm, ← Matrix.mul_assoc,
    ← selectedOp_mul, serial_split]

private def fiber (M : Out → ℂ) (v : Complement) : W → ℂ :=
  fun x => M ((layout p).symm (x, v))

private theorem branchSlice_eq_fiber (B : W → Matrix Out R ℂ) (ψ : R → ℂ)
    (t : FactoryOutputRecord R I p) :
    branchSlice p B ψ t = fiber p (B t.report *ᵥ ψ) (record p t) := by
  funext x
  simp only [branchSlice, fiber, row_eq]

private theorem rotated_fiber_scalar (A : Matrix W W ℂ) (E : Matrix OnHold OnHold ℂ)
    (M : Out → ℂ) (s : W → ℂ) (h : ∀ v : Complement, ∃ c : ℂ, fiber p M v = c • s)
    (v : Complement) :
    ∃ c : ℂ, fiber p ((selectedOp p A * heldOp p E) *ᵥ M) v = c • (A *ᵥ s) := by
  choose c hc using h
  let L := layout (I := I) (R := R) p
  let Q := withFlag p E
  have he : M = fun x => s (L x).1 * c (L x).2 := by
    funext x
    have hh := congrFun (hc (L x).2) (L x).1
    change M (L.symm (L x)) = c (L x).2 * s (L x).1 at hh
    rw [Equiv.symm_apply_apply, mul_comm] at hh
    exact hh
  refine ⟨(Q *ᵥ c) v, ?_⟩
  have hp : selectedOp p A * heldOp p E = (A ⊗ₖ Q).submatrix L L := by
    simp only [selectedOp, heldOp, lift, Matrix.submatrix_mul_equiv,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Q, L]
  rw [hp, he, Matrix.submatrix_mulVec_equiv]
  have hcomp : (fun x => s (L x).1 * c (L x).2) ∘ L.symm =
      fun x => s x.1 * c x.2 := by
    funext x
    simp
  rw [hcomp, Matrix.kronecker_mulVec_prod]
  funext x
  change (A *ᵥ s) (L (L.symm (x, v))).1 * (Q *ᵥ c) (L (L.symm (x, v))).2 =
    (Q *ᵥ c) v * (A *ᵥ s) x
  rw [L.apply_symm_apply, mul_comm]

variable [DecidableEq R]

/-- Arbitrary operations on the unrotated live complement at a physical
Fourier cut change only the coefficient of each output target slice. -/
theorem dit_held_scalar {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin (2 * d) ↪ I)
    (j : Tick I) (E : Matrix OnHold OnHold ℂ) (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    ∃ c : ℂ, branchSlice p (fun f => run p .forward (polynomialFourierWeights p α ha h₀) j E *
      RecoveryComplementaryFactory.cleanBranch (R := R) p α ha h₀ e f) ψ t =
        c • syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup := by
  let C := (zeroLabelCode α h₀ (2 * d)).toAddSubgroup
  rw [branchSlice_eq_fiber, ← Matrix.mulVec_mulVec, run_eq]
  have h (v : Complement) : ∃ c : ℂ,
      fiber p (RecoveryComplementaryFactory.cleanBranch (R := R) p α ha h₀ e t.report *ᵥ ψ)
        v = c • syndromeTarget C := by
    obtain ⟨c, hc⟩ := RecoveryComplementaryFactory.clean_selectedScalar p α ha h₀ e
      (by omega) ψ (withRecord p t.report v)
    rw [branchSlice_eq_fiber, record_withRecord] at hc
    exact ⟨c, hc⟩
  obtain ⟨c, hc⟩ := rotated_fiber_scalar p _ E _ _ h (record p t)
  refine ⟨c, ?_⟩
  rw [hc, fourierLayer_forward, ← labelZero_eq,
    polynomialFourier_zeroLabel_twiceDegree_eq_target α ha h₀ hm]

/-- The degree-d source gives the complementary phase target under the
same circuit, with no error on its selected word from a held operator. -/
theorem phase_held_scalar {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (j : Tick I) (E : Matrix OnHold OnHold ℂ) (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    ∃ c : ℂ, branchSlice p (fun f => run p .forward (polynomialFourierWeights p α ha h₀) j E *
      nativeFactoryBranch p R α ha h₀ e 0 f) ψ t =
        c • syndromeTarget (reedSolomon α (2 * d + 1)).toAddSubgroup := by
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  rw [branchSlice_eq_fiber, ← Matrix.mulVec_mulVec, run_eq]
  have h (v : Complement) : ∃ c : ℂ,
      fiber p (nativeFactoryBranch p R α ha h₀ e 0 t.report *ᵥ ψ)
        v = c • syndromeTarget C := by
    obtain ⟨c, hc⟩ := ideal_selectedScalar p α ha h₀ e hm ψ (withRecord p t.report v)
    change branchSlice p (nativeFactoryBranch p R α ha h₀ e 0) ψ
      (withRecord p t.report v) = _ at hc
    rw [branchSlice_eq_fiber, record_withRecord] at hc
    exact ⟨c, hc⟩
  obtain ⟨c, hc⟩ := rotated_fiber_scalar p _ E _ _ h (record p t)
  refine ⟨c, ?_⟩
  rw [hc, fourierLayer_forward, ← labelZero_eq,
    polynomialFourier_zeroLabel_eq_twiceDegree_target α ha h₀ hm]

open FactoryWireClock
open ElementaryReplacement (coordinates)

local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ

/-- All live nonselected locations after the readout, in the output layout. -/
inductive HeldWire (I : Type) [Fintype I] where
  | spare (i : I)
  | scratch (i : I)
  | record (w : FactorySelectionLifetime.Wire p I)

def HeldWire.wire : HeldWire p I → Wire p I
  | .spare i => .word 4 i
  | .scratch i => .scratch i
  | .record w => FactorySelectionCoverage.recordWire p w

/-- Exact, local matrix on the named factor of the unmeasured complement. -/
noncomputable def HeldWire.op (a : HeldWire p I) (K : DitOp) : Matrix OnHold OnHold ℂ :=
  match a with
  | .spare i =>
    (ManyBody.placeAt (X := fun _ : I => ZMod p) i K ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ
      (1 : Matrix Held Held ℂ)
  | .scratch i =>
    ((1 : Matrix W W ℂ) ⊗ₖ ManyBody.placeAt (X := fun _ : I => ZMod p) i K) ⊗ₖ
      (1 : Matrix Held Held ℂ)
  | .record w => (1 : Matrix (W × W) (W × W) ℂ) ⊗ₖ w.op p K

/-- A single disjoint wait at one appended Fourier tick. Its wire does
not change even if the operator is transported to its boundary cut. -/
inductive Wait (I : Type) [Fintype I] where
  | selected (s : RecoveryTargetFourierWait.Slot I)
  | held (j : Tick I) (w : HeldWire p I)

def Wait.tick : Wait p I → Tick I
  | .selected s => s.tick
  | .held j _ => j

def Wait.wire : Wait p I → Wire p I
  | .selected s => .word 0 s.coordinate
  | .held _ w => w.wire p

/-- The appended clock preserves the factory's live set: each onsite
Fourier allocates and measures nothing. The tick's own selected wire
is active, not a simultaneous quantum wait. -/
def IsWaitAt (xs : List (Schedule.Step I p)) (j : Tick I) (w : Wire p I) : Prop :=
  w ∈ live p xs ∧ w ≠ .word 0 (coordinates I)[j.val]

private theorem flag_retired {xs : List (Schedule.Step I p)}
    (z : FactoryWireCoverage.TerminalPrefix p xs) (i : I) :
    pairedFlag p i ∈ retired p xs := by
  apply (mem_retired p).mpr
  refine ⟨.flagReadout i, ?_, rfl⟩
  rw [z.split]
  apply List.mem_append_right
  change Schedule.Step.flagReadout (p := p) i ∈ (coordinates I).map Schedule.Step.flagReadout
  exact List.mem_map.mpr ⟨i, by simp [coordinates], rfl⟩

/-- Every valid physical wait is either an unrotated site or a
different selected site; retired flags have no wait descriptor. -/
theorem wait_at_tick {xs : List (Schedule.Step I p)} (z : FactoryWireCoverage.TerminalPrefix p xs)
    (j : Tick I) (w : Wire p I) (hw : IsWaitAt p xs j w) :
    ∃ a : Wait p I, a.tick p = j ∧ a.wire p = w := by
  have he := FactoryWireCoverage.terminalWire_address p w
  cases h : FactoryWireCoverage.terminalAddress p w with
  | inr i =>
    rw [h] at he
    exact (Finset.mem_sdiff.mp hw.1).2 (he ▸ flag_retired p z i) |>.elim
  | inl a =>
    rw [h] at he
    cases a with
    | selected i =>
      refine ⟨.selected ⟨j, i, ?_⟩, rfl, he⟩
      intro hi
      apply hw.2
      rw [← he]
      exact congrArg (Wire.word (p := p) 0) hi
    | spare i => exact ⟨.held j (.spare i), rfl, he⟩
    | scratch i => exact ⟨.held j (.scratch i), rfl, he⟩
    | record a =>
      refine ⟨.held j (.record a), rfl, ?_⟩
      cases a with
      | earlyRecord a => cases a <;> exact he
      | _ => exact he

/-- The actual selected-output slice for a physical wait in the
appended layer that supplies the dit-half recovery target. -/
noncomputable def ditBranch {d : ℕ}
    (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin (2 * d) ↪ I)
    (q : Wait p I) (K : DitOp) (ψ : R → ℂ) (t : FactoryOutputRecord R I p) : W → ℂ :=
  let w := polynomialFourierWeights p α ha h₀
  let B := RecoveryComplementaryFactory.cleanBranch (R := R) p α ha h₀ e
  match q with
  | .selected s => RecoveryTargetFourierWait.run p .forward w s K *ᵥ branchSlice p B ψ t
  | .held j a => branchSlice p (fun f => run p .forward w j (a.op (R := R) p K) * B f) ψ t

/-- Every live disjoint wire in the appended dit-target schedule has a
single-fault descriptor that works for all reference and raw outputs. -/
theorem dit_wait_complete {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin (2 * d) ↪ I)
    (j : Tick I) (w : Wire p I)
    (hw : IsWaitAt p ((RecoveryComplementaryFactory.nativeSegments p α ha h₀ e).steps p) j w)
    (K : DitOp) :
    ∃ q : Wait p I, q.tick p = j ∧ q.wire p = w ∧
      ∀ (ψ : R → ℂ) (t : FactoryOutputRecord R I p),
        SelectedSupport p (syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup)
          (ditBranch p α ha h₀ e q K ψ t) := by
  obtain ⟨q, hq, hw'⟩ :=
    wait_at_tick p (RecoveryComplementaryFactory.terminalPrefix p α ha h₀ e) j w hw
  refine ⟨q, hq, hw', fun ψ t => ?_⟩
  cases q with
  | selected s => exact RecoveryTargetFourierWait.dit_support p hm α ha h₀ e s K ψ t
  | held i a =>
    obtain ⟨c, hc⟩ := dit_held_scalar p hm α ha h₀ e i (a.op p K) ψ t
    rw [ditBranch, hc]
    exact SelectedSupport.clean p _ c

/-- At source degree `d` and length `3d + 1`, recompiling with the
complementary dimension leaves the whole phase factory clock unchanged. -/
theorem phase_clock_eq {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) :
    (RecoveryComplementaryFactory.nativeSegments p α ha h₀ e).steps p =
      Schedule.nativeSchedule p α ha h₀ e := by
  have hdim : Fintype.card I - d = 2 * d + 1 := by omega
  simp only [RecoveryComplementaryFactory.nativeSegments, hdim]
  rfl

/-- Exact phase-target output slice, with the degree-`d` native
resource factory and the actual physical wait in the Fourier schedule. -/
noncomputable def phaseBranch {d : ℕ}
    (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (q : Wait p I) (K : DitOp) (ψ : R → ℂ) (t : FactoryOutputRecord R I p) : W → ℂ :=
  let w := polynomialFourierWeights p α ha h₀
  match q with
  | .selected s => RecoveryTargetFourierWait.run p .forward w s K *ᵥ
      RecoveryVerifiedTarget.cleanSlice p α ha h₀ e ψ t
  | .held j a => branchSlice p (fun f => run p .forward w j (a.op (R := R) p K) *
      nativeFactoryBranch p R α ha h₀ e 0 f) ψ t

/-- Every live disjoint wire in the phase-target Fourier layer is
covered on the original phase clock, including the unmeasured
spectators. No fault is added to the clean incoming factory. -/
theorem phase_wait_complete {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (j : Tick I) (w : Wire p I)
    (hw : IsWaitAt p (Schedule.nativeSchedule p α ha h₀ e) j w) (K : DitOp) :
    ∃ q : Wait p I, q.tick p = j ∧ q.wire p = w ∧
      ∀ (ψ : R → ℂ) (t : FactoryOutputRecord R I p),
        SelectedSupport p (syndromeTarget (reedSolomon α (2 * d + 1)).toAddSubgroup)
          (phaseBranch p α ha h₀ e q K ψ t) := by
  rw [← phase_clock_eq p hm α ha h₀ e] at hw
  obtain ⟨q, hq, hw'⟩ :=
    wait_at_tick p (RecoveryComplementaryFactory.terminalPrefix p α ha h₀ e) j w hw
  refine ⟨q, hq, hw', fun ψ t => ?_⟩
  cases q with
  | selected s => exact RecoveryTargetFourierWait.phase_support p hm α ha h₀ e s K ψ t
  | held i a =>
    obtain ⟨c, hc⟩ := phase_held_scalar p hm α ha h₀ e i (a.op p K) ψ t
    rw [phaseBranch, hc]
    exact SelectedSupport.clean p _ c

end FTQCLean.AharonovBenOr.RecoveryTargetHeldFourier

end

end

/-!
## Joint target registers in an addressed recovery half

Only the unmarked copies are initialized by the recovery circuit.
The data, reference, and marked copies constitute a single input,
so the interface also applies to correlated native target factories.
-/

section

open Matrix Finset
open scoped Matrix

namespace FTQCLean.AharonovBenOr.RecoveryTargetPartition

open JointExtractionFault RecoveryResourceBoundary CompiledRecoveryAttachment
open RecoveryFaultLocations (Schedule)
open RepeatedExtraction (wordBasis)
open FTQCLean.CircuitGram FTQCLean.RecordedKraus

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "In" => JointExtractionFault.Input I p
local notation "Out" => JointExtractionFault.Output I p
local notation "Raw" => JointExtractionFault.Raw I p
local notation "Live" j:arg => ({k : I // k ∈ j} → W)
local notation "Rest" j:arg => ({k : I // k ∉ j} → W)
local notation "Payload" j:arg => (R × W) × Live j
local notation "Physical" => R × Out

/-- The partition preserves the physical names of both groups of copies. -/
def split (J : Finset I) : In ≃ (W × Live J) × Rest J :=
  wordBasis.trans ((Equiv.prodCongr (Equiv.refl W)
    (Equiv.piEquivPiSubtypeProd (fun j => j ∈ J) (fun _ => W))).trans
    (Equiv.prodAssoc W (Live J) (Rest J)).symm)

omit [Fintype I] [Fact p.Prime] in
theorem split_apply (J : Finset I) (x : In) :
    split J x = (((wordBasis x).1, fun j => (wordBasis x).2 j.val),
      fun j => (wordBasis x).2 j.val) := rfl

/-- The allocated part is independent of the marked quantum payload;
there is no independence requirement within the marked payload. -/
noncomputable def spectators (C : LinearCode (ZMod p) I) (J : Finset I) (t : Rest J) : ℂ :=
  ∏ k : {k : I // k ∉ J}, syndromeTarget C.toAddSubgroup (t k)

theorem spectators_dot (C : LinearCode (ZMod p) I) (J : Finset I) :
    (∑ t : Rest J, star (spectators C J t) * spectators C J t) = 1 := by
  classical
  calc
    _ = ∑ t : Rest J, ∏ k : {k : I // k ∉ J},
        star (syndromeTarget C.toAddSubgroup (t k)) * syndromeTarget C.toAddSubgroup (t k) := by
      simp only [spectators, star_prod, Finset.prod_mul_distrib]
    _ = ∏ _ : {k : I // k ∉ J}, ∑ w : W,
        star (syndromeTarget C.toAddSubgroup w) * syndromeTarget C.toAddSubgroup w :=
      (Fintype.prod_sum (κ := fun _ : {k : I // k ∉ J} => W)
        (fun _ w => star (syndromeTarget C.toAddSubgroup w) *
          syndromeTarget C.toAddSubgroup w)).symm
    _ = 1 := by simp only [syndromeTarget_normalized, Finset.prod_const_one]

/-- Install the marked bank and allocate precisely its complement. -/
noncomputable def load (C : LinearCode (ZMod p) I) (J : Finset I) :
    (Payload J → ℂ) →ₗ[ℂ] ((R × In) → ℂ) where
  toFun v y := v ((y.1, (split J y.2).1.1), (split J y.2).1.2) *
    spectators C J (split J y.2).2
  map_add' _ _ := funext fun _ => add_mul _ _ _
  map_smul' _ _ := funext fun _ => mul_assoc _ _ _

theorem load_dot_fiber (C : LinearCode (ZMod p) I) (J : Finset I)
    (v w : Payload J → ℂ) (r : R) :
    (∑ x : In, star (load C J v (r, x)) * load C J w (r, x)) =
      ∑ y : W × Live J, star (v ((r, y.1), y.2)) * w ((r, y.1), y.2) := by
  classical
  let e := (split (p := p) J).symm
  rw [← Equiv.sum_comp e, ← Equiv.sum_comp (Equiv.prodComm (Rest J) (W × Live J))]
  have h (f : Payload J → ℂ) (t : Rest J × (W × Live J)) :
      load C J f (r, e (t.2, t.1)) = spectators C J t.1 * f ((r, t.2.1), t.2.2) := by
    change f ((r, (split J (e (t.2, t.1))).1.1), (split J (e (t.2, t.1))).1.2) *
      spectators C J (split J (e (t.2, t.1))).2 = _
    rw [show split J (e (t.2, t.1)) = (t.2, t.1) from (split J).apply_symm_apply _]
    exact mul_comm _ _
  calc
    _ = ∑ t : Rest J × (W × Live J),
        star (spectators C J t.1 * v ((r, t.2.1), t.2.2)) *
          (spectators C J t.1 * w ((r, t.2.1), t.2.2)) := by
      apply Finset.sum_congr rfl
      intro t _
      change star (load C J v (r, e (t.2, t.1))) * load C J w (r, e (t.2, t.1)) = _
      rw [h v t, h w t]
    _ = _ := dot_fixedKet (spectators C J) (spectators_dot C J)
      (fun y : W × Live J => v ((r, y.1), y.2)) (fun y => w ((r, y.1), y.2))

/-- Complete the supplied marked-bank amplitude to the full bank.
The supplied bank can itself be an entangled superposition. -/
noncomputable def completeBank (C : LinearCode (ZMod p) I) (J : Finset I)
    (β : Live J → ℂ) (u : Raw) : ℂ :=
  β (fun j => u j.val) * spectators C J (fun j => u j.val)

theorem load_product (C : LinearCode (ZMod p) I) (J : Finset I)
    (β : Live J → ℂ) (v : R × W → ℂ) :
    load C J (fun y => v y.1 * β y.2) = loadTargets v (completeBank C J β) := by
  funext ⟨r, x⟩
  change (v (r, (wordBasis x).1) * β (fun j => (wordBasis x).2 j.val)) *
    spectators C J (fun j => (wordBasis x).2 j.val) =
    v (r, (wordBasis x).1) * (β (fun j => (wordBasis x).2 j.val) *
      spectators C J (fun j => (wordBasis x).2 j.val))
  exact mul_assoc _ _ _

/-- The actual compiled addressed half, with an arbitrary marked payload. -/
noncomputable def run (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : W) (J : Finset I) : (Payload J → ℂ) →ₗ[ℂ] (Physical → ℂ) where
  toFun v y := (halfMatrix p s C q b *ᵥ (fun x => load C J v (y.1, x))) y.2
  map_add' v w := by
    funext y
    have h : (fun x => load C J (v + w) (y.1, x)) =
        (fun x : In => load C J v (y.1, x)) + (fun x => load C J w (y.1, x)) := by
      rw [map_add]
      rfl
    change (halfMatrix p s C q b *ᵥ (fun x => load C J (v + w) (y.1, x))) y.2 =
      (halfMatrix p s C q b *ᵥ (fun x => load C J v (y.1, x))) y.2 +
        (halfMatrix p s C q b *ᵥ (fun x => load C J w (y.1, x))) y.2
    rw [h, Matrix.mulVec_add]
    rfl
  map_smul' a v := by
    funext y
    have h : (fun x => load C J (a • v) (y.1, x)) =
        a • (fun x : In => load C J v (y.1, x)) := by
      rw [map_smul]
      rfl
    change (halfMatrix p s C q b *ᵥ (fun x => load C J (a • v) (y.1, x))) y.2 =
      a * (halfMatrix p s C q b *ᵥ (fun x => load C J v (y.1, x))) y.2
    rw [h, Matrix.mulVec_smul]
    rfl

theorem run_product (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : W) (J : Finset I) (β : Live J → ℂ) (v : R × W → ℂ) :
    run s C q b J (fun y => v y.1 * β y.2) =
      loadedHalf s C q b 1 1 (completeBank C J β) v := by
  funext ⟨r, y⟩
  change (halfMatrix p s C q b *ᵥ
    (fun z => load C J (fun x => v x.1 * β x.2) (r, z))) y = _
  rw [load_product]
  simp only [loadedHalf, mul_one]
  rfl

variable [Fintype R]

/-- The arbitrary joint payload is faithfully embedded before the new
raw records are selected. -/
theorem run_dot (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : W) (J : Finset I) (v w : Payload J → ℂ) :
    star (run s C q b J v) ⬝ᵥ run s C q b J w = star v ⬝ᵥ w := by
  let e : R × (W × Live J) ≃ Payload J := (Equiv.prodAssoc R W (Live J)).symm
  let A : Matrix Out In ℂ := halfMatrix p s C q b
  let a (r : R) (x : In) := load C J v (r, x)
  let a' (r : R) (x : In) := load C J w (r, x)
  calc
    _ = ∑ r : R, ∑ y : Out, star ((A *ᵥ a r) y) * (A *ᵥ a' r) y :=
      Fintype.sum_prod_type (fun y : Physical => star ((A *ᵥ a y.1) y.2) * (A *ᵥ a' y.1) y.2)
    _ = ∑ r : R, ∑ z : W × Live J, star (v ((r, z.1), z.2)) * w ((r, z.1), z.2) := by
      apply Finset.sum_congr rfl
      intro r _
      exact (dot_isometry_mulVec (halfMatrix_gram p s C q b) (a r) (a' r)).trans
        (load_dot_fiber C J v w r)
    _ = ∑ z : R × (W × Live J), star (v (e z)) * w (e z) :=
      (Fintype.sum_prod_type (fun z : R × (W × Live J) => star (v (e z)) * w (e z))).symm
    _ = _ := e.sum_comp (fun z => star (v z) * w z)

variable [DecidableEq R]

/-- Basis matrix of the exact joint-input linear map. -/
noncomputable abbrev toMatrix (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : W) (J : Finset I) : Matrix Physical (Payload J) ℂ :=
  LinearMap.toMatrix' (run (R := R) s C q b J)

theorem toMatrix_gram (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : W) (J : Finset I) :
    (toMatrix (R := R) s C q b J)ᴴ * toMatrix (R := R) s C q b J = 1 := by
  classical
  let M : Matrix Physical (Payload J) ℂ := toMatrix s C q b J
  ext a a'
  change (∑ y : Physical, star (M y a) * M y a') = _
  let va : Payload J → ℂ := Pi.single a 1
  let vb : Payload J → ℂ := Pi.single a' 1
  have h' : (∑ y : Physical, star (M y a) * M y a') = ∑ x : Payload J, star (va x) * vb x :=
    run_dot s C q b J va vb
  rw [h']
  have h (x : Payload J) : star (va x) * vb x =
      if x = a then if a = a' then (1 : ℂ) else 0 else 0 := by
    by_cases hx : x = a
    · subst x
      simp [va, vb, Pi.single_apply, eq_comm (a := a) (b := a')]
    · simp [va, vb, Pi.single_apply, hx]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_apply]

/-- Read precisely the new raw bank after applying the isometry. -/
noncomputable abbrev instrument (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : W) (J : Finset I) : KrausFamily (Payload J) Physical :=
  readAfter (KrausFamily.single (toMatrix s C q b J)) (fun y => PrivateReports.readRaw y.2)

theorem instrument_isTP (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : W) (J : Finset I) : (instrument (R := R) s C q b J).IsTP := by
  apply readAfter_isTP
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
  exact toMatrix_gram s C q b J

variable {A F : Type} [Fintype A] [DecidableEq F]

/-- Append the addressed correction while retaining the source alternative. -/
noncomputable abbrev append (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : W) (J : Finset I) (K : KrausFamily A (Payload J)) (report₀ : K.Index → F) :
    KrausFamily A Physical :=
  onOutcome K report₀ (fun _ => instrument s C q b J)

omit [DecidableEq F] in
/-- The exact unnormalized matrix entry keeps the source alternative
and projects only the new raw report. -/
theorem append_branch_entry (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : W) (J : Finset I) (K : KrausFamily A (Payload J)) (report₀ : K.Index → F)
    (ρ : Matrix A A ℂ) (i : K.Index) (f : Raw) (y y' : Physical) :
    branch (append s C q b J K report₀) ρ ⟨i, ⟨(), f⟩⟩ y y' =
      if PrivateReports.readRaw y.2 = f ∧ PrivateReports.readRaw y'.2 = f then
        (toMatrix s C q b J * branch K ρ i *
          (toMatrix s C q b J)ᴴ : Matrix Physical Physical ℂ) y y'
      else 0 := by
  have h := bind_branch K (fun _ => instrument s C q b J) ρ i ⟨(), f⟩
  let V : KrausFamily (Payload J) Physical := KrausFamily.single (toMatrix s C q b J)
  have h' := bind_branch V (fun _ => flagRead (fun y : Physical =>
    PrivateReports.readRaw y.2)) (branch K ρ i) () f
  refine (congrFun (congrFun (h.trans h') y) y').trans ?_
  exact flagRead_entry _ _ f y y'

omit [Fintype A] in
/-- Marginalizing the new result preserves the full effect of the old
report, even for a source instrument that is not trace preserving. -/
theorem append_reportEffect (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : W) (J : Finset I) (K : KrausFamily A (Payload J)) (report₀ : K.Index → F) (f : F) :
    reportEffect (append s C q b J K report₀) (fun i => report₀ i.1) f =
      reportEffect K report₀ f :=
  onOutcome_reportEffect_of_isTP K report₀ _ f (instrument_isTP s C q b J)

end FTQCLean.AharonovBenOr.RecoveryTargetPartition

end
