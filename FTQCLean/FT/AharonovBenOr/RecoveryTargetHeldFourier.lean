/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.RecoveryTargetFourierWait

/-!
# Held quantum registers during the target Fourier layer

Separate the selected word from the actual output complement. After
the flag readout, this complement contains already recorded flags as
well as live registers, so a held fault is restricted to the live
factor. The one-fault statement is about full unnormalized branches;
no trace or normalization is used to commute the physical wait.
-/

open Matrix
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
  have hcomp : (fun x => s (L x).1 * c (L x).2) ∘ L.symm = Matrix.vecKronecker s c := by
    funext x
    simp [Matrix.vecKronecker]
  rw [hcomp, Matrix.kronecker_mulVec_vecKronecker]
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
