/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.DecodedEffect
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.RecoveryComplementaryActiveCoverage

/-!
# An active replacement at the original selection gate

The prefix contains a clean allocated bank and scratch. After the
inserted fault, the suffix is the literal addressed swap program on
the actual, possibly nonbinary, flags.
-/

open Matrix Finset
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.FactorySelectionInstrument

open PreparedFactory FactoryDecodedInstrument FactoryInstrumentBoundary
open RecoveryComplementarySelectionWait (activeCut selection_gate_support)
open FactorySelectionCoverage (SelectionTick gates)
open FTQCLean.AddressedFaultSupport (eval eval_unitary)
open FTQCLean.CircuitGram FTQCLean.RecordedKraus

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "TRef" => TailReference R I p
local notation "Work" => TailOutput R I p
local notation "Grid" => ElementarySwap.Basis I p
local notation "Sys" => fun _ : ElementarySwap.Site I => ZMod p
local notation "Bank" => PairedReplacement.Bank I p
local notation "Live" => PairedReplacement.Live TRef I p
local notation "Input" => PairedReplacement.Input TRef I p
local notation "Output" => PairedReplacement.Output TRef I p
local notation "Rest" => PairedReplacement.Spectator TRef I p

local instance : Fintype TRef := inferInstance
local instance : Fintype Live := inferInstance
local instance : Fintype Bank := inferInstance
local instance : Fintype Input := inferInstance
local instance : Fintype Output := inferInstance
local instance : Fintype Work := inferInstance
local instance : Fintype Rest := inferInstance
local instance : DecidableEq TRef := inferInstance
local instance : DecidableEq Live := inferInstance
local instance : DecidableEq Bank := inferInstance
local instance : DecidableEq Input := inferInstance
local instance : DecidableEq Output := inferInstance
local instance : DecidableEq Work := FinalFactoryFault.finalDecEqWork p
local instance : DecidableEq Rest := FinalFactoryFault.finalDecEqRest p

omit [Fintype R] in
theorem work_conjTranspose (M : Matrix Grid Grid ℂ) :
    (FinalFactoryFault.workOp (R := TRef) p M)ᴴ = FinalFactoryFault.workOp p Mᴴ := by
  simp only [FinalFactoryFault.workOp, FactoryProbes.lift_conjTranspose,
    Matrix.conjTranspose_submatrix]

/-- The actual grid embedding carries whole Kraus effects, not only
placed square unitaries. -/
noncomputable def workHom : Matrix Grid Grid ℂ →+* Matrix Work Work ℂ where
  toFun := FinalFactoryFault.workOp p
  map_zero' := by
    ext x y
    rw [FinalFactoryFault.workOp_apply]
    simp
  map_one' := by
    rw [FinalFactoryFault.workOp, Matrix.submatrix_one_equiv, FactoryProbes.lift_one]
  map_add' _ _ := by
    ext x y
    simp only [FinalFactoryFault.workOp_apply, Matrix.add_apply, add_mul]
  map_mul' := FinalFactoryFault.workOp_mul p

private noncomputable abbrev gridBefore (j : SelectionTick (I := I) p) : Matrix Grid Grid ℂ :=
  eval ((gates (I := I) p).take j.val)

private noncomputable abbrev gridAfter (j : SelectionTick (I := I) p) : Matrix Grid Grid ℂ :=
  eval ((gates (I := I) p).drop (j.val + 1))

/-- Before and after use the exact list split at the original active
position, even if neighboring gates carry identical labels. -/
noncomputable abbrev gridProgram (j : SelectionTick (I := I) p)
    (fault : KrausFamily Grid Grid) : KrausFamily Grid Grid :=
  ⟨fault.Index, fun i => gridAfter p j * fault.op i * gridBefore p j⟩

omit [Fintype R] [DecidableEq R] in
theorem gridProgram_isTP (j : SelectionTick (I := I) p) {fault : KrausFamily Grid Grid}
    (hF : fault.IsTP) : (gridProgram p j fault).IsTP := by
  have ha : (gridAfter p j)ᴴ * gridAfter p j = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (eval_unitary _)
  have hb : (gridBefore p j)ᴴ * gridBefore p j = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (eval_unitary _)
  let L : fault.Index → Matrix Grid Grid ℂ := fun i => gridAfter p j * fault.op i
  have hL : (replaceOps fault L).IsTP :=
    replaceOps_isTP fault L (fun i => by
      change (gridAfter p j * fault.op i)ᴴ * (gridAfter p j * fault.op i) = _
      rw [gram_mul, ha, mul_one]) hF
  change (afterMatrix (replaceOps fault L) (gridBefore p j)).IsTP
  exact afterMatrix_isTP hL hb

/-- Clean copy and predicate stages, and actual scratch attachment,
ending before the first active selection gate. -/
noncomputable abbrev beforeGrid (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) : Matrix Work R ℂ :=
  (Matrix.basisInclusion (ElementaryReplacement.appendScratch p) *
    PairedReplacement.prepare p TRef (zeroLabelCode α h₀ d)
      (reedSolomon α (Fintype.card I - d))) *
      (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id

theorem beforeGrid_isometry (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) :
    (beforeGrid (R := R) p α ha h₀ e)ᴴ * beforeGrid (R := R) p α ha h₀ e = 1 := by
  dsimp only [beforeGrid]
  apply isometry_mul
  · apply isometry_mul
    · exact Matrix.basisInclusion_isIsometry _
    · rw [PairedReplacement.prepare_eq]
      exact Matrix.basisInclusion_isIsometry _
  rw [gram_reindex_rows]
  exact beforeTail_isometry p α ha h₀ d (attachHead_zero_isometry p α ha h₀ e)

/-- Only the gate at the fixed original position is replaced. Every
alternative uses the physical unmeasured output, including scratch. -/
noncomputable abbrev selectionPrefix (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (j : SelectionTick (I := I) p)
    (fault : KrausFamily Grid Grid) : KrausFamily R Work :=
  afterMatrix (placeFamily (workHom p) (gridProgram p j fault)) (beforeGrid p α ha h₀ e)

theorem selectionPrefix_isTP (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (j : SelectionTick (I := I) p)
    {fault : KrausFamily Grid Grid} (hF : fault.IsTP) :
    (selectionPrefix (R := R) p α ha h₀ e j fault).IsTP :=
  afterMatrix_isTP (placeFamily_isTP _ (fun M => (work_conjTranspose (R := R) p M).symm)
    (gridProgram_isTP p j hF)) (beforeGrid_isometry p α ha h₀ e)

/-- The report projector is the original projector after the entire
literal faulty schedule, not a projector optimized for clean flags. -/
theorem selectionPrefix_branch (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (j : SelectionTick (I := I) p)
    (fault : KrausFamily Grid Grid) (i : fault.Index)
    (hK : fault.op i ∈ ManyBody.supportedOperators Sys (gates (I := I) p)[j.val].ports)
    (f : W) :
    FinalFactoryFault.projectReport (R := TRef) p f * (selectionPrefix p α ha h₀ e j fault).op i =
      FinalFactoryFault.branch p (zeroLabelCode α h₀ d) (reedSolomon α (Fintype.card I - d))
        (.swap (activeCut p j (fault.op i) hK)) f *
          (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id := by
  rw [FinalFactoryFault.branch_swap_eq_program, FinalFactoryFault.swapBranchWithProgram]
  let Q := FinalFactoryFault.projectReport (R := TRef) p f
  let V := FinalFactoryFault.workOp (R := TRef) p ((gridProgram p j fault).op i)
  let A : Matrix Work Output ℂ := Matrix.basisInclusion (ElementaryReplacement.appendScratch p)
  let B : Matrix Output Input ℂ := PairedReplacement.prepare p TRef (zeroLabelCode α h₀ d)
    (reedSolomon α (Fintype.card I - d))
  let H : Matrix Input R ℂ := (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id
  change Q * (V * ((A * B) * H)) = (Q * (V * (A * B))) * H
  simp only [Matrix.mul_assoc]

theorem slice_support (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (hk : d < Fintype.card I) (j : SelectionTick (I := I) p)
    (fault : KrausFamily Grid Grid)
    (hF : ∀ i, fault.op i ∈ ManyBody.supportedOperators Sys (gates (I := I) p)[j.val].ports) :
    let T := terminal p (selectionPrefix (R := R) p α ha h₀ e j fault)
    ∀ i a r, SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
      (fun x => T.op i (x, r) a) := by
  dsimp only
  apply terminal_slice_support p α h₀ d
  intro i ψ b
  rw [funext fun f => selectionPrefix_branch p α ha h₀ e j fault i (hF i) f]
  exact (selection_gate_support p α ha h₀ e hk j (fault.op i) (hF i)).2 ψ b

/-- A complete local replacement at an actual selection gate yields a
complete decoded instrument. No renormalization on success appears. -/
theorem decoded_isTP (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d) (e : Fin d ↪ I)
    (j : SelectionTick (I := I) p) {fault : KrausFamily Grid Grid}
    (hF : fault.IsTP)
    (hloc : ∀ i, fault.op i ∈ ManyBody.supportedOperators Sys (gates (I := I) p)[j.val].ports) :
    let T := terminal p (selectionPrefix (R := R) p α ha h₀ e j fault)
    (decode p α ha h₀ d T).IsTP :=
  (terminal_decoded_isTP_iff p α ha h₀ hm hd _
    (slice_support p α ha h₀ e (by omega) j fault hloc)).mpr
      (selectionPrefix_isTP p α ha h₀ e j hF)

/-- The probability of each report comes from the actual faulty gate
schedule and is unchanged by the ideal label decoder. -/
theorem report_trace (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d) (e : Fin d ↪ I)
    (j : SelectionTick (I := I) p) (fault : KrausFamily Grid Grid)
    (hloc : ∀ i, fault.op i ∈ ManyBody.supportedOperators Sys (gates (I := I) p)[j.val].ports)
    (ρ : Matrix R R ℂ) (f : W) :
    let K := selectionPrefix p α ha h₀ e j fault
    let T := terminal p K
    (outcome (decode p α ha h₀ d T) (report p K) ρ f).trace =
      (outcome T (report p K) ρ f).trace :=
  decode_outcome_trace p α ha h₀ hm hd _ _ ρ f fun i _ =>
    slice_support p α ha h₀ e (by omega) j fault hloc i

/-- The selected word decodes to zero for each true report, with
unconditioned quantum syndrome and reference outputs. -/
theorem outcome_zero (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d) (e : Fin d ↪ I)
    (j : SelectionTick (I := I) p) (fault : KrausFamily Grid Grid)
    (hloc : ∀ i, fault.op i ∈ ManyBody.supportedOperators Sys (gates (I := I) p)[j.val].ports)
    (ρ : Matrix R R ℂ) (f : W) :
    let K := selectionPrefix p α ha h₀ e j fault
    let D := decode p α ha h₀ d (terminal p K)
    outcome D (report p K) ρ f =
      Matrix.single 0 0 (1 : ℂ) ⊗ₖ outcome (restrictLabel D 0) (report p K) ρ f := by
  apply FactoryDecodedInstrument.outcome_zero p α ha h₀ hm hd
  exact fun i _ => slice_support p α ha h₀ e (by omega) j fault hloc i

end FTQCLean.AharonovBenOr.FactorySelectionInstrument
