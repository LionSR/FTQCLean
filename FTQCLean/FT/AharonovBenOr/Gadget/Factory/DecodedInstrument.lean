/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.FixedQuantumOutput
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.InstrumentBoundary
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.RecoveryComplementaryFactory

/-!
# Mixed-state logical output of the polynomial zero target

Apply the existing ideal syndrome correction and logical adjoint on the
selected word. Neither the premeasurement reference nor the two coherent
syndrome words are treated as classical outcomes. The source theorem is
conditional on the actual instrument's Kraus columns having the one-site
span proved at fixed hardware records.
-/

open Finset Matrix
open scoped Matrix Kronecker

namespace FTQCLean.AharonovBenOr.FactoryDecodedInstrument

open PreparedFactory FactoryOutputRecovery FTQCLean.RecordedKraus

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "L" => ZMod p
local notation "P" => R × (W × W)
local notation "Work" => TailOutput R I p

local instance : Fintype (TailReference R I p) := inferInstance
local instance : Fintype (PairedReplacement.Live (TailReference R I p) I p) := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype (PairedReplacement.Output (TailReference R I p) I p) := inferInstance
local instance : Fintype Work := inferInstance

/-- Apply correction and the label adjoint to every column of the
same physical Kraus operator, leaving its original index intact. -/
noncomputable abbrev decode (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (d : ℕ) (K : KrausFamily R (W × R)) : KrausFamily R (L × P) :=
  ⟨K.Index, fun k => Matrix.of fun b a =>
    decodedSlice p α ha h₀ d (fun x => K.op k (x, b.2.1) a) b.2.2.1 b.2.2.2 b.1⟩

omit [Fintype R] [DecidableEq R] in
theorem decode_off_zero (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d) (K : KrausFamily R (W × R))
    (k : K.Index) (a : R) (r : R)
    (hs : SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
      (fun x => K.op k (x, r) a)) (l : L) (hl : l ≠ 0) (z y : W) :
    (decode p α ha h₀ d K).op k (l, (r, (z, y))) a = 0 := by
  obtain ⟨junk, hj⟩ := decoded_records p α ha h₀ hm hd
    (fun _ : Unit => fun x => K.op k (x, r) a) (fun _ => hs)
  change decodedSlice p α ha h₀ d (fun x => K.op k (x, r) a) z y l = 0
  rw [hj () z y]
  exact ite_eq_right hl

variable {F : Type} [DecidableEq F]

omit [DecidableEq R] in
/-- The corrected logical label factors from each outcome for every
operator on the original reference, not just a pure input or a classical
mixture of reference-basis states. -/
theorem outcome_zero (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d) (K : KrausFamily R (W × R))
    (rpt : K.Index → F) (ρ : Matrix R R ℂ) (f : F)
    (hs : ∀ k, rpt k = f → ∀ a r, SelectedSupport p
      (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup) (fun x => K.op k (x, r) a)) :
    outcome (decode p α ha h₀ d K) rpt ρ f =
      (Matrix.single 0 0 (1 : ℂ)) ⊗ₖ
        outcome (restrictLabel (decode p α ha h₀ d K) 0) rpt ρ f := by
  apply fixedLabel_outcome
  rintro k hk ⟨l, r, z, y⟩ a hl
  exact decode_off_zero p α ha h₀ hm hd K k a r (hs k hk a r) l hl z y

/-- Convert the native branch support statement to an assertion about
each individual column of the actual measured instrument. The
discarded workspace remains part of its hidden Kraus index. -/
theorem terminal_slice_support (α : W) (h₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (K : KrausFamily R Work)
    (hs : ∀ (k : K.Index) (ψ : R → ℂ) (t : FactoryOutputRecord R I p),
      SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
        (branchSlice p (fun b =>
          FinalFactoryFault.projectReport (R := TailReference R I p) p b * K.op k) ψ t)) :
    ∀ (i : (FactoryInstrumentBoundary.terminal p K).Index) a r,
      SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
        (fun x => (FactoryInstrumentBoundary.terminal p K).op i (x, r) a) := by
  intro i a r
  change (Σ _ : Σ _ : K.Index, W, FactoryInstrumentBoundary.Junk I p) at i
  rcases i with ⟨⟨k, b⟩, j⟩
  have h := hs k (Pi.single a 1) (FactoryInstrumentBoundary.sliceRecord p b r j)
  unfold branchSlice at h
  simp only [Matrix.mulVec_single_one, Matrix.col_apply] at h
  convert h using 1
  funext x
  exact FactoryInstrumentBoundary.terminal_entry p K k b j x r a

/-- The explicit terminal instrument uses exactly the original selected
amplitude support predicate. The hypothesis is per physical alternative,
and includes impossible raw outcomes (their amplitudes vanish). -/
theorem terminal_zero (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (K : KrausFamily R Work) (ρ : Matrix R R ℂ) (f : W)
    (hs : ∀ (k : K.Index) (ψ : R → ℂ) (t : FactoryOutputRecord R I p),
      SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
        (branchSlice p (fun b =>
          FinalFactoryFault.projectReport (R := TailReference R I p) p b * K.op k) ψ t)) :
    let T := FactoryInstrumentBoundary.terminal p K
    let result := decode p α ha h₀ d T
    let rpt := FactoryInstrumentBoundary.report p K
    outcome result rpt ρ f =
      (Matrix.single 0 0 (1 : ℂ)) ⊗ₖ outcome (restrictLabel result 0) rpt ρ f := by
  dsimp only
  apply outcome_zero p α ha h₀ hm hd
  exact fun i _ => terminal_slice_support p α h₀ d K hs i

section TerminalFault

open FactoryTerminalClock
open RecoveryComplementaryFactory (cleanBeforeReadout terminalBranch terminal_support)
open FactoryInstrumentBoundary (terminal report)

local notation "Project" => FinalFactoryFault.projectReport (R := TailReference R I p) p

/-- The active location is fixed once for the whole Kraus family, prior
to observing any outcome. Only the operator at its actual port varies. -/
noncomputable abbrev terminalFaultPrefix (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (q : Tick I)
    (fault : KrausFamily L L) : KrausFamily R Work :=
  ⟨fault.Index, fun j =>
    let A := cleanBeforeReadout (R := R) p α ha h₀ e
    match q with
    | .selectedIdle z =>
      portOp p ((ElementaryReplacement.coordinates I)[z.val], some .data) (fault.op j) * A
    | .flagReadout z =>
      portOp p ((ElementaryReplacement.coordinates I)[z.val], some .reject) (fault.op j) * A⟩

/-- Coalescing the honest scheduled readout projectors reproduces the
old terminal-cut branch exactly, with no change to the classical rule. -/
theorem terminalFaultPrefix_eq (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (q : Tick I)
    (fault : KrausFamily L L) (j : (terminalFaultPrefix (R := R) p α ha h₀ e q fault).Index)
    (f : W) :
    Project f * (terminalFaultPrefix p α ha h₀ e q fault).op j =
      terminalBranch (R := R) p α ha h₀ e q (fault.op j) f := by
  cases q with
  | selectedIdle z =>
    simp only [terminalBranch, FactoryNativeRecovery.terminalColumns,
      readPart_complete, Matrix.mul_assoc]
  | flagReadout z =>
    simp only [terminalBranch, FactoryNativeRecovery.readout_columns,
      Matrix.mul_assoc]

/-- A local Kraus replacement at the addressed selected idle or actual
flag readout has the same fixed logical output for each honest report,
even for a mixed or coherent input reference. The equation is about
unnormalized outcomes, with no prefix completeness assertion. -/
theorem terminalFault_zero (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e : Fin d ↪ I) (q : Tick I) (fault : KrausFamily L L) (ρ : Matrix R R ℂ) (f : W) :
    let K := terminalFaultPrefix (R := R) p α ha h₀ e q fault
    let result := decode p α ha h₀ d (terminal p K)
    outcome result (report p K) ρ f =
      (Matrix.single 0 0 (1 : ℂ)) ⊗ₖ outcome (restrictLabel result 0) (report p K) ρ f := by
  apply terminal_zero p α ha h₀ hm hd
  intro j ψ t
  have h (f : W) := terminalFaultPrefix_eq (R := R) p α ha h₀ e q fault j f
  rw [funext h]
  exact terminal_support p α ha h₀ e (by omega) q (fault.op j) ψ t

end TerminalFault
end FTQCLean.AharonovBenOr.FactoryDecodedInstrument
