/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.CleanNormalization
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.DecodedInstrument

/-!
# The honest native terminal instrument is normalized

Both its reported flag law and the joint selected-word/reference state
come from the original schedule. At either covered terminal port an
arbitrary local trace-preserving Kraus family may replace the idle or
precede flag readout. No accepted-record renormalization is used.
-/

open Matrix Finset
open scoped Matrix ComplexOrder

namespace FTQCLean.AharonovBenOr.FactoryDecodedInstrument

open PreparedFactory FactoryTerminalClock FactoryInstrumentBoundary
open FTQCLean.CircuitGram FTQCLean.RecordedKraus

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "D" => ZMod p
local notation "TRef" => TailReference R I p
local notation "Work" => TailOutput R I p

local instance : Fintype TRef := inferInstance
local instance : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype (PairedReplacement.Output (TailReference R I p) I p) := inferInstance
local instance : Fintype Work := inferInstance

local instance : DecidableEq TRef := inferInstance
local instance : DecidableEq (PairedReplacement.Live TRef I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Bank I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Output TRef I p) := inferInstance
local instance : DecidableEq Work := FinalFactoryFault.finalDecEqWork p

/-- Each physical prefix is the clean native isometry followed by the
addressed local fault. This proof includes nonunitary Kraus alternatives. -/
theorem terminalFaultPrefix_isTP (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (q : Tick I)
    {fault : KrausFamily D D} (hF : fault.IsTP) :
    (terminalFaultPrefix (R := R) p α ha h₀ e q fault).IsTP := by
  let A := RecoveryComplementaryFactory.cleanBeforeReadout (R := R) p α ha h₀ e
  have hA : Aᴴ * A = 1 := cleanBeforeReadout_isometry p α ha h₀ e
  cases q with
  | selectedIdle j =>
    change (afterMatrix (placeFamily (portRingHom (R := R) p
      ((ElementaryReplacement.coordinates I)[j.val], some .data)) fault) A).IsTP
    exact afterMatrix_isTP (portFamily_isTP p _ hF) hA
  | flagReadout j =>
    change (afterMatrix (placeFamily (portRingHom (R := R) p
      ((ElementaryReplacement.coordinates I)[j.val], some .reject)) fault) A).IsTP
    exact afterMatrix_isTP (portFamily_isTP p _ hF) hA

/-- The measured physical factory is trace preserving when viewed
without conditioning on a report. -/
theorem terminalFault_isTP (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (q : Tick I)
    {fault : KrausFamily D D} (hF : fault.IsTP) :
    (terminal p (terminalFaultPrefix (R := R) p α ha h₀ e q fault)).IsTP :=
  terminal_isTP p _ (terminalFaultPrefix_isTP p α ha h₀ e q hF)

/-- The total Born mass of the honest reports equals the input mass. -/
theorem terminalFault_sum_trace (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (q : Tick I)
    {fault : KrausFamily D D} (hF : fault.IsTP) (ρ : Matrix R R ℂ) :
    let K := terminalFaultPrefix p α ha h₀ e q fault
    ∑ f, (outcome (terminal p K) (report p K) ρ f).trace = ρ.trace :=
  terminal_sum_trace p _ (terminalFaultPrefix_isTP p α ha h₀ e q hF) ρ

/-- Any law of physical Kraus alternatives at this fixed port produces
positive report branches for positive input operators. -/
theorem terminalFault_outcome_posSemidef (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (q : Tick I)
    (fault : KrausFamily D D) {ρ : Matrix R R ℂ} (hρ : ρ.PosSemidef) (f : W) :
    let K := terminalFaultPrefix p α ha h₀ e q fault
    (outcome (terminal p K) (report p K) ρ f).PosSemidef :=
  outcome_posSemidef _ _ hρ f

/-- The probability law of the genuinely recorded word is normalized.
No promise about accepted flags is made: the sum includes the rejected
records and their actual resident fallback outputs. -/
theorem terminalFault_born_normalized (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (q : Tick I)
    {fault : KrausFamily D D} (hF : fault.IsTP) {ρ : Matrix R R ℂ}
    (hρ : ρ.PosSemidef) (hρ₁ : ρ.trace.re = 1) :
    let K := terminalFaultPrefix p α ha h₀ e q fault
    let mass := fun f => (outcome (terminal p K) (report p K) ρ f).trace.re
    (∀ f, 0 ≤ mass f) ∧ ∑ f, mass f = 1 := by
  constructor
  · intro f
    exact (terminalFault_outcome_posSemidef p α ha h₀ e q fault hρ f).trace_nonneg.1
  · rw [← Complex.re_sum, terminalFault_sum_trace p α ha h₀ e q hF ρ]
    exact hρ₁

end FTQCLean.AharonovBenOr.FactoryDecodedInstrument
