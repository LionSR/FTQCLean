/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.ProjectiveRecord
import FTQCLean.Circuit.FixedQuantumOutput
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.ComplementaryFactory

/-!
# The decoded output of the factory

The recorded instrument at the output of the zero factory, its normalization, its decoder, and the
first part of the complementary factory.
-/

section

open Finset Matrix

/-!
## Native polynomial factory: terminal recorded instrument

Read the actual flag word; then trace out the laboratory work registers.
The input reference and selected block stay jointly quantum. Trace
preservation of the entire factory still needs the physical prefix to be
trace preserving. This boundary does not assume such a prefix exists for
an arbitrary list of already sliced replacement matrices.
-/

section

open scoped Matrix ComplexOrder

namespace FTQCLean.AharonovBenOr.FactoryInstrumentBoundary

open PreparedFactory FTQCLean.RecordedKraus

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "Work" => TailOutput R I p

/-- Quantum workspace actually discarded after flag readout. The external
reference, unlike the prefix probe and pre-bank, does not occur here. -/
abbrev Junk (I : Type) [Fintype I] (p : ℕ) [Fact p.Prime] :=
  ((I → ZMod p) × PreBank I p) ×
    (((I → ZMod p) × PairedReplacement.Probe I p) × (PairedReplacement.Bank I p × (I → ZMod p)))

local notation "J" => Junk I p

local instance : Fintype (TailReference R I p) := inferInstance
local instance : Fintype (PairedReplacement.Live (TailReference R I p) I p) := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype (PairedReplacement.Output (TailReference R I p) I p) := inferInstance
local instance : Fintype Work := inferInstance
local instance : DecidableEq (PairedReplacement.Probe I p) := inferInstance
local instance : DecidableEq (PreBank I p) := inferInstance
local instance : DecidableEq (TailReference R I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Live (TailReference R I p) I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Bank I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Output (TailReference R I p) I p) := inferInstance
local instance : DecidableEq Work := inferInstance
local instance : Fintype J := inferInstance
local instance : DecidableEq J := inferInstance

/-- A permutation of all the native output wires, not a measurement or
a partial trace. The selected word and external reference come first. -/
def layout : ((W × R) × J) ≃ Work where
  toFun t := selectedOutputRow p ((t.1.2, t.2.1.1), t.2.1.2)
    t.2.2.1.1 t.2.2.1.2 t.2.2.2.1 t.2.2.2.2 t.1.1
  invFun t := ((t.1.1.1.1.2, t.1.1.1.1.1.1.1),
    ((t.1.1.1.1.1.1.2, t.1.1.1.1.1.2), ((t.1.1.1.2, t.1.1.2), (t.1.2, t.2))))
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq I] [Fintype R] [DecidableEq R] in
/-- Exact conversion to the existing unnormalized amplitude record. -/
def sliceRecord (f : W) (r : R) (j : J) : FactoryOutputRecord R I p :=
  ⟨f, ((r, j.1.1), j.1.2), j.2.1.1, j.2.1.2, j.2.2.1, j.2.2.2⟩

/-- Read precisely the bank contents used by the original factory. -/
def nativeFlag (t : Work) : W :=
  PairedReplacement.flags p t.1.2

omit [Fintype R] in
theorem projector_eq (f : W) :
    (flagRead (nativeFlag (R := R) p)).op f =
      FinalFactoryFault.projectReport (R := TailReference R I p) p f := rfl

/-- Compose genuine flag readout, reindexing, and the work trace in
chronological order. A hidden index retains both the physical alternative
and the discarded workspace; the output remains the joint selected/reference. -/
def terminal (K : KrausFamily R Work) : KrausFamily R (W × R) :=
  discardWork ((readAfter K (nativeFlag p)).reindex (Equiv.refl R) (layout p))

def report (K : KrausFamily R Work) (t : (terminal p K).Index) : W :=
  t.1.2

/-- The terminal stage cannot hide an incomplete prefix, even when
only aggregate trace preservation is being tested. -/
theorem terminal_effect (K : KrausFamily R Work) : (terminal p K).effect = K.effect := by
  unfold terminal
  rw [discardWork_effect, KrausFamily.effect_reindex, readAfter_effect]
  rfl

theorem terminal_isTP_iff (K : KrausFamily R Work) : (terminal p K).IsTP ↔ K.IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.isTP_iff_effect_eq_one, terminal_effect]

theorem terminal_isTP (K : KrausFamily R Work) (hK : K.IsTP) : (terminal p K).IsTP :=
  (terminal_isTP_iff p K).mpr hK

/-- The terminal Kraus entries are the original raw branch entries,
slice for slice, with the external reference in the output row. -/
theorem terminal_entry (K : KrausFamily R Work) (k : K.Index) (f : W)
    (j : J) (x : W) (r a : R) :
    (terminal p K).op ⟨⟨k, f⟩, j⟩ (x, r) a =
      (FinalFactoryFault.projectReport (R := TailReference R I p) p f * K.op k)
        (layout p ((x, r), j)) a := by
  change ((Matrix.basisInclusion (Function.Embedding.sectL (W × R) j))ᴴ *
    ((FinalFactoryFault.projectReport (R := TailReference R I p) p f * K.op k).submatrix
      (layout p) id)) (x, r) a = _
  rw [Matrix.conjTranspose_basisInclusion_mul_apply]
  rfl

/-- Summing over truly discarded work preserves the actual outcome
normalization. This hypothesis is deliberately about the original
premeasurement schedule, not about its already postselected branches. -/
theorem terminal_sum_trace (K : KrausFamily R Work) (hK : K.IsTP) (ρ : Matrix R R ℂ) :
    ∑ f, (outcome (terminal p K) (report p K) ρ f).trace = ρ.trace :=
  sum_trace_outcome _ _ (terminal_isTP p K hK) ρ

/-- The raw branch acts on a pure input exactly as the corresponding
column of the flagged terminal family. The same link is used in each
factor of a mixed-state Kraus update. -/
theorem terminal_mulVec (K : KrausFamily R Work) (k : K.Index) (f : W)
    (j : J) (x : W) (r : R) (ψ : R → ℂ) :
    ((terminal p K).op ⟨⟨k, f⟩, j⟩ *ᵥ ψ) (x, r) =
      ((FinalFactoryFault.projectReport (R := TailReference R I p) p f * K.op k) *ᵥ ψ)
        (layout p ((x, r), j)) := by
  simp only [Matrix.mulVec, dotProduct, terminal_entry]

/-- Each matrix unit of the input reference contributes one first-column
amplitude and the conjugate of the other. In particular this formula is
not a sum of squared amplitudes unless both output coordinates coincide. -/
theorem terminal_record_matrixUnit (K : KrausFamily R Work) (f : W) (a a' : R)
    (x x' : W) (r r' : R) :
    outcome (terminal p K) (report p K) (Matrix.single a a' (1 : ℂ)) f (x, r) (x', r') =
      ∑ k : K.Index, ∑ j : J,
        (FinalFactoryFault.projectReport (R := TailReference R I p) p f * K.op k)
            (layout p ((x, r), j)) a *
          star ((FinalFactoryFault.projectReport (R := TailReference R I p) p f * K.op k)
            (layout p ((x', r'), j)) a') := by
  rw [outcome_entry]
  simp only [sum_filter]
  change (∑ u : Σ _ : Σ _ : K.Index, W, J,
    if u.1.2 = f then branch (terminal p K) (Matrix.single a a' 1) u (x, r) (x', r')
      else 0) = _
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  apply sum_congr rfl
  intro k _
  rw [sum_eq_single f]
  · apply sum_congr rfl
    intro j _
    simp only [ite_true]
    exact (branch_matrixUnit (terminal p K) ⟨⟨k, f⟩, j⟩ a a' (x, r) (x', r')).trans
      (congrArg₂ (fun u v : ℂ => u * star v) (terminal_entry p K k f j x r a)
        (terminal_entry p K k f j x' r' a'))
  · intro b _ hb
    simp [hb]
  · intro hf
    exact (hf (mem_univ _)).elim

end FTQCLean.AharonovBenOr.FactoryInstrumentBoundary

end

/-!
## Mixed-state logical output of the polynomial zero target

Apply the existing ideal syndrome correction and logical adjoint on the
selected word. Neither the premeasurement reference nor the two coherent
syndrome words are treated as classical outcomes. The source theorem is
conditional on the actual instrument's Kraus columns having the one-site
span proved at fixed hardware records.
-/

section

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

end

end

section

open Matrix Finset

/-!
## The honest native terminal instrument is normalized

Both its reported flag law and the joint selected-word/reference state
come from the original schedule. At either covered terminal port an
arbitrary local trace-preserving Kraus family may replace the idle or
precede flag readout. No accepted-record renormalization is used.
-/

section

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

end

/-!
## The polynomial factory decoder preserves physical report weights

The syndrome correction is a rectangular isometry. The final label
adjoint is only an isometry on the code image: the one-site error-space
hypothesis is what ensures that no weight is lost there. Both the
external reference and the coherent syndrome registers stay live.
-/

namespace FTQCLean.AharonovBenOr.FactoryDecodedInstrument

open PreparedFactory FactoryOutputRecovery FactoryInstrumentBoundary FactoryTerminalClock
open FTQCLean.CircuitGram FTQCLean.RecordedKraus

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "L" => ZMod p
local notation "S" => W × W
local notation "Z" => (W × W) × W
local notation "Work" => TailOutput R I p
local notation "TRef" => TailReference R I p

local instance : Fintype TRef := inferInstance
local instance : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance : Fintype Work := inferInstance

omit [Fintype R] [DecidableEq R] in
/-- The singleton in the correction slice changes neither the input
nor the output Gram matrix. This step does not use a support promise. -/
theorem correctSlice_dot (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (d : ℕ) (u v : W → ℂ) :
    star (correctSlice p α ha h₀ d u) ⬝ᵥ correctSlice p α ha h₀ d v =
      star u ⬝ᵥ v := by
  let V := coherentPolynomialCorrection (R := Unit) (polynomialFourierWeights p α ha h₀)
    (reedSolomon α (d + 1)) (reedSolomon α (2 * d + 1))
  let e : Z ≃ ((Unit × W) × W) × W :=
    ⟨fun z => ((((), z.1.1), z.1.2), z.2),
      fun z => ((z.1.1.2, z.1.2), z.2), fun _ => rfl, fun _ => rfl⟩
  change (∑ z : Z, star ((V *ᵥ (fun w : Unit × W => u w.2)) (e z)) *
    (V *ᵥ (fun w : Unit × W => v w.2)) (e z)) = _
  rw [Equiv.sum_comp e (fun z => star ((V *ᵥ (fun w : Unit × W => u w.2)) z) *
    (V *ᵥ (fun w : Unit × W => v w.2)) z)]
  change star (V *ᵥ (fun w : Unit × W => u w.2)) ⬝ᵥ
    (V *ᵥ (fun w : Unit × W => v w.2)) = _
  have hV : Vᴴ * V = 1 := coherentPolynomialCorrection_isometry _ _ _
  rw [dot_isometry_mulVec hV]
  change (∑ w : Unit × W, star (u w.2) * v w.2) = _
  rw [Fintype.sum_prod_type_right]
  simp only [Fintype.sum_unique, dotProduct, Pi.star_apply]

omit [Fintype R] [DecidableEq R] in
/-- On the supported output slices, the label adjoint preserves cross
terms, not only the norm of an individual corrected vector. -/
theorem decodedSlice_dot (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d) (u v : W → ℂ)
    (hu : SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup) u)
    (hv : SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup) v) :
    (∑ t : L × S, star (decodedSlice p α ha h₀ d u t.2.1 t.2.2 t.1) *
      decodedSlice p α ha h₀ d v t.2.1 t.2.2 t.1) = star u ⬝ᵥ v := by
  let a : Bool → W → ℂ := fun b => cond b u v
  obtain ⟨j, hj⟩ := corrected_records p α ha h₀ hm hd a
    (fun b => by cases b <;> assumption)
  have hdecode (b : Bool) (z y : W) :
      decodedSlice p α ha h₀ d (a b) z y = fun l => if l = 0 then j b (z, y) else 0 := by
    unfold decodedSlice
    rw [show (fun x => correctSlice p α ha h₀ d (a b) ((x, z), y)) =
      (fun x => polynomialLabelKet α h₀ d 0 x * j b (z, y)) from funext fun x => hj b x z y]
    exact decodeLabel_zero p α ha h₀ (by omega) _
  have hid : (∑ t : W × S, star (polynomialLabelKet α h₀ d 0 t.1 * j true t.2) *
      (polynomialLabelKet α h₀ d 0 t.1 * j false t.2)) =
      ∑ t : S, star (j true t) * j false t := by
    apply dot_fixedKet
    rw [FactoryProbes.labelZero_eq, syndromeTarget_normalized]
  calc
    _ = ∑ t : S, star (j true t) * j false t := by
      rw [Fintype.sum_prod_type_right]
      apply sum_congr rfl
      intro s _
      change (∑ l, star (decodedSlice p α ha h₀ d (a true) s.1 s.2 l) *
        decodedSlice p α ha h₀ d (a false) s.1 s.2 l) = _
      simp_rw [hdecode]
      simp only [apply_ite star, star_zero, ite_mul, mul_ite, mul_zero, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = star (correctSlice p α ha h₀ d u) ⬝ᵥ correctSlice p α ha h₀ d v := by
      symm
      change (∑ t : Z, star (correctSlice p α ha h₀ d (a true) t) *
        correctSlice p α ha h₀ d (a false) t) = _
      rw [← Equiv.sum_comp (Equiv.prodAssoc W W W).symm]
      simpa only [Equiv.prodAssoc_symm_apply, hj] using hid
    _ = _ := correctSlice_dot p α ha h₀ d u v

omit [DecidableEq R] in
/-- The composed decoder preserves the entire effect of a fixed
physical alternative, even across different reference input columns. -/
theorem decode_gram (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (K : KrausFamily R (W × R)) (i : K.Index)
    (hs : ∀ a r, SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
      (fun x => K.op i (x, r) a)) :
    ((decode p α ha h₀ d K).op i)ᴴ * (decode p α ha h₀ d K).op i =
      (K.op i)ᴴ * K.op i := by
  ext a a'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  let out (l : L) (r : R) (s : S) (b : R) :=
    decodedSlice p α ha h₀ d (fun x => K.op i (x, r) b) s.1 s.2 l
  let g (t : L × (R × S)) := star (out t.1 t.2.1 t.2.2 a) * out t.1 t.2.1 t.2.2 a'
  let j (t : W × R) := star (K.op i t a) * K.op i t a'
  change (∑ t, g t) = ∑ t, j t
  rw [Fintype.sum_prod_type_right g, Fintype.sum_prod_type
    (fun t : R × S => ∑ l : L, g (l, t)), Fintype.sum_prod_type_right j]
  apply sum_congr rfl
  intro r _
  have h := decodedSlice_dot p α ha h₀ hm hd _ _ (hs a r) (hs a' r)
  rw [Fintype.sum_prod_type_right] at h
  exact h

omit [DecidableEq R] in
theorem decode_effect (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d) (K : KrausFamily R (W × R))
    (hs : ∀ i a r, SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
      (fun x => K.op i (x, r) a)) :
    (decode p α ha h₀ d K).effect = K.effect :=
  replaceOps_effect K (decode p α ha h₀ d K).op fun i =>
    decode_gram p α ha h₀ hm hd K i (hs i)

omit [DecidableEq R] in
/-- Each true report has exactly the physical effect on the input
reference after ideal decoding, even when the report has zero mass. -/
theorem decode_reportEffect {F : Type} [DecidableEq F] (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (K : KrausFamily R (W × R)) (rpt : K.Index → F) (f : F)
    (hs : ∀ i, rpt i = f → ∀ a r,
      SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
        (fun x => K.op i (x, r) a)) :
    reportEffect (decode p α ha h₀ d K) rpt f = reportEffect K rpt f :=
  reportEffect_of_gram K (decode p α ha h₀ d K).op rpt f fun i hi =>
    decode_gram p α ha h₀ hm hd K i (hs i hi)

omit [DecidableEq R] in
theorem decode_outcome_trace {F : Type} [DecidableEq F] (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (K : KrausFamily R (W × R)) (rpt : K.Index → F) (ρ : Matrix R R ℂ) (f : F)
    (hs : ∀ i, rpt i = f → ∀ a r,
      SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
        (fun x => K.op i (x, r) a)) :
    (outcome (decode p α ha h₀ d K) rpt ρ f).trace = (outcome K rpt ρ f).trace := by
  rw [trace_outcome_eq_trace_effect, trace_outcome_eq_trace_effect,
    decode_reportEffect p α ha h₀ hm hd K rpt f hs]

/-- At the measured boundary, the support property and physical
completeness are independent obligations. With the former proved,
decoding is complete exactly when the actual prefix is complete. -/
theorem terminal_decoded_isTP_iff (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (K : KrausFamily R Work)
    (hs : ∀ i a r, SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
      (fun x => (terminal p K).op i (x, r) a)) :
    (decode p α ha h₀ d (terminal p K)).IsTP ↔ K.IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, decode_effect p α ha h₀ hm hd _ hs,
    terminal_effect, KrausFamily.isTP_iff_effect_eq_one]

/-- At each hidden physical alternative, ideal correction is applied to
exactly the supported slice of the measured factory, not to an average
over true flags. -/
theorem terminalFault_slice (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (e : Fin d ↪ I) (q : Tick I) (fault : KrausFamily L L) :
    let T := terminal p (terminalFaultPrefix (R := R) p α ha h₀ e q fault)
    ∀ i a r, SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
      (fun x => T.op i (x, r) a) := by
  dsimp only
  apply terminal_slice_support p α h₀ d
  intro k ψ t
  have he (f : W) := terminalFaultPrefix_eq (R := R) p α ha h₀ e q fault k f
  rw [funext he]
  exact RecoveryComplementaryFactory.terminal_support p α ha h₀ e (by omega) q
    (fault.op k) ψ t

theorem terminalFault_decoded_report_trace (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e : Fin d ↪ I) (q : Tick I) (fault : KrausFamily L L) (ρ : Matrix R R ℂ) (f : W) :
    let K := terminalFaultPrefix p α ha h₀ e q fault
    let T := terminal p K
    (outcome (decode p α ha h₀ d T) (report p K) ρ f).trace =
      (outcome T (report p K) ρ f).trace :=
  decode_outcome_trace p α ha h₀ hm hd _ _ ρ f fun i _ =>
    terminalFault_slice p α ha h₀ hm e q fault i

/-- The physical terminal replacement followed by the actual ideal
decoder is trace preserving, although the label adjoint alone is not. -/
theorem terminalFault_decoded_isTP (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e : Fin d ↪ I) (q : Tick I) {fault : KrausFamily L L} (hF : fault.IsTP) :
    (decode p α ha h₀ d (terminal p (terminalFaultPrefix (R := R) p α ha h₀ e q fault))).IsTP := by
  exact (terminal_decoded_isTP_iff p α ha h₀ hm hd _
    (terminalFault_slice p α ha h₀ hm e q fault)).mpr
      (terminalFaultPrefix_isTP p α ha h₀ e q hF)

/-- Discarding the fixed logical zero does not change normalization.
This is the actual quantum spectator channel, including both syndrome
words and the live reference; it is not a family of normalized states
conditioned on each record. -/
theorem terminalFault_spectator_isTP (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e : Fin d ↪ I) (q : Tick I) {fault : KrausFamily L L} (hF : fault.IsTP) :
    let T := terminal p (terminalFaultPrefix (R := R) p α ha h₀ e q fault)
    (restrictLabel (decode p α ha h₀ d T) 0).IsTP := by
  dsimp only
  apply restrictLabel_isTP _ _ (terminalFault_decoded_isTP p α ha h₀ hm hd e q hF)
  rintro i ⟨l, r, z, y⟩ a hl
  exact decode_off_zero p α ha h₀ hm hd _ i a r
    (terminalFault_slice p α ha h₀ hm e q fault i a r) l hl z y

end FTQCLean.AharonovBenOr.FactoryDecodedInstrument

end

/-!
## The complementary factory before final pairing

Keep each fault at its physical cut through the first inverse Fourier
layer. The final paired compiler and replacement are ideal here. Their
complete joint record can be used to evaluate, or to change, just that
ideal suffix, without discarding an intermediate flag.
-/

section

open Matrix ManyBody

namespace FTQCLean.AharonovBenOr.RecoveryComplementaryEarly

open PreparedFactory FactoryProbes FactoryOutputRecovery
open RepeatedExtraction (Site Basis extractionGate)

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ
local notation "TRef" => TailReference R I p
local notation "Pre" => WithPreBank R I p
local notation "Work" => TailOutput R I p

local instance : Fintype TRef := inferInstance
local instance : DecidableEq TRef := inferInstance
local instance : Fintype Pre := inferInstance
local instance : Fintype Work := inferInstance
local instance : DecidableEq Work := FinalFactoryFault.finalDecEqWork p

/-- Recover the exact incoming column from the complete, unnormalized
family of output branches of an ideal paired compiler. The report of
each row is read from the ideal bank image of that input. -/
noncomputable def inputColumns (C D : Set W) (A : W → Matrix Work R ℂ) : Matrix Pre R ℂ :=
  fun x r =>
    let u := tailLayout p x
    A (fun _ => PairedReplacement.reject p C D u.2) (coherentImage p C D u) r

theorem inputColumns_elementaryTail (C D : Set W) (M : Matrix Pre R ℂ) :
    inputColumns p C D (fun f => elementaryTail p C D f M) = M := by
  classical
  ext x r
  have h := elementaryTail_at_image p C D M (Pi.single r 1)
    (fun _ => PairedReplacement.reject p C D (tailLayout p x).2) (tailLayout p x)
  rw [ite_eq_left rfl, Equiv.symm_apply_apply, Matrix.mulVec_single_one,
    Matrix.mulVec_single_one] at h
  exact h

/-- Substitute the complementary paired compiler for the old ideal
tail. When the input is a native branch with an ideal tail this is
exactly the same earlier circuit at every fixed report. -/
noncomputable def recompile (C D D' : Set W) (A : W → Matrix Work R ℂ) (f : W) :
    Matrix Work R ℂ :=
  elementaryTail p C D' f (inputColumns p C D A)

theorem recompile_elementaryTail (C D D' : Set W) (M : Matrix Pre R ℂ) (f : W) :
    recompile p C D D' (fun u => elementaryTail p C D u M) f =
      elementaryTail p C D' f M := by
  rw [recompile, inputColumns_elementaryTail]

variable {k : ℕ}

/-- One native gate replacement before final paired copying. Each
constructor identifies its original data ports and physical cut. -/
inductive Fault (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) where
  | preparation (block : SourceResource ⊕ ProbeResource)
      (loc : NativePreparationLocation p α ha h₀ e)
      (K : Matrix (loc.Local p) (loc.Local p) ℂ)
  | forward (i : I) (g : HeadGateFault p)
  | preliminaryCopy (cut : PreliminaryCopyCut (I := I) p)
  | preliminaryPredicate (i : I) (cut : PredicateLocation p (zeroLabelCode α h₀ k : Set W))
  | weightedCell (i : I) (K : FlaggedCoupling.CellMatrix p i)
  | late (g : LateGateFault I p)

/-- Attach the four ideal resource words and the actual faulty fifth,
in the specified resource position. This is used for native resource
gate faults and for a local initializer ket. -/
noncomputable def resourceInput (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I)
    (block : SourceResource ⊕ ProbeResource) (β : W → ℂ) :
    Matrix Pre R ℂ :=
  match block with
  | .inl b =>
    let clean : W → ℂ := fun x => FifthPreparation.preparationOp p α ha h₀ e x 0
    let a := b.kets p clean β
    beforeTail p α ha h₀ k (attachSources p R α ha h₀ e a.1 a.2.1 a.2.2)
  | .inr b => beforeTailWithProbe p α ha h₀ e b β

/-- Evaluate the circuit at the entrance of the paired compiler. -/
noncomputable def Fault.columns (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I)
    (g : Fault p α ha h₀ e) : Matrix Pre R ℂ :=
  match g with
  | .preparation b l K => resourceInput p α ha h₀ e b (locatedPreparation p α ha h₀ e l K)
  | .forward i g => beforeTailWithHeadFault p α ha h₀ e i g
  | .preliminaryCopy cut => beforeTailWithCopyFault p α ha h₀ e cut.before cut.after cut.replacement
  | .preliminaryPredicate i cut => predicateLocationBeforeTail p α ha h₀ e i cut
  | .weightedCell i K => couplingCellBeforeTail p α ha h₀ e i K
  | .late g => lateGateBeforeTail p α ha h₀ e g

/-- Actual fixed-report branch after compiling the complementary tail. -/
noncomputable def Fault.branch (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I)
    (g : Fault p α ha h₀ e) (f : W) : Matrix Work R ℂ :=
  elementaryTail p (zeroLabelCode α h₀ k) (reedSolomon α (Fintype.card I - k)) f
    (Fault.columns p α ha h₀ e g)

/-- Decode the prepaired part of the original active witness. The later
gates have no such prepaired witness since they run inside the suffix. -/
noncomputable def ofOriginal (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) : LocatedFault p α ha h₀ e → Option (Fault p α ha h₀ e)
  | .sourcePreparation b l K => .some (.preparation (.inl b) l K)
  | .probePreparation b l K => .some (.preparation (.inr b) l K)
  | .initialGate i g => .some (.forward i g)
  | .preliminaryCopy cut => .some (.preliminaryCopy cut)
  | .preliminaryPredicate i cut => .some (.preliminaryPredicate i cut)
  | .weightedCell i K => .some (.weightedCell i K)
  | .lateGate g => .some (.late g)
  | .finalCopy _ | .finalTail _ => .none

theorem ofOriginal_branch [Nonempty I] (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I)
    (g : LocatedFault p α ha h₀ e)
    (v : Fault p α ha h₀ e) (hv : ofOriginal p α ha h₀ e g = some v) (f : W) :
    g.branch (R := R) p f =
      elementaryTail p (zeroLabelCode α h₀ k) (reedSolomon α (2 * k + 1)) f
        (Fault.columns p α ha h₀ e v) := by
  cases g <;> simp only [ofOriginal, Option.some.injEq, reduceCtorEq] at hv
  all_goals subst v
  case probePreparation b l K => cases b <;> rfl
  all_goals rfl

/-- The whole early fault family uses the same corrected tail as
a native early branch expressed using the original measurement basis. -/
theorem ofOriginal_recompile [Nonempty I] (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I)
    (g : LocatedFault p α ha h₀ e)
    (v : Fault p α ha h₀ e) (hv : ofOriginal p α ha h₀ e g = some v) (f : W) :
    recompile p (zeroLabelCode α h₀ k) (reedSolomon α (2 * k + 1))
      (reedSolomon α (Fintype.card I - k)) (g.branch (R := R) p) f =
      Fault.branch p α ha h₀ e v f := by
  rw [funext (ofOriginal_branch p α ha h₀ e g v hv), recompile_elementaryTail]
  rfl

/-- The two conditions required of each early recorded slice. If the
first-word slice is nonzero, the same raw probe pair must pass the
paired predicate. A changed preliminary report can change the
operator coefficient and still satisfy this condition. -/
def PassingSlices (C D : Set W) (S : W → ℂ) (a : Pre → ℂ) : Prop :=
  ∀ (s : Spectators R I p) (y w : W) (bank : PreBank I p),
    SelectedSupport p S (firstSlice p a s y w bank) ∧
      (firstSlice p a s y w bank ≠ 0 →
        PairedReplacement.reject p C D (PairedReplacement.packProbe p s.1.2 y) = 0)

private theorem passing_support_image (C D : Set W) (S : W → ℂ)
    (M : Matrix Pre R ℂ) (ψ : R → ℂ) (f : W)
    (h : PassingSlices p C D S (M *ᵥ ψ))
    (s : TRef) (q y v : W) :
    SelectedSupport p S (fun x => (elementaryTail p C D f M *ᵥ ψ)
        (selectedSourceRecord p C D s q y v x)) := by
  let z := PairedReplacement.reject p C D (PairedReplacement.packProbe p q y)
  let a : Spectators R I p := ((s.1.1, q), v)
  let fiber := firstSlice p (M *ᵥ ψ) a y s.1.2 s.2
  have hfiber (u : W) (hzero : z ≠ 0) :
      firstSlice p (M *ᵥ ψ) ((s.1.1, q), u) y s.1.2 s.2 = 0 :=
    not_not.mp fun hne => hzero ((h _ _ _ _).2 hne)
  by_cases hf : (fun _ : I => z) = f
  · by_cases hzero : z = 0
    · have hn : z ≠ 1 := hzero.trans_ne zero_ne_one
      have he : (fun x => (elementaryTail p C D f M *ᵥ ψ)
          (selectedSourceRecord p C D s q y v x)) = fiber := by
        funext x
        rw [elementaryTail_record, ite_eq_left hf, selectedInput, ite_eq_right hn]
        rcases s with ⟨⟨r, w⟩, bank⟩
        rfl
      rw [he]
      exact (h a y s.1.2 s.2).1
    · have he : (fun x => (elementaryTail p C D f M *ᵥ ψ)
          (selectedSourceRecord p C D s q y v x)) = 0 := by
        funext x
        rw [elementaryTail_record, ite_eq_left hf, selectedInput]
        by_cases hz : z = 1
        · rw [ite_eq_left hz]
          exact congrFun (hfiber x hzero) v
        · rw [ite_eq_right hz]
          exact congrFun (hfiber v hzero) x
      rw [he]
      exact SelectedSupport.zero p _
  · have he : (fun x => (elementaryTail p C D f M *ᵥ ψ)
        (selectedSourceRecord p C D s q y v x)) = 0 := by
      funext x
      rw [elementaryTail_record, ite_eq_right hf]
      rfl
    rw [he]
    exact SelectedSupport.zero p _

/-- Promote the raw compiler-image proof to every complete hardware
record, including inconsistent reports and rows outside that image. -/
theorem passing_support (C D : Set W) (S : W → ℂ)
    (M : Matrix Pre R ℂ) (ψ : R → ℂ) (t : FactoryOutputRecord R I p)
    (h : PassingSlices p C D S (M *ᵥ ψ)) :
    SelectedSupport p S (branchSlice p (fun f => elementaryTail p C D f M) ψ t) := by
  unfold branchSlice
  exact selectedProperty_of_ideal_image p C D (SelectedSupport p S) (SelectedSupport.zero p S)
    (elementaryTail p C D t.report M *ᵥ ψ) (elementaryTail_off_image p C D M ψ t.report)
    (passing_support_image p C D S M ψ t.report h) t.reference t.other t.probes t.bank t.scratch

private theorem slice_contract {S : W → ℂ} {q : Prop} {a : W → ℂ} {j : I}
    {E : Matrix W W ℂ} (hs : E.IsSupportedOn {j}) (he : a = E *ᵥ S)
    (hq : E ≠ 0 → q) : SelectedSupport p S a ∧ (a ≠ 0 → q) := by
  refine ⟨SelectedSupport.of_site p hs he, fun hn => hq ?_⟩
  intro h
  exact hn (by rw [he, h, Matrix.zero_mulVec])

/-- Forward SUM or Fourier replacement at the actual coordinate. -/
theorem forward_passing (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I)
    (hk : k < Fintype.card I) (j : I) (g : HeadGateFault p)
    (ψ : R → ℂ) :
    PassingSlices p (zeroLabelCode α h₀ k) (reedSolomon α (Fintype.card I - k))
      (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (beforeTailWithHeadFault p α ha h₀ e j g *ᵥ ψ) := by
  intro s y w bank
  obtain ⟨E, hE, he⟩ := beforeTailWithHeadFault_firstSlice_of_lt p α ha h₀ e hk j g ψ s y w bank
  refine ⟨SelectedSupport.of_site p hE he, ?_⟩
  intro hn
  obtain ⟨x, hx⟩ : ∃ x : W, firstSlice p
      (beforeTailWithHeadFault p α ha h₀ e j g *ᵥ ψ) s y w bank x ≠ 0 := by
    by_contra h
    push Not at h
    exact hn (funext h)
  have hpass := beforeTailWithHeadFault_probes_pass_of_lt p α ha h₀ e hk j g ψ
    ((((s, x), y), w), bank) hx
  exact hpass

/-- The preliminary predicate is evaluated with the actual corrupted
lane and bank. Its changed report remains in the first-word slice. -/
theorem preliminaryPredicate_passing (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I)
    (hk : k < Fintype.card I) (j : I)
    (cut : PredicateLocation (I := I) p (zeroLabelCode α h₀ k)) (ψ : R → ℂ) :
    PassingSlices p (zeroLabelCode α h₀ k) (reedSolomon α (Fintype.card I - k))
      (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (predicateLocationBeforeTail p α ha h₀ e j cut *ᵥ ψ) := by
  intro s y w bank
  obtain ⟨E, hE, he, hp⟩ := predicateLocation_beforeTail_with_pass_of_lt
    p α ha h₀ e hk j cut ψ s y w bank
  exact slice_contract p hE he hp

/-- A physical weighted cell can affect its data, third-probe and
preliminary-flag ports. The passing proof uses one shared paired edit. -/
theorem coupling_passing (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I)
    (hk : k < Fintype.card I) (j : I)
    (K : FlaggedCoupling.CellMatrix p j) (ψ : R → ℂ) :
    PassingSlices p (zeroLabelCode α h₀ k) (reedSolomon α (Fintype.card I - k))
      (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (couplingCellBeforeTail p α ha h₀ e j K *ᵥ ψ) := by
  intro s y w bank
  obtain ⟨E, hE, he, hp⟩ := couplingCell_beforeTail_of_lt p α ha h₀ e hk j K ψ s y w bank
  exact slice_contract p hE he fun hn => (hp hn).2

/-- The elementary coupling gates and native inverse rotation each
retain their actual location and the same paired passing property. -/
theorem late_passing (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I)
    (hk : k < Fintype.card I) (g : LateGateFault I p) (ψ : R → ℂ) :
    PassingSlices p (zeroLabelCode α h₀ k) (reedSolomon α (Fintype.card I - k))
      (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (lateGateBeforeTail p α ha h₀ e g *ᵥ ψ) := by
  intro s y w bank
  obtain ⟨E, hE, he, hp⟩ := lateGate_beforeTail_of_lt p α ha h₀ e hk g ψ s y w bank
  exact slice_contract p hE he fun hn => (hp hn).2

/-- One preliminary copy replacement can alter the fourth word and
bank amplitudes coherently. The selected data and both paired probe
factors keep their clean support. -/
theorem preliminaryCopy_passing (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I)
    (hk : k < Fintype.card I)
    (g : PreliminaryCopyCut (I := I) p) (ψ : R → ℂ) :
    PassingSlices p (zeroLabelCode α h₀ k) (reedSolomon α (Fintype.card I - k))
      (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (beforeTailWithCopyFault p α ha h₀ e g.before g.after g.replacement *ᵥ ψ) := by
  intro s y w bank
  let C := (zeroLabelCode α h₀ k).toAddSubgroup
  let D := (reedSolomon α (Fintype.card I - k)).toAddSubgroup
  let S := syndromeTarget C
  let T := syndromeTarget D
  let g₀ := ψ s.1.1 * S s.1.2 * T y *
    copiedFourth p C g.before g.after g.replacement S w bank * S s.2
  rw [beforeTailWithCopyFault_mulVec_of_lt p α ha h₀ e hk g.before g.after
    g.visit.1 g.visit.2 g.cut g.replacement g.support ψ]
  have he : firstSlice p
      (liveTensor p ψ S S T (copiedFourth p C g.before g.after g.replacement S) S) s y w bank =
      g₀ • S := by
    funext x
    change ψ s.1.1 * S x * S s.1.2 * T y *
      copiedFourth p C g.before g.after g.replacement S w bank * S s.2 = g₀ * S x
    dsimp only [g₀]
    ring
  change SelectedSupport p S _ ∧ (_ ≠ 0 → _)
  rw [he]
  refine ⟨SelectedSupport.clean p S g₀, fun hn => ?_⟩
  have hg : g₀ ≠ 0 := fun h => hn (by rw [h, zero_smul])
  have hq : s.1.2 ∈ C := by
    by_contra hh
    exact hg (by simp [g₀, show S s.1.2 = 0 from ite_eq_right hh])
  have hy : y ∈ D := by
    by_contra hh
    exact hg (by simp [g₀, show T y = 0 from ite_eq_right hh])
  exact (PairedReplacement.reject_pack p _ _ _ _).mpr
    ⟨PairedProbe.zip s.1.2 y, ⟨hq, hy⟩, by simp⟩

private theorem preparation_image_support (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (b : SourceResource ⊕ ProbeResource) (l : NativePreparationLocation p α ha h₀ e)
    (K : Matrix (l.Local p) (l.Local p) ℂ) (ψ : R → ℂ) (f : W)
    (s : TRef) (q y v : W) :
    let C := zeroLabelCode α h₀ k
    let D := reedSolomon α (Fintype.card I - k)
    SelectedSupport p (syndromeTarget C.toAddSubgroup)
      (fun x => (elementaryTail p C D f
          (resourceInput p α ha h₀ e b (locatedPreparation p α ha h₀ e l K)) *ᵥ ψ)
        (selectedSourceRecord p C D s q y v x)) := by
  intro C D
  cases b with
  | inl b =>
    rcases s with ⟨⟨r, w⟩, bank⟩
    change SelectedSupport p (syndromeTarget C.toAddSubgroup) (fun x =>
      (nativeSourceBranchWithPredicate p R α ha h₀ e D b l K f *ᵥ ψ)
        (selectedSourceRecord p C D ((r, w), bank) q y v x))
    obtain ⟨J, E, hJ, hE, he⟩ := nativeSource_complement_selected_supported p α ha h₀ e hk
      b l K f r q y w v bank
    refine ⟨ψ r • E, (hE.smul _).mem_siteErrors hJ, ?_⟩
    rw [Matrix.smul_mulVec]
    simpa only [Submodule.coe_toAddSubgroup] using he ψ
  | inr b =>
    exact probeTail_selectedSupport p α ha h₀ e hk D b
      (locatedPreparation p α ha h₀ e l K) ψ f s q y v

private theorem preparation_support (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (b : SourceResource ⊕ ProbeResource) (l : NativePreparationLocation p α ha h₀ e)
    (K : Matrix (l.Local p) (l.Local p) ℂ) (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice p (Fault.branch p α ha h₀ e (.preparation b l K)) ψ t) := by
  unfold branchSlice Fault.branch Fault.columns
  let C : Set W := zeroLabelCode α h₀ k
  let D : Set W := reedSolomon α (Fintype.card I - k)
  let S := syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup
  let M : Matrix Pre R ℂ := resourceInput p α ha h₀ e b (locatedPreparation p α ha h₀ e l K)
  exact selectedProperty_of_ideal_image p C D (SelectedSupport p S)
    (SelectedSupport.zero p S) (elementaryTail p C D t.report M *ᵥ ψ)
    (elementaryTail_off_image p C D M ψ t.report)
    (preparation_image_support p α ha h₀ e hk b l K ψ t.report)
    t.reference t.other t.probes t.bank t.scratch

/-- Full-record output support for each native gate before the paired
copying stage. All these alternatives charge exactly one location. -/
theorem Fault.support (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I)
    (hk : k < Fintype.card I) (g : Fault p α ha h₀ e) (ψ : R → ℂ)
    (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice p (Fault.branch p α ha h₀ e g) ψ t) := by
  cases g with
  | preparation b l K => exact preparation_support p α ha h₀ e hk b l K ψ t
  | forward i g => exact passing_support p _ _ _ _ ψ t (forward_passing p α ha h₀ e hk i g ψ)
  | preliminaryCopy g =>
    exact passing_support p _ _ _ _ ψ t (preliminaryCopy_passing p α ha h₀ e hk g ψ)
  | preliminaryPredicate i g =>
    exact passing_support p _ _ _ _ ψ t (preliminaryPredicate_passing p α ha h₀ e hk i g ψ)
  | weightedCell i K =>
    exact passing_support p _ _ _ _ ψ t (coupling_passing p α ha h₀ e hk i K ψ)
  | late g => exact passing_support p _ _ _ _ ψ t (late_passing p α ha h₀ e hk g ψ)

open FactoryInitialization in
/-- The physical resource initializer is applied before any gate of
its block. The ket contains the chosen local amplitudes at the born
wire and computational zero on the other initializers. -/
noncomputable def resourceInitializerBranch (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I)
    (b : SourceResource ⊕ ProbeResource) (i : I) (a : ZMod p → ℂ) (f : W) :
    Matrix Work R ℂ :=
  elementaryTail p (zeroLabelCode α h₀ k) (reedSolomon α (Fintype.card I - k)) f
    (resourceInput p α ha h₀ e b
      (FifthPreparation.preparationOp p α ha h₀ e *ᵥ seedInitializationKet p i a))

/-- Seed and nonseed initialization both resolve to the first actual
touch on that wire. The nonseed case needs positive source degree. -/
theorem resourceInitializer_resolve (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I)
    (hk : 1 ≤ k)
    (b : SourceResource ⊕ ProbeResource) (i : I) (a : ZMod p → ℂ) :
    ∃ g : Fault p α ha h₀ e, ∀ f, resourceInitializerBranch (R := R) p α ha h₀ e b i a f =
      Fault.branch p α ha h₀ e g f := by
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hi
    refine ⟨.preparation b (.seed j)
      (weightedFourier p 1 * Matrix.of (fun a' b' : ZMod p => if b' = 0 then a a' else 0)), ?_⟩
    intro f
    rw [resourceInitializerBranch, PreparedFactory.seedInitialization_eq]
    rfl
  · obtain ⟨l, K, he⟩ := FactoryInitialization.nonseed_location p α ha h₀ e hk i hi a
    refine ⟨.preparation b l K, fun f => ?_⟩
    rw [resourceInitializerBranch, he]
    rfl

end FTQCLean.AharonovBenOr.RecoveryComplementaryEarly

end
