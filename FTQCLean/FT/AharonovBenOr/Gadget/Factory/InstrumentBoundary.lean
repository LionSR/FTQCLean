/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.ProjectiveRecord
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.BranchSupport

/-!
# Native polynomial factory: terminal recorded instrument

Read the actual flag word; then trace out the laboratory work registers.
The input reference and selected block stay jointly quantum. Trace
preservation of the entire factory still needs the physical prefix to be
trace preserving. This boundary does not assume such a prefix exists for
an arbitrary list of already sliced replacement matrices.
-/

open Finset Matrix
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
