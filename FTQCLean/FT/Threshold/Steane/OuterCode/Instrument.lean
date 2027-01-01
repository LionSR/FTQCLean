/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.OuterCode.Terminal

/-! # Two-level factory instrument on two resident 49-wire banks

Both banks overwrite their old data and run noisy encoders. They couple once.
The candidate is converted in place while the verifier is read destructively.
Lower rejection and outer rejection are classical outputs of this fixed
schedule; every branch runs the same gates. -/

open Matrix Finset QuantumCircuit Steane713.Syndrome Steane713.Syndrome.CNOT
open Steane713.Ancilla.Preparation.Nested
open scoped Kronecker

namespace Steane713.Ancilla.Preparation.Outer

structure History where
  lower : Bool → Batch
  encoder : Bool → Clocks
  check : Bool → Labels
  last : Bool → Labels

abbrev Paths (h : History) := ∀ b, Path (h.lower b)

noncomputable def prepMatrix (v : Batch) (l : Clocks) (p : Path v) : Matrix Words Old ℂ :=
  Matrix.of fun y x => runEncoder l (resetRows v p *ᵥ Pi.single x 1) y

private theorem prep_entry (v : Batch) (l : Clocks) (p : Path v) (x : Old) (y : Words) :
    prepMatrix v l p y x = if x = old v p then amplitude v (reports v p) *
      applyFrames (encodedFrame v l) zero y else 0 := by
  have h := congrFun (prepared v l p (Pi.single x 1)) y
  simp only [prepMatrix,Matrix.of_apply]
  by_cases eq : x = old v p <;> simpa [Pi.single_apply,eq,eq_comm] using h

noncomputable def prepBanks (h : History) (p : Paths h) :=
  prepMatrix (h.lower false) (h.encoder false) (p false) ⊗ₖ
    prepMatrix (h.lower true) (h.encoder true) (p true)

noncomputable def lowerWeight (h : History) (p : Paths h) :=
  amplitude (h.lower false) (reports _ (p false)) * amplitude (h.lower true) (reports _ (p true))

def beforeCheck (h : History) (b : Bool) := encodedFrame (h.lower b) (h.encoder b)

def checked (h : History) (b : Bool) := words (h.check b) *
  afterPair (beforeCheck h false) (beforeCheck h true) b

def outputFrame (h : History) (a : Axis) := finalFrame a (h.last false) (checked h false)

def detectorFrame (h : History) := words (h.last true) * checked h true

noncomputable def oldPair (h : History) (p : Paths h) : Old × Old :=
  (old _ (p false),old _ (p true))

theorem prepare_joint (h : History) (p : Paths h) (d : Old × Old → ℂ) :
    prepBanks h p *ᵥ d = (d (oldPair h p) * lowerWeight h p) • prodKet
      (applyFrames (beforeCheck h false) zero) (applyFrames (beforeCheck h true) zero) := by
  funext y
  simp only [prepBanks,mulVec,dotProduct,kroneckerMap_apply,prep_entry]
  rw [sum_eq_single (oldPair h p)]
  · simp [oldPair,lowerWeight,prodKet,beforeCheck]
    ring
  · intro x _ ne
    have off : x.1 ≠ old _ (p false) ∨ x.2 ≠ old _ (p true) :=
      not_and_or.mp (fun e => ne (Prod.ext e.1 e.2))
    rcases off with h | h <;> simp [h]
  · simp

private theorem kron_prod (A B : Matrix Words Words ℂ) (x y : Vector) :
    (A ⊗ₖ B) *ᵥ prodKet x y = prodKet (A *ᵥ x) (B *ᵥ y) := by
  funext ⟨u,v⟩
  simp only [mulVec,dotProduct,kroneckerMap_apply,prodKet,Fintype.sum_prod_type]
  have term (i j : Words) := mul_mul_mul_comm (A u i) (B v j) (x i) (y j)
  simp only [term]
  simp only [← mul_sum,← sum_mul]

noncomputable def branch (h : History) (p : Paths h) (a : Axis)
    (q : Wire → Gate.ideal.circuit.Index) (r : FinishPath a (h.last false))
    (m : Words) (d : Old × Old → ℂ) : Vector := fun x =>
  ((finalRows a (h.last false) r ⊗ₖ BareRead.Nested.readTwice .bit (h.last true)) *ᵥ
    ((leaves (h.check false) ⊗ₖ leaves (h.check true)) *ᵥ
      (pairRows q *ᵥ (prepBanks h p *ᵥ d)))) (x,m)

/-- Exact native fixed-record transfer for any correlated signed Pauli
history. Applying it to each slice of an entangled reference retains the
old joint amplitude. -/
theorem branch_eq (h : History) (p : Paths h) (a : Axis) (q : Wire → Gate.ideal.circuit.Index)
    (r : FinishPath a (h.last false)) (m : Words) (d : Old × Old → ℂ) :
    branch h p a q r m d = (d (oldPair h p) * lowerWeight h p *
      applyFrames (detectorFrame h) zero m) • applyFrames (outputFrame h a) (target a) := by
  funext x
  unfold branch
  rw [prepare_joint,mulVec_smul,mulVec_smul,mulVec_smul,coupled_frames,kron_prod,
    leaves_eq,leaves_eq,frames_matrix,frames_matrix,frames_mul,frames_mul,kron_prod,
    final_run]
  simp only [prodKet,Pi.smul_apply,smul_eq_mul,read_run,outputFrame,detectorFrame,checked]
  ring

/-- The flag retains the reason for failure. No successful upstream input
is presumed by the physical branch. -/
structure Flags where
  primary : Bool
  verifier : Bool
  check : Bool
  deriving DecidableEq

def Flags.ok (f : Flags) := f.primary && f.verifier && f.check

def flags (r : Bool → Words) (m : Words) : Flags :=
  ⟨accepted (r false),accepted (r true),accepts (decoded m)⟩

def historyFlags (h : History) : Flags :=
  let code (b : Bool) : Words := fun j => (FactoryHistory.verifierFrame (h.lower b j).history).x
  ⟨accepted (code false),accepted (code true),accepts (decoded fun j => (detectorFrame h j).x)⟩

theorem actual_flags (h : History) (p : Paths h) (m : Words)
    (live : lowerWeight h p * applyFrames (detectorFrame h) zero m ≠ 0) :
    flags (fun b => reports _ (p b)) m = historyFlags h := by
  have low := left_ne_zero_of_mul live
  unfold lowerWeight at low
  unfold flags historyFlags
  rw [actual_flag (left_ne_zero_of_mul low),actual_flag (right_ne_zero_of_mul low),
    actual_verification (right_ne_zero_of_mul live)]

end Steane713.Ancilla.Preparation.Outer
