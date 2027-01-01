/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.PauliHistory.Reduction

/-!
# Classical correction of the final physical Z strings

A late data wait can leave a change of syndrome on the measured data even when
every logical gate is good. Syndrome correction of each seven-bit Z string
recovers the full ideal raw distribution before any further classical decoding.
-/

open Matrix Finset Steane713.Ancilla Steane713.Syndrome.CNOT
open Steane713.Syndrome.HadamardRect Steane713.Syndrome.PauliHistory

namespace Steane713.Syndrome.WaitHistory

def wordAt (u : Registers) (b : Bool) : Word := fun j => u (b,j)

def correctWord (x : Word) : Word := x - Hamming743.decoder (report x)

def correctPair (u : Registers) : Registers := fun i => correctWord (wordAt u i.1) i.2

def Readable (P : Pauli Wire) := Hamming743.decoder (report P.x) = P.x

theorem readable_one : Readable 1 := by unfold Readable; decide

theorem readable_repr (z : Sector) : Readable (representative z) := by
  simp [Readable, representative, xz, report_decoder]

theorem readable_small (P : Pauli Wire) (h : P.support.card ≤ 1) : Readable P := by
  apply Hamming743.isSyndromeDecoder_decoder
  apply (card_le_card (t := P.support) ?_).trans h
  intro j hj
  exact GenPauli.mem_support.mpr (Or.inl (mem_filter.mp hj).2)

private theorem supported_word {d : State} (hd : d ∈ Encoded) {x : Registers} (nz : d x ≠ 0)
    (b : Bool) : wordAt x b ∈ Hamming743.code := by
  classical
  by_contra outside
  apply nz
  change d ∈ LinearMap.ker (LinearMap.proj x : State →ₗ[ℂ] ℂ)
  apply (show Encoded ≤ LinearMap.ker (LinearMap.proj x) from ?_) hd
  rw [Encoded, ← CSSCode.span_cosetState_eq_codeSpace]
  apply Submodule.span_le.mpr
  rintro _ ⟨s,hs,rfl⟩
  change css.twoBlock.cosetState s x = 0
  have mem := dual_parts hs
  have src : wordAt s b ∈ Hamming743.code := by
    cases b
    · change (fun i => s (false,i)) ∈ Hamming743.code
      simpa only [css, CSSCode.ofWeaklySelfDual_C_Z, LinearCode.dual_dual] using mem.1
    · change (fun i => s (true,i)) ∈ Hamming743.code
      simpa only [css, CSSCode.ofWeaklySelfDual_C_Z, LinearCode.dual_dual] using mem.2
  have no : x - s ∉ css.twoBlock.C_X := by
    intro cx
    have both := CSSCode.mem_twoBlock_C_X.mp cx
    have diff : wordAt x b - wordAt s b ∈ S := by cases b <;> first | exact both.1 | exact both.2
    have inc : wordAt x b - wordAt s b ∈ Hamming743.code := by
      simpa only [LinearCode.dual_dual] using isWeaklySelfDual_dual diff
    exact outside (by simpa using Hamming743.code.add_mem inc src)
  simp [CSSCode.cosetState, no]

private theorem monomial {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Pauli ι)
    (d : (ι → F2) → ℂ) (x : ι → F2) :
    Complex.normSq ((Pauli.toMatrix P *ᵥ d) (x + P.x)) = Complex.normSq (d x) := by
  change Complex.normSq (∑ y, _ * _) = _
  rw [sum_eq_single x]
  · simp [Pauli.toMatrix_apply, Complex.normSq_mul]
  · intro y _ ne
    simp [Pauli.toMatrix_apply, Ne.symm ne]
  · simp

private theorem correct_add (m : Word) (hm : m ∈ Hamming743.code) (P : Pauli Wire)
    (hr : Readable P) : correctWord (m + P.x) = m := by
  have hz : report m = 0 := (LinearCode.mem_ofCheck.mp hm)
  have add : report (m + P.x) = report m + report P.x := Matrix.mulVec_add ..
  unfold Readable at hr
  simp [correctWord, add, hz, hr]

theorem corrected_readout {R O : Type*} [Fintype R] [DecidableEq O] (decode : Registers → O)
    (v : R → State) (hv : ∀ t, v t ∈ Encoded) (P Q : Pauli Wire) (hp : Readable P)
    (hq : Readable Q) (o : O) :
    readout (decode ∘ correctPair) (fun t => errorOp P Q (v t)) o = readout decode v o := by
  apply sum_congr rfl
  intro t _
  let T := Gadget.twoBlockPauli (P,Q)
  rw [← Equiv.sum_comp (Equiv.addRight T.x)
    (fun x => if (decode ∘ correctPair) x = o then Complex.normSq (errorOp P Q (v t) x) else 0)]
  apply sum_congr rfl
  intro x _
  change (if decode (correctPair (x + T.x)) = o then
    Complex.normSq ((Pauli.toMatrix T *ᵥ v t) (x + T.x)) else 0) = _
  rw [monomial]
  by_cases hz : v t x = 0
  · simp [hz]
  · have fix : correctPair (x + T.x) = x := by
      funext ⟨b,j⟩
      cases b
      · exact congrFun (correct_add _ (supported_word (hv t) hz false) P hp) j
      · exact congrFun (correct_add _ (supported_word (hv t) hz true) Q hq) j
    rw [fix]

end Steane713.Syndrome.WaitHistory
