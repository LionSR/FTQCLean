/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteanePrepInstrument
import FTQCLean.FT.Threshold.SteaneBareReadout

/-! # Syndrome and logical output of a noisy preparation

The comparison uses the fixed Hamming representatives of the existing
Steane decoder. Every history produces a signed bare Pauli on the prepared
qubit. For an accepted attempt with at most one physical fault only its
central phase can survive decoding. -/

open Matrix Finset QuantumCircuit Steane713.Ancilla.FactoryHistory
open Steane713.Syndrome Steane713.Syndrome.HadamardRect Steane713.Syndrome.CNOT
open Steane713.Syndrome.PauliHistory Steane713.Syndrome.Extraction

namespace Steane713.Ancilla.Preparation

def normal (P : Pauli Wire) : Normal :=
  ⟨(representative (syndromeOf P))⁻¹ * P, residual_normalizes P⟩

def label (a : Axis) (v : Seed) : Bare.Label := Bare.project (normal (frame a v))

noncomputable def basisKet (a : Axis) : F2 → ℂ := BareRead.basis a *ᵥ Pi.single 0 1

theorem ideal_encoded (a : Axis) : ideal a = BareRead.encode (basisKet a) := by
  have vacuum : BareRead.encode (Pi.single 0 1) = zeroKet := by
    simp [BareRead.encode, Pi.single_apply, ite_smul]
    rfl
  exact (congrArg (basisMap a) vacuum.symm).trans (BareRead.rotated a _)

private theorem ideal_mem (a : Axis) : ideal a ∈ code.codeSpace := by
  have hz := code.codeSpace.smul_mem scale (Gadget.steaneZeroState_mem_codeSpace css)
  cases a
  · exact hz
  · exact hadamard_encoded hz

private theorem whole_le (v : BareRead.Bank) :
    (BareRead.whole v).weight ≤ (finishSites v).card := by
  rw [GenPauli.weight_eq_card_support]
  apply card_le_card
  intro j hj
  apply mem_filter.mpr ⟨mem_univ _,?_⟩
  intro eq
  simp [BareRead.whole,signed,BareRead.exponents,pauli,xz,GenPauli.mem_support,eq] at hj

private theorem turned_weight (a : Axis) (P : Pauli Wire) : (inBasis a P).weight = P.weight := by
  cases a
  · rfl
  · simp only [GenPauli.weight_eq_card_support]
    apply congrArg Finset.card
    ext i
    simp [inBasis, GenPauli.mem_support, Pauli.transversalHFun, or_comm]

theorem accepted_small (a : Axis) (v : Seed) (budget : v.path.card ≤ 1)
    (ok : accepts (verifierFrame v.history).x = true) : (frame a v).weight ≤ 1 := by
  rw [Seed.path, card_disjSum] at budget
  have bound : (representativeOf (candidate v.history)).weight ≤ v.history.charged.card := by
    by_cases empty : v.history.charged = ∅
    · rw [eq_zero_of_empty empty,clean_frames.1]
      decide +kernel
    · exact (accepted_representative (by omega) ok).trans
        (card_pos.mpr (ne_empty_iff_nonempty.mp empty))
  exact (GenPauli.weight_mul_le _ _).trans (by rw [turned_weight]; have := whole_le v.finish; omega)

theorem small_normal {P : Pauli Wire} (small : P.weight ≤ 1) :
    (normal P).val = Pauli.scalar P.phase := by
  have hxz : (xz P.x P.z).weight = P.weight := by
    simp only [GenPauli.weight_eq_card_support]
    apply congrArg Finset.card
    ext j
    simp [xz,GenPauli.mem_support]
  obtain ⟨hx,hz⟩ := decode_components (hxz.le.trans small)
  have word : representative (syndromeOf P) = xz P.x P.z := by
    simp [representative,syndromeOf,hx,hz]
  have parts : xz P.x P.z * Pauli.scalar P.phase = P := by
    ext <;> simp [xz]
  change (representative (syndromeOf P))⁻¹ * P = _
  rw [word]
  exact inv_mul_eq_iff_eq_mul.mpr parts.symm

/-- All nonzero accepted one-fault outputs have the exact intended logical ket
up to the recorded Pauli phase. A harmless nontrivial syndrome is retained. -/
theorem accepted_scalar (a : Axis) (v : Seed) (budget : v.path.card ≤ 1)
    (ok : accepts (verifierFrame v.history).x = true) :
    label a v = Pauli.scalar (frame a v).phase := by
  have eq := small_normal (accepted_small a v budget ok)
  ext <;> simp [label,Bare.project,eq,parity]

end Steane713.Ancilla.Preparation
