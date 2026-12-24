/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CSSMachine.Procedures
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Library.CodeLibrary

/-!
# A timed library for the CSS codes of Section 4 of Aharonov and Ben-Or

Let `C` be the punctured code of a self-dual binary code whose weights are divisible by four.

* `correct_reset`: without faults, error correction sends every state of the block, encoded or not,
  to an encoded state. This needs no assumption on the distance.
* `correct_damaged`: if the distance is at least `2 (a + b) + 1`, error correction with `b ≤ 1`
  faults sends a state with errors on `a` bits to a state with errors on `b` bits.
* `exists_library`: if the distance is at least five, there is a book of circuits over the alphabet
  `𝒢₁`, one for every gate and all of the same duration, which satisfies the local rule for one
  fault. Distance five is the case `a = b = 1` of the bound: error correction may meet an error on
  one bit of its input and a fault of its own.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.CSSMachine

open LevelReduction ReversibleArithmetic PolynomialMachine TwoBlockSumBoundary.PolynomialFrame
  RecoveryFaultSets NativeReset

noncomputable section

local notation "κ" => ZMod 2

instance cssSymbols : Fintype cssAlphabet.Symbol :=
  inferInstanceAs (Fintype (Option (polynomialAlphabet 2).Symbol))

/-- Every gate has an input or an output. -/
theorem css_used : ∀ g : cssAlphabet.Symbol,
    1 ≤ max (Fintype.card (cssAlphabet.input g)) (Fintype.card (cssAlphabet.output g))
  | none => (show 1 ≤ Fintype.card Unit by decide).trans (le_max_left _ _)
  | some g => polynomial_used g

namespace DoublyEvenCode

variable {I : Type} [Fintype I] [DecidableEq I] (C : DoublyEvenCode I)

local notation "E" => encode C
local notation "F" => weightedFourierCircuit 2 fun _ : I => 1

/-! ### Error correction prepares encoded states -/

theorem check_le : C.check ≤ C.punctured := fun x hx =>
  C.mem_punctured.mpr ⟨0, by rwa [show (x - fun _ => 0) = x from sub_zero x]⟩

/-- A state on the words of the code which is invariant under the dual code is encoded. -/
theorem encoded_of_invariant {v : (I → κ) → ℂ} (h : Inside C.punctured v)
    (hv : Invariant C.check v) : ∃ a : κ → ℂ, v = E *ᵥ a := by
  refine ⟨fun a => (syndromeAmplitude C.check.toAddSubgroup)⁻¹ * v fun _ => a, funext fun x => ?_⟩
  rw [Matrix.mulVec, dotProduct]
  by_cases hx : x ∈ C.punctured
  · obtain ⟨a, ha⟩ := C.mem_punctured.mp hx
    have hs := C.sum_of_code (C.mem_coset.mp ha)
    rw [Fintype.sum_eq_single a fun b hb => mul_eq_zero_of_left (Classical.byContradiction fun h =>
      hb ((C.sum_of_encode h).symm.trans hs)) _]
    rw [show E x a = syndromeAmplitude C.check.toAddSubgroup from ite_eq_left ha,
      mul_inv_cancel_left₀ (amp_nonzero _), ← hv (fun _ => a) _ ha, add_sub_cancel]
  rw [sum_eq_zero fun a _ => mul_eq_zero_of_left (C.encode_supported x hx a) _]
  exact Classical.byContradiction fun hn => hx (h x hn)

/-- The Fourier transform of a state on the words of the code is invariant under the dual code. -/
theorem fourier_invariant {v : (I → κ) → ℂ} (h : Inside C.punctured v) :
    Invariant C.check ((F).op *ᵥ v) := by
  have ht := referenceFourier_invariant_of_support (R := Unit) (fun _ => 1) C.check C.punctured
    (fun t ht x hx => (sum_congr rfl fun i _ => congrArg (x i * ·) (one_mul (t i))).trans
      (LinearCode.mem_dual.mp ht x hx)) (fun a => v a.2) fun a => h a.2
  intro x z hz
  have he := ht () x z hz
  rw [referenceWeightedFourier, referenceWord_mulVec, referenceWord_mulVec] at he
  exact he

/-- The inverse Fourier transform of an encoded state is encoded. -/
theorem encode_inverse : (F).opᴴ * E = E * (weightedFourier 2 1)ᴴ := by
  have hF : (F).opᴴ * (F).op = 1 := Matrix.mem_unitaryGroup_iff'.mp (F).op_mem_unitaryGroup
  have hW : weightedFourier 2 1 * (weightedFourier 2 1)ᴴ = 1 := (weightedFourier_unitary 2 1).2
  calc (F).opᴴ * E = (F).opᴴ * (E * (weightedFourier 2 1 * (weightedFourier 2 1)ᴴ)) := by
        rw [hW, Matrix.mul_one]
    _ = (F).opᴴ * (F).op * E * (weightedFourier 2 1)ᴴ := by
        rw [← Matrix.mul_assoc E, ← C.encode_fourier]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hF, Matrix.one_mul]

variable [Nonempty I]

/-- Without faults, error correction sends every state of a block to an encoded state. -/
theorem correct_reset {A : Matrix (I → κ) (I → κ) ℂ} (hA : C.correct.act 0 A) :
    ∃ L, A = E * L := by
  obtain ⟨B, D, hB, hD, rfl⟩ := LevelReduction.Program.seq_clean hA
  obtain ⟨T, R, hT, hR, rfl⟩ := LevelReduction.Program.seq_clean hB
  obtain ⟨P, U, hP, hU, rfl⟩ := LevelReduction.Program.seq_clean hT
  rw [spin_exact _ _ hU, spin_exact _ _ hD, negative_weight,
    ← QuantumCircuit.UnitaryCircuit.op_adjoint]
  have h (v : (I → κ) → ℂ) : ∃ a, ((F).adjoint.op * (R * ((F).op * P))) *ᵥ v = E *ᵥ a := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    obtain ⟨a, ha⟩ := C.encoded_of_invariant (dit_inside C.punctured hR _)
      (dit_preserves C.punctured hR C.check_le (C.fourier_invariant (dit_inside C.punctured hP v)))
    rw [ha, QuantumCircuit.UnitaryCircuit.op_adjoint, Matrix.mulVec_mulVec, C.encode_inverse,
      ← Matrix.mulVec_mulVec]
    exact ⟨_, rfl⟩
  choose a ha using fun y => h (Pi.single y 1)
  refine ⟨Matrix.of fun b y => a y b, Matrix.ext fun x y => ?_⟩
  exact (congrFun (Matrix.mulVec_single_one _ y) x).symm.trans (congrFun (ha y) x)

/-- Error correction with `b ≤ 1` faults of an encoded state with errors on `a` bits leaves errors
on `b` bits. -/
theorem correct_damaged {a b : ℕ} (hb : b ≤ 1)
    (hd : ((2 * (a + b) + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C.punctured : Set (I → κ)))
    {A : Matrix (I → κ) (I → κ) ℂ} (hA : C.correct.act b A) {s : Finset I} (hs : s.card ≤ a)
    {T : Matrix (I → κ) κ ℂ} (hT : T ∈ Window s E) : A * T ∈ damaged E b := by
  refine mul_span ?_ (window_pauli hT)
  rintro _ ⟨e, z, he, hz, rfl⟩
  have hn {x : I → κ} (hx : ∀ i ∉ s, x i = 0) : hammingNorm x ≤ a :=
    (card_le_card (s := univ.filter (x · ≠ 0)) fun i hi =>
      by_contra fun h => (mem_filter.mp hi).2 (hx i h)).trans hs
  obtain ⟨t, ht, hm⟩ := recovery_disturbed C.encode_supported C.encode_fourier hb hd (hn he) (hn hz)
    le_rfl hA
  have h := hm (t := ∅) _ (by simp) (window_unit _ _)
  rw [union_empty] at h
  exact window_damaged ht h

/-! ### The library -/

/-- Error correction as a program over the alphabet `𝒢₁`. -/
def repair : Program cssAlphabet ((cell 2).many I) ((cell 2).many I) :=
  C.correct.adjoin (S := quarterGate) (hS := quarter_gram)

theorem repair_reset {A : Matrix (I → κ) (I → κ) ℂ} (hA : C.repair.act 0 A) : ∃ L, A = E * L :=
  C.correct_reset (Program.adjoin_act hA)

theorem repair_corrects {q : ℕ}
    (hq : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C.punctured : Set (I → κ))) :
    Corrects C.repair q E E := fun _ hA =>
  recovery_corrects C.encode_supported C.encode_fourier hq (Program.adjoin_act hA)

variable (hd : 5 ≤ ClassicalCode.minDist (C.punctured : Set (I → ZMod 2)))
include hd

omit [Nonempty I] in
theorem three_le : 3 ≤ ClassicalCode.minDist (C.punctured : Set (I → ZMod 2)) :=
  (show (3 : ℕ∞) ≤ 5 by decide).trans hd

/-- The coding of a block: the encoder, with arbitrary operators on one bit as errors, and the
decoder which corrects the errors first. -/
def coding : Coding (fieldPorts 2) (Ports.of I) :=
  repairCoding (f := C.read) C.encode_gram (fun _ => C.repair_reset)
    (C.repair_corrects (q := 1) (C.three_le hd))
      fun _ _ h _ hs _ hw => C.read_encode (C.three_le hd) h hs hw

theorem coding_site : SiteCode (C.coding hd) 1 := repairCoding_site _ _ _ _

theorem coding_bank : RepairBank (C.coding hd) C.repair.net := by
  refine repairCoding_bank _ _ _ _ fun n hn A hA s hs T hT => ?_
  have h := C.correct_damaged (a := 1) hn (le_trans (by norm_cast; omega) hd)
    (Program.adjoin_act hA) hs hT
  exact iSup_le (fun t => window_damaged (t.property.trans hn)) h

/-- Every gate of the alphabet `𝒢₁` has a program on encoded blocks. -/
theorem exists_implements (g : cssAlphabet.Symbol) :
    ∃ P, Implements (I := I) (blockEncoder E) g P := by
  rcases g with _ | g
  · exact ⟨quarterLayer I, .inl ⟨quarterGate, Submodule.subset_span ⟨(), rfl⟩, C.quarter_moves⟩⟩
  by_cases hg : g = Sum.inr Extra.discard
  · subst hg
    let P : Program cssAlphabet (raw one) (raw LevelReduction.start) :=
      Program.vertex (G := cssAlphabet) (some (Sum.inr Extra.discard)) (Equiv.refl _)
        (Equiv.refl _)
    exact ⟨(Program.Batch.assemble (t := 1) (fun _ : I => P) fun _ => rfl).program,
      .inr ⟨inferInstanceAs (IsEmpty Empty), top_unique fun T _ => traceWord_span T⟩⟩
  have ha (a : κˣ) : a = 1 := Subsingleton.elim _ _
  have h₃ := C.three_le hd
  obtain ⟨P, V, hV, hm⟩ := gate_moves (fun g => ⟨fun _ => g, C.encodes_field g⟩)
    (fun a => ⟨turn I, ha a ▸ C.turn_moves⟩)
      ⟨toffoli C C.productSource, C.toffoli_moves h₃ (C.product_source h₃)⟩
        ⟨verified C.check, C.encode_zero ▸ verified_source _⟩ g hg
  refine ⟨P.adjoin, .inl ⟨V, ?_, hm.adjoin quarterGate quarter_gram⟩⟩
  change V ∈ alphabetSpace (polynomialAlphabet 2) g
  rw [alphabetSpace, hV]
  exact Submodule.subset_span ⟨(), rfl⟩

/-- **A library for the CSS codes of Section 4.** If the distance of the punctured code is at least
five, there is a book of circuits over the alphabet `𝒢₁`, all of the same duration, in which every
circuit with at most one fault acts as its gate between blocks with errors on at most one bit. -/
theorem exists_library : ∃ m t w, ∃ P : Book cssAlphabet (Ports.of I) m,
    P.LocalRule (C.coding hd).full.cut 1 ∧ P.Schedule t w :=
  exists_book (C.coding_site hd) (waits_polynomial.adjoin quarterGate quarter_gram)
    (C.coding_bank hd) css_used (C.exists_implements hd)

end DoublyEvenCode

end

end FTQCLean.AharonovBenOr.CSSMachine
