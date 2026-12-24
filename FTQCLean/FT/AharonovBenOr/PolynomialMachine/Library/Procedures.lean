/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Library.Library
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Simulation

/-!
# Theorem 6 of Aharonov and Ben-Or

Every gate of the alphabet `𝒢₂` for polynomial codes has a fault-tolerant procedure on encoded
blocks, and so have encoding, decoding and error correction. One fault affects at most one letter of
every block at the end.

* `gate_procedure`: the gates, together with the addition and the removal of a qudit,
* `encode_procedure`: the word `a a ⋯ a` becomes the encoded state `S_a`,
* `decode_procedure`: the encoded state `S_a` becomes the word `a a ⋯ a`,
* `repair_procedure` and `repair_channel`: error correction.

The procedures are circuits over the alphabet itself. They contain no measurement. The degree `d` of
the polynomials is at least `2`: at `d = 1` the code, of length `3 d + 1`, corrects no error.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open LevelReduction ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame RecoveryFaultSets

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {G : Alphabet (fieldPorts p)}

/-! ### Procedures for the gates of an alphabet

Here `E` is the encoder of any block code. A gate which is a unitary needs a program which carries
encoded states to encoded states and keeps errors in their columns. For the removal of a letter
every program without outputs will do.
-/

section

variable {E : Matrix (I → ZMod p) (ZMod p) ℂ} (hE : Eᴴ * E = 1)

include hE

theorem gate_of_moves {A B : Ports} {P : Program G ((raw A).many I) ((raw B).many I)}
    {V : Act (fieldPorts p) B A} (hV : (KrausFamily.single V).IsTP)
    (h : Moves P 1 ((raw A).encoded (I := I) (blockEncoder E))
      ((raw B).encoded (I := I) (blockEncoder E) * V)) :
    FaultTolerant P 1 ((raw A).encoded (I := I) (blockEncoder E))
      ((raw B).encoded (I := I) (blockEncoder E)) (KrausFamily.single V) := by
  refine Moves.faultTolerant h (encoded_gram hE _) (encoded_gram hE _) ?_
  rwa [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single] at hV

theorem discard_procedure
    (P : Program G ((raw one).many I) ((raw (p := p) LevelReduction.start).many I)) :
    FaultTolerant P 1 ((raw one).encoded (I := I) (blockEncoder E))
      ((raw LevelReduction.start).encoded (I := I) (blockEncoder E))
        (traceWord (fieldPorts p) one) := by
  let : Unique (LevelReduction.Wire LevelReduction.start (fieldPorts p)) :=
    ⟨⟨fun e => Empty.elim e⟩, fun _ => funext fun e => Empty.elim e⟩
  refine FaultTolerant.of_unique (Y := LevelReduction.Wire LevelReduction.start (fieldPorts p))
    (K := LevelReduction.Wire LevelReduction.start (fieldPorts p)) _ (encoded_gram hE _)
      (encoded_gram hE _) (traceWord_tp (fieldPorts p) one) ?_ 1
  symm
  rw [eq_top_iff]
  intro T _
  have ht : T = ∑ x, T default x • (traceWord (fieldPorts p) one).op x := by
    ext e y
    rw [Subsingleton.elim e default, Matrix.sum_apply]
    simp [traceWord]
  rw [ht]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

end

variable [Nonempty I] {b : Bool}

/-- A gate of the field in every column. -/
def fieldGates (D : I → FieldGate p b) :
    Program (polynomialAlphabet p) ((raw (width b)).many I) ((raw (width b)).many I) :=
  (Program.Batch.assemble (t := 1) (fun i => fieldStep (D i)) fun _ => rfl).program

theorem fieldGates_moves {E : Matrix (I → ZMod p) (ZMod p) ℂ} {D : I → FieldGate p b}
    {V : Act (fieldPorts p) (width b) (width b)}
    (h : Encodes (blockEncoder E) (fun i => (D i).matrix) V) :
    Moves (fieldGates D) 1 ((raw (width b)).encoded (I := I) (blockEncoder E))
      ((raw (width b)).encoded (I := I) (blockEncoder E) * V) :=
  Encodes.moves (H := fieldLayout p b) h _ fun _ => (field_exact _).line

/-- Every unitary gate of the alphabet has a program on encoded blocks, if the field gates act
column by column, and if there are programs for the Fourier transforms, for the Toffoli gate and for
the preparation of the letter `0`. -/
theorem gate_moves {E : Matrix (I → ZMod p) (ZMod p) ℂ}
    (hf : ∀ {b : Bool} (g : FieldGate p b), ∃ D : I → FieldGate p b,
      Encodes (blockEncoder E) (fun i => (D i).matrix) g.matrix)
    (hr : ∀ a, ∃ P : Program (polynomialAlphabet p) ((cell p).many I) ((cell p).many I),
      Moves P 1 E (E * weightedFourier p a))
    (ht : ∃ P : Program (polynomialAlphabet p) ((threeCells p).many I) ((threeCells p).many I),
      Moves P 1 (paired (paired E E) E) (paired (paired E E) E * forwardMatrix (tripleAdd p)))
    (hb : ∃ P : Program (polynomialAlphabet p) (vacuum p) ((cell p).many I),
      Source P (E * freshState (0 : ZMod p)) 1) :
    ∀ g : (polynomialAlphabet p).Symbol, g ≠ Sum.inr Extra.discard →
      ∃ P : Program (polynomialAlphabet p) ((raw ((polynomialAlphabet p).input g)).many I)
          ((raw ((polynomialAlphabet p).output g)).many I),
        ∃ V : Act (fieldPorts p) ((polynomialAlphabet p).output g) ((polynomialAlphabet p).input g),
          (polynomialAlphabet p).gate g = KrausFamily.single V ∧
            Moves P 1 ((raw ((polynomialAlphabet p).input g)).encoded (I := I) (blockEncoder E))
              ((raw ((polynomialAlphabet p).output g)).encoded (I := I) (blockEncoder E) * V)
  | .inl ⟨_, g⟩, _ => by
    obtain ⟨D, hD⟩ := hf g
    exact ⟨fieldGates D, g.matrix, rfl, fieldGates_moves hD⟩
  | .inr (.fourier a), _ => by
    obtain ⟨P, hP⟩ := hr a
    refine ⟨_, rotation a, rfl, Moves.wires (L := cell p) (M := cell p) (P := P) ?_⟩
    have h : (cell p).encoded (I := I) (blockEncoder E) = E := cell_encoded
    exact (congrArg₂ (Moves P 1) h (congrArg (· * weightedFourier p a) h)).mpr hP
  | .inr .toffoli, _ => by
    obtain ⟨P, hP⟩ := ht
    refine ⟨_, forwardMatrix (productShift p), rfl, Moves.wires (L := threeCells p)
      (M := threeCells p) (P := P) ?_⟩
    have h : (threeCells p).encoded (I := I) (blockEncoder E) = paired (paired E E) E :=
      three_encoded _
    exact (congrArg₂ (Moves P 1) h (congrArg₂ (· * ·) h triple_gate)).mpr hP
  | .inr .blank, _ => by
    obtain ⟨P, hP⟩ := hb
    refine ⟨_, blankVector p, rfl, Moves.wires (L := vacuum p) (M := cell p)
      (P := liftSource P) ?_⟩
    have h : (cell p).encoded (I := I) (blockEncoder E) = E := cell_encoded
    exact (congrArg (Moves (liftSource P) 1 _) (congrArg₂ (· * ·) h zero_read)).mpr (hP.moves _)
  | .inr .discard, h => absurd rfl h

/-- Every gate of the alphabet has a fault-tolerant procedure, under the same conditions. -/
theorem gate_procedures {E : Matrix (I → ZMod p) (ZMod p) ℂ} (hE : Eᴴ * E = 1)
    (hf : ∀ {b : Bool} (g : FieldGate p b), ∃ D : I → FieldGate p b,
      Encodes (blockEncoder E) (fun i => (D i).matrix) g.matrix)
    (hr : ∀ a, ∃ P : Program (polynomialAlphabet p) ((cell p).many I) ((cell p).many I),
      Moves P 1 E (E * weightedFourier p a))
    (ht : ∃ P : Program (polynomialAlphabet p) ((threeCells p).many I) ((threeCells p).many I),
      Moves P 1 (paired (paired E E) E) (paired (paired E E) E * forwardMatrix (tripleAdd p)))
    (hb : ∃ P : Program (polynomialAlphabet p) (vacuum p) ((cell p).many I),
      Source P (E * freshState (0 : ZMod p)) 1) (g : (polynomialAlphabet p).Symbol) :
    ∃ P : Program (polynomialAlphabet p) ((raw ((polynomialAlphabet p).input g)).many I)
        ((raw ((polynomialAlphabet p).output g)).many I),
      FaultTolerant P 1 ((raw ((polynomialAlphabet p).input g)).encoded (I := I) (blockEncoder E))
        ((raw ((polynomialAlphabet p).output g)).encoded (I := I) (blockEncoder E))
          ((polynomialAlphabet p).gate g) := by
  by_cases hg : g = Sum.inr Extra.discard
  · subst hg
    let P : Program (polynomialAlphabet p) (raw one) (raw LevelReduction.start) :=
      Program.vertex (G := polynomialAlphabet p) (Sum.inr Extra.discard) (Equiv.refl _)
        (Equiv.refl _)
    exact ⟨(Program.Batch.assemble (t := 1) (fun _ : I => P) fun _ => rfl).program,
      discard_procedure hE _⟩
  obtain ⟨P, V, hV, hm⟩ := gate_moves hf hr ht hb g hg
  exact ⟨P, hV ▸ gate_of_moves hE (hV ▸ (polynomialAlphabet p).complete g) hm⟩

/-! ### Decoding, and error correction of noise -/

omit [Nonempty I] in
theorem Moves.decode_procedure {E : Matrix (I → ZMod p) (ZMod p) ℂ} (hE : Eᴴ * E = 1)
    {P : Program G ((cell p).many I) ((cell p).many I)} {a : ZMod p}
    (h : Moves P 1 (E * freshState a) (freshState fun _ : I => a)) :
    FaultTolerant P 1 (E * freshState a) (freshState fun _ : I => a) (KrausFamily.single 1) := by
  refine Moves.faultTolerant (W := 1) ?_ ?_ (fresh_gram _) (by simp)
  · rwa [Matrix.mul_one]
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ, hE, Matrix.one_mul,
    fresh_gram]

omit [Nonempty I] in
/-- If the operators of `P` send every operator of the noise on encoded states to a multiple of the
encoder, then `P` corrects the noise. -/
theorem noise_corrected {E : Matrix (I → ZMod p) (ZMod p) ℂ} (hE : Eᴴ * E = 1)
    {P : Program G ((cell p).many I) ((cell p).many I)}
    {N : KrausFamily (I → ZMod p) (I → ZMod p)} (hN : N.IsTP)
    (h : ∀ T, P.act 0 T → ∀ i, ∃ z : ℂ, T * (N.op i * E) = z • E)
    (ρ : Matrix (ZMod p) (ZMod p) ℂ) :
    P.ideal.map (N.map (E * ρ * Eᴴ)) = E * ρ * Eᴴ := by
  have h₁ := channel_map (P.ideal_tp.comp hN) hE hE (fun i => ?_) ρ
  · rwa [KrausFamily.map_comp] at h₁
  change ∃ z : ℂ, (P.ideal.op i.1 * N.op i.2) * E = _
  rw [Matrix.mul_assoc]
  exact h _ (P.ideal_act i.1) i.2

end

end FTQCLean.AharonovBenOr.PolynomialMachine

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  (f : PolynomialFrame I p)

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wd" => (I → ZMod p)
local notation "Letters" => Layout.many I (cell p)
local notation "Low" => reedSolomon f.points (f.degree + 1)

variable [Nonempty I]

local notation "Γi" => positionsOf I

/-! ### The gates -/

/-- **Theorem 6**, the gates. The alphabet contains `𝒢₂`: the shifts, the addition of one qudit to
another, the exchange, the multiplications, the phase rotations, the Fourier transforms and the
generalized Toffoli gate. It also contains the preparation and the removal of a qudit, waiting, and
three gates which are products of gates of `𝒢₂`. -/
theorem gate_procedure (hd : 2 ≤ f.degree) (g : (G₁).Symbol) :
    ∃ P : LevelReduction.Program G₁ ((raw ((G₁).input g)).many I) ((raw ((G₁).output g)).many I),
      FaultTolerant P 1 ((raw ((G₁).input g)).encoded f.encoder)
        ((raw ((G₁).output g)).encoded f.encoder) ((G₁).gate g) := by
  refine gate_procedures f.encodeWord_gram (fun g => ⟨f.angles g, f.lemma_one g⟩)
    (fun a => ⟨f.physicalFourier a, f.physical_fourier_moves hd a⟩)
      ⟨f.physicalToffoli, f.toffoli_moves hd⟩
        ⟨verified (zeroLabelCode f.points f.nz f.degree), ?_⟩ g
  rw [zero_encoded]
  exact verified_source _

/-! ### Encoding and decoding -/

/-- **Theorem 6**, encoding: the word `a a ⋯ a` becomes the encoded state of `a`. -/
theorem encode_procedure (a : κ) :
    FaultTolerant f.writeWord 1 (freshState fun _ : I => a) f.encodeWord
      (KrausFamily.single (freshState a)) :=
  Moves.faultTolerant (f.write_moves a) (fresh_gram _) f.encodeWord_gram (fresh_gram _)

/-- Every column computes the label of the block and adds it to a fresh qudit. -/
def decoder : LevelReduction.Program G₁ Letters Letters := readOut f.reportWord

theorem decoder_moves (hd : 1 ≤ f.degree) (a : κ) :
    Moves f.decoder 1 (f.encodeWord * freshState a) (freshState fun _ : I => a) := by
  refine readOut_moves fun r h s hs w hw => ?_
  have hl : f.degree < Fintype.card I := by rw [f.length]; omega
  obtain ⟨hm, he⟩ : r ∈ Low ∧ f.evalWord r = a := by
    by_contra hn
    refine h ?_
    rw [fresh_column]
    exact (f.label_entry hl a r).trans (ite_eq_right hn)
  exact (f.read_agrees hl (by rw [f.length]; omega) hm hw).trans he

/-- **Theorem 6**, decoding: the encoded state of `a` becomes the word `a a ⋯ a`. -/
theorem decode_procedure (hd : 1 ≤ f.degree) (a : κ) :
    FaultTolerant f.decoder 1 (f.encodeWord * freshState a) (freshState fun _ : I => a)
      (KrausFamily.single 1) :=
  Moves.decode_procedure f.encodeWord_gram (f.decoder_moves hd a)

/-! ### Error correction -/

/-- **Theorem 6**, error correction: it does not change encoded states, and one fault leaves errors
in one letter. -/
theorem repair_procedure (hd : 2 ≤ f.degree) :
    FaultTolerant f.physicalRepair 1 f.encodeWord f.encodeWord (KrausFamily.single 1) := by
  refine Moves.faultTolerant (W := 1) ?_ f.encodeWord_gram f.encodeWord_gram (by simp)
  have h := f.repair_moves (a := 0) (b := 1) (by omega) le_rfl (e := 0) (z := 0)
    (by simp) (by simp)
  have he : f.disturbed 0 0 = f.encodeWord := by
    rw [disturbed, shiftWord_zero, Matrix.one_mul]
  rw [Matrix.mul_one]
  rwa [he] at h

/-- **Theorem 6**, error correction: without faults it corrects every noise on at most `d / 2`
letters of a block. The noise is an arbitrary channel on the letters `s`. -/
theorem repair_channel {s : Finset I} (hs : 2 * s.card ≤ f.degree) {N : KrausFamily Wd Wd}
    (hN : N.IsTP) (hn : ∀ i, Matrix.IsSupportedOn (X := fun _ : I => κ) (N.op i) s)
    (ρ : Matrix κ κ ℂ) :
    f.physicalRepair.ideal.map (N.map (f.encodeWord * ρ * (f.encodeWord)ᴴ)) =
      f.encodeWord * ρ * (f.encodeWord)ᴴ := by
  refine noise_corrected f.encodeWord_gram hN (fun T hT i => ?_) ρ
  exact f.sector_zero (f.repair_sector (a := s.card) (by omega) (by omega) hT
    (f.site_sector ((hn i).mem_siteErrors le_rfl)))

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
