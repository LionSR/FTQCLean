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

theorem toffoli_encoded (hd : 2 ≤ f.degree) :
    Moves f.physicalToffoli 1 ((threeCells p).encoded f.encoder)
      ((threeCells p).encoded f.encoder *
        (threeCells p).readGate (threeCells p) (forwardMatrix (productShift p))) := by
  rw [f.triple_encoded, triple_gate]
  exact f.toffoli_moves hd

/-- The unitary gates and the preparation of a qudit. -/
theorem gate_moves (hd : 2 ≤ f.degree) : ∀ g : (G₁).Symbol, g ≠ Sum.inr Extra.discard →
    ∃ P : LevelReduction.Program G₁ ((raw ((G₁).input g)).many I) ((raw ((G₁).output g)).many I),
      ∃ V : Act Σp ((G₁).output g) ((G₁).input g), (G₁).gate g = KrausFamily.single V ∧
        Moves P 1 ((raw ((G₁).input g)).encoded f.encoder)
          ((raw ((G₁).output g)).encoded f.encoder * V)
  | .inl ⟨b, g⟩, _ => ⟨(f.fieldLayer g).program, g.matrix, rfl,
      Encodes.moves (H := fieldLayout p b) (f.lemma_one g) (f.fieldLayer g)
        (fun _ => (field_exact _).line)⟩
  | .inr (.fourier a), _ => by
    refine ⟨_, rotation a, rfl, Moves.wires (L := cell p) (M := cell p)
      (P := f.physicalFourier a) ?_⟩
    rw [cell_encoded]
    exact f.physical_fourier_moves hd a
  | .inr .toffoli, _ => by
    refine ⟨_, forwardMatrix (productShift p), rfl, Moves.wires (L := threeCells p)
      (M := threeCells p) (P := f.physicalToffoli) ?_⟩
    exact f.toffoli_encoded hd
  | .inr .blank, _ => by
    refine ⟨_, blankVector p, rfl, Moves.wires (L := vacuum p) (M := cell p)
      (P := f.blankBody) ?_⟩
    rw [cell_encoded, zero_read, zero_encoded]
    exact (verified_source _).moves _
  | .inr .discard, h => absurd rfl h

/-- **Theorem 6**, the gates. The alphabet contains `𝒢₂`: the shifts, the addition of one qudit to
another, the exchange, the multiplications, the phase rotations, the Fourier transforms and the
generalized Toffoli gate. It also contains the preparation and the removal of a qudit, waiting, and
three gates which are products of gates of `𝒢₂`. -/
theorem gate_procedure (hd : 2 ≤ f.degree) (g : (G₁).Symbol) :
    ∃ P : LevelReduction.Program G₁ ((raw ((G₁).input g)).many I) ((raw ((G₁).output g)).many I),
      FaultTolerant P 1 ((raw ((G₁).input g)).encoded f.encoder)
        ((raw ((G₁).output g)).encoded f.encoder) ((G₁).gate g) := by
  have hE (A : Ports) := encoded_gram (I := I) (E := f.encoder) f.encodeWord_gram (raw (p := p) A)
  by_cases hg : g = Sum.inr Extra.discard
  · subst hg
    let P : LevelReduction.Program G₁ (raw one) (raw LevelReduction.start) :=
      LevelReduction.Program.vertex (G := G₁) (Sum.inr Extra.discard) (Equiv.refl _) (Equiv.refl _)
    let b : LevelReduction.Program.Batch (fun _ : I => P) 1 :=
      LevelReduction.Program.Batch.assemble _ fun _ => rfl
    let : Unique (LevelReduction.Wire LevelReduction.start Σp) :=
      ⟨⟨fun e => Empty.elim e⟩, fun _ => funext fun e => Empty.elim e⟩
    refine ⟨b.program, FaultTolerant.of_unique (Y := LevelReduction.Wire LevelReduction.start Σp)
      (K := LevelReduction.Wire LevelReduction.start Σp) _ (hE _) (hE _) (traceWord_tp Σp one)
      ?_ 1⟩
    symm
    rw [eq_top_iff]
    intro T _
    have ht : T = ∑ x, T default x • (traceWord Σp one).op x := by
      ext e y
      rw [Subsingleton.elim e default, Matrix.sum_apply]
      simp [traceWord]
    rw [ht]
    exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  obtain ⟨P, V, hV, hm⟩ := f.gate_moves hd g hg
  refine ⟨P, hV ▸ Moves.faultTolerant hm (hE _) (hE _) ?_⟩
  have ht := (G₁).complete g
  rwa [hV, KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single] at ht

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
      (KrausFamily.single 1) := by
  refine Moves.faultTolerant (W := 1) ?_ ?_ (fresh_gram _) (by simp)
  · rw [Matrix.mul_one]
    exact f.decoder_moves hd a
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (f.encodeWord)ᴴ,
    f.encodeWord_gram, Matrix.one_mul, fresh_gram]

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
  have h := channel_map (f.physicalRepair.ideal_tp.comp hN) f.encodeWord_gram f.encodeWord_gram
    (fun i => ?_) ρ
  · rwa [KrausFamily.map_comp] at h
  change ∃ z : ℂ, (f.physicalRepair.ideal.op i.1 * N.op i.2) * f.encodeWord = _
  rw [Matrix.mul_assoc]
  exact f.sector_zero (f.repair_sector (a := s.card) (by omega) (by omega)
    (f.physicalRepair.ideal_act i.1) (f.site_sector ((hn i.2).mem_siteErrors le_rfl)))

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
