/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CSSMachine.Ancilla
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Library.Procedures

/-!
# Theorem 5 of Aharonov and Ben-Or

Let `C` be the punctured code of a self-dual binary code whose weights are divisible by four. If its
distance is at least three, every gate of the alphabet `𝒢₁` has a fault-tolerant procedure on blocks
encoded by the CSS code of `C⊥ ⊆ C`, and so have encoding, decoding and error correction. One fault
affects at most one bit of every block at the end; the paper allows four.

* `gate_procedure`: the gates, together with the addition and the removal of a bit,
* `encode_procedure`: the word `a a ⋯ a` becomes the encoded state `S_a`,
* `decode_procedure`: the encoded state `S_a` becomes the word `a a ⋯ a`,
* `repair_procedure` and `repair_channel`: error correction.

The procedures are circuits over the alphabet itself. They contain no measurement.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.CSSMachine

open LevelReduction ReversibleArithmetic PolynomialMachine TwoBlockSumBoundary.PolynomialFrame
  RecoveryFaultSets

noncomputable section

local notation "κ" => ZMod 2

/-! ### The alphabet -/

/-- The phases of the gate `|a⟩ ↦ i^a |a⟩`. -/
def quarterPhase (x : LevelReduction.Wire one (fieldPorts 2)) : ℂ :=
  if FieldGate.letter (x ()) = 0 then 1 else Complex.I

theorem quarter_norm (x : LevelReduction.Wire one (fieldPorts 2)) :
    star (quarterPhase x) * quarterPhase x = 1 := by
  unfold quarterPhase
  split_ifs <;> simp

/-- The phase rotation `|a⟩ ↦ i^a |a⟩`. -/
def quarterGate : Act (fieldPorts 2) one one := Matrix.diagonal quarterPhase

theorem quarter_gram : quarterGateᴴ * quarterGate = 1 := phase_gram quarter_norm

/-- The alphabet `𝒢₁`: the phase rotation, and the alphabet `𝒢₂` at `p = 2`, which contains NOT,
controlled NOT, the controlled phase, the Hadamard gate, the Toffoli gate, the exchange, the
preparation and the removal of a bit. The other gates of `𝒢₂` are products of these. -/
def cssAlphabet : Alphabet (fieldPorts 2) := (polynomialAlphabet 2).adjoin quarterGate quarter_gram

namespace DoublyEvenCode

variable {I : Type} [Fintype I] [DecidableEq I] (C : DoublyEvenCode I)

local notation "E" => encode C

/-! ### Gates in every column -/

theorem encodes_field {b : Bool} (g : FieldGate 2 b) :
    Encodes (blockEncoder E) (fun _ : I => g.matrix) g.matrix := by
  have h := encodes_gate C.check (w := fun _ => 1) (fun x y a b hx hy => by
    simp only [one_mul]
    exact C.dot_of_encode hx hy) g
  have h₁ : (fun _ : I => (FieldGate.weighted (1 : κ) g).matrix) = fun _ => g.matrix := by
    cases g <;> simp only [FieldGate.weighted, mul_one]
  exact (congrArg (fun T => Encodes (blockEncoder E) T g.matrix) h₁).mp h

theorem quarter_product {x : I → κ} {a : κ} (h : E x a ≠ 0) :
    ∏ i, (if x i = 0 then 1 else Complex.I) ^ 3 = if a = 0 then 1 else Complex.I := by
  have hw := C.weight_of_encode h
  have h₁ : ∏ i, (if x i = 0 then 1 else Complex.I) = Complex.I ^ hammingNorm x := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    rfl
  rw [Finset.prod_pow, h₁, ← pow_mul, Complex.I_pow_eq_pow_mod, Nat.mul_mod, hw]
  split_ifs <;> simp

/-- Three phase rotations in every column rotate the phase of the encoded bit. -/
theorem encodes_quarter :
    Encodes (blockEncoder E) (fun _ : I => quarterGate * quarterGate * quarterGate)
      quarterGate := by
  have h : quarterGate * quarterGate * quarterGate =
      Matrix.diagonal fun x => quarterPhase x ^ 3 := by
    rw [quarterGate, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact congrArg _ (funext fun x => by ring)
  rw [h]
  refine encodes_diagonal _ _ _ (fun _ x => ?_) fun x y hx => ?_
  · rw [star_pow, ← mul_pow, quarter_norm, one_pow]
  exact C.quarter_product (hx ())

variable [Nonempty I]

/-- One phase rotation. -/
def quarterStep : Program cssAlphabet (raw one) (raw one) :=
  Program.vertex (G := cssAlphabet) none (Equiv.refl _) (Equiv.refl _)

/-- Three phase rotations in every column. -/
def quarterLayer (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Program cssAlphabet ((raw one).many I) ((raw one).many I) :=
  (Program.Batch.assemble (t := 3) (fun _ : I => (quarterStep.seq quarterStep).seq quarterStep)
    fun _ => rfl).program

theorem quarter_moves : Moves (quarterLayer I) 1 ((raw one).encoded (I := I) (blockEncoder E))
    ((raw one).encoded (I := I) (blockEncoder E) * quarterGate) := by
  have h : quarterStep.Exact quarterGate :=
    Program.vertex_exact (G := cssAlphabet) none _ _ quarterGate rfl
  have h₃ : ((quarterStep.seq quarterStep).seq quarterStep).Exact
      (quarterGate * quarterGate * quarterGate) := by
    have h₂ := (h.seq h).seq h
    rwa [← Matrix.mul_assoc] at h₂
  exact Encodes.moves (H := raw one) C.encodes_quarter _ fun _ => h₃.line

/-! ### Encoding -/

/-- Add the second letter to the first one. -/
def addWord : Equiv.Perm (κ × κ) where
  toFun x := (x.1 + x.2, x.2)
  invFun x := (x.1 + x.2, x.2)
  left_inv := by decide
  right_inv := by decide

/-- Add the letters of a word to a block in the encoded state of `0`, and discard the word. -/
def encoder : Program (polynomialAlphabet 2) ((cell 2).many I) ((cell 2).many I) :=
  relay (verified C.check) addWord fun _ _ => Equiv.refl _

theorem encoder_moves (a : κ) :
    Moves C.encoder 1 (freshState fun _ : I => a) (E * freshState a) := by
  refine relay_moves (verified_source _) _ fun s hs r => ?_
  have hr : rows (couple addWord (Matrix.of fun (x : I → κ × κ) j =>
      uniformColumn C.check (fun i => (x i).1) () *
        freshState (fun _ : I => a) (fun i => (x i).2) j)) r =
          (if r = fun _ => a then (1 : ℂ) else 0) • (E * freshState a) := by
    ext x j
    rw [rows, Matrix.submatrix_apply, couple, perm_pull, ← C.encode_zero, Matrix.smul_apply,
      fresh_column]
    change (E * freshState (0 : κ)) (fun i => x i + r i) () * (if r = fun _ => a then 1 else 0) =
      (if r = fun _ => a then 1 else 0) * E x a
    rw [mul_comm, fresh_column]
    by_cases h : r = fun _ => a
    · subst h
      rw [C.encode_shift, zero_add]
    · rw [ite_eq_right h, zero_mul, zero_mul]
  refine Or.inr ⟨fun _ _ _ _ => rfl, ?_⟩
  have h : decided (fun (_ : I) (_ : I → κ) => Equiv.refl κ) r = 1 := by
    rw [decided, perm_tensor]
    ext x y
    rw [fwd, Matrix.one_apply]
    rfl
  rw [h, Matrix.one_mul, hr]
  exact Submodule.smul_mem _ _ (window_unit _ _)

/-- **Theorem 5**, encoding: the word `a a ⋯ a` becomes the encoded state of `a`. -/
theorem encode_procedure (a : κ) :
    FaultTolerant C.encoder 1 (freshState fun _ : I => a) E (KrausFamily.single (freshState a)) :=
  Moves.faultTolerant (C.encoder_moves a) (fresh_gram _) C.encode_gram (fresh_gram _)

variable (hd : 3 ≤ ClassicalCode.minDist (C.punctured : Set (I → ZMod 2)))
include hd

/-- **Theorem 5**, the gates. The code is a punctured self-dual code whose weights are divisible by
four, as in Section 4.3 of the paper, and its distance is at least three. -/
theorem gate_procedure (g : cssAlphabet.Symbol) :
    ∃ P : Program cssAlphabet ((raw (cssAlphabet.input g)).many I)
        ((raw (cssAlphabet.output g)).many I),
      FaultTolerant P 1 ((raw (cssAlphabet.input g)).encoded (I := I) (blockEncoder E))
        ((raw (cssAlphabet.output g)).encoded (I := I) (blockEncoder E)) (cssAlphabet.gate g) := by
  rcases g with _ | g
  · exact ⟨quarterLayer I, gate_of_moves C.encode_gram (cssAlphabet.complete none) C.quarter_moves⟩
  by_cases hg : g = Sum.inr Extra.discard
  · subst hg
    let P : Program cssAlphabet (raw one) (raw LevelReduction.start) :=
      Program.vertex (G := cssAlphabet) (some (Sum.inr Extra.discard)) (Equiv.refl _)
        (Equiv.refl _)
    exact ⟨(Program.Batch.assemble (t := 1) (fun _ : I => P) fun _ => rfl).program,
      discard_procedure C.encode_gram _⟩
  have ha (a : κˣ) : a = 1 := Subsingleton.elim _ _
  obtain ⟨P, V, hV, hm⟩ := gate_moves (fun g => ⟨fun _ => g, C.encodes_field g⟩)
    (fun a => ⟨turn I, ha a ▸ C.turn_moves⟩)
      ⟨toffoli C C.productSource, C.toffoli_moves hd (C.product_source hd)⟩
        ⟨verified C.check, C.encode_zero ▸ verified_source _⟩ g hg
  exact ⟨P.adjoin, hV ▸ gate_of_moves C.encode_gram (hV ▸ (polynomialAlphabet 2).complete g)
    (hm.adjoin quarterGate quarter_gram)⟩

/-! ### Decoding and error correction -/

/-- **Theorem 5**, decoding: the encoded state of `a` becomes the word `a a ⋯ a`. Every column
decodes its own copy of the word and adds the result to a fresh bit. -/
theorem decode_procedure (a : κ) :
    FaultTolerant (readOut (I := I) C.read) 1 (E * freshState a) (freshState fun _ : I => a)
      (KrausFamily.single 1) :=
  Moves.decode_procedure C.encode_gram (readOut_moves fun _ h _ hs _ hw =>
    C.read_encode hd (by rwa [fresh_column] at h) hs hw)

/-- **Theorem 5**, error correction: it does not change encoded states, and one fault leaves errors
in one bit. -/
theorem repair_procedure : FaultTolerant C.correct 1 E E (KrausFamily.single 1) := by
  refine Moves.faultTolerant (W := 1) ?_ C.encode_gram C.encode_gram (by simp)
  rw [Matrix.mul_one]
  exact C.correct_moves hd

omit hd in
/-- **Theorem 5**, error correction: without faults it corrects every noise on fewer than half as
many bits as the distance. The noise is an arbitrary channel on the bits `s`. -/
theorem repair_channel {s : Finset I}
    (hs : ((2 * s.card + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C.punctured : Set (I → ZMod 2)))
    {N : KrausFamily (I → κ) (I → κ)} (hN : N.IsTP)
    (hn : ∀ i, Matrix.IsSupportedOn (X := fun _ : I => κ) (N.op i) s) (ρ : Matrix κ κ ℂ) :
    C.correct.ideal.map (N.map (E * ρ * Eᴴ)) = E * ρ * Eᴴ :=
  noise_corrected C.encode_gram hN (fun _ hT i => recovery_corrects C.encode_supported
    C.encode_fourier hs hT s le_rfl _ (support_window (hn i) _)) ρ

end DoublyEvenCode

end

end FTQCLean.AharonovBenOr.CSSMachine
