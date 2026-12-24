/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.TowerProcedures
import FTQCLean.FT.AharonovBenOr.Computation.Direct.UnitCode

/-!
# Encoding one letter into a block, and back

Let `|S_a⟩` be the encoded letter `a` of a polynomial code. We give exact circuits over the target
hardware for the maps `|a⟩ ↦ |S_a⟩`, `|S_a⟩ ↦ |a⟩` and `|a⟩ ↦ |a, a, …, a⟩`, also on superpositions
of letters.

The encoder prepares `|S_0⟩` next to the letter `a` and applies the inverse of the decoding map
`(x, z) ↦ (x - (z + λ(x)) 1, z + λ(x))`, where `λ(x)` is the interpolated value of the word `x` at
zero. The word becomes `|S_a⟩` and the cell of the letter becomes blank, so it can be discarded.
The other two circuits are the two halves of the exact coherent decoder.

Only the behaviour without faults is considered: a single fault may damage the whole block.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode.PolynomialBase

open Target TwoBlockSumBoundary TwoBlockSumBoundary.PolynomialFrame ReversibleArithmetic
open PolynomialMachine

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I] (f : PolynomialFrame I p)

local notation "κ" => ZMod p
local notation "G₁" => polynomialAlphabet p
local notation "Wd" => (I → ZMod p)
local notation "ZeroC" => zeroLabelCode f.points f.nz f.degree

/-! ### The encoder on registers -/

/-- The words of the encoded letter `a` interpolate to `a` at zero. -/
theorem evalWord_of_encoded {x : Wd} {a : κ} (h : f.encodeWord x a ≠ 0) : f.evalWord x = a := by
  have hd : f.degree < Fintype.card I := by rw [f.length]; omega
  change polynomialLabelKet f.points f.nz f.degree a x ≠ 0 at h
  rw [f.label_entry hd] at h
  by_contra hn
  exact h (ite_eq_right fun hh => hn hh.2)

/-- One branch of the encoder, which discards the cell of the letter with outcome `y`. -/
theorem encoded_row (y : κ) :
    selectRow Wd y * (forwardMatrix (decoding f).symm *
      (uniformColumn ZeroC ⊗ₖ (1 : Matrix κ κ ℂ)).submatrix id fun a => ((), a)) =
        (if y = 0 then (1 : ℂ) else 0) • f.encodeWord := by
  ext x a
  have hr (T : Matrix (Wd × κ) κ ℂ) : (selectRow Wd y * T) x a = T (x, y) a := by
    rw [Matrix.mul_apply, sum_eq_single (x, y)]
    · simp [selectRow]
    · rintro ⟨c, d⟩ _ hc
      have : ¬ (x = c ∧ y = d) := fun hh => hc (by rw [hh.1, hh.2])
      simp [selectRow, this]
    exact fun hh => (hh (mem_univ _)).elim
  have hu (w : Wd) : uniformColumn ZeroC w () = f.encodeWord w 0 := by
    rw [← zero_encoded, Matrix.mul_apply]
    simp [freshState]
  rw [hr, pre_map, Equiv.symm_symm, Matrix.smul_apply, smul_eq_mul]
  change uniformColumn ZeroC (x - fun _ => y + f.evalWord x) () *
    (1 : Matrix κ κ ℂ) (y + f.evalWord x) a = _
  rw [hu, Matrix.one_apply]
  by_cases ha : y + f.evalWord x = a
  · have ht := f.encodeWord_translate (x - fun _ => a) a
    rw [sub_add_cancel] at ht
    rw [ite_eq_left ha, mul_one, ha, ← ht]
    by_cases hy : y = 0
    · rw [ite_eq_left hy, one_mul]
    rw [ite_eq_right hy, zero_mul]
    by_contra hn
    exact hy (add_eq_right.mp (ha.trans (evalWord_of_encoded f hn).symm))
  rw [ite_eq_right ha, mul_zero]
  by_cases hy : y = 0
  · rw [ite_eq_left hy, one_mul]
    by_contra hn
    refine ha ?_
    rw [hy, zero_add]
    exact evalWord_of_encoded f (Ne.symm hn)
  rw [ite_eq_right hy, zero_mul]

variable [Nonempty I]

/-- The verified source of the encoded letter `0`. -/
def zeroSource : Program G₁ (vacuum p) (registers p I) :=
  (verified ZeroC).route (Wiring.refl _) (Wiring.flatten (fieldPorts p) I)

theorem zeroSource_line : (zeroSource f).Line (uniformColumn ZeroC) :=
  (verified_clean ZeroC).route (Wiring.refl _) (Wiring.flatten (fieldPorts p) I)

/-- Encode a letter: prepare the encoded letter `0` in a fresh block, move the letter into the
block, and discard its cell. -/
def loadProgram : Program G₁ (cell p) (registers p I) :=
  let P := zeroSource f
  ((((extraWait P 1).par (extraWait (PolynomialMachine.hold (cell p)) P.time) (by
    rw [wait_time, wait_time, PolynomialMachine.hold_time, add_comm])).route
      (Wiring.addLeft (cell p)) (Wiring.refl _)).seq
    (PolynomialMachine.reversible ((registers p I).pair (cell p)) (decoding f).symm)).seq
      (release (registers p I) (cell p))

/-- Every fault-free branch of the encoder sends each letter to the encoded letter, with an
amplitude which does not depend on it. -/
theorem loadProgram_line : (loadProgram f).Line f.encodeWord := by
  intro T h
  obtain ⟨A, B, ha, hb, rfl⟩ := Program.seq_clean h
  obtain ⟨z, rfl⟩ := ((((wait_line _ (zeroSource_line f) 1).par
    (wait_line _ (hold_exact (cell p)).line _) _).route _ _).seq
      (reversible_line _ (decoding f).symm)) A ha
  obtain ⟨y, rfl⟩ := release_matrix (registers p I) (cell p) hb
  refine ⟨z * if y = 0 then 1 else 0, ?_⟩
  rw [Matrix.mul_smul, ← smul_smul, ← encoded_row f y]
  rfl

/-! ### The circuits over the target hardware -/

omit [Fintype I] [DecidableEq I] [Nonempty I] in
/-- If every fault-free branch of a circuit takes `E` to a multiple of `V`, its implementation over
the target hardware takes `E` to `V`. -/
theorem physical_performs {A B X : Ports} {u : Script G₁ A B} {E : Act (fieldPorts p) A X}
    {V : Act (fieldPorts p) B X} (hE : Eᴴ * E = 1) (hV : Vᴴ * V = 1)
    (h : ∀ {M}, Branch u 0 M → ∃ z : ℂ, M * E = z • V) :
    Performs ((physical p).script u) E V :=
  Performs.transfer (exact_channel u.ideal_tp hE hV fun i =>
    Submodule.mem_span_singleton.mpr ((h (ideal_branch u i)).imp fun _ hz => hz.symm))
      ((physical_exact p).script_ideal u)

/-- Encode one site into a block of the polynomial code. -/
def loadBlock : Script (hardware p) one (positionsOf I) :=
  (physical p).script (loadProgram f).net

theorem loadBlock_timed : (loadBlock f).Timed :=
  (physical_fits p).script_timed (loadProgram f).timed

/-- Without faults `loadBlock` is the encoding isometry of the polynomial code. -/
theorem loadBlock_performs (hd : 0 < f.degree) :
    Performs (loadBlock f) (1 : Act (fieldPorts p) one one) (polynomialCode f hd).embed := by
  refine physical_performs (by simp) (polynomialCode f hd).gram fun {M} hM => ?_
  obtain ⟨z, hz⟩ := loadProgram_line f _ ⟨M, hM, rfl⟩
  exact ⟨z, (Matrix.mul_one M).trans (congrArg (fun T : Matrix Wd κ ℂ =>
    T.submatrix (Equiv.refl _) (oneBasis (fieldPorts p))) hz)⟩

/-- Decode a block of the polynomial code into one site. -/
def unloadBlock : Script (hardware p) (positionsOf I) one :=
  (physical p).script (extract f).net

theorem unloadBlock_timed : (unloadBlock f).Timed :=
  (physical_fits p).script_timed (extract f).timed

/-- Without faults `unloadBlock` inverts the encoding isometry of the polynomial code. -/
theorem unloadBlock_performs (hd : 0 < f.degree) :
    Performs (unloadBlock f) (polynomialCode f hd).embed (1 : Act (fieldPorts p) one one) := by
  refine physical_performs (polynomialCode f hd).gram (by simp) fun {M} hM => ?_
  obtain ⟨z, hz⟩ := extract_act f ⟨M, hM, rfl⟩
  let e : Wire one (fieldPorts p) ≃ κ := oneBasis (fieldPorts p)
  have h₁ : (z • (1 : Matrix κ κ ℂ)).submatrix e e = z • 1 := by
    rw [Matrix.submatrix_smul, Pi.smul_apply, Pi.smul_apply, Matrix.submatrix_one_equiv]
  exact ⟨z, (congrArg (fun T : Matrix κ κ ℂ => T.submatrix e e) hz).trans h₁⟩

variable (p I)

/-- Copy the letter of one site coherently to all sites of a block. -/
def fanBlock : Script (hardware p) one (positionsOf I) :=
  (physical p).script (spreadLetter p I).net

theorem fanBlock_timed : (fanBlock p I).Timed :=
  (physical_fits p).script_timed (spreadLetter p I).timed

/-- Without faults `fanBlock` sends the letter `a` to `|a, a, …, a⟩` coherently. -/
theorem fanBlock_performs :
    Performs (fanBlock p I) (1 : Act (fieldPorts p) one one)
      (Code.repeat (fieldPorts p) (positionsOf I)) := by
  have : Nonempty (positionsOf I) := inferInstanceAs (Nonempty I)
  refine physical_performs (by simp) (repeat_gram _ _) fun {M} hM => ?_
  obtain ⟨z, hz⟩ := spreadLetter_line _ ⟨M, hM, rfl⟩
  exact ⟨z, (Matrix.mul_one M).trans (congrArg (fun T : Matrix Wd κ ℂ =>
    T.submatrix (Equiv.refl _) (oneBasis (fieldPorts p))) hz)⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode.PolynomialBase
