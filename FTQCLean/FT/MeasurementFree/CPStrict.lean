/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.CPView

/-!
# The noise of the measurement-free form is strictly weaker than that of the circuit

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 15.3.1, replaces the
measurements of a circuit by unitaries onto fresh qubits. The realizations of the measurement-free
form with CP faults (`QSpec.MFReal`) have outcome distributions of realizations of the circuit with
measurements and noiseless classical memory (`QSpec.mfNoisy_realizedIn`). This file shows that the
converse fails: the two classes of realizations are different, already for a circuit with one qubit
and one faulty location.

The circuit `QSpec.recallSpec` prepares its qubit in `|0⟩`, measures it in the `X` basis with the
outcome `a`, applies a Hadamard gate, prepares the qubit in `|0⟩` again and once more; the readout
is `a + x`, `x` the final value of the qubit. The only faulty location is the last preparation.

* With measurements an ideal measurement may hand its outcome to the environment of the qubit. The
  fault reads `a` there and leaves the qubit in `|a⟩`, so that the readout is always `0`
  (`QSpec.recallView`).
* In the measurement-free form an ideal measurement is one unitary, whose environment does not
  depend on `a`. The Hadamard gate and the ideal preparation erase what the qubit knows of `a`, so
  the state of the qubit and its environment that the fault meets does not depend on `a`, a uniform
  bit, and the readout is `0` with probability `1 / 2` (`QSpec.MFReal.out_recall`).

So the noise on the measurement-free form cannot be defined as the noise on the circuit with
measurements.

## Main definitions

* `QSpec.recallSpec`: the circuit.
* `QSpec.copyView`: for a circuit on one qubit, the realization whose environment holds a copy of
  the classical memory, with a unitary controlled by this copy after the faulty locations.

## Main statements

* `QSpec.not_realizedIn_mfNoisy`: the noise on `QSpec.recallSpec` is not noise on its
  measurement-free form.
* `QSpec.exists_mfNoisy_ssubset`: the inclusion of the noise on the measurement-free form in the
  noise from joint initial states is strict.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290), Definitions 10.2, 10.3.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode SteaneCh

namespace QSpec

/-! ### Matrix identities -/

theorem hZ_zero_mul_ket0bra (o : F2) : hZ 0 * Matrix.single (0 : F2) o (1 : ℂ) = Matrix.single
    (0 : F2) o
      (1 : ℂ) := by
  ext a b
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> simp [Matrix.mul_apply, F2.sum_eq, hZ,
    Matrix.single_apply]

/-- The two outcomes of the `X` measurement of `|0⟩` differ by a bit flip. -/
theorem hX_add_one_mul_hZ (a : F2) : hX (a + 1) * hZ 0 = xzMat 1 0 * (hX a * hZ 0) := by
  ext x y
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one x with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one y with rfl | rfl <;>
    simp [Matrix.mul_apply, hZ, hX, hb, PauliFrame.ECCircuit.sgn, xzMat, (F2.add_self 1)]

theorem hadM_mul_pauliM : hadM * xzMat 1 0 = xzMat 0 1 * hadM := by
  ext x y
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> rcases F2.eq_zero_or_eq_one y with rfl | rfl <;>
    simp [Matrix.mul_apply, hadM, hb, PauliFrame.ECCircuit.sgn, xzMat, (F2.add_self 1),
      (ZMod.val_one 2)]

/-- A preparation does not see a phase flip. -/
theorem ket0bra_mul_pauliM (o : F2) : Matrix.single (0 : F2) o (1 : ℂ) * xzMat 0 1 =
    (-1 : ℂ) ^ o.val • Matrix.single (0 : F2) o (1 : ℂ) := by
  ext x y
  rcases F2.eq_zero_or_eq_one o with rfl | rfl <;> rcases F2.eq_zero_or_eq_one x with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one y with rfl | rfl <;>
    simp [Matrix.mul_apply, Matrix.single_apply, xzMat, (ZMod.val_one 2)]

/-- **Conjugating the input and the output of a sum of Kraus terms**: if
`V' k U = s k T V k S` with `|s k| = 1`, then `∑ V' (U ρ U†) V'† = T (∑ V (S ρ S†) V†) T†`. -/
theorem sum_conj_eq {κ Y : Type*} [Fintype κ] [Fintype Y] {V V' : κ → Matrix Y Y ℂ}
    {ρ U S T : Matrix Y Y ℂ} (s : κ → ℂ) (hs : ∀ k, s k * star (s k) = 1)
    (h : ∀ k, V' k * U = s k • (T * (V k * S))) :
    ∑ k, V' k * (U * ρ * Uᴴ) * (V' k)ᴴ = T * (∑ k, V k * (S * ρ * Sᴴ) * (V k)ᴴ) * Tᴴ := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc V' k * (U * ρ * Uᴴ) * (V' k)ᴴ = V' k * U * ρ * (V' k * U)ᴴ := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = (s k * star (s k)) • (T * (V k * S) * ρ * (T * (V k * S))ᴴ) := by
        rw [h, conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = _ := by
        rw [hs, one_smul]
        simp only [conjTranspose_mul, Matrix.mul_assoc]

/-! ### The circuit -/

/-- The locations of `QSpec.recallSpec`. -/
def recallKind : Fin (3 + 2) → QK Unit :=
  ![.prep (), .measX (), .had (), .prep (), .prep ()]

/-- **The circuit**: prepare `|0⟩`, measure in the `X` basis with the outcome `a`, apply a Hadamard
gate, prepare `|0⟩` twice; the readout is `a + x`, `x` the final value of the qubit. -/
def recallSpec : QSpec Unit 3 F2 where
  kind := recallKind
  valid j := by
    fin_cases j
    exacts [QK.valid_prep _, QK.valid_measX _, QK.valid_had _, QK.valid_prep _, QK.valid_prep _]
  input := Pi.single 0 1
  input_norm := by simp
  read m x := m () + x ()

theorem resetFirst_recall : recallSpec.ResetFirst := fun ⟨⟩ =>
  ⟨0, Or.inl rfl, fun i hi => absurd hi (Fin.not_lt_zero i)⟩

/-! ### The measurement-free form -/

namespace MFReal

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} {A : QSpec Q n Out}
  {F : Finset (Fin (n + 2))}

omit [Fintype Q] in
/-- **An ideal measurement-free location read in its cell**: the operator on the environment does
not depend on the value `b` found there. -/
theorem exists_block {R I : Type} [Fintype R] [DecidableEq R] [Fintype I] (a : QK Q)
    (g : a.op.O → Matrix (Q → F2) (Q → F2) ℂ)
    (K : I → Matrix (((Q → F2) × F2) × R) (((Q → F2) × F2) × R) ℂ) (lab : I → a.MI)
    (h : IdealCM (mfFam a g) ⟨I, K⟩ lab) : ∃ A₀ : I → Matrix R R ℂ, ∀ k b y f x e,
      K k ((y, b), f) ((x, 0), e) =
        (if a.isMeas = true ∨ b = 0 then g (a.outOf (lab k) b) y x else 0) * A₀ k f e := by
  obtain ⟨A₀, hA, -⟩ := h
  refine ⟨A₀, fun k b y f x e => ?_⟩
  have h1 : K k ((y, b), f) ((x, 0), e) = a.mfOp g (lab k) (y, b) (x, 0) * A₀ k f e :=
    congrFun (congrFun (hA k) ((y, b), f)) ((x, 0), e)
  rw [h1, QK.mfOp_apply_zero]

/-- An ideal preparation read in its cell, which stays in `|0⟩`. -/
theorem exists_block_prep {R I : Type} [Fintype R] [DecidableEq R] [Fintype I] (q : Q)
    (N : F2 → Matrix F2 F2 ℂ) (K : I → Matrix (((Q → F2) × F2) × R) (((Q → F2) × F2) × R) ℂ)
    (lab : I → F2)
    (h : IdealCM (mfFam (.prep q) fun o : F2 => place1 q (N o)) ⟨I, K⟩ lab) :
    ∃ A₀ : I → Matrix R R ℂ, ∀ k b,
      (K k).submatrix (fun p => ((p.1, b), p.2)) (fun p => ((p.1, 0), p.2)) =
        place1 q (if b = 0 then N (lab k) else 0) ⊗ₖ A₀ k := by
  obtain ⟨A₀, hA⟩ := exists_block (.prep q) (fun o : F2 => place1 q (N o)) K lab h
  refine ⟨A₀, fun k b => ?_⟩
  ext ⟨y, f⟩ ⟨x, e⟩
  refine (hA k b y f x e).trans (congrArg (· * A₀ k f e) ?_)
  change (if false = true ∨ b = 0 then place1 q (N (lab k)) y x else 0) =
    place1 q (if b = 0 then N (lab k) else 0) y x
  by_cases hb : b = 0 <;> simp [hb, CompiledEC.place1_apply]

/-- An ideal Hadamard gate read in its cell, which stays in `|0⟩`. -/
theorem exists_block_had {R I : Type} [Fintype R] [DecidableEq R] [Fintype I] (q : Q)
    (N : Matrix F2 F2 ℂ) (K : I → Matrix (((Q → F2) × F2) × R) (((Q → F2) × F2) × R) ℂ)
    (lab : I → Unit) (h : IdealCM (mfFam (.had q) fun _ : Unit => place1 q N) ⟨I, K⟩ lab) :
    ∃ A₀ : I → Matrix R R ℂ, ∀ k b,
      (K k).submatrix (fun p => ((p.1, b), p.2)) (fun p => ((p.1, 0), p.2)) =
        place1 q (if b = 0 then N else 0) ⊗ₖ A₀ k := by
  obtain ⟨A₀, hA⟩ := exists_block (.had q) (fun _ : Unit => place1 q N) K lab h
  refine ⟨A₀, fun k b => ?_⟩
  ext ⟨y, f⟩ ⟨x, e⟩
  refine (hA k b y f x e).trans (congrArg (· * A₀ k f e) ?_)
  change (if false = true ∨ b = 0 then place1 q N y x else 0) =
    place1 q (if b = 0 then N else 0) y x
  by_cases hb : b = 0 <;> simp [hb, CompiledEC.place1_apply]

/-- An ideal `X` measurement read in its cell. -/
theorem exists_block_measX {R I : Type} [Fintype R] [DecidableEq R] [Fintype I] (q : Q)
    (N : F2 → Matrix F2 F2 ℂ) (K : I → Matrix (((Q → F2) × F2) × R) (((Q → F2) × F2) × R) ℂ)
    (lab : I → Unit)
    (h : IdealCM (mfFam (.measX q) fun o : F2 => place1 q (N o)) ⟨I, K⟩ lab) :
    ∃ A₀ : I → Matrix R R ℂ, ∀ k b,
      (K k).submatrix (fun p => ((p.1, b), p.2)) (fun p => ((p.1, 0), p.2)) =
        place1 q (N b) ⊗ₖ A₀ k := by
  obtain ⟨A₀, hA⟩ := exists_block (.measX q) (fun o : F2 => place1 q (N o)) K lab h
  refine ⟨A₀, fun k b => ?_⟩
  ext ⟨y, f⟩ ⟨x, e⟩
  exact (hA k b y f x e).trans (congrArg (· * A₀ k f e) (ite_eq_left (Or.inl rfl)))

section Recall

variable (r : recallSpec.MFReal {4})

/-- The configuration of the cells with the cell of the measurement flipped. -/
def flipCell (c : Fin (3 + 2) → F2) : Fin (3 + 2) → F2 :=
  Function.update c 1 (c 1 + 1)

theorem flipCell_of_ne (c : Fin (3 + 2) → F2) {j : Fin (3 + 2)} (hj : j ≠ 1) :
    flipCell c j = c j :=
  Function.update_of_ne hj _ _

theorem update_flipCell (c : Fin (3 + 2) → F2) {j : Fin (3 + 2)} (hj : j ≠ 1) (b : F2) :
    Function.update (flipCell c) j b = flipCell (Function.update c j b) := by
  rw [flipCell, flipCell, Function.update_comm hj.symm, Function.update_of_ne hj.symm]

theorem flipCell_flipCell (c : Fin (3 + 2) → F2) : flipCell (flipCell c) = c := by
  rw [flipCell, flipCell, Function.update_idem, Function.update_self, add_assoc, (F2.add_self 1),
    add_zero, Function.update_eq_self]

/-- The Kraus operator `k` of the location `j` with its cell found in `b`. -/
noncomputable def stepOp (j : Fin (3 + 2)) (k : r.I j) (b : F2) :
    Matrix ((Unit → F2) × (Unit → r.Eb)) ((Unit → F2) × (Unit → r.Eb)) ℂ :=
  r.vOp j (recallSpec.circuit.gate j 0) (k, b)

/-- No gate of the circuit is controlled by the memory. -/
theorem gate_recall (j : Fin (3 + 2)) (m : Unit → F2) :
    recallSpec.circuit.gate j m = recallSpec.circuit.gate j 0 := by
  fin_cases j <;> rfl

theorem cellBlock_succ {t : ℕ} (ht : t < 3 + 2) (c : Fin (3 + 2) → F2) :
    r.cellBlock (r.state (t + 1)) c = ∑ k, r.stepOp ⟨t, ht⟩ k (c ⟨t, ht⟩) *
      r.cellBlock (r.state t) (Function.update c ⟨t, ht⟩ 0) *
        (r.stepOp ⟨t, ht⟩ k (c ⟨t, ht⟩))ᴴ := by
  have h := r.cellBlock_state_succ ht c
  rw [gate_recall ⟨t, ht⟩ (recallSpec.cellMem t c)] at h
  exact h

/-- An operator on the qubit beside the environment. -/
noncomputable abbrev onQubit (N : Matrix F2 F2 ℂ) :
    Matrix ((Unit → F2) × (Unit → r.Eb)) ((Unit → F2) × (Unit → r.Eb)) ℂ :=
  place1 () N ⊗ₖ 1

theorem kronecker_mul_onQubit (M N : Matrix F2 F2 ℂ) (B : Matrix (Unit → r.Eb) (Unit → r.Eb) ℂ) :
    (place1 () M ⊗ₖ B) * r.onQubit N = place1 () (M * N) ⊗ₖ B := by
  rw [← mul_kronecker_mul, place1_mul, Matrix.mul_one]

theorem onQubit_mul_kronecker (M N : Matrix F2 F2 ℂ) (B : Matrix (Unit → r.Eb) (Unit → r.Eb) ℂ) :
    r.onQubit N * (place1 () M ⊗ₖ B) = place1 () (N * M) ⊗ₖ B := by
  rw [← mul_kronecker_mul, place1_mul, Matrix.one_mul]

/-- After the first preparation the qubit is in `|0⟩`. -/
theorem cellBlock_state_one (c : Fin (3 + 2) → F2) :
    r.cellBlock (r.state 1) c =
      r.onQubit (hZ 0) * r.cellBlock (r.state 1) c * (r.onQubit (hZ 0))ᴴ := by
  obtain ⟨A₀, o, hA⟩ : ∃ (A₀ : r.I 0 → Matrix _ _ ℂ) (o : r.I 0 → F2), ∀ k b, r.stepOp 0 k b =
      place1 () (if b = 0 then Matrix.single (0 : F2) (o k) (1 : ℂ) else 0) ⊗ₖ A₀ k :=
    (exists_block_prep () (fun x => Matrix.single (0 : F2) x
      (1 : ℂ)) _ _ (r.ideal 0 (by decide) 0)).imp fun _ h => ⟨_,
      h⟩
  have hs : r.cellBlock (r.state 1) c = ∑ k, r.stepOp 0 k (c 0) *
      r.cellBlock (r.state 0) (Function.update c 0 0) * (r.stepOp 0 k (c 0))ᴴ :=
    r.cellBlock_succ (t := 0) (by norm_num) c
  have h := sum_conj_eq (V := fun k => r.stepOp 0 k (c 0)) (V' := fun k => r.stepOp 0 k (c 0))
    (ρ := r.cellBlock (r.state 0) (Function.update c 0 0)) (U := 1) (S := 1)
    (T := r.onQubit (hZ 0)) (fun _ => 1) (fun _ => by simp) fun k => by
      rw [one_smul, Matrix.mul_one, hA, onQubit_mul_kronecker]
      split_ifs
      · rw [hZ_zero_mul_ket0bra]
      · rw [Matrix.mul_zero]
  simp only [Matrix.one_mul, conjTranspose_one, Matrix.mul_one] at h
  rwa [← hs] at h

/-- After the measurement the two outcomes differ by a bit flip of the qubit. -/
theorem cellBlock_state_two (c : Fin (3 + 2) → F2) :
    r.cellBlock (r.state 2) (flipCell c) =
      r.onQubit (xzMat 1 0) * r.cellBlock (r.state 2) c * (r.onQubit (xzMat 1 0))ᴴ := by
  obtain ⟨A₀, hA⟩ : ∃ A₀ : r.I 1 → Matrix _ _ ℂ, ∀ k b, r.stepOp 1 k b =
      place1 () (hX b) ⊗ₖ A₀ k :=
    exists_block_measX () hX _ _ (r.ideal 1 (by decide) 0)
  have hu : Function.update (flipCell c) 1 0 = Function.update c 1 0 := Function.update_idem ..
  have h' : r.cellBlock (r.state 2) (flipCell c) = ∑ k, r.stepOp 1 k (flipCell c 1) *
      r.cellBlock (r.state 1) (Function.update (flipCell c) 1 0) *
        (r.stepOp 1 k (flipCell c 1))ᴴ := r.cellBlock_succ (t := 1) (by norm_num) _
  have h : r.cellBlock (r.state 2) c = ∑ k, r.stepOp 1 k (c 1) *
      r.cellBlock (r.state 1) (Function.update c 1 0) * (r.stepOp 1 k (c 1))ᴴ :=
    r.cellBlock_succ (t := 1) (by norm_num) _
  rw [h', h, hu, r.cellBlock_state_one (Function.update c 1 0)]
  refine sum_conj_eq (fun _ => 1) (fun _ => by simp) fun k => ?_
  rw [one_smul, hA, hA, flipCell, Function.update_self, kronecker_mul_onQubit,
    kronecker_mul_onQubit, onQubit_mul_kronecker, hX_add_one_mul_hZ]

/-- After the Hadamard gate the two outcomes differ by a phase flip of the qubit. -/
theorem cellBlock_state_three (c : Fin (3 + 2) → F2) :
    r.cellBlock (r.state 3) (flipCell c) =
      r.onQubit (xzMat 0 1) * r.cellBlock (r.state 3) c * (r.onQubit (xzMat 0 1))ᴴ := by
  obtain ⟨A₀, hA⟩ : ∃ A₀ : r.I 2 → Matrix _ _ ℂ, ∀ k b, r.stepOp 2 k b =
      place1 () (if b = 0 then hadM else 0) ⊗ₖ A₀ k :=
    exists_block_had () hadM _ _ (r.ideal 2 (by decide) 0)
  have hs : ∀ c, r.cellBlock (r.state 3) c = ∑ k, r.stepOp 2 k (c 2) *
      r.cellBlock (r.state 2) (Function.update c 2 0) * (r.stepOp 2 k (c 2))ᴴ :=
    r.cellBlock_succ (t := 2) (by norm_num)
  rw [hs, hs, flipCell_of_ne c (by decide), update_flipCell c (by decide), cellBlock_state_two]
  refine (sum_conj_eq (V := fun k => r.stepOp 2 k (c 2)) (S := 1) (T := r.onQubit (xzMat 0 1))
    (fun _ => 1) (fun _ => by simp) fun k => ?_).trans
      (by simp only [Matrix.one_mul, conjTranspose_one, Matrix.mul_one])
  rw [one_smul, Matrix.mul_one, hA, kronecker_mul_onQubit, onQubit_mul_kronecker]
  split_ifs
  · rw [hadM_mul_pauliM]
  · rw [Matrix.mul_zero, Matrix.zero_mul]

/-- **After the second preparation the qubit and its environment know nothing of the outcome.** -/
theorem cellBlock_state_four (c : Fin (3 + 2) → F2) :
    r.cellBlock (r.state 4) (flipCell c) = r.cellBlock (r.state 4) c := by
  obtain ⟨A₀, o, hA⟩ : ∃ (A₀ : r.I 3 → Matrix _ _ ℂ) (o : r.I 3 → F2), ∀ k b, r.stepOp 3 k b =
      place1 () (if b = 0 then Matrix.single (0 : F2) (o k) (1 : ℂ) else 0) ⊗ₖ A₀ k :=
    (exists_block_prep () (fun x => Matrix.single (0 : F2) x
      (1 : ℂ)) _ _ (r.ideal 3 (by decide) 0)).imp fun _ h => ⟨_,
      h⟩
  have hs : ∀ c, r.cellBlock (r.state 4) c = ∑ k, r.stepOp 3 k (c 3) *
      r.cellBlock (r.state 3) (Function.update c 3 0) * (r.stepOp 3 k (c 3))ᴴ :=
    r.cellBlock_succ (t := 3) (by norm_num)
  rw [hs, hs, flipCell_of_ne c (by decide), update_flipCell c (by decide), cellBlock_state_three]
  refine (sum_conj_eq (V := fun k => r.stepOp 3 k (c 3)) (S := 1) (T := 1)
    (fun k => (-1 : ℂ) ^ (o k).val) (fun k => ?_) fun k => ?_).trans
      (by simp only [Matrix.one_mul, conjTranspose_one, Matrix.mul_one])
  · rw [star_pow, star_neg, star_one, ← mul_pow, neg_mul_neg, one_mul, one_pow]
  · rw [Matrix.mul_one, Matrix.one_mul, hA, kronecker_mul_onQubit, ← smul_kronecker, ← place1_smul]
    split_ifs
    · rw [ket0bra_mul_pauliM]
    · rw [Matrix.zero_mul, smul_zero]

/-- Whatever the last location does, the two outcomes give the same final state. -/
theorem cellBlock_state_five (c : Fin (3 + 2) → F2) :
    r.cellBlock (r.state 5) (flipCell c) = r.cellBlock (r.state 5) c := by
  have hs : ∀ c, r.cellBlock (r.state 5) c = ∑ k, r.stepOp 4 k (c 4) *
      r.cellBlock (r.state 4) (Function.update c 4 0) * (r.stepOp 4 k (c 4))ᴴ :=
    r.cellBlock_succ (t := 4) (by norm_num)
  rw [hs, hs, flipCell_of_ne c (by decide), update_flipCell c (by decide), cellBlock_state_four]

/-- The memory the cells encode at the end holds the outcome of the measurement. -/
theorem cellMem_recall (c : Fin (3 + 2) → F2) : recallSpec.cellMem 5 c () = c 1 :=
  rfl

/-- **The readout of the measurement-free form is a uniform bit**, whatever the fault at the last
location. -/
theorem out_recall_add_one (o : F2) : r.out (o + 1) = r.out o := by
  refine Finset.sum_nbij' (fun p => (p.1, flipCell p.2)) (fun p => (p.1, flipCell p.2)) ?_ ?_
    (fun p _ => by rw [flipCell_flipCell]) (fun p _ => by rw [flipCell_flipCell]) fun p _ => ?_
  · intro p hp
    have h : p.2 1 + p.1.1 () = o + 1 := (Finset.mem_filter.1 hp).2
    refine Finset.mem_filter.2 ⟨mem_univ _, ?_⟩
    change flipCell p.2 1 + p.1.1 () = o
    rw [flipCell, Function.update_self, add_right_comm, h, add_assoc, (F2.add_self 1), add_zero]
  · intro p hp
    have h : p.2 1 + p.1.1 () = o := (Finset.mem_filter.1 hp).2
    refine Finset.mem_filter.2 ⟨mem_univ _, ?_⟩
    change flipCell p.2 1 + p.1.1 () = o + 1
    rw [flipCell, Function.update_self, add_right_comm, h]
  · exact congrArg Complex.re (congrFun (congrFun (r.cellBlock_state_five p.2) p.1) p.1).symm

/-- The readout of the measurement-free form is each bit with probability `1 / 2`. -/
theorem out_recall (o : F2) : r.out o = 1 / 2 := by
  have h := r.isProbDist_out.sum_eq_one
  have h0 := r.out_recall_add_one 0
  rw [F2.sum_eq] at h
  rw [zero_add] at h0
  rcases F2.eq_zero_or_eq_one o with rfl | rfl <;> linarith

end Recall

end MFReal

/-! ### The realization with measurements -/

section Copy

open scoped Classical in
/-- The environment operators `|w e o⟩⟨e|` reporting the outcome `o` are trace preserving. -/
theorem sum_copy_eq_one {O R : Type} [Fintype O] [Fintype R] [DecidableEq R]
    (w : R → O → R) (o : O) :
    ∑ k : O × R with k.1 = o,
      (Matrix.single (w k.2 k.1) k.2 (1 : ℂ))ᴴ * Matrix.single (w k.2 k.1) k.2 1 = 1 := by
  simp only [Finset.sum_filter, Fintype.sum_prod_type, conjTranspose_single, star_one,
    single_mul_single_same, mul_one]
  rw [Finset.sum_eq_single o (fun o' _ ho => by simp [ho]) (by simp)]
  simp only [ite_true]
  exact Matrix.sum_single_one

variable {n : ℕ} {Out : Type} (A : QSpec Unit n Out)

/-- **The environment holds a copy of the memory**: at the location `j` the instrument acts on the
qubit, the environment, found in `e`, is set to the memory after the reported outcome, and the
qubit undergoes the unitary `U j e`, which is the identity outside `F`. -/
noncomputable def copyView (U : Fin (n + 2) → (Unit → F2) → Matrix (Unit → F2) (Unit → F2) ℂ)
    (hU : ∀ j e, (U j e)ᴴ * U j e = 1) {F : Finset (Fin (n + 2))} (hF : ∀ j ∉ F, ∀ e, U j e = 1)
    (hA : ∀ j, A.layout.blk j = univ) :
    A.circuit.ViewLocalRealization A.layout.blk F2 F where
  env := vecMulVec (Pi.single 0 1 : (Unit → F2) → ℂ) (star (Pi.single 0 1))
  env_psd := posSemidef_vecMulVec_self_star _
  env_trace := by simp [trace, vecMulVec_apply, Pi.single_apply]
  I j := (A.kind j).op.O × (Unit → F2)
  op j g k := (U j k.2 * g k.1) ⊗ₖ Matrix.single ((A.kind j).op.upd k.2 k.1) k.2 1
  outc _ _ k := k.1
  tp j m := by
    have htp : ∑ o, (A.circuit.gate j m o)ᴴ * A.circuit.gate j m o = 1 :=
      (A.circuit.gate_proj j m).tp
    rw [Fintype.sum_prod_type]
    calc _ = ∑ o, ∑ e : Unit → F2, ((A.circuit.gate j m o)ᴴ * A.circuit.gate j m o) ⊗ₖ
          Matrix.single e e (1 : ℂ) := by
          refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun e _ => ?_
          rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_mul, Matrix.mul_assoc,
            ← Matrix.mul_assoc (U j e)ᴴ, hU, Matrix.one_mul, conjTranspose_single, star_one,
            single_mul_single_same, mul_one]
      _ = 1 := by
          simp_rw [← HilbertExRec.kronecker_sum, Matrix.sum_single_one, ← KFam.sum_kronecker_left]
          rw [htp, one_kronecker_one]
  ideal j hj m := by
    refine ⟨fun k => Matrix.single ((A.kind j).op.upd k.2 k.1) k.2 1, fun k => ?_, fun o => ?_⟩
    · change (U j k.2 * _) ⊗ₖ _ = _
      rw [hF j hj, Matrix.one_mul]
      rfl
    · exact sum_copy_eq_one (A.kind j).op.upd o
  loc_local j m k := by
    rw [hA]
    refine ⟨fun _ _ ⟨v, hv, _⟩ => absurd (mem_univ v) hv, fun σ τ σ' τ' h h' _ _ => ?_⟩
    rw [funext fun v => h v (mem_univ v), funext fun v => h' v (mem_univ v)]

variable {A}
variable {U : Fin (n + 2) → (Unit → F2) → Matrix (Unit → F2) (Unit → F2) ℂ}
  {hU : ∀ j e, (U j e)ᴴ * U j e = 1} {F : Finset (Fin (n + 2))} {hF : ∀ j ∉ F, ∀ e, U j e = 1}
  {hA : ∀ j, A.layout.blk j = univ}

/-- **A row of the state after a location** vanishes unless the environment is in the memory `m'`
and the operator applied to the qubit has a nonzero entry in this row. -/
theorem stateFrom_copyView_succ {ρ₀ : Matrix ((Unit → F2) × (Unit → F2)) _ ℂ} {t : ℕ}
    (ht : t < n + 2)
    (ih : ∀ m x e q, e ≠ m →
      (A.copyView U hU hF hA).toViewRealization.stateFrom ρ₀ t m (x, e) q = 0)
    {m' x e : Unit → F2}
    (h : e = m' → ∀ m o y, (A.kind ⟨t, ht⟩).op.upd m o = m' →
      (U ⟨t, ht⟩ m * A.circuit.gate ⟨t, ht⟩ m o) x y = 0) (q) :
    (A.copyView U hU hF hA).toViewRealization.stateFrom ρ₀ (t + 1) m' (x, e) q = 0 := by
  rw [CMCircuit.ViewRealization.stateFrom_succ_of_lt _ _ ht, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [Matrix.sum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  split_ifs with hk
  · rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun p _ => ?_
    obtain ⟨y, e₁⟩ := p
    obtain ⟨o, e₂⟩ := k
    change ((U ⟨t, ht⟩ e₂ * A.circuit.gate ⟨t, ht⟩ m o) ⊗ₖ
      Matrix.single ((A.kind ⟨t, ht⟩).op.upd e₂ o) e₂ 1) (x, e) (y, e₁) * _ = 0
    have hk' : (A.kind ⟨t, ht⟩).op.upd m o = m' := hk
    rw [kroneckerMap_apply, Matrix.single_apply]
    split_ifs with he
    · obtain ⟨he1, rfl⟩ := he
      by_cases hm : e₂ = m
      · subst hm
        rw [h (he1.symm.trans hk') e₂ o y hk', zero_mul, zero_mul]
      · refine mul_eq_zero_of_right _ ?_
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun p _ => mul_eq_zero_of_left (ih _ _ _ _ hm) _
    · rw [mul_zero, zero_mul]
  · rfl

/-- **The environment is in the memory** at any time. -/
theorem stateFrom_copyView_eq_zero (t : ℕ) (m x e : Unit → F2) (q) (he : e ≠ m) :
    (A.copyView U hU hF hA).toViewRealization.stateFrom
      (A.circuit.inState ⊗ₖ (A.copyView U hU hF hA).env) t m (x, e) q = 0 := by
  induction t generalizing m x e q with
  | zero =>
    rw [CMCircuit.ViewRealization.stateFrom_zero]
    by_cases hm : m = A.circuit.m0
    · subst hm
      rw [Pi.single_eq_same]
      exact mul_eq_zero_of_right _ (mul_eq_zero_of_left
        (Pi.single_eq_of_ne (M := fun _ : Unit → F2 => ℂ) he 1) _)
    · rw [Pi.single_eq_of_ne hm]
      rfl
  | succ t ih =>
    by_cases ht : t < n + 2
    · exact stateFrom_copyView_succ ht (fun m x e q he => ih m x e q he) (fun h => absurd h he) q
    · rw [CMCircuit.ViewRealization.stateFrom_succ_of_le _ _ (Nat.not_lt.1 ht)]
      exact ih m x e q he

end Copy

/-- **The fault that recalls the outcome**: the last preparation is followed by the bit flip
`X^a`, `a` read from the environment. -/
noncomputable def recallU (j : Fin (3 + 2)) (e : Unit → F2) : Matrix (Unit → F2) (Unit → F2) ℂ :=
  if j = 4 then place1 () (xzMat (e ()) 0) else 1

theorem recallU_unitary (j : Fin (3 + 2)) (e : Unit → F2) : (recallU j e)ᴴ * recallU j e = 1 := by
  unfold recallU
  split_ifs
  · rw [place1_conjTranspose, place1_mul, conjTranspose_xzMat_mul_self, place1_one]
  · rw [conjTranspose_one, Matrix.one_mul]

theorem recallU_eq_one (j : Fin (3 + 2)) (hj : j ∉ ({4} : Finset (Fin (3 + 2)))) (e : Unit → F2) :
    recallU j e = 1 :=
  ite_eq_right fun h => hj (Finset.mem_singleton.2 h)

theorem blk_recall (j : Fin (3 + 2)) : recallSpec.layout.blk j = univ := by
  fin_cases j <;> rfl

/-- **The realization of `QSpec.recallSpec` with one fault, at the last location, that leaves the
qubit in the state of the outcome of the measurement.** -/
noncomputable def recallView : recallSpec.circuit.AnyViewRealization recallSpec.layout.blk {4} where
  Eb := F2
  real := recallSpec.copyView recallU recallU_unitary recallU_eq_one blk_recall

/-- **With measurements the readout is never `1`.** -/
theorem out_recallView : recallView.real.toViewRealization.out 1 = 0 := by
  rw [← CMCircuit.ViewRealization.outFrom_inState]
  refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun x hx =>
    Finset.sum_eq_zero fun e _ => ?_
  have hx' : m () + x () = 1 := (Finset.mem_filter.1 hx).2
  refine (congrArg Complex.re (?_ : _ = (0 : ℂ))).trans Complex.zero_re
  refine stateFrom_copyView_succ (hU := recallU_unitary) (hF := recallU_eq_one) (hA := blk_recall)
    (ρ₀ := recallSpec.circuit.inState ⊗ₖ recallView.real.env) (t := 4) (by norm_num)
    (fun m x e q he => stateFrom_copyView_eq_zero 4 m x e q he) (fun _ m₁ o y hm => ?_) (x, e)
  obtain rfl : m₁ = m := hm
  change F2 at o
  change (recallU 4 m₁ * place1 () (Matrix.single (0 : F2) o (1 : ℂ))) x y = 0
  rw [recallU, ite_eq_left rfl, place1_mul, CompiledEC.place1_apply]
  split_ifs
  · rw [Matrix.mul_apply, F2.sum_eq]
    rcases F2.eq_zero_or_eq_one (m₁ ()) with h | h <;> rcases F2.eq_zero_or_eq_one (x ()) with h1 |
      h1 <;>
      simp_all [xzMat, Matrix.single_apply, (F2.add_self 1)]
  · rfl

/-! ### The inclusion is strict -/

/-- **The noise on a circuit with measurements is not the noise on its measurement-free form**
(Section 15.3.1): a fault pattern on the last location of `QSpec.recallSpec` has an outcome
distribution that no fault pattern on the same location of the measurement-free form has. -/
theorem not_realizedIn_mfNoisy :
    ¬ (recallSpec.circuit.noisyViewAny recallSpec.layout.blk).RealizedIn
      (recallSpec.mfNoisy resetFirst_recall) := fun h => by
  obtain ⟨r, hr⟩ := h recallView
  have h1 : (1 / 2 : ℝ) = 0 :=
    (MFReal.out_recall r 1).symm.trans ((congrFun hr 1).trans out_recallView)
  norm_num at h1

/-- **The noise on the measurement-free form is strictly weaker than the noise from joint initial
states of the circuit with measurements** (Section 15.3.1), for some circuit that resets first. -/
theorem exists_mfNoisy_ssubset : ∃ (A : QSpec Unit 3 F2) (h : A.ResetFirst),
    (A.mfNoisy h).RealizedIn (A.noisyJoint h) ∧ ¬ (A.noisyJoint h).RealizedIn (A.mfNoisy h) :=
  ⟨recallSpec, resetFirst_recall, mfNoisy_realizedIn_noisyJoint _, fun h =>
    not_realizedIn_mfNoisy ((withInput_realizedIn_noisyJoint resetFirst_recall recallSpec.input
      recallSpec.input_norm).trans h)⟩

end QSpec

end MemTower

end HilbertMB
