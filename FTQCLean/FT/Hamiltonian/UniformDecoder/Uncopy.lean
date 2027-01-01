/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.UniformDecoder.Tracker
/-!
# Lemma 15.7: the basis of the \*-decoder, with the measured ancillas disentangled

The gadget of a measurement of the Steane simulation couples the data block to an ancilla block
and measures the seven qubits of the ancilla. In the model of `QCoh` the measured qubits stay in
the register of the qubits: after a measurement in the basis `Z` each of them holds the value of
its cell, and after a measurement in the basis `X` it is the eigenstate of `X` named by its
cell. So no vector of fault runs is invariant, up to a sign, under a flip of the seven cells
alone, and the logical shift of the block of a measurement (`QHam.blockShift` on the cells of
`QHam.measCell`) annihilates the ideal run. The ideal decoder `𝒟` of Gottesman's Lemma 15.7,
eq. (15.67), treats the measured ancilla as junk; as a function of the configuration this
needs the change of basis of this file (`QHam.measUncopy`): the value of the cell is added to
the measured qubit of a measurement in the basis `Z`, and the sign of the product of the cell
and the qubit is applied at a measurement in the basis `X`. After it the measured qubits are
in a state that does not depend on the cells.

`QHam.decB` is this change of basis after the Hadamard transform of the cells of the
preparations of the data blocks (`QHam.cellHad (QHam.prepCells E σ)`); it is an isometry and it
keeps the decoded record.

## Main definitions

* `QHam.ancQub`: the qubits of the ancilla measured by the gadget of a measurement.
* `QHam.measUncopy`: the change of basis that disentangles them from the cells.
* `QHam.decB`: the basis of the \*-decoder.

## Main statements

* `QHam.decB_inner`, `QHam.decB_rec`: the basis change is an isometry and keeps the decoded
  record.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eq. (15.67); Section 14.4.2.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-- The qubits of the ancilla block measured by the gadget of the measurement `l`. -/
noncomputable def ancQub (E : STower.Circuit Out) (σ : E.L → ℕ) (l : E.L) (i : Fin 7) :
    (ftW E σ).Q :=
  (Sum.inr (Sum.inl (l, 0)), i)

/-- The basis of the location `l` if it is a measurement of `E` (after its waits on unprepared
qubits are turned into preparations). -/
noncomputable def measKind (E : STower.Circuit Out) (l : E.L) : Option Bool :=
  match opOf E.fixC l with
  | .meas _ => some (E.fixC.basis l)
  | _ => none

/-- The qubit word that holds, on the measured ancilla of every measurement in the basis `Z`,
the values of the cells of the measurement, and `0` elsewhere. -/
noncomputable def mCopy (E : STower.Circuit Out) (σ : E.L → ℕ) (s : (ftW E σ).L → Bool) :
    (ftW E σ).Q → F2 :=
  fun x => ∑ l : E.L, ∑ i : Fin 7,
    if measKind E l = some false ∧ ancQub E σ l i = x then F2.ofBool (s (measCell E σ l i)) else 0

/-- The sign of a configuration on the measured ancillas of the measurements in the basis `X`:
`-1` for every position where the cell of the measurement and the measured qubit are both
`1`. -/
noncomputable def mSign (E : STower.Circuit Out) (σ : E.L → ℕ)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) : ℂ :=
  ∏ l : E.L, ∏ i : Fin 7,
    if measKind E l = some true ∧ p.1 (measCell E σ l i) = true ∧ p.2 (ancQub E σ l i) = 1
    then -1 else 1

/-- The configuration with the values of the cells of the measurements in the basis `Z` added
to their measured qubits. -/
noncomputable def mShift (E : STower.Circuit Out) (σ : E.L → ℕ)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) : Cfg (ftW E σ).L (ftW E σ).Q :=
  (p.1, p.2 + mCopy E σ p.1)

/-- Adding the values of the cells twice changes nothing. -/
theorem mShift_mShift (E : STower.Circuit Out) (σ : E.L → ℕ)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) : mShift E σ (mShift E σ p) = p := by
  simp only [mShift, add_assoc, F2.vec_add_self, add_zero]

/-- The square of the sign of a configuration is `1`. -/
theorem mSign_mul_self (E : STower.Circuit Out) (σ : E.L → ℕ)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) : mSign E σ p * mSign E σ p = 1 := by
  simp only [mSign, ← prod_mul_distrib]
  refine prod_eq_one fun l _ => prod_eq_one fun i _ => ?_
  split_ifs <;> norm_num

/-- The sign of a configuration is real. -/
theorem star_mSign (E : STower.Circuit Out) (σ : E.L → ℕ)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) : star (mSign E σ p) = mSign E σ p := by
  simp only [mSign, Complex.star_def, map_prod]
  refine prod_congr rfl fun l _ => prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- **The change of basis that disentangles the measured ancillas from the cells**: the
amplitude of a configuration is, up to the sign of the measurements in the basis `X`, the
amplitude of the configuration with the cells of the measurements in the basis `Z` added to
their measured qubits. -/
noncomputable def measUncopy (E : STower.Circuit Out) (σ : E.L → ℕ) :
    (Cfg (ftW E σ).L (ftW E σ).Q → ℂ) →ₗ[ℂ] (Cfg (ftW E σ).L (ftW E σ).Q → ℂ) where
  toFun ξ p := mSign E σ p * ξ (mShift E σ p)
  map_add' ξ ξ' := by
    funext p
    simp only [Pi.add_apply, mul_add]
  map_smul' c ξ := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm]

/-- **The basis of the \*-decoder**: the Hadamard transform of the cells of the preparations of
the data blocks, then the change of basis that disentangles the measured ancillas. -/
noncomputable def decB (E : STower.Circuit Out) (σ : E.L → ℕ) :
    (Cfg (ftW E σ).L (ftW E σ).Q → ℂ) →ₗ[ℂ] (Cfg (ftW E σ).L (ftW E σ).Q → ℂ) :=
  measUncopy E σ ∘ₗ cellHad (prepCells E σ)

/-- The change of basis of the measured ancillas is an isometry. -/
theorem measUncopy_inner (E : STower.Circuit Out) (σ : E.L → ℕ)
    (ξ ξ' : Cfg (ftW E σ).L (ftW E σ).Q → ℂ) :
    ∑ p, star (measUncopy E σ ξ p) * measUncopy E σ ξ' p = ∑ p, star (ξ p) * ξ' p := by
  have e : ∀ p, star (measUncopy E σ ξ p) * measUncopy E σ ξ' p =
      star (ξ (mShift E σ p)) * ξ' (mShift E σ p) := fun p => by
    change star (mSign E σ p * ξ (mShift E σ p)) * (mSign E σ p * ξ' (mShift E σ p)) = _
    rw [star_mul', star_mSign, mul_mul_mul_comm, mSign_mul_self, one_mul]
  simp only [e]
  exact Fintype.sum_equiv (Function.Involutive.toPerm _ (mShift_mShift E σ)) _ _ fun _ => rfl

/-- **The basis of the \*-decoder is an isometry.** -/
theorem decB_inner (E : STower.Circuit Out) (σ : E.L → ℕ)
    (ξ ξ' : Cfg (ftW E σ).L (ftW E σ).Q → ℂ) :
    ∑ p, star (decB E σ ξ p) * decB E σ ξ' p = ∑ p, star (ξ p) * ξ' p :=
  (measUncopy_inner E σ _ _).trans (cellHad_inner (prepCells E σ) ξ ξ')

/-- **The basis of the \*-decoder keeps the decoded record**: it sends a configuration of the
simulation to configurations with the same decoded record. -/
theorem decB_rec (E : STower.Circuit Out) (σ : E.L → ℕ) {p p' : Cfg (ftW E σ).L (ftW E σ).Q}
    (h : decB E σ (Pi.single p 1) p' ≠ 0) : decR E σ p' = decR E σ p := by
  have e : decB E σ (Pi.single p 1) p' =
      mSign E σ p' * cellHad (prepCells E σ) (Pi.single p 1) (mShift E σ p') := rfl
  rw [e] at h
  have h1 : decR E σ (mShift E σ p') = decR E σ p :=
    decR_of_cellHad_prepCells_ne_zero E σ (right_ne_zero_of_mul h)
  have h2 : decR E σ p' = decR E σ (mShift E σ p') :=
    decR_eq_of_forall_meas E σ fun _ _ _ _ => rfl
  exact h2.trans h1

end QHam
