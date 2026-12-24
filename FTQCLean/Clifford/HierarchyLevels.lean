/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Hierarchy
import Mathlib.Topology.Instances.Matrix
import Mathlib.Order.Interval.Set.Infinite

/-!
# Levels of the Clifford hierarchy: Toffoli, `Z` rotations, and finiteness modulo phases

This file proves the remaining statements of Gottesman's Section 13.2.2 about the Clifford
hierarchy `C_k` (`Clifford.hierarchy`).

1. **The Toffoli gate** (eqs. (13.4)–(13.9)). `Clifford.tof a b t` sends `|s⟩` to the basis
   state with `s a · s b` added to the bit `t`. We prove its six conjugation identities
   `Tof X_a Tof = X_a CNOT_{b,t}`, `Tof X_b Tof = CNOT_{a,t} X_b`, `Tof X_t Tof = X_t`,
   `Tof Z_a Tof = Z_a`, `Tof Z_b Tof = Z_b`, `Tof Z_t Tof = CZ_{a,b} Z_t`, deduce
   `Tof ∈ C_3 \ C_2`, and show `Tof = H_t CCZ H_t`.

2. **Rotations about `Z`** (eqs. (13.10)–(13.11)). The group commutator of `R_θ` (on qubit `j`)
   with a Pauli operator `P` is `R_{2θ}` when `P` has an `X` or `Y` on qubit `j` and `1`
   otherwise, so `R_θ ∈ C_{k+1}` if and only if `R_{2θ} ∈ C_k`. Hence `R_θ ∈ C_k` exactly when
   `θ ∈ (π / 2^k) ℤ` (`rot_mem_hierarchy_iff`); in particular `R_{mπ/2^k} ∈ C_k \ C_{k-1}` for
   odd `m`, and `R_θ` lies in no level of the hierarchy when `θ / π` is not a dyadic rational.

3. **Finiteness modulo phases** (Section 13.2.2, after eq. (13.11)). For each `k` there is a
   finite set `F` of unitaries such that every element of `C_k` is a phase times an element of
   `F` (`hierarchy_finite_mod_phase`): a unitary is determined up to a phase by its action by
   conjugation on the Pauli group, and since `P² = ±1` the image `U P U† ∈ C_{k-1}` is one of
   finitely many phase multiples of the representatives of `C_{k-1}`. Consequently no level
   `C_k` is dense in the unitary group of a nonempty register (`hierarchy_not_dense`): the phase
   orbits of `F` form a closed set, and the rotations `R_θ`, `0 ≤ θ < π`, cannot all lie in
   finitely many phase orbits.

Phases follow `FTQCLean.Clifford.Matrix.Gates`: `R_θ = diag(e^{-iθ}, e^{iθ})`, so `R_{π/4}` is
the phase gate and `R_{π/8}` is the `T` gate.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 13.2.2, Definition 13.1 and eqs. (13.4)–(13.11).

## Main definitions

* `Clifford.tof a b t`: the Toffoli gate with controls `a`, `b` and target `t`.

## Main statements

* `Clifford.tof_mul_X_left_mul_tof`, …, `Clifford.tof_mul_Z_target_mul_tof`:
  eqs. (13.4)–(13.9).
* `Clifford.tof_mem_hierarchy_three`, `Clifford.tof_notMem_clifford`: `Tof ∈ C_3 \ C_2`.
* `Clifford.hadamard_mul_ccz_mul_hadamard`: `H_t CCZ H_t = Tof`.
* `Clifford.rot_comm_toMatrix`: the commutator of `R_θ` with a Pauli operator.
* `Clifford.rot_mem_hierarchy_iff`: `R_θ ∈ C_k ↔ θ ∈ (π / 2^k) ℤ` (eq. (13.11) and the text
  after it).
* `Clifford.rot_odd_mem_hierarchy_sdiff`: `R_{mπ/2^(k+1)} ∈ C_{k+1} \ C_k` for odd `m`.
* `Clifford.rot_notMem_hierarchy`: `R_θ ∉ C_k` for every `k` when `θ / π` is not dyadic.
* `Clifford.hierarchy_finite_mod_phase`: `C_k` is finite modulo phases.
* `Clifford.hierarchy_not_dense`: no `C_k` is dense.
-/

open Matrix

namespace Clifford

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Permutation matrices of bit-string maps -/

section Perm

/-- The matrix of a map `f` of bit strings: entry `1` at `(f s, s)` and `0` elsewhere. -/
def permMat (f : (ι → F2) → (ι → F2)) : Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.of fun s' s => if s' = f s then 1 else 0

theorem permMat_mul_permMat (f g : (ι → F2) → (ι → F2)) :
    permMat f * permMat g = permMat (f ∘ g) := by
  ext s' s
  rw [Matrix.mul_apply, Finset.sum_eq_single (g s)]
  · simp [permMat]
  · intro u _ hu
    simp [permMat, hu]
  · simp

theorem diagonal_mul_permMat (d : (ι → F2) → ℂ) (f : (ι → F2) → (ι → F2)) :
    Matrix.diagonal d * permMat f = Matrix.of fun s' s => if s' = f s then d s' else 0 := by
  ext s' s
  rw [Matrix.diagonal_mul]
  simp [permMat]

theorem permMat_mul_diagonal (d : (ι → F2) → ℂ) (f : (ι → F2) → (ι → F2)) :
    permMat f * Matrix.diagonal d = Matrix.of fun s' s => if s' = f s then d s else 0 := by
  ext s' s
  rw [Matrix.mul_diagonal]
  simp [permMat]

omit [DecidableEq ι] in
theorem permMat_id : permMat (id : (ι → F2) → (ι → F2)) = 1 := by
  ext s' s
  simp [permMat, Matrix.one_apply]

omit [DecidableEq ι] in
theorem permMat_conjTranspose_of_involutive {f : (ι → F2) → (ι → F2)}
    (hf : Function.Involutive f) : (permMat f)ᴴ = permMat f := by
  ext s' s
  simp only [Matrix.conjTranspose_apply, permMat, Matrix.of_apply]
  have : (s = f s') ↔ (s' = f s) := by
    constructor
    · intro h; rw [h, hf]
    · intro h; rw [h, hf]
  by_cases h : s' = f s
  · subst h
    simp [hf s]
  · have h' : ¬ s = f s' := fun e => h (this.mp e)
    simp [h, h']

theorem permMat_mul_self_of_involutive {f : (ι → F2) → (ι → F2)}
    (hf : Function.Involutive f) : permMat f * permMat f = 1 := by
  rw [permMat_mul_permMat, hf.comp_self, permMat_id]

theorem permMat_mul_diagonal_of_involutive {f : (ι → F2) → (ι → F2)}
    (hf : Function.Involutive f) (d : (ι → F2) → ℂ) :
    permMat f * Matrix.diagonal d = Matrix.diagonal (d ∘ f) * permMat f := by
  rw [permMat_mul_diagonal, diagonal_mul_permMat]
  ext s' s
  simp only [Matrix.of_apply, Function.comp_apply]
  by_cases h : s' = f s
  · subst h
    simp [hf s]
  · simp [h]

theorem permMat_mem_unitaryGroup_of_involutive {f : (ι → F2) → (ι → F2)}
    (hf : Function.Involutive f) : permMat f ∈ Matrix.unitaryGroup (ι → F2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    permMat_conjTranspose_of_involutive hf, permMat_mul_self_of_involutive hf]

theorem toMatrix_X_eq_permMat (j : ι) :
    Pauli.toMatrix (Pauli.X j) = permMat (fun s => s + Pi.single j 1) := by
  ext t s
  rw [toMatrix_X_apply]
  rfl

theorem toMatrix_Z_eq_diagonal (j : ι) :
    Pauli.toMatrix (Pauli.Z j) = Matrix.diagonal fun s : ι → F2 => (-1 : ℂ) ^ (s j).val := by
  ext t s
  rw [toMatrix_Z_apply, Matrix.diagonal_apply]
  by_cases h : t = s
  · subst h; simp
  · simp [h]

theorem cnot_eq_permMat (c t : ι) :
    cnot c t = permMat (fun s => Function.update s t (s t + s c)) :=
  rfl

end Perm

/-! ### The Toffoli gate (eqs. (13.4)–(13.9)) -/

section Toffoli

/-- The Toffoli gate with controls `a`, `b` and target `t`: it sends the basis state `|s⟩` to the
basis state with the product `s a · s b` added to the bit `t` (Gottesman, Section 6.5 and
Section 13.2.2). -/
def tof (a b t : ι) : Matrix (ι → F2) (ι → F2) ℂ :=
  permMat fun s => Function.update s t (s t + s a * s b)

variable {a b t : ι}

omit [Fintype ι] in
private theorem tofMap_involutive (hat : a ≠ t) (hbt : b ≠ t) :
    Function.Involutive fun s : ι → F2 => Function.update s t (s t + s a * s b) := by
  intro s
  funext i
  simp only [Function.update_apply, hat, hbt, ite_true, ite_false]
  split_ifs <;> subst_vars <;> ring_nf; simp_all [show (2 : F2) = 0 from rfl]

/-- The Toffoli gate is a self-inverse unitary. -/
theorem tof_mem_unitaryGroup (hat : a ≠ t) (hbt : b ≠ t) :
    tof a b t ∈ Matrix.unitaryGroup (ι → F2) ℂ :=
  permMat_mem_unitaryGroup_of_involutive (tofMap_involutive hat hbt)

theorem tof_mul_self (hat : a ≠ t) (hbt : b ≠ t) : tof a b t * tof a b t = 1 :=
  permMat_mul_self_of_involutive (tofMap_involutive hat hbt)

theorem tof_conjTranspose (hat : a ≠ t) (hbt : b ≠ t) : (tof a b t)ᴴ = tof a b t :=
  permMat_conjTranspose_of_involutive (tofMap_involutive hat hbt)

/-- **Eq. (13.4)**: `Tof X_a Tof = X_a CNOT_{b,t}`. -/
theorem tof_mul_X_left_mul_tof (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    tof a b t * Pauli.toMatrix (Pauli.X a) * tof a b t =
      Pauli.toMatrix (Pauli.X a) * cnot b t := by
  rw [tof, toMatrix_X_eq_permMat, cnot_eq_permMat, permMat_mul_permMat, permMat_mul_permMat,
    permMat_mul_permMat]
  congr 1
  funext s i
  simp only [Function.comp_apply, Pi.add_apply, Function.update_apply, Pi.single_apply, hat, hbt,
    Ne.symm hat, Ne.symm hab, ite_true, ite_false]
  split_ifs <;> subst_vars <;> ring_nf <;> simp_all [show (2 : F2) = 0 from rfl]

/-- **Eq. (13.5)**: `Tof X_b Tof = CNOT_{a,t} X_b`. -/
theorem tof_mul_X_right_mul_tof (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    tof a b t * Pauli.toMatrix (Pauli.X b) * tof a b t =
      cnot a t * Pauli.toMatrix (Pauli.X b) := by
  rw [tof, toMatrix_X_eq_permMat, cnot_eq_permMat, permMat_mul_permMat, permMat_mul_permMat,
    permMat_mul_permMat]
  congr 1
  funext s i
  simp only [Function.comp_apply, Pi.add_apply, Function.update_apply, Pi.single_apply, hat, hbt,
    hab, Ne.symm hbt, ite_true, ite_false]
  split_ifs <;> subst_vars <;> ring_nf; simp_all [show (2 : F2) = 0 from rfl]

/-- **Eq. (13.6)**: `Tof X_t Tof = X_t`. -/
theorem tof_mul_X_target_mul_tof (hat : a ≠ t) (hbt : b ≠ t) :
    tof a b t * Pauli.toMatrix (Pauli.X t) * tof a b t = Pauli.toMatrix (Pauli.X t) := by
  rw [tof, toMatrix_X_eq_permMat, permMat_mul_permMat, permMat_mul_permMat]
  congr 1
  funext s i
  simp only [Function.comp_apply, Pi.add_apply, Function.update_apply, Pi.single_apply, hat, hbt,
    ite_true, ite_false]
  split_ifs <;> subst_vars <;> ring_nf; simp_all [show (2 : F2) = 0 from rfl]

/-- A diagonal matrix whose entries do not depend on the target bit commutes with `Tof`. -/
private theorem tof_mul_diagonal_mul_tof_of_indep (hat : a ≠ t) (hbt : b ≠ t)
    (d : (ι → F2) → ℂ) (hd : ∀ s x, d (Function.update s t x) = d s) :
    tof a b t * Matrix.diagonal d * tof a b t = Matrix.diagonal d := by
  rw [tof, permMat_mul_diagonal_of_involutive (tofMap_involutive hat hbt), Matrix.mul_assoc,
    permMat_mul_self_of_involutive (tofMap_involutive hat hbt), Matrix.mul_one]
  congr 1
  funext s
  exact hd s _

/-- **Eq. (13.7)**: `Tof Z_a Tof = Z_a`. -/
theorem tof_mul_Z_left_mul_tof (hat : a ≠ t) (hbt : b ≠ t) :
    tof a b t * Pauli.toMatrix (Pauli.Z a) * tof a b t = Pauli.toMatrix (Pauli.Z a) := by
  rw [toMatrix_Z_eq_diagonal]
  exact tof_mul_diagonal_mul_tof_of_indep hat hbt _ fun s x => by
    rw [Function.update_of_ne hat]

/-- **Eq. (13.8)**: `Tof Z_b Tof = Z_b`. -/
theorem tof_mul_Z_right_mul_tof (hat : a ≠ t) (hbt : b ≠ t) :
    tof a b t * Pauli.toMatrix (Pauli.Z b) * tof a b t = Pauli.toMatrix (Pauli.Z b) := by
  rw [toMatrix_Z_eq_diagonal]
  exact tof_mul_diagonal_mul_tof_of_indep hat hbt _ fun s x => by
    rw [Function.update_of_ne hbt]

/-- **Eq. (13.9)**: `Tof Z_t Tof = CZ_{a,b} Z_t`. -/
theorem tof_mul_Z_target_mul_tof (hat : a ≠ t) (hbt : b ≠ t) :
    tof a b t * Pauli.toMatrix (Pauli.Z t) * tof a b t = cz a b * Pauli.toMatrix (Pauli.Z t) := by
  rw [toMatrix_Z_eq_diagonal, cz, Matrix.diagonal_mul_diagonal, tof,
    permMat_mul_diagonal_of_involutive (tofMap_involutive hat hbt), Matrix.mul_assoc,
    permMat_mul_self_of_involutive (tofMap_involutive hat hbt), Matrix.mul_one]
  congr 1
  funext s
  simp only [Function.comp_apply, Function.update_self]
  rcases F2.eq_zero_or_eq_one (s t) with h1 | h1 <;>
    rcases F2.eq_zero_or_eq_one (s a) with h2 | h2 <;>
    rcases F2.eq_zero_or_eq_one (s b) with h3 | h3 <;>
    simp [h1, h2, h3, show (1 : F2).val = 1 from rfl, show (1 : F2) + 1 = 0 by decide]

/-- `Tof` commutes with `X_i` for every qubit `i` other than `a`, `b`, `t`. -/
theorem tof_mul_X_of_ne (hat : a ≠ t) (hbt : b ≠ t) {i : ι} (hia : i ≠ a) (hib : i ≠ b)
    (hit : i ≠ t) :
    tof a b t * Pauli.toMatrix (Pauli.X i) * tof a b t = Pauli.toMatrix (Pauli.X i) := by
  rw [tof, toMatrix_X_eq_permMat, permMat_mul_permMat, permMat_mul_permMat]
  congr 1
  funext s j
  simp only [Function.comp_apply, Pi.add_apply, Function.update_apply, Pi.single_apply, hat, hbt,
    Ne.symm hia, Ne.symm hib, Ne.symm hit, ite_true, ite_false]
  split_ifs <;> subst_vars <;> ring_nf <;> simp_all [show (2 : F2) = 0 from rfl]

private theorem cnot_mem_clifford' {c t : ι} (h : c ≠ t) :
    (⟨cnot c t, cnot_mem_unitaryGroup h⟩ : Matrix.unitaryGroup (ι → F2) ℂ) ∈ Clifford ι :=
  (exists_conjAut_eq_of_forall_mul_eq (cnot_mem_unitaryGroup h) (PauliAut.cnot c t h)
    (cnot_mul_toMatrix c t h)).1

/-- The Toffoli gate as an element of the unitary group. -/
noncomputable def tofU (hat : a ≠ t) (hbt : b ≠ t) : Matrix.unitaryGroup (ι → F2) ℂ :=
  ⟨tof a b t, tof_mem_unitaryGroup hat hbt⟩

private theorem coe_tofU_conj (hat : a ≠ t) (hbt : b ≠ t) (P : Pauli ι) :
    ((tofU hat hbt * Pauli.toUnitary P * (tofU hat hbt)⁻¹ : Matrix.unitaryGroup (ι → F2) ℂ) :
      Matrix (ι → F2) (ι → F2) ℂ) = tof a b t * Pauli.toMatrix P * tof a b t := by
  change tof a b t * Pauli.toMatrix P * star (tof a b t) = _
  rw [Matrix.star_eq_conjTranspose, tof_conjTranspose hat hbt]

/-- **The Toffoli gate lies in `C_3`** (Gottesman, Section 13.2.2): by eqs. (13.4)–(13.9) it
conjugates every `X_i` and `Z_i` into the Clifford group. -/
theorem tof_mem_hierarchy_three (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    tofU hat hbt ∈ hierarchy ι 3 := by
  rw [mem_hierarchy_three_iff_generators]
  have hcomm : ∀ (P : Pauli ι), tof a b t * Pauli.toMatrix P * tof a b t = Pauli.toMatrix P →
      tofU hat hbt * Pauli.toUnitary P * (tofU hat hbt)⁻¹ ∈ Clifford ι := by
    intro P hP
    have : tofU hat hbt * Pauli.toUnitary P * (tofU hat hbt)⁻¹ = Pauli.toUnitary P :=
      Subtype.ext ((coe_tofU_conj hat hbt P).trans hP)
    rw [this]
    exact (ofPauli P).property
  refine ⟨fun i => ?_, fun i => ?_⟩
  · by_cases hia : i = a
    · subst hia
      have : tofU hat hbt * Pauli.toUnitary (Pauli.X i) * (tofU hat hbt)⁻¹ =
          Pauli.toUnitary (Pauli.X i) * ⟨cnot b t, cnot_mem_unitaryGroup hbt⟩ :=
        Subtype.ext ((coe_tofU_conj hat hbt _).trans (tof_mul_X_left_mul_tof hab hat hbt))
      rw [this]
      exact mul_mem (ofPauli _).property (cnot_mem_clifford' hbt)
    by_cases hib : i = b
    · subst hib
      have : tofU hat hbt * Pauli.toUnitary (Pauli.X i) * (tofU hat hbt)⁻¹ =
          ⟨cnot a t, cnot_mem_unitaryGroup hat⟩ * Pauli.toUnitary (Pauli.X i) :=
        Subtype.ext ((coe_tofU_conj hat hbt _).trans (tof_mul_X_right_mul_tof hab hat hbt))
      rw [this]
      exact mul_mem (cnot_mem_clifford' hat) (ofPauli _).property
    by_cases hit : i = t
    · subst hit
      exact hcomm _ (tof_mul_X_target_mul_tof hat hbt)
    · exact hcomm _ (tof_mul_X_of_ne hat hbt hia hib hit)
  · by_cases hit : i = t
    · subst hit
      have : tofU hat hbt * Pauli.toUnitary (Pauli.Z i) * (tofU hat hbt)⁻¹ =
          ⟨cz a b, cz_mem_unitaryGroup a b⟩ * Pauli.toUnitary (Pauli.Z i) :=
        Subtype.ext ((coe_tofU_conj hat hbt _).trans (tof_mul_Z_target_mul_tof hat hbt))
      rw [this]
      exact mul_mem (cz_mem_clifford hab) (ofPauli _).property
    · refine hcomm _ ?_
      rw [toMatrix_Z_eq_diagonal]
      exact tof_mul_diagonal_mul_tof_of_indep hat hbt _ fun s x => by
        rw [Function.update_of_ne hit]

/-- **The Toffoli gate is not Clifford** (`Tof ∈ C_3 \ C_2`): by eq. (13.9) it conjugates `Z_t`
to `CZ_{a,b} Z_t`, which is not a Pauli operator. -/
theorem tof_notMem_clifford (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    tofU hat hbt ∉ Clifford ι := by
  intro hC
  have h1 : tofU hat hbt * Pauli.toUnitary (Pauli.Z t) * (tofU hat hbt)⁻¹ ∈ hierarchy ι 1 :=
    (mem_hierarchy_two_iff.mpr hC) (Pauli.Z t)
  have hconj : tofU hat hbt * Pauli.toUnitary (Pauli.Z t) * (tofU hat hbt)⁻¹ =
      ⟨cz a b, cz_mem_unitaryGroup a b⟩ * Pauli.toUnitary (Pauli.Z t) :=
    Subtype.ext ((coe_tofU_conj hat hbt _).trans (tof_mul_Z_target_mul_tof hat hbt))
  rw [hconj] at h1
  have h2 := mul_mem_hierarchy_one h1 (toUnitary_mem_hierarchy_one (Pauli.Z t))
  rw [mul_assoc, ← map_mul, Pauli.Z_mul_Z, map_one, mul_one] at h2
  exact cz_notMem_hierarchy_one hab h2

/-- The projector onto the basis states with both control bits set. -/
private def ctrlBoth (a b : ι) : Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.diagonal fun s => if s a = 1 ∧ s b = 1 then 1 else 0

omit [DecidableEq ι] in
private theorem F2_cases (x : F2) : x = 0 ∨ x = 1 := F2.eq_zero_or_eq_one x

private theorem ccz_eq_ctrlBoth :
    ccz a b t = ctrlBoth a b * Pauli.toMatrix (Pauli.Z t) + (1 - ctrlBoth a b) := by
  rw [ccz, ctrlBoth, toMatrix_Z_eq_diagonal, Matrix.diagonal_mul_diagonal]
  ext s' s
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
  by_cases h : s' = s
  · subst h
    rcases F2_cases (s' t) with h1 | h1 <;> rcases F2_cases (s' a) with h2 | h2 <;>
      rcases F2_cases (s' b) with h3 | h3 <;>
      simp [h1, h2, h3, show (1 : F2).val = 1 from rfl]
  · simp [h]

private theorem tof_eq_ctrlBoth (hat : a ≠ t) (hbt : b ≠ t) :
    tof a b t = ctrlBoth a b * Pauli.toMatrix (Pauli.X t) + (1 - ctrlBoth a b) := by
  rw [tof, ctrlBoth, toMatrix_X_eq_permMat, diagonal_mul_permMat]
  ext s' s
  simp only [permMat, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.diagonal_apply]
  have hta : (Pi.single t (1 : F2) : ι → F2) a = 0 := Pi.single_eq_of_ne hat 1
  have htb : (Pi.single t (1 : F2) : ι → F2) b = 0 := Pi.single_eq_of_ne hbt 1
  have hne : s + Pi.single t 1 ≠ s := by
    intro h
    have := congrFun h t
    simp at this
  by_cases hab1 : s a = 1 ∧ s b = 1
  · have hupd : Function.update s t (s t + s a * s b) = s + Pi.single t 1 := by
      funext i
      by_cases hi : i = t
      · subst hi; simp [hab1.1, hab1.2]
      · simp [hi]
    simp only [hupd]
    by_cases hs : s' = s + Pi.single t 1
    · subst hs
      simp [hta, htb, hab1, hne]
    · by_cases hss : s' = s
      · subst hss; simp [hab1, Ne.symm hne]
      · simp [hs, hss]
  · have hupd : Function.update s t (s t + s a * s b) = s := by
      funext i
      by_cases hi : i = t
      · subst hi
        rcases F2_cases (s a) with h2 | h2 <;> rcases F2_cases (s b) with h3 | h3 <;>
          simp_all
      · simp [Function.update_of_ne hi]
    simp only [hupd]
    by_cases hss : s' = s
    · subst hss
      simp [Ne.symm hne, hab1]
    · by_cases hs : s' = s + Pi.single t 1
      · subst hs
        simp [hta, htb, hab1, hne]
      · simp [hs, hss]

omit [DecidableEq ι] in
private theorem onSite_apply' [DecidableEq ι] (j : ι) (K : Matrix F2 F2 ℂ) (t s : ι → F2) :
    Qubit.onSite j K t s = if ∀ i ≠ j, t i = s i then K (t j) (s j) else 0 := by
  unfold Qubit.onSite
  rw [Matrix.piKron_update_apply]
  simp only [Matrix.one_apply, Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_compl,
    Finset.mem_singleton, mul_ite, mul_one, mul_zero]

/-- A diagonal matrix whose entries do not depend on the bit `j` commutes with every gate acting
on qubit `j` alone. -/
theorem diagonal_mul_onSite_of_indep {j : ι} (d : (ι → F2) → ℂ)
    (hd : ∀ s x, d (Function.update s j x) = d s) (K : Matrix F2 F2 ℂ) :
    Matrix.diagonal d * Qubit.onSite j K = Qubit.onSite j K * Matrix.diagonal d := by
  ext s' s
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, onSite_apply']
  split_ifs with h
  · have hs : s' = Function.update s j (s' j) := by
      funext i
      by_cases hi : i = j
      · subst hi; simp
      · rw [Function.update_of_ne hi]; exact h i hi
    rw [hs, hd, Function.update_self, mul_comm]
  · simp

private theorem qubit_hadamard_conjTranspose : Qubit.hadamardᴴ = Qubit.hadamard := by
  have hstar : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  ext x y
  rw [Matrix.conjTranspose_apply, Qubit.hadamard, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.of_apply, smul_eq_mul, smul_eq_mul, star_mul', hstar, mul_comm y.val]
  congr 1
  rcases F2_cases x with rfl | rfl <;> rcases F2_cases y with rfl | rfl <;> simp

/-- The Hadamard gate is self-adjoint. -/
theorem hadamard_conjTranspose (j : ι) : (hadamard j)ᴴ = hadamard j := by
  rw [hadamard, Qubit.onSite_conjTranspose, qubit_hadamard_conjTranspose]

/-- The Hadamard gate is an involution. -/
theorem hadamard_mul_self (j : ι) : hadamard j * hadamard j = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp (hadamard_mem_unitaryGroup j)
  rwa [Matrix.star_eq_conjTranspose, hadamard_conjTranspose] at h

/-- **`Tof = H_t CCZ H_t`** (Gottesman, Section 13.2.2): conjugating the target of the
controlled-controlled-`Z` by Hadamards gives the Toffoli gate. -/
theorem hadamard_mul_ccz_mul_hadamard (hat : a ≠ t) (hbt : b ≠ t) :
    hadamard t * ccz a b t * hadamard t = tof a b t := by
  have hcomm : ctrlBoth a b * hadamard t = hadamard t * ctrlBoth a b :=
    diagonal_mul_onSite_of_indep _ (fun s x => by
      rw [Function.update_of_ne hat, Function.update_of_ne hbt]) _
  have hZX : hadamard t * Pauli.toMatrix (Pauli.Z t) * hadamard t = Pauli.toMatrix (Pauli.X t) := by
    rw [hadamard_mul_toMatrix, PauliAut.hadamard_Z, Matrix.mul_assoc, hadamard_mul_self,
      Matrix.mul_one]
  rw [ccz_eq_ctrlBoth, tof_eq_ctrlBoth hat hbt]
  calc hadamard t * (ctrlBoth a b * Pauli.toMatrix (Pauli.Z t) + (1 - ctrlBoth a b)) *
        hadamard t
      = (hadamard t * ctrlBoth a b) * Pauli.toMatrix (Pauli.Z t) * hadamard t +
          hadamard t * hadamard t - (hadamard t * ctrlBoth a b) * hadamard t := by noncomm_ring
    _ = ctrlBoth a b * (hadamard t * Pauli.toMatrix (Pauli.Z t) * hadamard t) +
          hadamard t * hadamard t - ctrlBoth a b * (hadamard t * hadamard t) := by
        rw [← hcomm]; noncomm_ring
    _ = ctrlBoth a b * Pauli.toMatrix (Pauli.X t) + (1 - ctrlBoth a b) := by
        rw [hZX, hadamard_mul_self]; noncomm_ring

end Toffoli

/-! ### Rotations about `Z` in the hierarchy (eqs. (13.10)–(13.11)) -/

section Rotations

/-- The rotation `R_θ` on qubit `j` as an element of the unitary group. -/
noncomputable def rotU (θ : ℝ) (j : ι) : Matrix.unitaryGroup (ι → F2) ℂ :=
  ⟨rot θ j, rot_mem_unitaryGroup θ j⟩

/-- A Pauli matrix moves a diagonal matrix past it by translating the diagonal by its `X` part. -/
theorem toMatrix_mul_diagonal (P : Pauli ι) (g : (ι → F2) → ℂ) :
    Pauli.toMatrix P * Matrix.diagonal g =
      Matrix.diagonal (fun t => g (t + P.x)) * Pauli.toMatrix P := by
  ext t s
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, toMatrix_apply]
  split_ifs with h
  · subst h
    rw [add_assoc, show P.x + P.x = 0 from funext fun i => CharTwo.add_self_eq_zero (P.x i),
      add_zero, mul_comm]
  · simp

private theorem rot_entry_mul_star (θ : ℝ) (v w : F2) :
    Complex.exp ((-1 : ℂ) ^ (v.val + 1) * θ * Complex.I) *
        star (Complex.exp ((-1 : ℂ) ^ (w.val + 1) * θ * Complex.I)) =
      if w = v + 1 then Complex.exp ((-1 : ℂ) ^ (v.val + 1) * (2 * θ : ℝ) * Complex.I)
      else 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  rcases F2_cases v with rfl | rfl <;> rcases F2_cases w with rfl | rfl <;>
    simp [show (1 : F2).val = 1 from rfl, show (1 : F2) + 1 = 0 by decide, map_mul,
      Complex.conj_ofReal] <;> ring_nf

/-- **The commutator of `R_θ` with a Pauli operator** (eqs. (13.10)–(13.11)): it is `R_{2θ}` (on
the same qubit) when `P` has an `X` or `Y` on qubit `j`, and the identity otherwise. -/
theorem rot_comm_toMatrix (θ : ℝ) (j : ι) (P : Pauli ι) :
    rot θ j * Pauli.toMatrix P * (rot θ j)ᴴ * (Pauli.toMatrix P)ᴴ =
      if P.x j = 1 then rot (2 * θ) j else 1 := by
  have hPP : Pauli.toMatrix P * (Pauli.toMatrix P)ᴴ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp (Pauli.toMatrix_mem_unitaryGroup P)
    rwa [Matrix.star_eq_conjTranspose] at this
  rw [rot_eq_diagonal, Matrix.diagonal_conjTranspose, Matrix.mul_assoc _ (Pauli.toMatrix P),
    toMatrix_mul_diagonal, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, Matrix.mul_assoc,
    hPP, Matrix.mul_one]
  split_ifs with hx
  · rw [rot_eq_diagonal]
    congr 1
    funext t
    simp only [Pi.star_apply]
    rw [rot_entry_mul_star]
    simp [hx]
  · rw [← Matrix.diagonal_one]
    congr 1
    funext t
    simp only [Pi.star_apply]
    have hx0 : P.x j = 0 := by
      rcases F2_cases (P.x j) with h | h
      · exact h
      · exact absurd h hx
    rw [rot_entry_mul_star]
    simp [hx0]

private theorem coe_rot_comm (θ : ℝ) (j : ι) (P : Pauli ι) :
    ((rotU θ j * Pauli.toUnitary P * (rotU θ j)⁻¹ * (Pauli.toUnitary P)⁻¹ :
      Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) =
      rot θ j * Pauli.toMatrix P * (rot θ j)ᴴ * (Pauli.toMatrix P)ᴴ := by
  change rot θ j * Pauli.toMatrix P * star (rot θ j) * star (Pauli.toMatrix P) = _
  rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose]

/-- `R_θ ∈ C_{k+1}` if and only if `R_{2θ} ∈ C_k` (eqs. (13.10)–(13.11)), for every `k`. -/
theorem rot_mem_hierarchy_succ_iff (k : ℕ) (θ : ℝ) (j : ι) :
    rotU θ j ∈ hierarchy ι (k + 1) ↔ rotU (2 * θ) j ∈ hierarchy ι k := by
  have hc : ∀ P : Pauli ι, rotU θ j * Pauli.toUnitary P * (rotU θ j)⁻¹ *
      (Pauli.toUnitary P)⁻¹ = if P.x j = 1 then rotU (2 * θ) j else 1 := by
    intro P
    apply Subtype.ext
    rw [coe_rot_comm, rot_comm_toMatrix]
    split_ifs <;> rfl
  rw [mem_hierarchy_succ_iff_commutator]
  constructor
  · intro h
    have h' := h (Pauli.X j)
    rw [hc] at h'
    simpa using h'
  · intro h P
    rw [hc]
    split_ifs
    · exact h
    · exact one_mem_hierarchy k

/-- `R_θ` is a global phase exactly when `θ ∈ π ℤ`. -/
theorem rot_mem_hierarchy_zero_iff (θ : ℝ) (j : ι) :
    rotU θ j ∈ hierarchy ι 0 ↔ ∃ m : ℤ, θ = m * Real.pi := by
  constructor
  · rintro ⟨c, hc⟩
    change rot θ j = c • 1 at hc
    rw [rot_eq_diagonal] at hc
    have h0 := congrFun (congrFun hc 0) 0
    have h1 := congrFun (congrFun hc (Pi.single j 1)) (Pi.single j 1)
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, Pi.zero_apply, Pi.single_eq_same] at h0 h1
    have h2 : Complex.exp (2 * θ * Complex.I) = 1 := by
      have e1 : Complex.exp (2 * θ * Complex.I) =
          Complex.exp ((-1 : ℂ) ^ ((1 : F2).val + 1) * θ * Complex.I) *
            Complex.exp (-((-1 : ℂ) ^ ((0 : F2).val + 1) * θ * Complex.I)) := by
        rw [← Complex.exp_add]
        congr 1
        simp only [show (1 : F2).val = 1 from rfl, show (0 : F2).val = 0 from rfl]
        ring
      rw [e1, h1, ← h0, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h2
    refine ⟨n, ?_⟩
    have him := congrArg Complex.im hn
    simp at him
    linarith
  · rintro ⟨m, rfl⟩
    refine ⟨Complex.exp (-((m * Real.pi : ℝ) : ℂ) * Complex.I), ?_⟩
    change rot _ j = _
    have key : Complex.exp (((m * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-((m * Real.pi : ℝ) : ℂ) * Complex.I) := by
      have e : Complex.exp (((m * Real.pi : ℝ) : ℂ) * Complex.I) =
          Complex.exp (-((m * Real.pi : ℝ) : ℂ) * Complex.I) *
            Complex.exp (m * (2 * Real.pi * Complex.I)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [e, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [rot_eq_diagonal, ← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    congr 1
    funext s
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    rcases F2_cases (s j) with h | h <;> rw [h]
    · congr 1; simp [show (0 : F2).val = 0 from rfl]
    · rw [← key]; congr 1; simp [show (1 : F2).val = 1 from rfl]

/-- **`R_θ ∈ C_k` if and only if `θ ∈ (π / 2^k) ℤ`** (Gottesman, Section 13.2.2, after
eqs. (13.10)–(13.11)). For `k = 3` this is the statement `R_θ ∈ C_3 ↔ θ ∈ (π/8) ℤ`. -/
theorem rot_mem_hierarchy_iff (k : ℕ) (θ : ℝ) (j : ι) :
    rotU θ j ∈ hierarchy ι k ↔ ∃ m : ℤ, θ = m * Real.pi / 2 ^ k := by
  induction k generalizing θ with
  | zero => simpa using rot_mem_hierarchy_zero_iff θ j
  | succ k ih =>
    rw [rot_mem_hierarchy_succ_iff, ih]
    have h2 : (0 : ℝ) < 2 ^ k := by positivity
    constructor <;> rintro ⟨m, hm⟩ <;> refine ⟨m, ?_⟩
    · rw [pow_succ]
      field_simp at hm ⊢
      linarith
    · rw [hm, pow_succ]
      field_simp

/-- The case `k = 3`: `R_θ ∈ C_3` exactly when `θ` is a multiple of `π/8`. -/
theorem rot_mem_hierarchy_three_iff (θ : ℝ) (j : ι) :
    rotU θ j ∈ hierarchy ι 3 ↔ ∃ m : ℤ, θ = m * Real.pi / 8 := by
  rw [rot_mem_hierarchy_iff]
  norm_num

/-- **`R_{mπ/2^(k+1)} ∈ C_{k+1} \ C_k` for odd `m`** (Gottesman, Section 13.2.2): every level of
the hierarchy contains rotations that are not in the level below. -/
theorem rot_odd_mem_hierarchy_sdiff (k : ℕ) {m : ℤ} (hm : Odd m) (j : ι) :
    rotU (m * Real.pi / 2 ^ (k + 1)) j ∈ hierarchy ι (k + 1) ∧
      rotU (m * Real.pi / 2 ^ (k + 1)) j ∉ hierarchy ι k := by
  refine ⟨(rot_mem_hierarchy_iff _ _ j).mpr ⟨m, rfl⟩, fun h => ?_⟩
  obtain ⟨m', hm'⟩ := (rot_mem_hierarchy_iff _ _ j).mp h
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hR : (m : ℝ) = 2 * m' := by
    rw [pow_succ] at hm'
    field_simp at hm'
    linarith
  have hZ : m = 2 * m' := by exact_mod_cast hR
  obtain ⟨r, hr⟩ := hm
  omega

/-- **Rotations by non-dyadic angles lie in no level of the hierarchy** (Gottesman,
Section 13.2.2): if `θ ≠ mπ/2^k` for all integers `m` and `k`, then `R_θ ∉ C_k` for every `k`. -/
theorem rot_notMem_hierarchy {θ : ℝ} (hθ : ∀ (k : ℕ) (m : ℤ), θ ≠ m * Real.pi / 2 ^ k)
    (j : ι) (k : ℕ) : rotU θ j ∉ hierarchy ι k := by
  intro h
  obtain ⟨m, hm⟩ := (rot_mem_hierarchy_iff k θ j).mp h
  exact hθ k m hm

end Rotations

/-! ### Finiteness modulo phases and non-density (Section 13.2.2) -/

section Finiteness

private theorem toMatrix_mul_self_eq (P : Pauli ι) :
    Pauli.toMatrix P * Pauli.toMatrix P = 1 ∨ Pauli.toMatrix P * Pauli.toMatrix P = -1 := by
  rcases Pauli.mul_self_eq_one_or P with h | h
  · left; rw [← map_mul, h, map_one]
  · right; rw [← map_mul, h, toMatrix_neg, map_one]

private theorem eq_I_pow_of_pow_four {z : ℂ} (h : z ^ 4 = 1) :
    ∃ j : Fin 4, z = Complex.I ^ (j : ℕ) := by
  have h0 : (z - 1) * (z + 1) * (z - Complex.I) * (z + Complex.I) = 0 := by
    linear_combination h + (1 - z ^ 2) * Complex.I_sq
  rcases mul_eq_zero.mp h0 with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · exact ⟨0, by simp; linear_combination h3⟩
      · exact ⟨2, by simp; linear_combination h3⟩
    · exact ⟨1, by simp; linear_combination h2⟩
  · exact ⟨3, by simp [pow_succ]; linear_combination h1⟩

omit [DecidableEq ι] in
private theorem smul_one_inj {x y : ℂ}
    (h : x • (1 : Matrix (ι → F2) (ι → F2) ℂ) = y • (1 : Matrix (ι → F2) (ι → F2) ℂ)) :
    x = y := by
  simpa using congrFun (congrFun h 0) 0

omit [DecidableEq ι] in
private theorem sq_sq_eq_of_sq_smul {c d : ℂ} {A : Matrix (ι → F2) (ι → F2) ℂ}
    (hc : c ^ 2 • A = 1 ∨ c ^ 2 • A = -1) (hd : d ^ 2 • A = 1 ∨ d ^ 2 • A = -1) :
    c ^ 4 = d ^ 4 := by
  have key : ∀ ε δ : ℂ, (ε = 1 ∨ ε = -1) → (δ = 1 ∨ δ = -1) →
      c ^ 2 • A = ε • (1 : Matrix (ι → F2) (ι → F2) ℂ) →
      d ^ 2 • A = δ • (1 : Matrix (ι → F2) (ι → F2) ℂ) → c ^ 4 = d ^ 4 := by
    intro ε δ hε hδ h1 h2
    have e1 : (d ^ 2 * ε) • (1 : Matrix (ι → F2) (ι → F2) ℂ) =
        (c ^ 2 * δ) • (1 : Matrix (ι → F2) (ι → F2) ℂ) := by
      rw [mul_smul, ← h1, mul_smul, ← h2, smul_smul, smul_smul, mul_comm]
    have e2 := smul_one_inj e1
    have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hδ2 : δ ^ 2 = 1 := by rcases hδ with rfl | rfl <;> norm_num
    calc c ^ 4 = (c ^ 2 * δ) ^ 2 := by rw [mul_pow, hδ2]; ring
      _ = (d ^ 2 * ε) ^ 2 := by rw [e2]
      _ = d ^ 4 := by rw [mul_pow, hε2]; ring
  have hc' : ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ c ^ 2 • A = ε • 1 := by
    rcases hc with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, one_smul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h, neg_one_smul]⟩
  have hd' : ∃ δ : ℂ, (δ = 1 ∨ δ = -1) ∧ d ^ 2 • A = δ • 1 := by
    rcases hd with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, one_smul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h, neg_one_smul]⟩
  obtain ⟨ε, hε, h1⟩ := hc'
  obtain ⟨δ, hδ, h2⟩ := hd'
  exact key ε δ hε hδ h1 h2

private theorem coe_conj_unitary (U : Matrix.unitaryGroup (ι → F2) ℂ) (P : Pauli ι) :
    ((U * Pauli.toUnitary P * U⁻¹ : Matrix.unitaryGroup (ι → F2) ℂ) :
      Matrix (ι → F2) (ι → F2) ℂ) =
      (U : Matrix (ι → F2) (ι → F2) ℂ) * Pauli.toMatrix P * (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ := by
  change (U : Matrix (ι → F2) (ι → F2) ℂ) * Pauli.toMatrix P * star (U : Matrix _ _ ℂ) = _
  rw [Matrix.star_eq_conjTranspose]

/-- The statement that the set `F` represents `C_k` modulo phases. -/
private def RepModPhase (k : ℕ) (F : Set (Matrix.unitaryGroup (ι → F2) ℂ)) : Prop :=
  ∀ U ∈ hierarchy ι k, ∃ V ∈ F, ∃ c : ℂ,
    (U : Matrix (ι → F2) (ι → F2) ℂ) = c • (V : Matrix (ι → F2) (ι → F2) ℂ)

private theorem finite_mod_phase_succ (k : ℕ) {F' : Set (Matrix.unitaryGroup (ι → F2) ℂ)}
    (hF' : F'.Finite) (hrep : RepModPhase (k + 1) F') :
    ∃ F : Set (Matrix.unitaryGroup (ι → F2) ℂ), F.Finite ∧ RepModPhase (k + 2) F := by
  classical
  let M := Matrix (ι → F2) (ι → F2) ℂ
  let cV : Matrix.unitaryGroup (ι → F2) ℂ → ℂ := fun V =>
    if h : ∃ c : ℂ, c ^ 2 • ((V : M) * V) = 1 ∨ c ^ 2 • ((V : M) * V) = -1 then h.choose else 0
  let W : Set M := (fun p : Matrix.unitaryGroup (ι → F2) ℂ × Fin 4 =>
    (Complex.I ^ (p.2 : ℕ) * cV p.1) • (p.1 : M)) '' (F' ×ˢ Set.univ)
  have hW : W.Finite := (hF'.prod Set.finite_univ).image _
  have hmemW : ∀ U ∈ hierarchy ι (k + 2), ∀ P : Pauli ι,
      (U : M) * Pauli.toMatrix P * (U : M)ᴴ ∈ W := by
    intro U hU P
    obtain ⟨V, hV, c, hc⟩ := hrep _ (hU P)
    rw [coe_conj_unitary] at hc
    have hUU : (U : M)ᴴ * (U : M) = 1 := conjTranspose_mul_self U
    have hsq : c ^ 2 • ((V : M) * V) = 1 ∨ c ^ 2 • ((V : M) * V) = -1 := by
      have e : c ^ 2 • ((V : M) * V) =
          (U : M) * (Pauli.toMatrix P * Pauli.toMatrix P) * (U : M)ᴴ := by
        calc c ^ 2 • ((V : M) * V) = (c • (V : M)) * (c • (V : M)) := by
              rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
          _ = ((U : M) * Pauli.toMatrix P * (U : M)ᴴ) *
                ((U : M) * Pauli.toMatrix P * (U : M)ᴴ) := by
              rw [hc]
          _ = (U : M) * (Pauli.toMatrix P * Pauli.toMatrix P) * (U : M)ᴴ := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (U : M)ᴴ (U : M), hUU, Matrix.one_mul]
      rw [e]
      rcases toMatrix_mul_self_eq P with h | h <;> rw [h]
      · left; rw [Matrix.mul_one, mul_conjTranspose_self]
      · right; rw [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, mul_conjTranspose_self]
    have hex : ∃ c : ℂ, c ^ 2 • ((V : M) * V) = 1 ∨ c ^ 2 • ((V : M) * V) = -1 := ⟨c, hsq⟩
    have hcV : cV V = hex.choose := dite_eq_left hex
    have hcVspec := hex.choose_spec
    rw [← hcV] at hcVspec
    have h4 : c ^ 4 = cV V ^ 4 := sq_sq_eq_of_sq_smul hsq hcVspec
    have hcV0 : cV V ≠ 0 := by
      intro h0
      rw [h0] at hcVspec
      rcases hcVspec with h | h
      · have := congrFun (congrFun h 0) 0
        simp at this
      · have := congrFun (congrFun h 0) 0
        simp at this
    obtain ⟨j, hj⟩ := eq_I_pow_of_pow_four (z := c / cV V) (by
      rw [div_pow, h4, div_self (pow_ne_zero 4 hcV0)])
    refine ⟨(V, j), ⟨hV, Set.mem_univ _⟩, ?_⟩
    simp only
    rw [hc, ← hj, div_mul_cancel₀ c hcV0]
  have : Finite W := hW.to_subtype
  let choose : (Pauli ι → W) → Matrix.unitaryGroup (ι → F2) ℂ := fun φ =>
    if h : ∃ U ∈ hierarchy ι (k + 2), ∀ P, (U : M) * Pauli.toMatrix P * (U : M)ᴴ = (φ P : M)
    then h.choose else 1
  refine ⟨Set.range choose, Set.finite_range _, ?_⟩
  intro U hU
  let φ : Pauli ι → W := fun P => ⟨(U : M) * Pauli.toMatrix P * (U : M)ᴴ, hmemW U hU P⟩
  have hφ : ∃ U' ∈ hierarchy ι (k + 2), ∀ P, (U' : M) * Pauli.toMatrix P * (U' : M)ᴴ =
      (φ P : M) := ⟨U, hU, fun _ => rfl⟩
  have hch : choose φ = hφ.choose := dite_eq_left hφ
  obtain ⟨-, hspec⟩ := hφ.choose_spec
  refine ⟨choose φ, ⟨φ, rfl⟩, ?_⟩
  obtain ⟨c, -, hc⟩ := exists_smul_eq_of_forall_conj_eq U.property (choose φ).property (fun P => by
    rw [hch, hspec P])
  exact ⟨c, hc⟩

/-- **Every level `C_k` of the Clifford hierarchy is finite modulo phases** (Gottesman,
Section 13.2.2): there is a finite set `F` of unitaries such that every `U ∈ C_k` is a phase
multiple `c • V` of some `V ∈ F`. -/
theorem hierarchy_finite_mod_phase (k : ℕ) :
    ∃ F : Set (Matrix.unitaryGroup (ι → F2) ℂ), F.Finite ∧
      ∀ U ∈ hierarchy ι k, ∃ V ∈ F, ∃ c : ℂ,
        (U : Matrix (ι → F2) (ι → F2) ℂ) = c • (V : Matrix (ι → F2) (ι → F2) ℂ) := by
  have hpos : ∀ k : ℕ, ∃ F : Set (Matrix.unitaryGroup (ι → F2) ℂ), F.Finite ∧
      RepModPhase (k + 1) F := by
    intro k
    induction k with
    | zero =>
      refine ⟨Set.range Pauli.toUnitary, Set.finite_range _, ?_⟩
      rintro U ⟨c, Q, hQ⟩
      exact ⟨Pauli.toUnitary Q, ⟨Q, rfl⟩, c, hQ⟩
    | succ k ih =>
      obtain ⟨F', hF', hrep⟩ := ih
      exact finite_mod_phase_succ k hF' hrep
  cases k with
  | zero =>
    refine ⟨{1}, Set.finite_singleton _, ?_⟩
    rintro U ⟨c, hc⟩
    exact ⟨1, rfl, c, hc⟩
  | succ k => exact hpos k

/-- The adjoint of `R_θ` is `R_{-θ}`. -/
theorem rot_conjTranspose (θ : ℝ) (j : ι) : (rot θ j)ᴴ = rot (-θ) j := by
  rw [rot_eq_diagonal, rot_eq_diagonal, Matrix.diagonal_conjTranspose]
  refine congrArg Matrix.diagonal (funext fun s => ?_)
  rw [Pi.star_apply, Complex.star_def, ← Complex.exp_conj]
  refine congrArg Complex.exp ?_
  rcases F2_cases (s j) with h | h <;>
    simp [h, show (1 : F2).val = 1 from rfl, map_mul, Complex.conj_ofReal]

private theorem mem_scalar_iff (U V : Matrix.unitaryGroup (ι → F2) ℂ) :
    (∃ c : ℂ, (U : Matrix (ι → F2) (ι → F2) ℂ) = c • (V : Matrix (ι → F2) (ι → F2) ℂ)) ↔
      ∀ s t, ((U : Matrix (ι → F2) (ι → F2) ℂ) * (V : Matrix (ι → F2) (ι → F2) ℂ)ᴴ) s t =
        if s = t then ((U : Matrix (ι → F2) (ι → F2) ℂ) * (V : Matrix (ι → F2) (ι → F2) ℂ)ᴴ) 0 0
        else 0 := by
  constructor
  · rintro ⟨c, hc⟩ s t
    rw [hc, Matrix.smul_mul, mul_conjTranspose_self]
    by_cases h : s = t
    · subst h; simp
    · simp [h, Matrix.one_apply_ne h]
  · intro h
    set d := ((U : Matrix (ι → F2) (ι → F2) ℂ) * (V : Matrix (ι → F2) (ι → F2) ℂ)ᴴ) 0 0
    have hsc : (U : Matrix (ι → F2) (ι → F2) ℂ) * (V : Matrix (ι → F2) (ι → F2) ℂ)ᴴ = d • 1 := by
      ext s t
      rw [h s t, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    refine ⟨d, ?_⟩
    calc (U : Matrix (ι → F2) (ι → F2) ℂ)
        = (U : Matrix (ι → F2) (ι → F2) ℂ) * (V : Matrix (ι → F2) (ι → F2) ℂ)ᴴ *
            (V : Matrix (ι → F2) (ι → F2) ℂ) := by
          rw [Matrix.mul_assoc, conjTranspose_mul_self, Matrix.mul_one]
      _ = _ := by rw [hsc, Matrix.smul_mul, Matrix.one_mul]

/-- **No level of the Clifford hierarchy is dense** (Gottesman, Section 13.2.2): on a nonempty
register, `C_k` is contained in finitely many phase orbits `{c V}` (`hierarchy_finite_mod_phase`),
a closed set that misses some rotation `R_θ` with `0 ≤ θ < π`, so the closure of `C_k` is not
the whole unitary group. Consequently, gate teleportation alone (which produces exactly the gates
of the hierarchy) cannot give a universal gate set; products of gates are needed. -/
theorem hierarchy_not_dense [Nonempty ι] (k : ℕ) : ¬ Dense (hierarchy ι k) := by
  classical
  obtain ⟨F, hF, hrep⟩ := hierarchy_finite_mod_phase (ι := ι) k
  obtain ⟨j⟩ := ‹Nonempty ι›
  let S : Matrix.unitaryGroup (ι → F2) ℂ → Set (Matrix.unitaryGroup (ι → F2) ℂ) := fun V =>
    {U | ∀ s t, ((U : Matrix (ι → F2) (ι → F2) ℂ) * (V : Matrix (ι → F2) (ι → F2) ℂ)ᴴ) s t =
      if s = t then ((U : Matrix (ι → F2) (ι → F2) ℂ) * (V : Matrix (ι → F2) (ι → F2) ℂ)ᴴ) 0 0
      else 0}
  have hS : ∀ V, IsClosed (S V) := by
    intro V
    have hcont : ∀ s t, Continuous fun U : Matrix.unitaryGroup (ι → F2) ℂ =>
        ((U : Matrix (ι → F2) (ι → F2) ℂ) * (V : Matrix (ι → F2) (ι → F2) ℂ)ᴴ) s t :=
      fun s t => (continuous_subtypeVal.matrix_mul continuous_const).matrix_elem s t
    simp only [S, Set.ofPred_forall]
    refine isClosed_iInter fun s => isClosed_iInter fun t => isClosed_eq (hcont s t) ?_
    by_cases h : s = t
    · simp only [h, ite_true]
      exact hcont 0 0
    · simp only [h, ite_false]
      exact continuous_const
  have hsub : hierarchy ι k ⊆ ⋃ V ∈ F, S V := by
    intro U hU
    obtain ⟨V, hV, c, hc⟩ := hrep U hU
    exact Set.mem_biUnion hV ((mem_scalar_iff U V).1 ⟨c, hc⟩)
  have hcl : IsClosed (⋃ V ∈ F, S V) := hF.isClosed_biUnion fun V _ => hS V
  intro hd
  have hall : ∀ U : Matrix.unitaryGroup (ι → F2) ℂ, ∃ V ∈ F, ∃ c : ℂ,
      (U : Matrix (ι → F2) (ι → F2) ℂ) = c • (V : Matrix (ι → F2) (ι → F2) ℂ) := by
    intro U
    have hU := closure_minimal hsub hcl (hd U)
    obtain ⟨V, hV, hUV⟩ := Set.mem_iUnion₂.mp hU
    exact ⟨V, hV, (mem_scalar_iff U V).2 hUV⟩
  choose g hgF c hc using hall
  obtain ⟨θ, hθ, θ', hθ', hne, heq⟩ :=
    (Set.Ico_infinite Real.pi_pos).exists_ne_map_eq_of_mapsTo
      (f := fun θ => g (rotU θ j)) (fun θ _ => hgF _) hF
  have h1 := hc (rotU θ j)
  have h2 := hc (rotU θ' j)
  rw [show g (rotU θ j) = g (rotU θ' j) from heq] at h1
  have hscal : rot (θ - θ') j = (c (rotU θ j) * star (c (rotU θ' j))) • 1 := by
    rw [show θ - θ' = θ + -θ' by ring, ← rot_mul_rot, ← rot_conjTranspose]
    change (rotU θ j : Matrix (ι → F2) (ι → F2) ℂ) * (rotU θ' j : Matrix (ι → F2) (ι → F2) ℂ)ᴴ = _
    rw [h1, h2, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_conjTranspose_self]
  obtain ⟨m, hm⟩ := (rot_mem_hierarchy_zero_iff (θ - θ') j).mp ⟨_, hscal⟩
  have hlt : (m : ℝ) * Real.pi < 1 * Real.pi := by linarith [hθ.2, hθ'.1]
  have hgt : (-1 : ℝ) * Real.pi < m * Real.pi := by linarith [hθ.1, hθ'.2]
  have hm1 : (m : ℝ) < 1 := lt_of_mul_lt_mul_right hlt Real.pi_pos.le
  have hm2 : (-1 : ℝ) < m := lt_of_mul_lt_mul_right hgt Real.pi_pos.le
  have hm0 : m = 0 := by
    have : m < 1 := by exact_mod_cast hm1
    have : -1 < m := by exact_mod_cast hm2
    omega
  apply hne
  rw [hm0, Int.cast_zero, zero_mul] at hm
  linarith

end Finiteness

end Clifford
