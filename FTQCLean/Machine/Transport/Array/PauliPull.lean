/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Network.Transfer
import FTQCLean.Circuit.PauliPull
import FTQCLean.ForMathlib.LinearAlgebra.ZeroExtension

/-!
# Unattenuated Pauli transfer through the array

Discard places the observable on the output carriers. Compression to a
basis ancilla input either kills the observable or contributes a sign.
Both steps preserve the Pauli-or-zero property of the circuit.
-/

open Matrix Finset Pauli FTQCLean.Semantics

namespace AtomArray.Transport

variable {A δ : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]

/-- Lift a Pauli onto arbitrary output carriers. -/
theorem placeData_toMatrix (f : δ ↪ A) (P : Pauli δ) :
    placeData f (toMatrix P) = toMatrix ⟨fill f 0 P.x, fill f 0 P.z, P.phase⟩ := by
  ext x y
  rw [placeData_apply, toMatrix_apply, toMatrix_apply, ← ite_and]
  refine if_congr ?_ (by simp only [fill, Function.Embedding.extend_dotProduct]) rfl
  simpa [Set.mem_range, fill] using (Function.Embedding.eq_add_extend_iff f P.x x y).symm

/-- A compressed Pauli has only a sign from the initial ancillas, unless
it flips an initialized bit. -/
theorem compress_pauli (g : δ ↪ A) (a : A → F2) (P : Pauli A) :
    (toMatrix P).submatrix (fill g a) (fill g a) = 0 ∨
      ∃ E : Pauli δ, (toMatrix P).submatrix (fill g a) (fill g a) = toMatrix E ∧
        (∀ i ∉ univ.map g, P.x i = 0) ∧ E.toSymp = Symp.mk (P.x ∘ g) (P.z ∘ g) := by
  by_cases hp : ∀ i ∉ univ.map g, P.x i = 0
  · right
    refine ⟨signed (P.z ⬝ᵥ fill g a 0) ⟨P.x ∘ g, P.z ∘ g, P.phase⟩, ?_, hp, toSymp_signed _ _⟩
    have h₁ (x y : δ → F2) : fill g a x = fill g a y + P.x ↔ x = y + P.x ∘ g := by
      constructor
      · intro h
        funext i
        simpa only [fill_apply, Pi.add_apply, Function.comp_apply] using congrFun h (g i)
      rintro rfl
      funext i
      by_cases hi : i ∈ univ.map g
      · obtain ⟨j, _, rfl⟩ := mem_map.mp hi
        simp only [fill_apply, Pi.add_apply, Function.comp_apply]
      rw [fill_outside g a _ hi, Pi.add_apply, fill_outside g a _ hi, hp i hi, add_zero]
    have h₂ (y : δ → F2) : P.z ⬝ᵥ fill g a y = P.z ⬝ᵥ fill g a 0 + (P.z ∘ g) ⬝ᵥ y := by
      have hy : fill g a y = fill g a 0 + Function.extend g y 0 := by
        apply (Function.Embedding.eq_add_extend_iff g y _ _).mpr
        refine ⟨fun i hi => ?_, funext fun i => ?_⟩
        · have hu : i ∉ univ.map g := by simpa [Set.mem_range] using hi
          rw [fill_outside g a _ hu, fill_outside g a _ hu]
        simp only [Function.comp_apply, fill_apply, Pi.add_apply, Pi.zero_apply, zero_add]
      rw [hy, dotProduct_add, dotProduct_comm P.z (Function.extend _ _ _),
        Function.Embedding.extend_dotProduct, dotProduct_comm y]
    ext x y
    rw [submatrix_apply, toMatrix_signed, Matrix.smul_apply, smul_eq_mul, toMatrix_apply,
      toMatrix_apply, h₂, F2.neg_one_pow_val_add]
    simp only [h₁, mul_ite, mul_zero, mul_left_comm]
  left
  push Not at hp
  obtain ⟨i, hi, hn⟩ := hp
  ext x y
  rw [submatrix_apply, toMatrix_apply, Matrix.zero_apply, ite_eq_right]
  intro he
  have h := congrFun he i
  rw [fill_outside g a _ hi, Pi.add_apply, fill_outside g a _ hi] at h
  exact hn (add_left_cancel (h.symm.trans (add_zero _).symm))

/-- Any Pauli on the data has zero or unitary pullback through the
unconditional record-and-discard channel. -/
theorem dataFamily_pauli {m : FlatCircuit A} (h : m.MeasHermitian) (g f : δ ↪ A)
    (a : A → F2) (P : Pauli δ) :
    (dataFamily m g f a univ).adjoint.map (toMatrix P) = 0 ∨
      ∃ E : Pauli δ, (dataFamily m g f a univ).adjoint.map (toMatrix P) = toMatrix E := by
  rw [dataFamily_adjoint, placeData_toMatrix, compress_initAncilla]
  rcases FlatCircuit.pull_pauli h ⟨fill f 0 P.x, fill f 0 P.z, P.phase⟩ with hz | hQ
  · exact Or.inl (by rw [hz]; rfl)
  rw [hQ]
  exact (compress_pauli g a _).imp_right fun ⟨E, he, _⟩ => ⟨E, he⟩

end AtomArray.Transport
