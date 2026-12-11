/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Quantum.Code.FourQubitUnique

/-!
# The slices of a `((5, 2, 3))` code at one qubit

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 8.2.2, p. 134, states that the five-qubit code is unique up to single-qubit unitaries.
In the proof for general codes, a `((5, 2, 3))` code `Q` is cut at one qubit `a`: the vectors
`⟨s|_a ψ` of the other four qubits, for `ψ` in `Q` and `s` a basis state of the qubit `a`,
span a `((4, 4, 2))` code (the code is pure, `QCode.isPure_of_hasParams_five_two_three`). By
`Code442.exists_localUnitary_eq_code422` this slice code is the `[[4, 2, 2]]` code in suitable
one-qubit frames, so `Q` is fixed by three products of one-qubit reflections on the qubits
other than `a`, and by `Code442.eq_pauliMat_of_fix_code422` by no other such product.

## Main definitions

* `FiveQubit513.sliceMap a s`, `FiveQubit513.sliceCode a Q`: the slice of a vector at the
  qubit `a`, and the span of the slices of a code.
* `FiveQubit513.frameOp a V i`: the factors of the product of the `i`-th Pauli matrix in the
  frames `V` on the qubits other than `a`.
* `FiveQubit513.IsFrameAt Q a V`: the three products `frameOp a V i` fix `Q`, and every
  product of one-qubit reflections on the qubits other than `a` that fixes `Q` is one of them
  up to signs of the factors.

## Main statements

* `FiveQubit513.finrank_sliceCode`, `FiveQubit513.distGE_sliceCode`: the slice code of a
  `((5, 2, 3))` code is a `((4, 4, 2))` code.
* `FiveQubit513.exists_isFrameAt`: a `((5, 2, 3))` code has a frame at every qubit.
-/

open Matrix Module

namespace FiveQubit513

/-- **The slice of a five-qubit vector at the qubit `a`**: the vector `⟨s|_a ψ` of the other
four qubits, numbered in increasing order. -/
def sliceMap (a : Fin 5) (s : F2) : ((Fin 5 → F2) → ℂ) →ₗ[ℂ] ((Fin 4 → F2) → ℂ) :=
  LinearMap.funLeft ℂ ℂ fun y : Fin 4 → F2 => (Fin.insertNth a s y : Fin 5 → F2)

/-- **The slice code** of a five-qubit code at the qubit `a`: the span of the slices of its
vectors. -/
def sliceCode (a : Fin 5) (Q : QCode (Fin 5 → F2)) : QCode (Fin 4 → F2) :=
  ⨆ s : F2, Q.map (sliceMap a s)

/-- The factors of the product of the `i`-th Pauli matrix, taken in the frame `V q` at every
qubit `q` other than `a`, and of the identity at `a`. -/
noncomputable def frameOp (a : Fin 5) (V : Fin 5 → Matrix F2 F2 ℂ) (i : Fin 3) :
    Fin 5 → Matrix F2 F2 ℂ :=
  fun q => if q = a then 1 else (V q)ᴴ * Code442.pauliMat i * V q

/-- **A frame of the code `Q` at the qubit `a`**: unitaries `V q` such that the three products
`⨂_{q ≠ a} (V q)ᴴ σ_i (V q)` fix `Q`, and such that every product of one-qubit reflections on
the qubits other than `a` that fixes `Q` is one of the three, up to signs of the factors. -/
structure IsFrameAt (Q : QCode (Fin 5 → F2)) (a : Fin 5) (V : Fin 5 → Matrix F2 F2 ℂ) :
    Prop where
  /-- The frames are unitary. -/
  unitary : ∀ q, V q ∈ Matrix.unitaryGroup F2 ℂ
  /-- The three products of Pauli matrices in the frames fix the code. -/
  fix : ∀ (i : Fin 3), ∀ ψ ∈ Q, piKron (frameOp a V i) *ᵥ ψ = ψ
  /-- A product of reflections on the qubits other than `a` that fixes the code is one of the
  three products, up to signs. -/
  unique : ∀ r : Fin 5 → Matrix F2 F2 ℂ, r a = 1 →
    (∀ q, q ≠ a → Code442.IsReflection (r q)) → (∀ ψ ∈ Q, piKron r *ᵥ ψ = ψ) →
    ∃ i : Fin 3, ∀ q, q ≠ a → r q = frameOp a V i q ∨ r q = -frameOp a V i q

/-- The entries of a slice are the entries of the vector with the bit `s` inserted at `a`. -/
theorem sliceMap_apply (a : Fin 5) (s : F2) (ψ : (Fin 5 → F2) → ℂ) (y : Fin 4 → F2) :
    sliceMap a s ψ y = ψ (Fin.insertNth a s y) := rfl

/-- A sum over the configurations of five qubits, split along the bit at the qubit `a`. -/
theorem sum_eq_sum_insertNth (a : Fin 5) (f : (Fin 5 → F2) → ℂ) :
    ∑ x, f x = ∑ s : F2, ∑ y : Fin 4 → F2, f (Fin.insertNth a s y) := by
  rw [← (Fin.insertNthEquiv (fun _ => F2) a).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The inner product of two five-qubit vectors is the sum of the inner products of their slices
at the qubit `a`. -/
theorem star_dotProduct_eq_sum_slice (a : Fin 5) (ψ χ : (Fin 5 → F2) → ℂ) :
    star ψ ⬝ᵥ χ = ∑ s, star (sliceMap a s ψ) ⬝ᵥ sliceMap a s χ := by
  simp only [dotProduct]
  rw [sum_eq_sum_insertNth a]
  rfl

/-- A product operator acts on the slices at the qubit `a` through its factor at `a`, which mixes
the slices, and its other four factors: `⟨s|_a (⨂ K) φ = ∑_t (K a)_{st} (⨂_{q ≠ a} K q) ⟨t|_a φ`. -/
theorem sliceMap_piKron_mulVec_eq_sum (a : Fin 5) (s : F2) (K : Fin 5 → Matrix F2 F2 ℂ)
    (φ : (Fin 5 → F2) → ℂ) :
    sliceMap a s (piKron K *ᵥ φ) =
      ∑ t, K a s t • (piKron (fun j : Fin 4 => K (a.succAbove j)) *ᵥ sliceMap a t φ) := by
  funext y
  simp only [sliceMap_apply, mulVec, dotProduct, piKron_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [sum_eq_sum_insertNth a]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun z _ => ?_
  rw [Fin.prod_univ_succAbove _ a]
  simp [mul_assoc]

/-- A product operator with the identity at the qubit `a` acts on the slices at `a` through
its other four factors. -/
theorem sliceMap_piKron_mulVec (a : Fin 5) (s : F2) (r : Fin 5 → Matrix F2 F2 ℂ) (hr : r a = 1)
    (ψ : (Fin 5 → F2) → ℂ) :
    sliceMap a s (piKron r *ᵥ ψ) =
      piKron (fun j : Fin 4 => r (a.succAbove j)) *ᵥ sliceMap a s ψ := by
  rw [sliceMap_piKron_mulVec_eq_sum, hr]
  simp [Matrix.one_apply, ite_smul]

/-- The sesquilinear form of a product operator on five qubits, through the slices at `a`. -/
theorem star_dotProduct_piKron_mulVec (a : Fin 5) (K : Fin 5 → Matrix F2 F2 ℂ)
    (ψ φ : (Fin 5 → F2) → ℂ) :
    star ψ ⬝ᵥ (piKron K *ᵥ φ) = ∑ s, ∑ t, K a s t *
      (star (sliceMap a s ψ) ⬝ᵥ (piKron (fun j : Fin 4 => K (a.succAbove j)) *ᵥ
        sliceMap a t φ)) := by
  rw [star_dotProduct_eq_sum_slice a]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sliceMap_piKron_mulVec_eq_sum, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]

-- SKEL unit=g08.five_qubit_slices size=M route=`⟨s|ψ⟩`, `⟨t|φ⟩` have inner product `δ_st ⟨ψ,φ⟩/2`
/-- The slice code of a `((5, 2, 3))` code has dimension four. -/
theorem finrank_sliceCode (Q : QCode (Fin 5 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 5 => F2) Q 2 3) (a : Fin 5) :
    finrank ℂ (sliceCode a Q) = 4 := by
  sorry

-- SKEL unit=g08.five_qubit_slices size=M route=`|s⟩⟨t|_a ⊗ σ_v` has weight at most two; purity
/-- The slice code of a `((5, 2, 3))` code has distance at least two. -/
theorem distGE_sliceCode (Q : QCode (Fin 5 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 5 => F2) Q 2 3) (a : Fin 5) :
    QCode.DistGE (X := fun _ : Fin 4 => F2) (sliceCode a Q) 2 := by
  sorry

/-- **The slice code of a `((5, 2, 3))` code is a `((4, 4, 2))` code.** -/
theorem hasParams_sliceCode (Q : QCode (Fin 5 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 5 => F2) Q 2 3) (a : Fin 5) :
    QCode.HasParams (X := fun _ : Fin 4 => F2) (sliceCode a Q) 4 2 :=
  ⟨finrank_sliceCode Q h a, distGE_sliceCode Q h a⟩

-- SKEL unit=g08.five_qubit_slices size=L route=frames of `exists_localUnitary_eq_code422`
/-- **A `((5, 2, 3))` code has a frame at every qubit**: in the one-qubit frames that carry the
slice code to the `[[4, 2, 2]]` code, the products of `X`, of `Y` and of `Z` on the other four
qubits fix the code, and they are the only products of reflections that do. -/
theorem exists_isFrameAt (Q : QCode (Fin 5 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 5 => F2) Q 2 3) (a : Fin 5) :
    ∃ V : Fin 5 → Matrix F2 F2 ℂ, IsFrameAt Q a V := by
  sorry

end FiveQubit513
