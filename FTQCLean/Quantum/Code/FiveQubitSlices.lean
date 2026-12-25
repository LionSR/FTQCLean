/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.MagicPolytope
import FTQCLean.Quantum.Code.FourQubitUnique
import FTQCLean.Quantum.Code.SmallPureCodes
import FTQCLean.Codes.Quantum.Distillation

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

open Matrix Module MagicTwirl
open scoped ComplexOrder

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
  fun q => if q = a then 1 else (V q)ᴴ * MagicPolytope.sigma i * V q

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

/-! ### Pauli matrices with one letter inserted -/

/-- The binary symplectic vector of five qubits with the letter `(x, z)` at the qubit `a` and
the letters of `w` at the other four qubits. -/
def insSymp (a : Fin 5) (x z : F2) (w : Symp (Fin 4) F2) : Symp (Fin 5) F2 :=
  Sum.elim (Fin.insertNth a x fun j => w (Sum.inl j)) (Fin.insertNth a z fun j => w (Sum.inr j))

/-- The one-qubit factors `X^x Z^z` of the Pauli matrix of a binary symplectic vector of four
qubits. -/
noncomputable def pauliFactors (w : Symp (Fin 4) F2) : Fin 4 → Matrix F2 F2 ℂ :=
  fun j => xzMat (w (Sum.inl j)) (w (Sum.inr j))

/-- The Pauli matrix of `insSymp a x z w` is a phase times the product of `X^x Z^z` at `a` and
of the factors of `w` at the other qubits. -/
theorem sigma_insSymp (a : Fin 5) (x z : F2) (w : Symp (Fin 4) F2) :
    Pauli.sigma (insSymp a x z w) = Pauli.phaseChar (Pauli.numY (insSymp a x z w) : ZMod 4) •
      piKron (Fin.insertNth a (xzMat x z) (pauliFactors w)) := by
  rw [Pauli.sigma, FaceDistillation.toMatrix_eq_smul_piKron]
  congr 2
  funext q
  rcases Fin.eq_self_or_eq_succAbove a q with rfl | ⟨j, rfl⟩
  · simp [insSymp, Symp.x, Symp.z]
  · simp [insSymp, Symp.x, Symp.z, pauliFactors]

/-- The Pauli matrix of a four-qubit vector is a phase times the product of its factors. -/
theorem sigma_eq_smul_piKron_pauliFactors (w : Symp (Fin 4) F2) :
    Pauli.sigma w = Pauli.phaseChar (Pauli.numY w : ZMod 4) • piKron (pauliFactors w) := by
  rw [Pauli.sigma, FaceDistillation.toMatrix_eq_smul_piKron]
  rfl

/-- The support of `insSymp a x z w` lies in `a` and the image of the support of `w`. -/
theorem support_insSymp_subset (a : Fin 5) (x z : F2) (w : Symp (Fin 4) F2) :
    Symp.support (insSymp a x z w) ⊆ insert a ((Symp.support w).map a.succAboveEmb) := by
  intro q hq
  rcases Fin.eq_self_or_eq_succAbove a q with rfl | ⟨j, rfl⟩
  · exact Finset.mem_insert_self _ _
  · refine Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ ?_)
    simpa [insSymp] using hq

/-- The image of the support of `w` lies in the support of `insSymp a x z w`. -/
theorem map_support_subset_support_insSymp (a : Fin 5) (x z : F2) (w : Symp (Fin 4) F2) :
    (Symp.support w).map a.succAboveEmb ⊆ Symp.support (insSymp a x z w) := by
  intro q hq
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hq
  simpa [insSymp] using hj

/-- Inserting a letter next to a vector of weight at most one gives weight at most two. -/
theorem weight_insSymp_lt (a : Fin 5) (x z : F2) (w : Symp (Fin 4) F2)
    (hw : Symp.weight w ≤ 1) : Symp.weight (insSymp a x z w) < 3 := by
  have := (Finset.card_le_card (support_insSymp_subset a x z w)).trans
    (Finset.card_insert_le _ _)
  rw [Finset.card_map] at this
  exact Nat.lt_of_le_of_lt this (by unfold Symp.weight at hw; omega)

/-- Inserting a letter gives a nonzero vector when the letter or the vector is nonzero. -/
theorem weight_insSymp_pos (a : Fin 5) (x z : F2) (w : Symp (Fin 4) F2)
    (h : (x ≠ 0 ∨ z ≠ 0) ∨ w ≠ 0) : 0 < Symp.weight (insSymp a x z w) := by
  rcases h with h | h
  · exact Finset.card_pos.2 ⟨a, by simpa [insSymp] using h⟩
  · have hne : (Symp.support w).Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty, Ne, Symp.support_eq_empty]
      exact h
    exact Finset.card_pos.2 (hne.map.mono (map_support_subset_support_insSymp a x z w))

/-- A one-qubit matrix `G` whose pairings `∑_{s,t} (X^x Z^z)_{st} G_{st}` with the three
nontrivial Pauli letters vanish is a multiple of the identity. -/
theorem eq_of_xzMat_sum (G : F2 → F2 → ℂ)
    (h : ∀ x z : F2, (x ≠ 0 ∨ z ≠ 0) → ∑ s, ∑ t, xzMat x z s t * G s t = 0) (s t : F2) :
    G s t = if s = t then (G 0 0 + G 1 1) / 2 else 0 := by
  have hv : ZMod.val (1 : F2) = 1 := rfl
  have h10 := h 1 0 (by decide)
  have h01 := h 0 1 (by decide)
  have h11 := h 1 1 (by decide)
  simp [xzMat_apply, sum_F2, F2_one_add_one, hv] at h10 h01 h11
  rcases F2.eq_zero_or_eq_one s with rfl | rfl <;> rcases F2.eq_zero_or_eq_one t with rfl | rfl
  · rw [ite_eq_left rfl]; linear_combination h01 / 2
  · rw [ite_eq_right (by decide)]; linear_combination (h10 - h11) / 2
  · rw [ite_eq_right (by decide)]; linear_combination (h10 + h11) / 2
  · rw [ite_eq_left rfl]; linear_combination -h01 / 2

/-- The sesquilinear form of a product operator with the factor `p` at the qubit `a`. -/
theorem star_dotProduct_insertNth (a : Fin 5) (p : Matrix F2 F2 ℂ) (K : Fin 4 → Matrix F2 F2 ℂ)
    (ψ φ : (Fin 5 → F2) → ℂ) :
    star ψ ⬝ᵥ (piKron (Fin.insertNth a p K) *ᵥ φ) =
      ∑ s, ∑ t, p s t * (star (sliceMap a s ψ) ⬝ᵥ (piKron K *ᵥ sliceMap a t φ)) := by
  rw [star_dotProduct_piKron_mulVec a]
  simp

/-- The factor `pauliFactors 0` is the identity at every qubit. -/
theorem pauliFactors_zero : pauliFactors (0 : Symp (Fin 4) F2) = fun _ => 1 := by
  funext j
  ext s t
  simp [pauliFactors, xzMat_apply, Matrix.one_apply]

section Pure

variable {Q : QCode (Fin 5 → F2)}

/-- For a code that is pure to distance three, a nonzero Pauli product of weight at most two
with letter `(x, z)` at `a` has vanishing sesquilinear form on the code. -/
theorem star_dotProduct_insertNth_eq_zero (hQ : Q.IsPure 3) {ψ φ : (Fin 5 → F2) → ℂ}
    (hψ : ψ ∈ Q) (hφ : φ ∈ Q) (a : Fin 5) (w : Symp (Fin 4) F2) (hw : Symp.weight w ≤ 1)
    (x z : F2) (h : (x ≠ 0 ∨ z ≠ 0) ∨ w ≠ 0) :
    star ψ ⬝ᵥ (piKron (Fin.insertNth a (xzMat x z) (pauliFactors w)) *ᵥ φ) = 0 := by
  have := hQ.star_dotProduct_sigma_mulVec (weight_insSymp_pos a x z w h)
    (weight_insSymp_lt a x z w hw) hψ hφ
  rw [sigma_insSymp, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_eq_zero] at this
  exact this.resolve_left (GenPauli.addChar_ne_zero _ _)

/-- For a code pure to distance three and `w` of weight at most one, the matrix of the form
of the product of the factors of `w` between the slices of two code vectors is a multiple of
the identity in the slice labels. -/
theorem star_sliceMap_dotProduct_piKron (hQ : Q.IsPure 3) {ψ φ : (Fin 5 → F2) → ℂ}
    (hψ : ψ ∈ Q) (hφ : φ ∈ Q) (a : Fin 5) (w : Symp (Fin 4) F2) (hw : Symp.weight w ≤ 1)
    (s t : F2) :
    star (sliceMap a s ψ) ⬝ᵥ (piKron (pauliFactors w) *ᵥ sliceMap a t φ) =
      if s = t then (star (sliceMap a 0 ψ) ⬝ᵥ (piKron (pauliFactors w) *ᵥ sliceMap a 0 φ) +
        star (sliceMap a 1 ψ) ⬝ᵥ (piKron (pauliFactors w) *ᵥ sliceMap a 1 φ)) / 2 else 0 :=
  eq_of_xzMat_sum
    (fun s t => star (sliceMap a s ψ) ⬝ᵥ (piKron (pauliFactors w) *ᵥ sliceMap a t φ))
    (fun x z hxz => by
      rw [← star_dotProduct_insertNth]
      exact star_dotProduct_insertNth_eq_zero hQ hψ hφ a w hw x z (Or.inl hxz)) s t

/-- The slices of two vectors of a code pure to distance three: `⟨s|ψ` and `⟨t|φ` are
orthogonal for `s ≠ t`, and have half the inner product of `ψ` and `φ` for `s = t`. -/
theorem star_sliceMap_dotProduct (hQ : Q.IsPure 3) {ψ φ : (Fin 5 → F2) → ℂ}
    (hψ : ψ ∈ Q) (hφ : φ ∈ Q) (a : Fin 5) (s t : F2) :
    star (sliceMap a s ψ) ⬝ᵥ sliceMap a t φ = if s = t then star ψ ⬝ᵥ φ / 2 else 0 := by
  have h := star_sliceMap_dotProduct_piKron hQ hψ hφ a 0 (by simp) s t
  simp only [pauliFactors_zero, piKron_one, one_mulVec] at h
  rw [h, star_dotProduct_eq_sum_slice a ψ φ, sum_F2]

/-- For a code pure to distance three, a Pauli matrix of weight one has vanishing form between
any two slices of code vectors. -/
theorem star_sliceMap_dotProduct_sigma (hQ : Q.IsPure 3) {ψ φ : (Fin 5 → F2) → ℂ}
    (hψ : ψ ∈ Q) (hφ : φ ∈ Q) (a : Fin 5) (w : Symp (Fin 4) F2) (hw : Symp.weight w = 1)
    (s t : F2) :
    star (sliceMap a s ψ) ⬝ᵥ (Pauli.sigma w *ᵥ sliceMap a t φ) = 0 := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have h00 := star_dotProduct_insertNth_eq_zero hQ hψ hφ a w hw.le 0 0 (Or.inr hw0)
  rw [star_dotProduct_insertNth] at h00
  simp only [xzMat_apply, add_zero, zero_mul, ZMod.val_zero, pow_zero, ite_mul, one_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sum_F2] at h00
  rw [sigma_eq_smul_piKron_pauliFactors, smul_mulVec, dotProduct_smul,
    star_sliceMap_dotProduct_piKron hQ hψ hφ a w hw.le, h00]
  simp

end Pure

/-- The slice code is spanned by the slices at `0` and the slices at `1`. -/
theorem sliceCode_eq_sup (a : Fin 5) (Q : QCode (Fin 5 → F2)) :
    sliceCode a Q = Q.map (sliceMap a 0) ⊔ Q.map (sliceMap a 1) := by
  refine le_antisymm (iSup_le fun s => ?_)
    (sup_le (le_iSup (fun s => Q.map (sliceMap a s)) 0) (le_iSup (fun s => Q.map (sliceMap a s)) 1))
  rcases F2.eq_zero_or_eq_one s with rfl | rfl
  exacts [le_sup_left, le_sup_right]

/-- The vectors of the slice code are the sums `⟨0|ψ + ⟨1|φ` with `ψ`, `φ` in the code. -/
theorem mem_sliceCode_iff {a : Fin 5} {Q : QCode (Fin 5 → F2)} {χ : (Fin 4 → F2) → ℂ} :
    χ ∈ sliceCode a Q ↔ ∃ ψ ∈ Q, ∃ φ ∈ Q, sliceMap a 0 ψ + sliceMap a 1 φ = χ := by
  rw [sliceCode_eq_sup, Submodule.mem_sup]
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨ψ, hψ, rfl⟩, _, ⟨φ, hφ, rfl⟩, rfl⟩
    exact ⟨ψ, hψ, φ, hφ, rfl⟩
  · rintro ⟨ψ, hψ, φ, hφ, rfl⟩
    exact ⟨_, ⟨ψ, hψ, rfl⟩, _, ⟨φ, hφ, rfl⟩, rfl⟩

/-- The slice code of a `((5, 2, 3))` code has dimension four. -/
theorem finrank_sliceCode (Q : QCode (Fin 5 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 5 => F2) Q 2 3) (a : Fin 5) :
    finrank ℂ (sliceCode a Q) = 4 := by
  have hQ : Q.IsPure 3 := Q.isPure_of_hasParams_five_two_three (by simp) h
  have hmap : ∀ s, finrank ℂ (Q.map (sliceMap a s)) = 2 := fun s => by
    rw [← h.finrank_eq, ← Submodule.range_subtype Q, ← LinearMap.range_comp,
      Submodule.range_subtype]
    refine LinearMap.finrank_range_of_inj fun ψ φ hψφ => Subtype.ext ?_
    rw [← sub_eq_zero, ← dotProduct_star_self_eq_zero]
    have hd := star_sliceMap_dotProduct hQ (Q.sub_mem ψ.property φ.property)
      (Q.sub_mem ψ.property φ.property) a s s
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at hψφ
    rw [map_sub, hψφ, sub_self, star_zero, zero_dotProduct, ite_eq_left rfl] at hd
    linear_combination -2 * hd
  have hinf : Q.map (sliceMap a 0) ⊓ Q.map (sliceMap a 1) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun χ hχ => ?_
    obtain ⟨⟨ψ, hψ, rfl⟩, ⟨φ, hφ, hφψ⟩⟩ := Submodule.mem_inf.1 hχ
    rw [← dotProduct_star_self_eq_zero]
    have hd := star_sliceMap_dotProduct hQ hψ hφ a 0 1
    rwa [hφψ, ite_eq_right (by decide)] at hd
  have := Submodule.finrank_sup_add_finrank_inf_eq (Q.map (sliceMap a 0)) (Q.map (sliceMap a 1))
  rw [hinf, finrank_bot, hmap, hmap, ← sliceCode_eq_sup] at this
  omega

/-- The slice code of a `((5, 2, 3))` code has distance at least two. -/
theorem distGE_sliceCode (Q : QCode (Fin 5 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 5 => F2) Q 2 3) (a : Fin 5) :
    QCode.DistGE (X := fun _ : Fin 4 => F2) (sliceCode a Q) 2 := by
  have hQ : Q.IsPure 3 := Q.isPure_of_hasParams_five_two_three (by simp) h
  rw [QCode.distGE_iff_sigma]
  intro w hw
  rcases Nat.lt_succ_iff_lt_or_eq.1 hw with hw0 | hw1
  · have : w = 0 := by
      rw [← Symp.support_eq_empty, ← Finset.card_eq_zero]
      exact Nat.lt_one_iff.1 hw0
    subst this
    rw [Pauli.sigma, Pauli.herm_zero, map_one]
    exact QCode.one_mem_detectable _
  refine ⟨0, fun χ hχ ξ hξ => ?_⟩
  obtain ⟨ψ, hψ, ψ', hψ', rfl⟩ := mem_sliceCode_iff.1 hχ
  obtain ⟨φ, hφ, φ', hφ', rfl⟩ := mem_sliceCode_iff.1 hξ
  simp only [star_add, add_dotProduct, mulVec_add, dotProduct_add, zero_mul,
    star_sliceMap_dotProduct_sigma hQ hψ hφ a w hw1,
    star_sliceMap_dotProduct_sigma hQ hψ hφ' a w hw1,
    star_sliceMap_dotProduct_sigma hQ hψ' hφ a w hw1,
    star_sliceMap_dotProduct_sigma hQ hψ' hφ' a w hw1, add_zero]

/-- **The slice code of a `((5, 2, 3))` code is a `((4, 4, 2))` code.** -/
theorem hasParams_sliceCode (Q : QCode (Fin 5 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 5 => F2) Q 2 3) (a : Fin 5) :
    QCode.HasParams (X := fun _ : Fin 4 => F2) (sliceCode a Q) 4 2 :=
  ⟨finrank_sliceCode Q h a, distGE_sliceCode Q h a⟩

/-- Two five-qubit vectors with the same slices at the qubit `a` are equal. -/
theorem eq_of_forall_sliceMap_eq (a : Fin 5) {ψ χ : (Fin 5 → F2) → ℂ}
    (h : ∀ s, sliceMap a s χ = sliceMap a s ψ) : χ = ψ := by
  funext x
  simpa [sliceMap_apply, Fin.insertNth_self_removeNth] using congrFun (h (x a)) (a.removeNth x)

/-- The conjugate `W R Wᴴ` of a one-qubit reflection `R` by a unitary `W` is a reflection. -/
theorem isReflection_unitary_conj {W R : Matrix F2 F2 ℂ} (hW : W ∈ Matrix.unitaryGroup F2 ℂ)
    (hR : Code442.IsReflection R) : Code442.IsReflection (W * R * Wᴴ) := by
  obtain ⟨hRh, hRt, hRR⟩ := hR
  have h1 : Wᴴ * W = 1 := (mem_unitaryGroup_iff').1 hW
  have h2 : W * Wᴴ = 1 := (mem_unitaryGroup_iff).1 hW
  refine ⟨?_, ?_, ?_⟩
  · rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hRh.eq,
      Matrix.mul_assoc]
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul, hRt]
  · calc W * R * Wᴴ * (W * R * Wᴴ) = W * (R * (Wᴴ * W) * R) * Wᴴ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, Matrix.mul_one, hRR, Matrix.mul_one, h2]

/-- **A `((5, 2, 3))` code has a frame at every qubit**: in the one-qubit frames that carry the
slice code to the `[[4, 2, 2]]` code, the products of `X`, of `Y` and of `Z` on the other four
qubits fix the code, and they are the only products of reflections that do. -/
theorem exists_isFrameAt (Q : QCode (Fin 5 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 5 => F2) Q 2 3) (a : Fin 5) :
    ∃ V : Fin 5 → Matrix F2 F2 ℂ, IsFrameAt Q a V := by
  obtain ⟨W, hWu, hW⟩ := Code442.exists_localUnitary_eq_code422 _ (hasParams_sliceCode Q h a)
  have hWW : ∀ j, (W j)ᴴ * W j = 1 := fun j => (mem_unitaryGroup_iff').1 (hWu j)
  have hP : piKron (fun j => (W j)ᴴ) * piKron W = 1 := by
    rw [piKron_mul]
    simp only [hWW, piKron_one]
  have hmem : ∀ χ ∈ sliceCode a Q, piKron W *ᵥ χ ∈ Code422.code.codeSpace := fun χ hχ => by
    rw [← hW]
    exact Submodule.mem_map_of_mem (f := (piKron W).mulVecLin) hχ
  have hconj : ∀ R : Fin 4 → Matrix F2 F2 ℂ, (∀ χ ∈ Code422.code.codeSpace, piKron R *ᵥ χ = χ) →
      ∀ χ ∈ sliceCode a Q, piKron (fun j => (W j)ᴴ * R j * W j) *ᵥ χ = χ := by
    intro R hR χ hχ
    rw [← piKron_mul, ← piKron_mul, ← mulVec_mulVec, ← mulVec_mulVec, hR _ (hmem χ hχ),
      mulVec_mulVec, hP, one_mulVec]
  have hframe : ∀ i j, frameOp a (Fin.insertNth a 1 W) i (a.succAbove j) =
      (W j)ᴴ * MagicPolytope.sigma i * W j := fun i j => by
    simp [frameOp, Fin.succAbove_ne]
  refine ⟨Fin.insertNth a 1 W, ⟨fun q => ?_, fun i ψ hψ => ?_, fun r hra hr hfix => ?_⟩⟩
  · rcases Fin.eq_self_or_eq_succAbove a q with rfl | ⟨j, rfl⟩
    · simp
    · simpa using hWu j
  · refine eq_of_forall_sliceMap_eq a fun s => ?_
    rw [sliceMap_piKron_mulVec a s _ (by simp [frameOp])]
    simp only [hframe]
    exact hconj _ (fun χ hχ => Code442.piKron_pauliMat_mulVec_of_mem_code422 i hχ) _
      (Submodule.mem_iSup_of_mem s (Submodule.mem_map_of_mem hψ))
  · have hrs : ∀ χ ∈ sliceCode a Q,
        piKron (fun j => r (a.succAbove j)) *ᵥ χ = χ := fun χ hχ => by
      obtain ⟨ψ, hψ, φ, hφ, rfl⟩ := mem_sliceCode_iff.1 hχ
      rw [mulVec_add, ← sliceMap_piKron_mulVec a 0 r hra, ← sliceMap_piKron_mulVec a 1 r hra,
        hfix ψ hψ, hfix φ hφ]
    have hfix' : ∀ χ ∈ Code422.code.codeSpace,
        piKron (fun j => W j * r (a.succAbove j) * (W j)ᴴ) *ᵥ χ = χ := by
      intro χ hχ
      rw [← hW] at hχ
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hχ
      rw [mulVecLin_apply, ← piKron_mul, ← piKron_mul, ← mulVec_mulVec, mulVec_mulVec x,
        hP, one_mulVec, ← mulVec_mulVec, hrs x hx]
    obtain ⟨i, hi⟩ := Code442.eq_pauliMat_of_fix_code422 _
      (fun j => isReflection_unitary_conj (hWu j) (hr _ (Fin.succAbove_ne a j))) hfix'
    refine ⟨i, fun q hq => ?_⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hq
    have hrj : r (a.succAbove j) = (W j)ᴴ * (W j * r (a.succAbove j) * (W j)ᴴ) * W j := by
      simp only [Matrix.mul_assoc, hWW, Matrix.mul_one]
      rw [← Matrix.mul_assoc, hWW, Matrix.one_mul]
    rw [hframe, hrj]
    rcases hi j with h1 | h1
    · exact Or.inl (by rw [h1])
    · exact Or.inr (by rw [h1, Matrix.mul_neg, Matrix.neg_mul])

end FiveQubit513
