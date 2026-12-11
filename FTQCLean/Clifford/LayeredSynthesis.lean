/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.CNOTSynthesis
import FTQCLean.Clifford.Counting
import FTQCLean.Clifford.Synthesis

/-!
# Clifford circuits with `O(n^2 / log n)` gates: a layered canonical form

The end of Section 6.3 of the book states that the `O(n^2)` gate count of Procedure 6.5 "can be
slightly improved, allowing an arbitrary element of the Clifford group to be written as a
product of `O(n^2 / log n)` generators". This file proves it, following the strategy of
Aaronson and Gottesman: every Clifford operation is a product of a constant number of layers,
each of which is

* a **CNOT layer**: a circuit of CNOT gates, with symplectic matrix `(A 0; 0 A⁻ᵀ)` for an
  invertible `A` (`Symp.cnotLayerMatrix`);
* a **phase layer**: phase gates on some of the qubits, with symplectic matrix `(1 0; Δ 1)` for
  a diagonal `Δ` (`Symp.lowerMatrix (diagonal d)`);
* a **Hadamard layer**: Hadamard gates on a set `T` of qubits (`Symp.hadamardLayerMatrix T`).

A phase or Hadamard layer has at most `n` gates, and by the theorem of Patel, Markov and Hayes
(`BinaryMatrix.isCNOTProduct_cnotBound`) a CNOT layer has `O(n^2 / log n)` gates.

The canonical form proved here has the eleven layers `C-P-C-P-C-H-C-P-C-P-H`, the same number
as the form `H-C-P-C-P-C-H-P-C-P-C` of Aaronson and Gottesman. Its proof:

1. **A Hadamard layer makes the upper left block invertible**
   (`Symp.exists_hadamardLayer_det_ne_zero`). The rows of the upper half `(A | B)` of a
   symplectic matrix span a Lagrangian subspace. Choose a set `P` of coordinates on which the
   row space of `A` is a graph (`Symp.exists_coordinate_set`); the columns `j ∈ P` of `A`
   together with the columns `j ∉ P` of `B` form an invertible matrix, because a vector of the
   Lagrangian subspace vanishing on these coordinates vanishes.
2. **Block `LDU` decomposition** (`Symp.eq_lowerMatrix_mul_cnotLayerMatrix_mul_upperMatrix`). A
   symplectic matrix `(A B; C D)` with invertible `A` is
   `(1 0; X 1) (A 0; 0 A⁻ᵀ) (1 Y; 0 1)` with `X = C A⁻¹` and `Y = A⁻¹ B` symmetric.
3. **Symmetric matrices** (`BinaryMatrix.exists_eq_transpose_mul_add_diagonal`). Every symmetric
   matrix over `F2` is `Gᵀ G + Δ` with `G` invertible (upper unitriangular) and `Δ` diagonal:
   the columns of `G` are built one at a time by triangular back substitution so that their
   pairwise inner products are the off-diagonal entries. Then
   `(1 0; Gᵀ G 1) = (G⁻¹ 0; 0 Gᵀ) (1 0; 1 1) (G 0; 0 G⁻ᵀ)`, so `(1 0; X 1)` is the product of
   the four layers `C-P-C-P`, and `(1 Y; 0 1)` is the same up to conjugation by the Hadamard
   layer on all qubits.

Counting gates gives at most `5 cnotBound n + 7n` one- and two-qubit gates and one Pauli
operator for every Clifford operation on `n` qubits, which is at most `308 n^2 / log₂ n`.
Conversely, counting circuits against the order of `Sp(2n, F2)` (`FTQCLean.Clifford.Counting`)
shows that `Ω(n^2 / log n)` gates are needed for some Clifford operations, so the bound is tight
up to the constant.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), end of
Section 6.3 (p. 104); S. Aaronson, D. Gottesman, *Improved simulation of stabilizer circuits*,
Phys. Rev. A 70, 052328 (2004), Theorem 8; K. N. Patel, I. L. Markov, J. P. Hayes, *Optimal
synthesis of linear reversible circuits*, Quantum Inf. Comput. 8 (2008).

## Main definitions

* `Symp.cnotLayerMatrix A`, `Symp.lowerMatrix X`, `Symp.upperMatrix Y`,
  `Symp.hadamardLayerMatrix T`: the symplectic matrices of the layers.

## Main statements

* `CliffordCircuit.realizes_cnotLayerMatrix`, `CliffordCircuit.realizes_lowerMatrix_diagonal`,
  `CliffordCircuit.realizes_hadamardLayerMatrix`: the gate counts of the layers.
* `Symp.exists_layer_decomposition`: every binary symplectic matrix is a product of eleven
  layers `C-P-C-P-C-H-C-P-C-P-H`.
* `CliffordCircuit.realizes_of_mem_cnotBound`: every binary symplectic matrix on `n` qubits is
  the matrix of a circuit of at most `5 cnotBound n + 7n` gates.
* `CliffordCircuit.exists_eq_length_le_cnotBound`, `CliffordCircuit.exists_eq_length_mul_log_le`:
  every Clifford operation on `n` qubits is, up to a global phase, a circuit of at most
  `5 cnotBound n + 7n + 1` gates, and this number times `log₂ n` is at most `308 n^2`.
* `CliffordCircuit.two_pow_sq_le_of_forall_realizes`,
  `CliffordCircuit.sq_le_mul_log_of_forall_realizes`: the counting lower bound
  `m = Ω(n^2 / log n)` for a gate count `m` sufficient for all Clifford operations.
-/

open Matrix Finset BinaryMatrix

namespace Symp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The layers -/

/-- The symplectic matrix `(A 0; 0 A⁻ᵀ)` of a layer of CNOT gates whose action on the
computational basis is the invertible matrix `A`. -/
noncomputable def cnotLayerMatrix (A : Matrix ι ι F2) : Matrix (ι ⊕ ι) (ι ⊕ ι) F2 :=
  fromBlocks A 0 0 A⁻¹ᵀ

/-- The symplectic matrix `(1 0; X 1)`: it adds `X x` to `z`. For diagonal `X` it is a layer of
phase gates. -/
def lowerMatrix (X : Matrix ι ι F2) : Matrix (ι ⊕ ι) (ι ⊕ ι) F2 :=
  fromBlocks 1 0 X 1

/-- The symplectic matrix `(1 Y; 0 1)`: it adds `Y z` to `x`. -/
def upperMatrix (Y : Matrix ι ι F2) : Matrix (ι ⊕ ι) (ι ⊕ ι) F2 :=
  fromBlocks 1 Y 0 1

/-- The symplectic matrix of the layer of Hadamard gates on the qubits of `T`: it exchanges
`x_j` and `z_j` for `j ∈ T`. -/
def hadamardLayerMatrix (T : Finset ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) F2 :=
  fromBlocks (diagonal fun j => if j ∈ T then 0 else 1) (diagonal fun j => if j ∈ T then 1 else 0)
    (diagonal fun j => if j ∈ T then 1 else 0) (diagonal fun j => if j ∈ T then 0 else 1)

theorem lowerMatrix_mul (X Y : Matrix ι ι F2) :
    lowerMatrix X * lowerMatrix Y = lowerMatrix (X + Y) := by
  simp [lowerMatrix, fromBlocks_multiply, add_comm]

omit [Fintype ι] in
theorem lowerMatrix_zero : lowerMatrix (0 : Matrix ι ι F2) = 1 := fromBlocks_one

omit [Fintype ι] in
theorem phaseMatrix_eq_lowerMatrix (j : ι) : phaseMatrix j = lowerMatrix (single j j 1) := rfl

/-- Adding one Hadamard gate to a Hadamard layer. -/
theorem hadamardMatrix_mul_hadamardLayerMatrix {T : Finset ι} {j : ι} (hj : j ∉ T) :
    hadamardMatrix j * hadamardLayerMatrix T = hadamardLayerMatrix (insert j T) := by
  rw [hadamardLayerMatrix, hadamardMatrix_mul_fromBlocks, hadamardLayerMatrix]
  congr 1 <;> ext r c <;> by_cases hr : r = j <;>
    simp [updateRow_apply, diagonal_apply, hr, hj]

theorem hadamardLayerMatrix_univ :
    hadamardLayerMatrix (univ : Finset ι) = fromBlocks 0 1 1 0 := by
  simp [hadamardLayerMatrix]

theorem hadamardLayerMatrix_mul_self (T : Finset ι) :
    hadamardLayerMatrix T * hadamardLayerMatrix T = 1 := by
  rw [hadamardLayerMatrix, fromBlocks_multiply, ← fromBlocks_one]
  simp only [diagonal_mul_diagonal, diagonal_add]
  congr 1 <;> ext r c <;> by_cases h : r ∈ T <;> simp [diagonal_apply, Matrix.one_apply, h]

/-- The upper layer is the lower layer conjugated by the Hadamard layer on all qubits. -/
theorem upperMatrix_eq (Y : Matrix ι ι F2) :
    upperMatrix Y =
      hadamardLayerMatrix univ * lowerMatrix Y * hadamardLayerMatrix univ := by
  simp [upperMatrix, lowerMatrix, hadamardLayerMatrix_univ, fromBlocks_multiply]

/-- A CNOT layer followed by one more CNOT gate. -/
theorem cnotLayerMatrix_transvection_mul {c t : ι} (h : c ≠ t) (A : Matrix ι ι F2) :
    cnotLayerMatrix (transvection t c 1 * A) = cnotMatrix c t * cnotLayerMatrix A := by
  have hinv : (transvection t c (1 : F2))⁻¹ = transvection t c 1 :=
    inv_eq_left_inv (transvection_mul_self h.symm)
  rw [cnotLayerMatrix, cnotLayerMatrix, cnotMatrix, fromBlocks_multiply, Matrix.mul_inv_rev,
    hinv, transpose_mul, transpose_transvection]
  simp [transvection]

/-- Conjugating the lower layer `(1 0; D 1)` by a CNOT layer gives `(1 0; Aᵀ D A; 1)`. -/
theorem cnotLayerMatrix_inv_mul_lowerMatrix_mul {A : Matrix ι ι F2} (hA : A.det ≠ 0)
    (D : Matrix ι ι F2) :
    cnotLayerMatrix A⁻¹ * lowerMatrix D * cnotLayerMatrix A = lowerMatrix (Aᵀ * D * A) := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  rw [cnotLayerMatrix, cnotLayerMatrix, lowerMatrix, lowerMatrix, fromBlocks_multiply,
    fromBlocks_multiply, nonsing_inv_nonsing_inv A hu]
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [nonsing_inv_mul A hu, ← transpose_mul, nonsing_inv_mul A hu, transpose_one,
    Matrix.mul_assoc]

end Symp

/-! ### Gate counts of the layers -/

namespace CliffordCircuit

open Symp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A CNOT layer whose matrix is a product of `N` transvections is a circuit of `N` CNOT
gates. -/
theorem realizes_cnotLayerMatrix {N : ℕ} {A : Matrix ι ι F2} (h : IsCNOTProduct N A) :
    Realizes N (cnotLayerMatrix A) := by
  obtain ⟨l, hl, hne, rfl⟩ := h
  refine Realizes.mono ?_ hl
  clear hl
  induction l with
  | nil =>
    simpa [cnotLayerMatrix] using (Realizes.one : Realizes (ι := ι) 0 1)
  | cons p l ih =>
    have hp := hne p List.mem_cons_self
    rw [List.map_cons, List.prod_cons, cnotLayerMatrix_transvection_mul hp.symm,
      List.length_cons, add_comm]
    exact (ih fun q hq => hne q (List.mem_cons_of_mem _ hq)).mul (Realizes.cnot hp.symm)

/-- Phase gates on the qubits of `T`. -/
theorem realizes_lowerMatrix_sum (T : Finset ι) :
    Realizes T.card (lowerMatrix (∑ j ∈ T, single j j (1 : F2))) := by
  induction T using Finset.induction_on with
  | empty => simpa [lowerMatrix_zero] using (Realizes.one : Realizes (ι := ι) 0 1)
  | @insert j T hj ih =>
    rw [sum_insert hj, ← lowerMatrix_mul, card_insert_of_notMem hj, add_comm]
    exact ih.mul (Realizes.phase j)

/-- A layer of phase gates: at most `n` gates. -/
theorem realizes_lowerMatrix_diagonal (d : ι → F2) :
    Realizes (Fintype.card ι) (lowerMatrix (diagonal d)) := by
  have hd : diagonal d = ∑ j ∈ univ.filter (fun j => d j = 1), single j j (1 : F2) := by
    ext r c
    rw [Matrix.sum_apply]
    by_cases hrc : r = c
    · subst hrc
      rcases F2.eq_zero_or_eq_one (d r) with h | h <;>
        simp [single_apply, h]
    · rw [diagonal_apply_ne _ hrc]
      exact (Finset.sum_eq_zero fun j _ => by
        rw [single_apply]; exact ite_eq_right fun h => hrc (h.1.symm.trans h.2)).symm
  rw [hd]
  exact (realizes_lowerMatrix_sum _).mono (card_le_univ _)

/-- A layer of Hadamard gates on the qubits of `T`. -/
theorem realizes_hadamardLayerMatrix (T : Finset ι) :
    Realizes T.card (hadamardLayerMatrix T) := by
  induction T using Finset.induction_on with
  | empty =>
    have : hadamardLayerMatrix (∅ : Finset ι) = 1 := by
      simp [hadamardLayerMatrix, ← diagonal_one, fromBlocks_diagonal]
    simpa [this] using (Realizes.one : Realizes (ι := ι) 0 1)
  | @insert j T hj ih =>
    rw [← hadamardMatrix_mul_hadamardLayerMatrix hj, card_insert_of_notMem hj, add_comm]
    exact ih.mul (Realizes.hadamard j)

end CliffordCircuit

/-! ### A Hadamard layer making the upper left block invertible -/

namespace Symp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- Every subspace `W` of `F2^ι` is a graph over a set `P` of coordinates: a vector of `W`
vanishing on `P` vanishes, and for every `j ∈ P` some vector of `W` restricts to the coordinate
vector of `j` on `P`. Take `P` of maximal size with the second property. -/
theorem exists_coordinate_set [Finite ι] (W : Submodule F2 (ι → F2)) :
    ∃ P : Finset ι, (∀ w ∈ W, (∀ j ∈ P, w j = 0) → w = 0) ∧
      ∀ j ∈ P, ∃ w ∈ W, w j = 1 ∧ ∀ i ∈ P, i ≠ j → w i = 0 := by
  classical
  cases nonempty_fintype ι
  let good : Finset ι → Prop := fun P =>
    ∀ j ∈ P, ∃ w ∈ W, w j = 1 ∧ ∀ i ∈ P, i ≠ j → w i = 0
  obtain ⟨P, hP, hmax⟩ := exists_max_image (univ.powerset.filter good) Finset.card
    ⟨∅, by simp [good]⟩
  have hgood : good P := (mem_filter.1 hP).2
  refine ⟨P, fun w hw hwP => ?_, hgood⟩
  by_contra hw0
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra h
    push Not at h
    exact hw0 (funext h)
  have hjP : j ∉ P := fun h => hj (hwP j h)
  have hwj : w j = 1 := F2.eq_one_of_ne_zero hj
  have hgood' : good (insert j P) := by
    intro j' hj'
    rcases mem_insert.1 hj' with h | hj'P
    · subst h
      refine ⟨w, hw, hwj, fun i hi hij => ?_⟩
      rcases mem_insert.1 hi with h | hiP
      · exact absurd h hij
      · exact hwP i hiP
    · obtain ⟨w', hw', hw'j', hw'i⟩ := hgood j' hj'P
      refine ⟨w' + w' j • w, W.add_mem hw' (W.smul_mem _ hw), ?_, fun i hi hij => ?_⟩
      · simp [hw'j', hwP j' hj'P]
      · rcases mem_insert.1 hi with h | hiP
        · subst h
          simp [hwj, CharTwo.add_self_eq_zero]
        · simp [hw'i i hiP hij, hwP i hiP]
  have := hmax (insert j P) (mem_filter.2 ⟨mem_powerset.2 (subset_univ _), hgood'⟩)
  rw [card_insert_of_notMem hjP] at this
  omega

/-- The upper blocks of a symplectic matrix satisfy `A Bᵀ = B Aᵀ`. -/
theorem toBlocks₁₁_mul_transpose_toBlocks₁₂ {S : Matrix (ι ⊕ ι) (ι ⊕ ι) F2}
    (hS : S ∈ symplecticGroup ι F2) :
    S.toBlocks₁₁ * S.toBlocks₁₂ᵀ = S.toBlocks₁₂ * S.toBlocks₁₁ᵀ := by
  have hT := SymplecticGroup.transpose_mem hS
  rw [← fromBlocks_toBlocks S, fromBlocks_transpose] at hT
  simpa using ((fromBlocks_mem_symplecticGroup_iff _ _ _ _).1 hT).1

/-- **A Hadamard layer makes the upper left block invertible.** For every binary symplectic
matrix `S` there is a set `T` of qubits such that the upper left block of `S H_T` is invertible.
The rows of the upper half `(A | B)` of `S` span a Lagrangian subspace; if `P` is a set of
coordinates over which the row space of `A` is a graph, the columns `j ∈ P` of `A` and the
columns `j ∉ P` of `B` form an invertible matrix. -/
theorem exists_hadamardLayer_det_ne_zero {S : Matrix (ι ⊕ ι) (ι ⊕ ι) F2}
    (hS : S ∈ symplecticGroup ι F2) :
    ∃ T : Finset ι, (S * hadamardLayerMatrix T).toBlocks₁₁.det ≠ 0 := by
  set A := S.toBlocks₁₁ with hAdef
  set B := S.toBlocks₁₂ with hBdef
  have hAB : A * Bᵀ = B * Aᵀ := toBlocks₁₁_mul_transpose_toBlocks₁₂ hS
  obtain ⟨P, hinj, hsurj⟩ := exists_coordinate_set (LinearMap.range A.vecMulLinear)
  refine ⟨univ \ P, ?_⟩
  have hblock : (S * hadamardLayerMatrix (univ \ P)).toBlocks₁₁ =
      Matrix.of fun i j => if j ∈ P then A i j else B i j := by
    conv_lhs => rw [← fromBlocks_toBlocks S]
    rw [hadamardLayerMatrix, fromBlocks_multiply, toBlocks_fromBlocks₁₁]
    ext i j
    by_cases hj : j ∈ P <;> simp [mul_diagonal, hj, A, B]
  rw [hblock]
  intro hdet
  obtain ⟨y, hy0, hy⟩ := exists_vecMul_eq_zero_iff.2 hdet
  have hyj : ∀ j, (y ᵥ* Matrix.of fun i j => if j ∈ P then A i j else B i j) j =
      if j ∈ P then (y ᵥ* A) j else (y ᵥ* B) j := by
    intro j
    by_cases hj : j ∈ P <;> simp [vecMul, dotProduct, hj]
  have haP : ∀ j ∈ P, (y ᵥ* A) j = 0 := fun j hj => by
    simpa [hyj, hj] using congrFun hy j
  have hbP : ∀ j ∉ P, (y ᵥ* B) j = 0 := fun j hj => by
    simpa [hyj, hj] using congrFun hy j
  have ha : y ᵥ* A = 0 := hinj _ ⟨y, rfl⟩ haP
  have hbW : ∀ u, (y ᵥ* B) ⬝ᵥ (u ᵥ* A) = 0 := by
    intro u
    rw [← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, ← hAB, ← mulVec_mulVec,
      dotProduct_mulVec, ha, zero_dotProduct]
  have hb : y ᵥ* B = 0 := by
    funext j
    by_cases hj : j ∈ P
    · obtain ⟨w, ⟨u, hu⟩, hwj, hwi⟩ := hsurj j hj
      have h := hbW u
      rw [show u ᵥ* A = w from hu] at h
      rw [dotProduct, sum_eq_single j (fun i _ hij => ?_) (by simp)] at h
      · simpa [hwj] using h
      · by_cases hi : i ∈ P
        · simp [hwi i hi hij]
        · simp [hbP i hi]
    · exact hbP j hj
  have hS0 : (Sum.elim y 0 : ι ⊕ ι → F2) ᵥ* S = 0 := by
    rw [← fromBlocks_toBlocks S, vecMul_fromBlocks]
    have h1 : (Sum.elim y 0 : ι ⊕ ι → F2) ∘ Sum.inl = y := rfl
    have h2 : (Sum.elim y 0 : ι ⊕ ι → F2) ∘ Sum.inr = 0 := rfl
    rw [h1, h2, ← hAdef, ← hBdef, ha, hb]
    simp
  have hne : (Sum.elim y 0 : ι ⊕ ι → F2) ≠ 0 := fun h =>
    hy0 (funext fun i => by simpa using congrFun h (Sum.inl i))
  exact (SymplecticGroup.symplectic_det hS).ne_zero
    (exists_vecMul_eq_zero_iff.1 ⟨_, hne, hS0⟩)

/-! ### The block `LDU` decomposition -/

/-- **Block `LDU` decomposition of a symplectic matrix.** A binary symplectic matrix
`S = (A B; C D)` with invertible `A` is `(1 0; X 1) (A 0; 0 A⁻ᵀ) (1 Y; 0 1)` with `X = C A⁻¹`
and `Y = A⁻¹ B`, and both `X` and `Y` are symmetric. -/
theorem eq_lowerMatrix_mul_cnotLayerMatrix_mul_upperMatrix {S : Matrix (ι ⊕ ι) (ι ⊕ ι) F2}
    (hS : S ∈ symplecticGroup ι F2) (hA : S.toBlocks₁₁.det ≠ 0) :
    ∃ X Y : Matrix ι ι F2, Xᵀ = X ∧ Yᵀ = Y ∧
      S = lowerMatrix X * cnotLayerMatrix S.toBlocks₁₁ * upperMatrix Y := by
  set A := S.toBlocks₁₁
  set B := S.toBlocks₁₂
  set C := S.toBlocks₂₁
  set D := S.toBlocks₂₂
  have hSe : S = fromBlocks A B C D := (fromBlocks_toBlocks S).symm
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  have huT : IsUnit Aᵀ.det := by rwa [det_transpose]
  have hAB : A * Bᵀ = B * Aᵀ := toBlocks₁₁_mul_transpose_toBlocks₁₂ hS
  obtain ⟨h1, -, h3⟩ := (fromBlocks_mem_symplecticGroup_iff A B C D).1 (hSe ▸ hS)
  have hX : Aᵀ⁻¹ * Cᵀ = C * A⁻¹ := by
    calc Aᵀ⁻¹ * Cᵀ = Aᵀ⁻¹ * (Cᵀ * A * A⁻¹) := by
          rw [Matrix.mul_assoc Cᵀ, mul_nonsing_inv A hu, Matrix.mul_one]
      _ = Aᵀ⁻¹ * (Aᵀ * C * A⁻¹) := by rw [← h1]
      _ = C * A⁻¹ := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul Aᵀ huT, Matrix.one_mul]
  have hY : Bᵀ * Aᵀ⁻¹ = A⁻¹ * B := by
    calc Bᵀ * Aᵀ⁻¹ = A⁻¹ * A * Bᵀ * Aᵀ⁻¹ := by rw [nonsing_inv_mul A hu, Matrix.one_mul]
      _ = A⁻¹ * (B * Aᵀ) * Aᵀ⁻¹ := by rw [Matrix.mul_assoc A⁻¹, hAB]
      _ = A⁻¹ * B := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv Aᵀ huT, Matrix.mul_one]
  have hD : D = C * A⁻¹ * B + A⁻¹ᵀ := by
    have h3' : Aᵀ * D = 1 + Cᵀ * B := by
      rw [← h3, sub_add_cancel]
    calc D = Aᵀ⁻¹ * (Aᵀ * D) := by rw [← Matrix.mul_assoc, nonsing_inv_mul Aᵀ huT, Matrix.one_mul]
      _ = C * A⁻¹ * B + A⁻¹ᵀ := by
          rw [h3', Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, hX, add_comm,
            transpose_nonsing_inv]
  refine ⟨C * A⁻¹, A⁻¹ * B, ?_, ?_, ?_⟩
  · rw [transpose_mul, transpose_nonsing_inv, hX]
  · rw [transpose_mul, transpose_nonsing_inv, hY]
  · conv_lhs => rw [hSe]
    rw [lowerMatrix, cnotLayerMatrix, upperMatrix, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      zero_add]
    rw [mul_nonsing_inv_cancel_left A B hu, nonsing_inv_mul_cancel_right A C hu, hD,
      Matrix.mul_assoc]

/-- Two Hadamard layers combine into one. -/
theorem hadamardLayerMatrix_univ_mul (T : Finset ι) :
    hadamardLayerMatrix univ * hadamardLayerMatrix T = hadamardLayerMatrix Tᶜ := by
  rw [hadamardLayerMatrix_univ, hadamardLayerMatrix, hadamardLayerMatrix, fromBlocks_multiply]
  congr 1 <;> ext r c <;> by_cases h : r ∈ T <;> simp [diagonal_apply, h]

end Symp

/-! ### Symmetric matrices over `F2` -/

namespace BinaryMatrix

variable {n : ℕ}

/-- Triangular back substitution: if `g i` has a one at `i` and zeros after `i`, then for any
right-hand side `c` there is a vector supported on the first `j` coordinates whose inner products
with `g i`, `i < j`, are `c i`. -/
theorem exists_dotProduct_eq (g : Fin n → Fin n → F2)
    (hg : ∀ i : Fin n, g i i = 1 ∧ ∀ k, i < k → g i k = 0) (c : Fin n → F2) (j : ℕ) :
    ∃ x : Fin n → F2, (∀ k : Fin n, j ≤ k.val → x k = 0) ∧
      ∀ i : Fin n, i.val < j → x ⬝ᵥ g i = c i := by
  induction j with
  | zero => exact ⟨0, fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ j ih =>
    obtain ⟨x, hx0, hx⟩ := ih
    by_cases hj : j < n
    · obtain ⟨J, hJ⟩ : ∃ J : Fin n, J.val = j := ⟨⟨j, hj⟩, rfl⟩
      refine ⟨x + Pi.single J (c J + x ⬝ᵥ g J), fun k hk => ?_, fun i hi => ?_⟩
      · have hkJ : k ≠ J := fun h => by rw [h] at hk; omega
        simp [hx0 k (by omega), hkJ]
      · rw [add_dotProduct, single_dotProduct]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
        · have hiJ : i < J := Fin.lt_def.2 (by omega)
          rw [(hg i).2 J hiJ, mul_zero, add_zero, hx i hi]
        · have : i = J := Fin.ext (by omega)
          subst this
          rw [(hg i).1, mul_one, add_comm (c i), ← add_assoc, CharTwo.add_self_eq_zero,
            zero_add]
    · exact ⟨x, fun k hk => hx0 k (by omega), fun i hi => hx i (by omega)⟩

/-- **Symmetric matrices over `F2`.** Every symmetric matrix `X` over `F2` is `Gᵀ G + Δ` for an
invertible (upper unitriangular) `G` and a diagonal `Δ`. The columns `g_i` of `G` are built one
at a time, with `g_i` having a one at `i` and zeros after `i`, and pairwise inner products
`g_i ⬝ g_j = X_{ij}` for `i ≠ j` (by triangular back substitution). -/
theorem exists_eq_transpose_mul_add_diagonal {X : Matrix (Fin n) (Fin n) F2} (hX : Xᵀ = X) :
    ∃ (G : Matrix (Fin n) (Fin n) F2) (d : Fin n → F2), G.det ≠ 0 ∧
      X = Gᵀ * G + diagonal d := by
  have key : ∀ j : ℕ, ∃ g : Fin n → Fin n → F2,
      (∀ i : Fin n, g i i = 1 ∧ ∀ k, i < k → g i k = 0) ∧
      ∀ i i' : Fin n, i.val < j → i'.val < j → i ≠ i' → g i ⬝ᵥ g i' = X i i' := by
    intro j
    induction j with
    | zero =>
      exact ⟨fun i => Pi.single i 1, fun i => ⟨by simp, fun k hk => by simp [hk.ne']⟩,
        fun i _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ j ih =>
      obtain ⟨g, hg, hgX⟩ := ih
      by_cases hj : j < n
      · obtain ⟨J, hJ⟩ : ∃ J : Fin n, J.val = j := ⟨⟨j, hj⟩, rfl⟩
        obtain ⟨x, hx0, hx⟩ := exists_dotProduct_eq g hg (fun i => X i J) j
        set v := x + Pi.single J 1 with hv
        have hvg : ∀ i : Fin n, i.val < j → v ⬝ᵥ g i = X i J := by
          intro i hi
          rw [hv, add_dotProduct, single_dotProduct, hx i hi,
            (hg i).2 J (Fin.lt_def.2 (by omega)), mul_zero, add_zero]
        refine ⟨Function.update g J v, fun i => ?_, fun i i' hi hi' hii' => ?_⟩
        · by_cases hiJ : i = J
          · subst hiJ
            refine ⟨by simp [hv, hx0 i (by omega)], fun k hk => ?_⟩
            have hk' : k ≠ i := hk.ne'
            simp [hv, hx0 k (by rw [Fin.lt_def] at hk; omega), hk']
          · simpa [hiJ] using hg i
        · by_cases hiJ : i = J
          · subst hiJ
            have hi'J : i' ≠ i := Ne.symm hii'
            have hi'j : i'.val < j := by
              have : i'.val ≠ i.val := fun h => hi'J (Fin.ext h)
              omega
            simp only [Function.update_self, Function.update_of_ne hi'J]
            rw [hvg i' hi'j]
            exact congrFun (congrFun hX i) i'
          · by_cases hi'J : i' = J
            · subst hi'J
              have hij : i.val < j := by
                have : i.val ≠ i'.val := fun h => hiJ (Fin.ext h)
                omega
              simp only [Function.update_self, Function.update_of_ne hiJ]
              rw [dotProduct_comm, hvg i hij]
            · have hij : i.val < j := by
                have : i.val ≠ J.val := fun h => hiJ (Fin.ext h)
                omega
              have hi'j : i'.val < j := by
                have : i'.val ≠ J.val := fun h => hi'J (Fin.ext h)
                omega
              simp only [Function.update_of_ne hiJ, Function.update_of_ne hi'J]
              exact hgX i i' hij hi'j hii'
      · exact ⟨g, hg, fun i i' hi hi' => hgX i i' (by omega) (by omega)⟩
  obtain ⟨g, hg, hgX⟩ := key n
  refine ⟨Matrix.of fun k i => g i k, fun i => X i i + g i ⬝ᵥ g i, ?_, ?_⟩
  · have htri : (Matrix.of fun k i => g i k).IsUpperTriangular := fun k i hik =>
      (hg i).2 k hik
    rw [det_of_isUpperTriangular htri]
    simp [(hg _).1]
  · ext i i'
    rw [Matrix.add_apply, Matrix.mul_apply]
    by_cases hii' : i = i'
    · subst hii'
      simp only [transpose_apply, of_apply, diagonal_apply_eq]
      change X i i = g i ⬝ᵥ g i + (X i i + g i ⬝ᵥ g i)
      rw [add_comm (X i i), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    · simp only [transpose_apply, of_apply, diagonal_apply_ne _ hii', add_zero]
      exact (hgX i i' i.isLt i'.isLt hii').symm

end BinaryMatrix

/-! ### The canonical form -/

namespace Symp

variable {n : ℕ}

/-- **A symmetric lower layer is four layers `C-P-C-P`.** For symmetric `X`, `(1 0; X 1)` is the
product of a CNOT layer, the phase layer on all qubits, a CNOT layer and a phase layer. -/
theorem exists_lowerMatrix_eq {X : Matrix (Fin n) (Fin n) F2} (hX : Xᵀ = X) :
    ∃ (G : Matrix (Fin n) (Fin n) F2) (d : Fin n → F2), G.det ≠ 0 ∧
      lowerMatrix X = cnotLayerMatrix G⁻¹ * lowerMatrix (diagonal fun _ => 1) *
        cnotLayerMatrix G * lowerMatrix (diagonal d) := by
  obtain ⟨G, d, hG, rfl⟩ := exists_eq_transpose_mul_add_diagonal hX
  refine ⟨G, d, hG, ?_⟩
  rw [cnotLayerMatrix_inv_mul_lowerMatrix_mul hG, lowerMatrix_mul, diagonal_one,
    Matrix.mul_one]

/-- **The canonical form `C-P-C-P-C-H-C-P-C-P-H`.** Every binary symplectic matrix on `n`
qubits is a product of eleven layers: five CNOT layers (`cnotLayerMatrix` of invertible
matrices), four phase layers (`lowerMatrix` of diagonal matrices) and two Hadamard layers. -/
theorem exists_layer_decomposition {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F2}
    (hS : S ∈ symplecticGroup (Fin n) F2) :
    ∃ (G₁ A G₂ : Matrix (Fin n) (Fin n) F2) (d₁ d₂ : Fin n → F2) (T : Finset (Fin n)),
      G₁.det ≠ 0 ∧ A.det ≠ 0 ∧ G₂.det ≠ 0 ∧
      S = cnotLayerMatrix G₁⁻¹ * lowerMatrix (diagonal fun _ => 1) * cnotLayerMatrix G₁ *
        lowerMatrix (diagonal d₁) * cnotLayerMatrix A * hadamardLayerMatrix univ *
        cnotLayerMatrix G₂⁻¹ * lowerMatrix (diagonal fun _ => 1) * cnotLayerMatrix G₂ *
        lowerMatrix (diagonal d₂) * hadamardLayerMatrix T := by
  obtain ⟨T, hT⟩ := exists_hadamardLayer_det_ne_zero hS
  have hS' : S * hadamardLayerMatrix T ∈ symplecticGroup (Fin n) F2 :=
    mul_mem hS (CliffordCircuit.realizes_hadamardLayerMatrix T).mem
  obtain ⟨X, Y, hX, hY, hXY⟩ := eq_lowerMatrix_mul_cnotLayerMatrix_mul_upperMatrix hS' hT
  obtain ⟨G₁, d₁, hG₁, hX'⟩ := exists_lowerMatrix_eq hX
  obtain ⟨G₂, d₂, hG₂, hY'⟩ := exists_lowerMatrix_eq hY
  refine ⟨G₁, _, G₂, d₁, d₂, Tᶜ, hG₁, hT, hG₂, ?_⟩
  have hSe : S = S * hadamardLayerMatrix T * hadamardLayerMatrix T := by
    rw [Matrix.mul_assoc, hadamardLayerMatrix_mul_self, Matrix.mul_one]
  calc S = (S * hadamardLayerMatrix T) * hadamardLayerMatrix T := hSe
    _ = _ := by
      conv_lhs => rw [hXY]
      rw [upperMatrix_eq, hX', hY', ← hadamardLayerMatrix_univ_mul]
      simp only [Matrix.mul_assoc]

end Symp

/-! ### The gate count -/

namespace CliffordCircuit

open Symp

variable {n : ℕ}

/-- **Every binary symplectic matrix is a circuit of `O(n^2 / log n)` gates.** A binary
symplectic matrix on `n` qubits is the matrix of a circuit of at most `5 cnotBound n + 7n`
Hadamard, phase, controlled-NOT and controlled-`Z` gates: five CNOT layers of at most
`cnotBound n` gates each (Patel-Markov-Hayes) and six phase or Hadamard layers of at most `n`
gates each. -/
theorem realizes_of_mem_cnotBound {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F2}
    (hS : S ∈ symplecticGroup (Fin n) F2) : Realizes (5 * cnotBound n + 7 * n) S := by
  obtain ⟨G₁, A, G₂, d₁, d₂, T, hG₁, hA, hG₂, rfl⟩ := exists_layer_decomposition hS
  have hC : ∀ {M : Matrix (Fin n) (Fin n) F2}, M.det ≠ 0 →
      Realizes (cnotBound n) (cnotLayerMatrix M) := fun h =>
    realizes_cnotLayerMatrix (isCNOTProduct_cnotBound h)
  have hinv : ∀ {M : Matrix (Fin n) (Fin n) F2}, M.det ≠ 0 → M⁻¹.det ≠ 0 := fun h =>
    (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.2 h)).ne_zero
  have hP : ∀ d : Fin n → F2, Realizes n (lowerMatrix (diagonal d)) := fun d => by
    simpa using realizes_lowerMatrix_diagonal d
  have hH : ∀ T : Finset (Fin n), Realizes n (hadamardLayerMatrix T) := fun T => by
    simpa using (realizes_hadamardLayerMatrix T).mono (card_le_univ T)
  exact ((hH _).mul ((hP d₂).mul ((hC hG₂).mul ((hP _).mul ((hC (hinv hG₂)).mul
    ((hH _).mul ((hC hA).mul ((hP d₁).mul ((hC hG₁).mul ((hP _).mul
    (hC (hinv hG₁)))))))))))).mono (by omega)

/-- **Every Clifford operation is a circuit of `O(n^2 / log n)` gates** (Gottesman, end of
Section 6.3, p. 104). Up to a global phase, every Clifford operation on `n` qubits is a circuit
of at most `5 cnotBound n + 7n` Hadamard, phase, controlled-NOT and controlled-`Z` gates
followed by a single Pauli operator. -/
theorem exists_eq_length_le_cnotBound (φ : PauliAut (Fin n)) :
    ∃ (C : CliffordCircuit (Fin n)) (Q : Pauli (Fin n)), (∀ g ∈ C, g.IsLocal) ∧
      C.length ≤ 5 * cnotBound n + 7 * n ∧ toPauliAut (C ++ [.pauli Q]) = φ := by
  obtain ⟨C, hlen, hloc, hC⟩ := realizes_of_mem_cnotBound φ.symplecticMatrix_mem
  have hsymp : PauliAut.toSymplectic (toPauliAut C) = PauliAut.toSymplectic φ :=
    Subtype.ext (by rw [PauliAut.coe_toSymplectic, PauliAut.coe_toSymplectic, hC])
  have hker : φ * (toPauliAut C)⁻¹ ∈ (PauliAut.toSymplectic (ι := Fin n)).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hsymp, mul_inv_cancel]
  rw [PauliAut.ker_toSymplectic] at hker
  obtain ⟨Q, hQ⟩ := hker
  refine ⟨C, Q, hloc, hlen, ?_⟩
  rw [toPauliAut_append]
  simp [CliffordGate.toPauliAut, hQ]

/-- **The gate count `O(n^2 / log n)`.** Every Clifford operation on `n` qubits is, up to a
global phase, a circuit of `N` gates (one- and two-qubit gates and one Pauli operator) with
`N log₂ n ≤ 308 n^2`. -/
theorem exists_eq_length_mul_log_le (φ : PauliAut (Fin n)) :
    ∃ C : CliffordCircuit (Fin n), C.length * Nat.log 2 n ≤ 308 * n ^ 2 ∧
      toPauliAut C = φ := by
  obtain ⟨C, Q, -, hlen, hC⟩ := exists_eq_length_le_cnotBound φ
  refine ⟨C ++ [.pauli Q], ?_, hC⟩
  rw [List.length_append, List.length_singleton]
  have hlog : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  have hb := cnotBound_mul_log_le n
  calc (C.length + 1) * Nat.log 2 n ≤ (5 * cnotBound n + 7 * n + 1) * Nat.log 2 n :=
        Nat.mul_le_mul_right _ (by omega)
    _ = 5 * (cnotBound n * Nat.log 2 n) + (7 * n + 1) * Nat.log 2 n := by ring
    _ ≤ 5 * (60 * n ^ 2) + (7 * n + 1) * n :=
        Nat.add_le_add (Nat.mul_le_mul_left 5 hb) (Nat.mul_le_mul_left _ hlog)
    _ ≤ 308 * n ^ 2 := by nlinarith

end CliffordCircuit

/-! ### The counting lower bound -/

namespace CliffordCircuit

open Symp

variable {n : ℕ}

/-- Codes for the local gates on `n` qubits (Hadamard, phase, CNOT, controlled-`Z`) and for the
absence of a gate. -/
private abbrev GateCode (n : ℕ) := Option (Fin n ⊕ Fin n ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n))

/-- The symplectic matrix of a gate code. -/
private def gateCodeMatrix : GateCode n → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F2
  | none => 1
  | some (.inl j) => hadamardMatrix j
  | some (.inr (.inl j)) => phaseMatrix j
  | some (.inr (.inr (.inl (c, t)))) => cnotMatrix c t
  | some (.inr (.inr (.inr (a, b)))) => czMatrix a b

private theorem exists_gateCode {g : CliffordGate (Fin n)} (hg : g.IsLocal) :
    ∃ c : GateCode n, gateCodeMatrix c = g.toPauliAut.symplecticMatrix := by
  cases g with
  | H j => exact ⟨some (.inl j), by
      simp [gateCodeMatrix, CliffordGate.toPauliAut, PauliAut.symplecticMatrix_hadamard]⟩
  | S j => exact ⟨some (.inr (.inl j)), by
      simp [gateCodeMatrix, CliffordGate.toPauliAut, PauliAut.symplecticMatrix_phaseGate]⟩
  | CNOT c t h => exact ⟨some (.inr (.inr (.inl (c, t)))), by
      simp [gateCodeMatrix, CliffordGate.toPauliAut, PauliAut.symplecticMatrix_cnot]⟩
  | CZ a b h => exact ⟨some (.inr (.inr (.inr (a, b)))), by
      simp [gateCodeMatrix, CliffordGate.toPauliAut, PauliAut.symplecticMatrix_cz]⟩
  | pauli Q => exact absurd hg id

private theorem exists_codes (C : CliffordCircuit (Fin n)) (hC : ∀ g ∈ C, g.IsLocal) :
    ∀ m, C.length ≤ m → ∃ w : Fin m → GateCode n,
      (List.ofFn fun i => gateCodeMatrix (w i)).prod = (toPauliAut C).symplecticMatrix := by
  induction C with
  | nil => exact fun m _ => ⟨fun _ => none, by simp [gateCodeMatrix]⟩
  | cons g C ih =>
    intro m hm
    rw [List.length_cons] at hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨w, hw⟩ := ih (fun g' hg' => hC g' (List.mem_cons_of_mem _ hg')) m' (by omega)
    obtain ⟨c, hc⟩ := exists_gateCode (hC g List.mem_cons_self)
    refine ⟨Fin.snoc (α := fun _ => GateCode n) w c, ?_⟩
    rw [List.ofFn_succ', List.prod_concat]
    simp [hw, hc, toPauliAut_cons]

/-- **The counting lower bound.** If every binary symplectic matrix on `n` qubits is the matrix
of a circuit of at most `m` Hadamard, phase, controlled-NOT and controlled-`Z` gates, then
`2^(n^2) ≤ (2n^2 + 2n + 1)^m`: there are at most `2n^2 + 2n` such gates, so at most
`(2n^2 + 2n + 1)^m` circuits of length at most `m`, while `|Sp(2n, F2)| ≥ 2^(n^2)`
(`Matrix.card_symplecticGroup`). -/
theorem two_pow_sq_le_of_forall_realizes {m : ℕ}
    (h : ∀ S ∈ symplecticGroup (Fin n) F2, Realizes m S) :
    2 ^ (n ^ 2) ≤ (2 * n ^ 2 + 2 * n + 1) ^ m := by
  let f : (Fin m → GateCode n) → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F2 := fun w =>
    (List.ofFn fun i => gateCodeMatrix (w i)).prod
  have hsub : ∀ S ∈ symplecticGroup (Fin n) F2, S ∈ univ.image f := by
    intro S hS
    obtain ⟨C, hlen, hloc, hC⟩ := h S hS
    obtain ⟨w, hw⟩ := exists_codes C hloc m hlen
    exact mem_image.2 ⟨w, mem_univ _, hw.trans hC⟩
  have hcard : Nat.card (symplecticGroup (Fin n) F2) ≤ (univ.image f).card := by
    have := Nat.card_le_card_of_injective
      (fun S : symplecticGroup (Fin n) F2 =>
        (⟨S.val, hsub S.val S.property⟩ : (univ.image f : Finset _)))
      (fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab))
    rwa [Nat.card_eq_finsetCard] at this
  have hlow : 2 ^ (n ^ 2) ≤ Nat.card (symplecticGroup (Fin n) F2) := by
    rw [Matrix.card_symplecticGroup, Fintype.card_fin, Nat.card_zmod]
    exact Nat.le_mul_of_pos_right _ (prod_pos fun i _ =>
      Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega)))
  calc 2 ^ (n ^ 2) ≤ (univ.image f).card := hlow.trans hcard
    _ ≤ (univ : Finset (Fin m → GateCode n)).card := card_image_le
    _ = (2 * n ^ 2 + 2 * n + 1) ^ m := by
        simp only [card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_sum,
          Fintype.card_prod, Fintype.card_fin]
        congr 1
        ring

/-- **The `Ω(n^2 / log n)` lower bound.** If every Clifford operation on `n` qubits (up to
Pauli operators and phases) is a circuit of at most `m` one- and two-qubit gates, then
`n^2 ≤ m (⌊log₂(2n^2 + 2n + 1)⌋ + 1)`, so `m = Ω(n^2 / log n)`. Together with
`realizes_of_mem_cnotBound` this shows that `Θ(n^2 / log n)` gates are needed and suffice. -/
theorem sq_le_mul_log_of_forall_realizes {m : ℕ}
    (h : ∀ S ∈ symplecticGroup (Fin n) F2, Realizes m S) :
    n ^ 2 ≤ m * (Nat.log 2 (2 * n ^ 2 + 2 * n + 1) + 1) := by
  have h1 := two_pow_sq_le_of_forall_realizes h
  have h2 : 2 * n ^ 2 + 2 * n + 1 < 2 ^ (Nat.log 2 (2 * n ^ 2 + 2 * n + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have h3 : 2 ^ (n ^ 2) ≤ 2 ^ (m * (Nat.log 2 (2 * n ^ 2 + 2 * n + 1) + 1)) := by
    refine h1.trans ?_
    rw [pow_mul']
    exact Nat.pow_le_pow_left h2.le m
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h3

end CliffordCircuit
