/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Recovery.Correction
/-!
# The recovery operation of a code

A code that satisfies the error-correction conditions for a set of errors has a decoder: a
quantum channel that undoes every error of the set on every encoded state. Together with the
converse this is the theorem that the operational definition of a quantum error-correcting
code and the error-correction conditions agree.

Source: Gottesman, Section 2.5, Theorem 2.7 (p. 36).

## Main statements

* `QCode.Corrects.isQECC`: Theorem 2.7, sufficiency: the conditions give a decoder.
* `isQECC_iff_corrects`: Theorem 2.7: a decoder exists if and only if the error-correction
  conditions hold.
* `Encoder.isQECC_iff`: the same for a code with a chosen encoder.
-/

open Matrix
open scoped ComplexOrder

section Orthogonalization

variable {m k : Type} [Fintype m] [Fintype k] [DecidableEq k]

omit [DecidableEq k] in
/-- If `P = ∑ a, V a (V a)ᴴ` fixes every `V b`, then it fixes every linear combination of the
`V b`. -/
theorem sum_mul_conjTranspose_mul_eq_self_of_mem_span
    {ι : Type} [Fintype ι] {V : ι → Matrix m k ℂ}
    (hP : ∀ b, (∑ a, V a * (V a)ᴴ) * V b = V b) {A : Matrix m k ℂ}
    (hA : A ∈ Submodule.span ℂ (Set.range V)) : (∑ a, V a * (V a)ᴴ) * A = A := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hA
  simp only [Matrix.mul_sum, Matrix.mul_smul, hP]

omit [Fintype k] in
/-- If all the products `(V a)ᴴ * V b` are scalar matrices, then so is `(V a)ᴴ * A` for every
linear combination `A` of the `V b`. -/
theorem exists_conjTranspose_mul_eq_smul_one_of_mem_span
    {ι : Type} [Finite ι] {V : ι → Matrix m k ℂ}
    (hs : ∀ a b, ∃ c : ℂ, (V a)ᴴ * V b = c • 1) (a : ι) {A : Matrix m k ℂ}
    (hA : A ∈ Submodule.span ℂ (Set.range V)) : ∃ c : ℂ, (V a)ᴴ * A = c • 1 := by
  have := Fintype.ofFinite ι
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hA
  choose s hs using hs
  exact ⟨∑ b, c b * s a b, by simp only [Matrix.mul_sum, Matrix.mul_smul, hs, smul_smul,
    Finset.sum_smul]⟩

omit [Fintype k] in
/-- If all the products `(G a)ᴴ * G b` of a finite family of operators on a nonempty system
are scalar matrices `C a b • 1`, then the matrix `C` of the scalars is positive
semidefinite. -/
theorem exists_posSemidef_conjTranspose_mul_eq_smul_one [Nonempty k] {ι : Type} [Finite ι]
    (G : ι → Matrix m k ℂ) (hs : ∀ a b, ∃ c : ℂ, (G a)ᴴ * G b = c • 1) :
    ∃ C : Matrix ι ι ℂ, C.PosSemidef ∧ ∀ a b, (G a)ᴴ * G b = C a b • 1 := by
  obtain ⟨x₀⟩ := ‹Nonempty k›
  let M : Matrix m ι ℂ := of fun y a ↦ G a y x₀
  refine ⟨Mᴴ * M, posSemidef_conjTranspose_mul_self M, fun a b ↦ ?_⟩
  obtain ⟨c, hc⟩ := hs a b
  have : (Mᴴ * M) a b = c := by
    have h := congrFun (congrFun hc x₀) x₀
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, one_apply_eq,
      smul_eq_mul, mul_one] at h
    simpa [M, Matrix.mul_apply] using h
  rw [this, hc]

/-- **Orthogonalization of the corrupted codes** (Gottesman, proof of Theorem 2.7, p. 36):
if all the products `(G a)ᴴ * G b` are scalar matrices, then the span of the `G a` is spanned
by operators `V a` with scalar products `(V a)ᴴ * V b` such that `∑ a, V a (V a)ᴴ` fixes every
`V b`. The `V a` are the normalized linear combinations of the `G a` given by a diagonalization
of the matrix of the scalars; those of norm zero vanish. -/
theorem exists_conjTranspose_mul_eq_smul_one_span [Nonempty k] {ι : Type} [Fintype ι]
    (G : ι → Matrix m k ℂ) (hs : ∀ a b, ∃ c : ℂ, (G a)ᴴ * G b = c • 1) :
    ∃ V : ι → Matrix m k ℂ, (∀ a b, ∃ c : ℂ, (V a)ᴴ * V b = c • 1) ∧
      (∀ b, (∑ a, V a * (V a)ᴴ) * V b = V b) ∧
      ∀ a, G a ∈ Submodule.span ℂ (Set.range V) := by
  classical
  obtain ⟨C, hC, hG⟩ := exists_posSemidef_conjTranspose_mul_eq_smul_one G hs
  obtain ⟨W, d, hW₁, hW₂, hCd⟩ := hC.isHermitian.exists_unitary_diagonal
  have hD : Wᴴ * C * W = diagonal fun i ↦ (d i : ℂ) := by
    rw [hCd]
    simp only [← Matrix.mul_assoc, hW₁, Matrix.one_mul]
    rw [Matrix.mul_assoc, hW₁, Matrix.mul_one]
  have hd : ∀ i, 0 ≤ d i := by
    have := hC.conjTranspose_mul_mul_same W
    rw [hD, posSemidef_diagonal_iff] at this
    exact fun i ↦ Complex.zero_le_real.mp (this i)
  let G' : ι → Matrix m k ℂ := fun a ↦ ∑ c, W c a • G c
  have hG' : ∀ a b, (G' a)ᴴ * G' b = (if a = b then (d a : ℂ) else 0) • 1 := by
    intro a b
    have h := congrFun (congrFun hD a) b
    simp only [Matrix.mul_apply, conjTranspose_apply, diagonal_apply] at h
    simp only [G', conjTranspose_sum, conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul, hG, smul_smul, ← Finset.sum_smul, ← h,
      Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm, Finset.sum_mul]
  have hG'0 : ∀ a, d a = 0 → G' a = 0 := fun a ha ↦
    conjTranspose_mul_self_eq_zero.mp (by simp [hG', ha])
  let σ : ι → ℂ := fun a ↦ ((√(d a))⁻¹ : ℝ)
  let V : ι → Matrix m k ℂ := fun a ↦ σ a • G' a
  have hGV : ∀ a, G' a = ((√(d a) : ℝ) : ℂ) • V a := fun a ↦ by
    by_cases ha : d a = 0
    · simp [V, hG'0 a ha]
    · have : √(d a) ≠ 0 := Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (hd a) (Ne.symm ha))
      simp only [V, σ, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ this,
        Complex.ofReal_one, one_smul]
  have hVV : ∀ a b, (V a)ᴴ * V b = (star (σ a) * σ b * if a = b then (d a : ℂ) else 0) • 1 :=
    fun a b ↦ by
      simp only [V, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hG', smul_smul]
      ring_nf
  refine ⟨V, fun a b ↦ ⟨_, hVV a b⟩, fun b ↦ ?_, fun a ↦ ?_⟩
  · simp only [Matrix.sum_mul, Matrix.mul_assoc, hVV, Matrix.mul_smul, Matrix.mul_one]
    simp only [mul_ite, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    by_cases hb : d b = 0
    · simp [V, hG'0 b hb]
    · have hpos : 0 < d b := lt_of_le_of_ne (hd b) (Ne.symm hb)
      have : star (σ b) * σ b * (d b : ℂ) = 1 := by
        simp only [σ, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
        norm_cast
        field_simp
        rw [Real.sq_sqrt hpos.le]
      rw [this, one_smul]
  · have hsum : G a = ∑ c, star (W a c) • G' c := by
      have h : ∀ x, ∑ i, star (W a i) * W x i = (1 : Matrix ι ι ℂ) x a := fun x ↦ by
        rw [← hW₂, Matrix.mul_apply]
        simp only [conjTranspose_apply, mul_comm]
      simp only [G', Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, h, Matrix.one_apply, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsum]
    refine Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ ?_
    rw [hGV]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)

end Orthogonalization

variable {n m k : Type} [Fintype n] [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
  {𝓔 : Set (Matrix m n ℂ)}

/-- **A decoder from a family of operators with scalar products** (Gottesman, proof of
Theorem 2.7, p. 36): let `V a` be operators into the corrupted system such that every
`(V a)ᴴ * V b` is a scalar matrix and `P = ∑ a, V a (V a)ᴴ` fixes every `V b`. If `E U` is a
linear combination of the `V a` for every error `E` of `𝓔`, then the channel with the Kraus
operators `(V a)ᴴ` and `|x₀⟩⟨y| (1 - P)` decodes `U` against `𝓔`. -/
theorem isQECC_of_conjTranspose_mul_eq_smul_one [Nonempty k] {U : Matrix n k ℂ} {ι : Type}
    [Fintype ι] (V : ι → Matrix m k ℂ) (hs : ∀ a b, ∃ c : ℂ, (V a)ᴴ * V b = c • 1)
    (hP : ∀ b, (∑ a, V a * (V a)ᴴ) * V b = V b)
    (hE : ∀ E ∈ 𝓔, E * U ∈ Submodule.span ℂ (Set.range V)) : IsQECC U 𝓔 := by
  obtain ⟨x₀⟩ := ‹Nonempty k›
  set P : Matrix m m ℂ := ∑ a, V a * (V a)ᴴ
  have hPh : Pᴴ = P := by simp [P, conjTranspose_sum]
  have hPP : P * P = P := by
    simp only [P, Matrix.mul_sum, ← Matrix.mul_assoc, hP]
  let D : KrausFamily m k :=
    ⟨ι ⊕ m, Sum.elim (fun a ↦ (V a)ᴴ) (fun y ↦ single x₀ y (1 : ℂ) * (1 - P))⟩
  refine ⟨D, isQECCWith_iff_forall_exists_scalar.mpr ⟨?_, fun E hE' j ↦ ?_⟩⟩
  · change ∑ j, (D.op j)ᴴ * D.op j = 1
    rw [Fintype.sum_sum_type]
    have h2 : ∑ y : m, (single x₀ y (1 : ℂ) * (1 - P))ᴴ * (single x₀ y (1 : ℂ) * (1 - P)) =
        1 - P := by
      have : ∀ y : m, (single x₀ y (1 : ℂ) * (1 - P))ᴴ * (single x₀ y (1 : ℂ) * (1 - P)) =
          (1 - P) * (single y y (1 : ℂ) * (1 - P)) := fun y ↦ by
        rw [conjTranspose_mul, conjTranspose_single, conjTranspose_sub, hPh, conjTranspose_one,
          star_one, Matrix.mul_assoc, ← Matrix.mul_assoc (single y x₀ 1),
          single_mul_single_same, mul_one]
      simp only [this, ← Matrix.mul_sum, ← Finset.sum_mul, sum_single_one, Matrix.one_mul]
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hPP, sub_self,
        sub_zero]
    simp only [D, Sum.elim_inl, Sum.elim_inr, conjTranspose_conjTranspose]
    rw [h2]
    simp [P]
  · have hEU := hE E hE'
    rcases j with a | y
    · simpa [D, Matrix.mul_assoc] using
        exists_conjTranspose_mul_eq_smul_one_of_mem_span hs a hEU
    · refine ⟨0, ?_⟩
      change single x₀ y (1 : ℂ) * (1 - P) * E * U = 0 • 1
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul,
        sum_mul_conjTranspose_mul_eq_self_of_mem_span hP hEU, sub_self, Matrix.mul_zero,
        zero_smul]

/-- **The error-correction conditions give a decoder**
(Gottesman, Theorem 2.7, p. 36, sufficiency): if the range of the isometry `U` corrects `𝓔`,
then some quantum channel decodes `U` against `𝓔`.

**Book ambiguity:** the statement in the book is for every encoder. When the logical system
is empty and the errors map into a nonempty system there is no trace-preserving map into
the logical system at all, so the logical system is taken nonempty here. -/
theorem QCode.Corrects.isQECC [Nonempty k] {U : Matrix n k ℂ} (hU : Uᴴ * U = 1)
    (h : QCode.Corrects (LinearMap.range U.mulVecLin) 𝓔) : IsQECC U 𝓔 := by
  classical
  have hC := (QCode.corrects_range_iff hU).mp (QCode.corrects_span_iff.mpr h)
  let b := Module.finBasis ℂ (Submodule.span ℂ 𝓔)
  let G : Fin _ → Matrix m k ℂ := fun i ↦ (b i : Matrix m n ℂ) * U
  have hs : ∀ i j, ∃ c : ℂ, (G i)ᴴ * G j = c • 1 := fun i j ↦ by
    obtain ⟨c, hc⟩ := hC _ (b i).property _ (b j).property
    exact ⟨c, by simpa [G, conjTranspose_mul, Matrix.mul_assoc] using hc⟩
  obtain ⟨V, hVs, hVP, hGV⟩ := exists_conjTranspose_mul_eq_smul_one_span G hs
  refine isQECC_of_conjTranspose_mul_eq_smul_one V hVs hVP fun E hE ↦ ?_
  have hEG : E * U ∈ Submodule.span ℂ (Set.range G) := by
    have hsum := congrArg (fun F : Submodule.span ℂ 𝓔 ↦ (F : Matrix m n ℂ) * U)
      (b.sum_repr ⟨E, Submodule.subset_span hE⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Matrix.sum_mul, Matrix.smul_mul] at hsum
    rw [← hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hGV) hEG

/-- **The quantum error-correction conditions** (Gottesman, Theorem 2.7, p. 36): for an
isometric encoder `U` of a nonempty logical system, a decoding channel for the set `𝓔` of
errors exists if and only if for all `E`, `F` in `𝓔` the operator `Eᴴ * F` acts on the range
of `U` as a multiple of the identity, in the sense of `QCode.Corrects`. -/
theorem isQECC_iff_corrects [Nonempty k] {U : Matrix n k ℂ} (hU : Uᴴ * U = 1) :
    IsQECC U 𝓔 ↔ QCode.Corrects (LinearMap.range U.mulVecLin) 𝓔 :=
  ⟨fun h ↦ h.corrects hU, fun h ↦ h.isQECC hU⟩

/-- Theorem 2.7 for a code with a chosen encoder (Gottesman, p. 36). -/
theorem Encoder.isQECC_iff [Nonempty k] {Q : QCode n} (U : Encoder Q k) :
    IsQECC U.toMatrix 𝓔 ↔ QCode.Corrects Q 𝓔 := by
  rw [isQECC_iff_corrects U.isometry, U.range_eq]
