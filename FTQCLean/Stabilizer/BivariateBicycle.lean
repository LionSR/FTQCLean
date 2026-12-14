/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Certificate
import FTQCLean.Stabilizer.CSS

/-!
# Two-block group algebra (2BGA) and bivariate bicycle (BB) qLDPC codes

Given any finite group `G` (not necessarily abelian) and binary elements `a, b : G → F2`,
the left-regular and right-regular matrices
* `A = leftRegMatrix a` with `A g h = a (g * h⁻¹)`,
* `B = rightRegMatrix b` with `B g h = b (g⁻¹ * h)`

commute unconditionally (`A * B = B * A`) by associativity of `G`. Assembling them into two-block
parity-check matrices `HX = [ A | B ]` and `HZ = [ Bᵀ | Aᵀ ]` gives a two-block group algebra
(2BGA) CSS code `CSSCode.twoBlockGroupAlgebra a b` on `2 * |G|` qubits (Lin–Pryadko, 2023). Every
`X`-check and `Z`-check has exact Hamming weight `hammingNorm a + hammingNorm b`, and every qubit
participates in `hammingNorm a` checks of one type and `hammingNorm b` checks of the other, giving
total check degree `hammingNorm a + hammingNorm b`.

In complete generality (including non-abelian groups), the number of encoded logical qubits is
`k = finrank (ker A ∩ ker B) + finrank (ker Aᵀ ∩ ker Bᵀ)`. When `G` is abelian, the inversion
involution `g ↦ g⁻¹` (or `g ↦ -g` additively) conjugates `A` to `Aᵀ` and `B` to `Bᵀ`, yielding:
* **Bravyi et al. Lemma 1**: `k = 2 * finrank (ker A ∩ ker B)`,
* **X/Z distance symmetry**: `xDistance = zDistance` and `distance = xDistance`.

Specializing the additive abelian two-block construction (`circMatrix a g h = a (g - h)`) to the
bivariate group `ZMod ℓ × ZMod m` yields the **bivariate bicycle (BB)** qLDPC codes of Bravyi et
al. (Nature 2024) on `2 * ℓ * m` qubits. We conclude with kernel-verified parameter certifications
for two concrete weight-6 BB codes:
* `BB18` (`[[18, 4, 4]]`): `ℓ = 3, m = 3`, `A = 1 + x + y`, `B = 1 + x² + y²`, with all parameters
  `n = 18`, `k = 4`, `d_X = d_Z = d = 4`, check weight `6`, and self-duality certified.
* `GrossCode` (`[[144, 12, 12]]`): `ℓ = 12, m = 6`, `A = x³ + y + y²`, `B = y³ + x + x²`, with
  `n = 144`, check weight `6`, qubit degree `6`, exact `k = 12` (via a sparse bitmask rank and
  kernel certificate), `d_X = d_Z`, and `d ≤ 12` (via an explicit weight-12 logical operator)
  certified. (Proving the matching lower bound `12 ≤ d` for `GrossCode` requires ruling out all
  low-weight logicals of weight `≤ 11`, which Bravyi et al. verified using an integer linear
  program.)

Source:
* H.-K. Lin and L. P. Pryadko, *Quantum two-block group algebra codes*, Phys. Rev. A 109, 022407
  (2024), arXiv:2306.16400v1.
* S. Bravyi, A. W. Cross, J. M. Gambetta, D. Maslov, P. Rall, and T. J. Yoder,
  *High-threshold and low-overhead fault-tolerant quantum memory*, Nature 627, 778–782 (2024),
  arXiv:2308.07915v2 (Lemma 1 and Table 1).

## Main definitions

* `twoBlockMatrixHX`, `twoBlockMatrixHZ`, `CSSCode.ofCommuting`: two-block CSS code from any pair
  of commuting binary square matrices `A, B`.
* `groupConv`, `leftRegMatrix`, `rightRegMatrix`: binary group-algebra convolution and left/right
  regular matrix representations over an arbitrary finite group `G`.
* `twoBlockHX`, `twoBlockHZ`, `CSSCode.twoBlockGroupAlgebra`: Lin–Pryadko 2BGA CSS codes.
* `circMatrix`, `circTwoBlockHX`, `circTwoBlockHZ`, `CSSCode.abelianTwoBlock`: additive abelian
  two-block circulant CSS codes.
* `finsetIndicator`, `bbPoly`, `bbHX`, `bbHZ`, `CSSCode.bivariateBicycle`: Bravyi et al. bivariate
  bicycle (BB) CSS codes on `ZMod ℓ × ZMod m`.
* `BB18`: the certified `[[18, 4, 4]]` weight-6 BB code.
* `GrossCode`: the `[[144, 12, 12]]` weight-6 gross code of Bravyi et al. (Nature 2024).

## Main statements

* `leftRegMatrix_mul`, `rightRegMatrix_mul`, `leftRegMatrix_mul_rightRegMatrix`: algebra
  homomorphisms and unconditional left/right commutation on any finite group `G`.
* `twoBlockHX_mul_twoBlockHZ_transpose`: unconditional CSS orthogonality `HX * HZᵀ = 0` for any
  finite group `G`.
* `CSSCode.numLogical_twoBlockGroupAlgebra`: general (possibly non-abelian) 2BGA dimension
  formula `k = finrank (ker A ∩ ker B) + finrank (ker Aᵀ ∩ ker Bᵀ)`.
* `hammingNorm_row_twoBlockHX`, `hammingNorm_row_twoBlockHZ`, `qubitCheckDegree_twoBlock`:
  exact LDPC check weights and qubit degrees.
* `CSSCode.numLogical_twoBlockGroupAlgebra_comm`, `CSSCode.numLogical_abelianTwoBlock`,
  `CSSCode.numLogical_bivariateBicycle`: Bravyi et al. Lemma 1 (`k = 2 * finrank (ker A ∩ ker B)`).
* `CSSCode.xDistance_eq_zDistance_twoBlockGroupAlgebra_comm`,
  `CSSCode.xDistance_eq_zDistance_abelianTwoBlock`,
  `CSSCode.xDistance_eq_zDistance_bivariateBicycle`: `X`/`Z` distance symmetry `d_X = d_Z`.
* `BB18.card_qubits`, `BB18.numLogical`, `BB18.distance`, `BB18.checkWeight_X`,
  `BB18.checkWeight_Z`: complete `[[18, 4, 4]]` weight-6 certification.
* `GrossCode.card_qubits`, `GrossCode.numLogical`, `GrossCode.checkWeight_X`,
  `GrossCode.checkWeight_Z`, `GrossCode.distance_le_twelve`: certified `n = 144`, `k = 12`,
  check weight `6`, `d_X = d_Z`, and `d ≤ 12` for the gross code.
-/

open Finset Function Matrix Module

/-! ### Auxiliary lemmas -/

private theorem hammingNorm_sum_elim {α β γ : Type*} [Fintype α] [Fintype β]
    [Zero γ] [DecidableEq γ] (f : α → γ) (g : β → γ) :
    hammingNorm (Sum.elim f g) = hammingNorm f + hammingNorm g := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

private theorem enat_eq_of_forall_natCast_le_iff {a b : ℕ∞}
    (h : ∀ d : ℕ, (d : ℕ∞) ≤ a ↔ (d : ℕ∞) ≤ b) : a = b := by
  cases a with
  | top =>
    cases b with
    | top => rfl
    | coe n =>
      have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := (h (n + 1)).1 le_top
      exact absurd (Nat.cast_le.1 h1) (by omega)
  | coe m =>
    cases b with
    | top =>
      have h1 : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := (h (m + 1)).2 le_top
      exact absurd (Nat.cast_le.1 h1) (by omega)
    | coe n =>
      have hmn : m ≤ n := Nat.cast_le.1 ((h m).1 le_rfl)
      have hnm : n ≤ m := Nat.cast_le.1 ((h n).2 le_rfl)
      exact congrArg Nat.cast (le_antisymm hmn hnm)

/-! ### Two-block CSS codes from commuting square matrices -/

section CommutingTwoBlock

variable {ι : Type*}

/-- The `X`-check matrix `[ A | B ]` of a two-block CSS code on `ι ⊕ ι`. -/
def twoBlockMatrixHX (A B : Matrix ι ι F2) : Matrix ι (ι ⊕ ι) F2 :=
  Matrix.of fun i p => Sum.elim (A i) (B i) p

/-- The `Z`-check matrix `[ Bᵀ | Aᵀ ]` of a two-block CSS code on `ι ⊕ ι`. -/
def twoBlockMatrixHZ (A B : Matrix ι ι F2) : Matrix ι (ι ⊕ ι) F2 :=
  Matrix.of fun i p => Sum.elim (Bᵀ i) (Aᵀ i) p

@[simp] theorem twoBlockMatrixHX_apply_inl (A B : Matrix ι ι F2) (i j : ι) :
    twoBlockMatrixHX A B i (Sum.inl j) = A i j :=
  rfl

@[simp] theorem twoBlockMatrixHX_apply_inr (A B : Matrix ι ι F2) (i j : ι) :
    twoBlockMatrixHX A B i (Sum.inr j) = B i j :=
  rfl

@[simp] theorem twoBlockMatrixHZ_apply_inl (A B : Matrix ι ι F2) (i j : ι) :
    twoBlockMatrixHZ A B i (Sum.inl j) = B j i :=
  rfl

@[simp] theorem twoBlockMatrixHZ_apply_inr (A B : Matrix ι ι F2) (i j : ι) :
    twoBlockMatrixHZ A B i (Sum.inr j) = A j i :=
  rfl

/-- The block-swapping permutation on `ι ⊕ ι` induced by a bijection `e : ι ≃ ι`:
`inl i ↦ inr (e i)` and `inr i ↦ inl (e i)`. -/
def twoBlockSwapEquiv (e : ι ≃ ι) : (ι ⊕ ι) ≃ (ι ⊕ ι) :=
  (Equiv.sumCongr e e).trans (Equiv.sumComm ι ι)

@[simp] theorem twoBlockSwapEquiv_inl (e : ι ≃ ι) (i : ι) :
    twoBlockSwapEquiv e (Sum.inl i) = Sum.inr (e i) :=
  rfl

@[simp] theorem twoBlockSwapEquiv_inr (e : ι ≃ ι) (i : ι) :
    twoBlockSwapEquiv e (Sum.inr i) = Sum.inl (e i) :=
  rfl

/-- Under a symmetry `e` conjugating `A` to `Aᵀ` and `B` to `Bᵀ`, the `Z`-check matrix is a
row-and-column relabeling of the `X`-check matrix. -/
theorem twoBlockMatrixHZ_eq_submatrix_twoBlockMatrixHX {A B : Matrix ι ι F2} (e : ι ≃ ι)
    (hA : Aᵀ = A.submatrix e e) (hB : Bᵀ = B.submatrix e e) :
    twoBlockMatrixHZ A B = (twoBlockMatrixHX A B).submatrix e (twoBlockSwapEquiv e) := by
  ext i q
  cases q with
  | inl j =>
    have h := congrFun (congrFun hB i) j
    simpa [twoBlockMatrixHZ, twoBlockMatrixHX, twoBlockSwapEquiv] using h
  | inr j =>
    have h := congrFun (congrFun hA i) j
    simpa [twoBlockMatrixHZ, twoBlockMatrixHX, twoBlockSwapEquiv] using h

/-- Under an involutive symmetry `e` (`e (e i) = i`) conjugating `A` to `Aᵀ` and `B` to `Bᵀ`,
the `X`-check matrix is also obtained from the `Z`-check matrix by the same relabeling. -/
theorem twoBlockMatrixHX_eq_submatrix_twoBlockMatrixHZ {A B : Matrix ι ι F2} (e : ι ≃ ι)
    (he : ∀ i, e (e i) = i) (hA : Aᵀ = A.submatrix e e) (hB : Bᵀ = B.submatrix e e) :
    twoBlockMatrixHX A B = (twoBlockMatrixHZ A B).submatrix e (twoBlockSwapEquiv e) := by
  ext i q
  cases q with
  | inl j =>
    have h := congrFun (congrFun hA (e i)) (e j)
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, he] at h
    simpa [twoBlockMatrixHX, twoBlockMatrixHZ, twoBlockSwapEquiv] using h.symm
  | inr j =>
    have h := congrFun (congrFun hB (e i)) (e j)
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, he] at h
    simpa [twoBlockMatrixHX, twoBlockMatrixHZ, twoBlockSwapEquiv] using h.symm

variable [Fintype ι]

/-- CSS orthogonality for any two commuting binary square matrices `A * B = B * A`:
`[ A | B ] * [ Bᵀ | Aᵀ ]ᵀ = A * B + B * A = 0`. -/
theorem twoBlockMatrixHX_mul_twoBlockMatrixHZ_transpose {A B : Matrix ι ι F2}
    (hAB : A * B = B * A) :
    twoBlockMatrixHX A B * (twoBlockMatrixHZ A B)ᵀ = 0 := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Fintype.sum_sum_type,
    twoBlockMatrixHX_apply_inl, twoBlockMatrixHX_apply_inr, twoBlockMatrixHZ_apply_inl,
    twoBlockMatrixHZ_apply_inr]
  have h1 : (∑ j : ι, A i j * B j k) = (A * B) i k := rfl
  have h2 : (∑ j : ι, B i j * A j k) = (B * A) i k := rfl
  rw [h1, h2, hAB, F2.add_self]

/-- The two-block CSS code on `ι ⊕ ι` built from commuting binary square matrices `A` and `B`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/two_block_quantum> -/
def CSSCode.ofCommuting (A B : Matrix ι ι F2) (hAB : A * B = B * A) : CSSCode (ι ⊕ ι) :=
  CSSCode.ofCheck (twoBlockMatrixHX A B) (twoBlockMatrixHZ A B)
    (twoBlockMatrixHX_mul_twoBlockMatrixHZ_transpose hAB)

/-- The kernel of `(twoBlockMatrixHX A B)ᵀ` is `ker Aᵀ ∩ ker Bᵀ`. -/
theorem ofCheck_twoBlockMatrixHX_transpose (A B : Matrix ι ι F2) :
    LinearCode.ofCheck (twoBlockMatrixHX A B)ᵀ =
      LinearCode.ofCheck Aᵀ ⊓ LinearCode.ofCheck Bᵀ := by
  ext v
  simp only [LinearCode.mem_ofCheck, Submodule.mem_inf]
  constructor
  · intro hv
    refine ⟨funext fun j => ?_, funext fun j => ?_⟩
    · have h := congrFun hv (Sum.inl j)
      simpa [Matrix.mulVec, dotProduct] using h
    · have h := congrFun hv (Sum.inr j)
      simpa [Matrix.mulVec, dotProduct] using h
  · rintro ⟨hA, hB⟩
    funext q
    cases q with
    | inl j =>
      have h := congrFun hA j
      simpa [Matrix.mulVec, dotProduct] using h
    | inr j =>
      have h := congrFun hB j
      simpa [Matrix.mulVec, dotProduct] using h

/-- The kernel of `(twoBlockMatrixHZ A B)ᵀ` is `ker A ∩ ker B`. -/
theorem ofCheck_twoBlockMatrixHZ_transpose (A B : Matrix ι ι F2) :
    LinearCode.ofCheck (twoBlockMatrixHZ A B)ᵀ =
      LinearCode.ofCheck A ⊓ LinearCode.ofCheck B := by
  ext v
  simp only [LinearCode.mem_ofCheck, Submodule.mem_inf]
  constructor
  · intro hv
    refine ⟨funext fun j => ?_, funext fun j => ?_⟩
    · have h := congrFun hv (Sum.inr j)
      simpa [Matrix.mulVec, dotProduct] using h
    · have h := congrFun hv (Sum.inl j)
      simpa [Matrix.mulVec, dotProduct] using h
  · rintro ⟨hA, hB⟩
    funext q
    cases q with
    | inl j =>
      have h := congrFun hB j
      simpa [Matrix.mulVec, dotProduct] using h
    | inr j =>
      have h := congrFun hA j
      simpa [Matrix.mulVec, dotProduct] using h

/-- Exact logical-qubit count of a two-block CSS code from commuting matrices `A, B`:
`k = finrank (ker A ∩ ker B) + finrank (ker Aᵀ ∩ ker Bᵀ)`. -/
theorem CSSCode.numLogical_ofCommuting (A B : Matrix ι ι F2) (hAB : A * B = B * A) :
    (CSSCode.ofCommuting A B hAB).toStabCode.numLogical =
      Module.finrank F2 ↥(LinearCode.ofCheck A ⊓ LinearCode.ofCheck B) +
      Module.finrank F2 ↥(LinearCode.ofCheck Aᵀ ⊓ LinearCode.ofCheck Bᵀ) := by
  have hnum := CSSCode.numLogical_ofCheck_add (twoBlockMatrixHX A B) (twoBlockMatrixHZ A B)
    (twoBlockMatrixHX_mul_twoBlockMatrixHZ_transpose hAB)
  rw [Fintype.card_sum] at hnum
  have hX := LinearCode.finrank_ofCheck_add_rank (twoBlockMatrixHX A B)ᵀ
  rw [ofCheck_twoBlockMatrixHX_transpose, Matrix.rank_transpose] at hX
  have hZ := LinearCode.finrank_ofCheck_add_rank (twoBlockMatrixHZ A B)ᵀ
  rw [ofCheck_twoBlockMatrixHZ_transpose, Matrix.rank_transpose] at hZ
  change (CSSCode.ofCommuting A B hAB).toStabCode.numLogical +
    (twoBlockMatrixHX A B).rank + (twoBlockMatrixHZ A B).rank =
    Fintype.card ι + Fintype.card ι at hnum
  omega

/-- If a bijection `e : ι ≃ ι` conjugates `A` to `Aᵀ` and `B` to `Bᵀ`, then `ker Aᵀ ∩ ker Bᵀ`
and `ker A ∩ ker B` have the same dimension. -/
theorem finrank_ofCheck_transpose_inf_eq_of_submatrix {A B : Matrix ι ι F2} (e : ι ≃ ι)
    (hA : Aᵀ = A.submatrix e e) (hB : Bᵀ = B.submatrix e e) :
    Module.finrank F2 ↥(LinearCode.ofCheck Aᵀ ⊓ LinearCode.ofCheck Bᵀ) =
      Module.finrank F2 ↥(LinearCode.ofCheck A ⊓ LinearCode.ofCheck B) := by
  have hmul : ∀ (M : Matrix ι ι F2), Mᵀ = M.submatrix e e →
      ∀ (v : ι → F2), Mᵀ *ᵥ (v ∘ e) = (M *ᵥ v) ∘ e := by
    intro M hM v
    funext i
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply, hM, Matrix.submatrix_apply]
    exact Fintype.sum_equiv e (fun j => M (e i) (e j) * v (e j)) (fun u => M (e i) u * v u)
      (fun _ => rfl)
  have hiff : ∀ v : ι → F2,
      v ∘ e ∈ LinearCode.ofCheck Aᵀ ⊓ LinearCode.ofCheck Bᵀ ↔
        v ∈ LinearCode.ofCheck A ⊓ LinearCode.ofCheck B := by
    intro v
    simp only [Submodule.mem_inf, LinearCode.mem_ofCheck, hmul A hA v, hmul B hB v]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨funext fun i => by simpa using congrFun h1 (e.symm i),
        funext fun i => by simpa using congrFun h2 (e.symm i)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨funext fun i => by simp [h1], funext fun i => by simp [h2]⟩
  let φ : (LinearCode.ofCheck A ⊓ LinearCode.ofCheck B : LinearCode F2 ι) ≃ₗ[F2]
      (LinearCode.ofCheck Aᵀ ⊓ LinearCode.ofCheck Bᵀ : LinearCode F2 ι) :=
    { toFun := fun v => ⟨v.val ∘ e, (hiff v.val).2 v.property⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl
      invFun := fun w => ⟨w.val ∘ e.symm, (hiff (w.val ∘ e.symm)).1 (by
        have hcomp : (w.val ∘ e.symm) ∘ e = w.val := funext fun i => by simp
        rw [hcomp]
        exact w.property)⟩
      left_inv := fun v => Subtype.ext (funext fun i => by simp)
      right_inv := fun w => Subtype.ext (funext fun i => by simp) }
  exact φ.finrank_eq.symm

omit [Fintype ι] in
/-- If `e : ι ≃ ι` conjugates `A` to `Aᵀ` and `B` to `Bᵀ`, then `twoBlockMatrixHX A B` and
`twoBlockMatrixHZ A B` have the same rank. -/
theorem rank_twoBlockMatrixHZ_eq_rank_twoBlockMatrixHX_of_submatrix [Finite ι]
    {A B : Matrix ι ι F2} (e : ι ≃ ι) (hA : Aᵀ = A.submatrix e e) (hB : Bᵀ = B.submatrix e e) :
    (twoBlockMatrixHZ A B).rank = (twoBlockMatrixHX A B).rank := by
  have := Fintype.ofFinite ι
  have hX := LinearCode.finrank_ofCheck_add_rank (twoBlockMatrixHX A B)ᵀ
  rw [ofCheck_twoBlockMatrixHX_transpose, Matrix.rank_transpose] at hX
  have hZ := LinearCode.finrank_ofCheck_add_rank (twoBlockMatrixHZ A B)ᵀ
  rw [ofCheck_twoBlockMatrixHZ_transpose, Matrix.rank_transpose] at hZ
  have heq := finrank_ofCheck_transpose_inf_eq_of_submatrix e hA hB
  omega

/-- Logical-qubit formula under transpose-conjugation symmetry:
`k = 2 * finrank (ker A ∩ ker B)`. -/
theorem CSSCode.numLogical_ofCommuting_of_submatrix {A B : Matrix ι ι F2} (hAB : A * B = B * A)
    (e : ι ≃ ι) (hA : Aᵀ = A.submatrix e e) (hB : Bᵀ = B.submatrix e e) :
    (CSSCode.ofCommuting A B hAB).toStabCode.numLogical =
      2 * Module.finrank F2 ↥(LinearCode.ofCheck A ⊓ LinearCode.ofCheck B) := by
  rw [CSSCode.numLogical_ofCommuting, finrank_ofCheck_transpose_inf_eq_of_submatrix e hA hB,
    two_mul]

/-- Under an involutive symmetry `e` conjugating `A` to `Aᵀ` and `B` to `Bᵀ`, the `X`-distance
and `Z`-distance predicates coincide. -/
theorem CSSCode.xDistGE_iff_zDistGE_ofCommuting_of_submatrix {A B : Matrix ι ι F2}
    (hAB : A * B = B * A) (e : ι ≃ ι) (he : ∀ i, e (e i) = i)
    (hA : Aᵀ = A.submatrix e e) (hB : Bᵀ = B.submatrix e e) (d : ℕ) :
    (CSSCode.ofCommuting A B hAB).XDistGE d ↔ (CSSCode.ofCommuting A B hAB).ZDistGE d := by
  let σ := twoBlockSwapEquiv e
  have hσ_inv : ∀ q, σ (σ q) = q := by
    rintro (i | i) <;> simp [σ, he]
  have hHZ : twoBlockMatrixHZ A B = (twoBlockMatrixHX A B).submatrix e σ :=
    twoBlockMatrixHZ_eq_submatrix_twoBlockMatrixHX e hA hB
  have hHX : twoBlockMatrixHX A B = (twoBlockMatrixHZ A B).submatrix e σ :=
    twoBlockMatrixHX_eq_submatrix_twoBlockMatrixHZ e he hA hB
  have hmulX : ∀ x : ι ⊕ ι → F2,
      twoBlockMatrixHZ A B *ᵥ x = 0 ↔ twoBlockMatrixHX A B *ᵥ (x ∘ σ) = 0 := by
    intro x
    have hcomp : ∀ i, (twoBlockMatrixHZ A B *ᵥ x) i =
        (twoBlockMatrixHX A B *ᵥ (x ∘ σ)) (e i) := by
      intro i
      simp only [Matrix.mulVec, dotProduct, hHZ, Matrix.submatrix_apply]
      exact Fintype.sum_equiv σ _ _ fun q => by simp [hσ_inv]
    constructor
    · intro hx
      funext i
      have h1 := hcomp (e i)
      rw [he] at h1
      exact h1.symm.trans (congrFun hx (e i))
    · intro hx
      funext i
      exact (hcomp i).trans (congrFun hx (e i))
  have hgenX : ∀ x : ι ⊕ ι → F2,
      x ∈ LinearCode.ofGenerator (twoBlockMatrixHX A B) ↔
        x ∘ σ ∈ LinearCode.ofGenerator (twoBlockMatrixHZ A B) := by
    intro x
    simp only [LinearCode.mem_ofGenerator]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c ∘ e, ?_⟩
      funext q
      have h := congrFun hc (σ q)
      simp only [Matrix.vecMul, dotProduct, hHZ, Matrix.submatrix_apply, Function.comp_apply] at h ⊢
      rw [← h]
      exact Fintype.sum_equiv e (fun i => c (e i) * twoBlockMatrixHX A B (e i) (σ q))
        (fun i => c i * twoBlockMatrixHX A B i (σ q)) (fun _ => rfl)
    · rintro ⟨c, hc⟩
      refine ⟨c ∘ e, ?_⟩
      funext q
      have h := congrFun hc (σ q)
      simp only [Matrix.vecMul, dotProduct, hHX, Matrix.submatrix_apply, Function.comp_apply,
        hσ_inv] at h ⊢
      rw [← h]
      exact Fintype.sum_equiv e (fun i => c (e i) * twoBlockMatrixHZ A B (e i) (σ q))
        (fun i => c i * twoBlockMatrixHZ A B i (σ q)) (fun _ => rfl)
  simp only [CSSCode.ofCommuting, CSSCode.xDistGE_ofCheck_iff, CSSCode.zDistGE_ofCheck_iff]
  constructor
  · intro h z hz hw
    have hz' : twoBlockMatrixHZ A B *ᵥ (z ∘ σ) = 0 :=
      (hmulX (z ∘ σ)).2 (by
        have hcomp : (z ∘ σ) ∘ σ = z := funext fun q => by simp [hσ_inv]
        rwa [hcomp])
    have hw' : hammingNorm (z ∘ σ) < d := by rwa [hammingNorm_comp_equiv]
    have hmem := (hgenX (z ∘ σ)).1 (h (z ∘ σ) hz' hw')
    have hcomp : (z ∘ σ) ∘ σ = z := funext fun q => by simp [hσ_inv]
    rwa [hcomp] at hmem
  · intro h x hx hw
    have hw' : hammingNorm (x ∘ σ) < d := by rwa [hammingNorm_comp_equiv]
    exact (hgenX x).2 (h (x ∘ σ) ((hmulX x).1 hx) hw')

/-- Under an involutive symmetry `e` conjugating `A` to `Aᵀ` and `B` to `Bᵀ`, the `X`-distance
and `Z`-distance are equal. -/
theorem CSSCode.xDistance_eq_zDistance_ofCommuting_of_submatrix {A B : Matrix ι ι F2}
    (hAB : A * B = B * A) (e : ι ≃ ι) (he : ∀ i, e (e i) = i)
    (hA : Aᵀ = A.submatrix e e) (hB : Bᵀ = B.submatrix e e) :
    (CSSCode.ofCommuting A B hAB).xDistance = (CSSCode.ofCommuting A B hAB).zDistance := by
  refine enat_eq_of_forall_natCast_le_iff fun d => ?_
  rw [CSSCode.le_xDistance_iff, CSSCode.le_zDistance_iff]
  exact CSSCode.xDistGE_iff_zDistGE_ofCommuting_of_submatrix hAB e he hA hB d

/-- Under an involutive symmetry `e` conjugating `A` to `Aᵀ` and `B` to `Bᵀ`, the stabilizer
distance equals the `X`-distance. -/
theorem CSSCode.distance_ofCommuting_of_submatrix {A B : Matrix ι ι F2}
    (hAB : A * B = B * A) (e : ι ≃ ι) (he : ∀ i, e (e i) = i)
    (hA : Aᵀ = A.submatrix e e) (hB : Bᵀ = B.submatrix e e) :
    (CSSCode.ofCommuting A B hAB).toStabCode.distance =
      (CSSCode.ofCommuting A B hAB).xDistance := by
  rw [CSSCode.distance_toStabCode,
    ← CSSCode.xDistance_eq_zDistance_ofCommuting_of_submatrix hAB e he hA hB, min_self]

/-- Exact Hamming weight of row `i` of `twoBlockMatrixHX A B`. -/
theorem hammingNorm_row_twoBlockMatrixHX (A B : Matrix ι ι F2) (i : ι) :
    hammingNorm ((twoBlockMatrixHX A B).row i) =
      hammingNorm (A.row i) + hammingNorm (B.row i) := by
  have hrow : (twoBlockMatrixHX A B).row i = Sum.elim (A.row i) (B.row i) := by
    funext p
    cases p <;> rfl
  rw [hrow, hammingNorm_sum_elim]

/-- Exact Hamming weight of row `i` of `twoBlockMatrixHZ A B`. -/
theorem hammingNorm_row_twoBlockMatrixHZ (A B : Matrix ι ι F2) (i : ι) :
    hammingNorm ((twoBlockMatrixHZ A B).row i) =
      hammingNorm (B.col i) + hammingNorm (A.col i) := by
  have hrow : (twoBlockMatrixHZ A B).row i = Sum.elim (B.col i) (A.col i) := by
    funext p
    cases p <;> rfl
  rw [hrow, hammingNorm_sum_elim]

/-- Exact Hamming weight of a left-block column of `twoBlockMatrixHX A B`. -/
theorem hammingNorm_col_twoBlockMatrixHX_inl (A B : Matrix ι ι F2) (j : ι) :
    hammingNorm ((twoBlockMatrixHX A B).col (Sum.inl j)) = hammingNorm (A.col j) :=
  rfl

/-- Exact Hamming weight of a right-block column of `twoBlockMatrixHX A B`. -/
theorem hammingNorm_col_twoBlockMatrixHX_inr (A B : Matrix ι ι F2) (j : ι) :
    hammingNorm ((twoBlockMatrixHX A B).col (Sum.inr j)) = hammingNorm (B.col j) :=
  rfl

/-- Exact Hamming weight of a left-block column of `twoBlockMatrixHZ A B`. -/
theorem hammingNorm_col_twoBlockMatrixHZ_inl (A B : Matrix ι ι F2) (j : ι) :
    hammingNorm ((twoBlockMatrixHZ A B).col (Sum.inl j)) = hammingNorm (B.row j) :=
  rfl

/-- Exact Hamming weight of a right-block column of `twoBlockMatrixHZ A B`. -/
theorem hammingNorm_col_twoBlockMatrixHZ_inr (A B : Matrix ι ι F2) (j : ι) :
    hammingNorm ((twoBlockMatrixHZ A B).col (Sum.inr j)) = hammingNorm (A.row j) :=
  rfl

end CommutingTwoBlock

/-! ### Two-block group algebra (2BGA) codes over any finite group `G` -/

section GroupAlgebra

variable {G : Type*} [Group G]

/-- Binary group-algebra convolution `(a * b)(g) = ∑ x, a x * b (x⁻¹ * g)` in `F2[G]`. -/
def groupConv [Fintype G] (a b : G → F2) : G → F2 :=
  fun g => ∑ x : G, a x * b (x⁻¹ * g)

/-- The left-regular matrix of `a ∈ F2[G]`: `(leftRegMatrix a) g h = a (g * h⁻¹)`. -/
def leftRegMatrix (a : G → F2) : Matrix G G F2 :=
  Matrix.of fun g h => a (g * h⁻¹)

/-- The right-regular matrix of `b ∈ F2[G]`: `(rightRegMatrix b) g h = b (g⁻¹ * h)`. -/
def rightRegMatrix (b : G → F2) : Matrix G G F2 :=
  Matrix.of fun g h => b (g⁻¹ * h)

@[simp] theorem leftRegMatrix_apply (a : G → F2) (g h : G) :
    leftRegMatrix a g h = a (g * h⁻¹) :=
  rfl

@[simp] theorem rightRegMatrix_apply (b : G → F2) (g h : G) :
    rightRegMatrix b g h = b (g⁻¹ * h) :=
  rfl

/-- The transpose of `leftRegMatrix a` is `leftRegMatrix (fun g => a g⁻¹)`. -/
theorem leftRegMatrix_transpose (a : G → F2) :
    (leftRegMatrix a)ᵀ = leftRegMatrix (fun g => a g⁻¹) := by
  ext g h
  simp [_root_.mul_inv_rev]

/-- The transpose of `rightRegMatrix b` is `rightRegMatrix (fun g => b g⁻¹)`. -/
theorem rightRegMatrix_transpose (b : G → F2) :
    (rightRegMatrix b)ᵀ = rightRegMatrix (fun g => b g⁻¹) := by
  ext g h
  simp [_root_.mul_inv_rev]

variable [Fintype G]

/-- `leftRegMatrix` is a multiplicative homomorphism with respect to group-algebra convolution. -/
theorem leftRegMatrix_mul (a b : G → F2) :
    leftRegMatrix a * leftRegMatrix b = leftRegMatrix (groupConv a b) := by
  ext g k
  simp only [Matrix.mul_apply, leftRegMatrix_apply, groupConv]
  let e : G ≃ G := (Equiv.inv G).trans (Equiv.mulLeft g)
  refine Fintype.sum_equiv e (fun h => a (g * h⁻¹) * b (h * k⁻¹))
    (fun x => a x * b (x⁻¹ * (g * k⁻¹))) fun h => ?_
  simp [e, mul_assoc]

/-- `rightRegMatrix` is a multiplicative homomorphism with respect to group-algebra convolution. -/
theorem rightRegMatrix_mul (a b : G → F2) :
    rightRegMatrix a * rightRegMatrix b = rightRegMatrix (groupConv a b) := by
  ext g k
  simp only [Matrix.mul_apply, rightRegMatrix_apply, groupConv]
  refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) (fun h => a (g⁻¹ * h) * b (h⁻¹ * k))
    (fun x => a x * b (x⁻¹ * (g⁻¹ * k))) fun h => ?_
  simp [mul_assoc]

/-- Left-regular and right-regular matrices commute over EVERY finite group `G` (even non-abelian),
via the bijection `h ↦ g * h⁻¹ * k` (Lin–Pryadko, 2023). -/
theorem leftRegMatrix_mul_rightRegMatrix (a b : G → F2) :
    leftRegMatrix a * rightRegMatrix b = rightRegMatrix b * leftRegMatrix a := by
  ext g k
  simp only [Matrix.mul_apply, leftRegMatrix_apply, rightRegMatrix_apply]
  let e : G ≃ G :=
    { toFun := fun h => g * h⁻¹ * k
      invFun := fun u => k * u⁻¹ * g
      left_inv := fun h => by group
      right_inv := fun u => by group }
  refine Fintype.sum_equiv e (fun h => a (g * h⁻¹) * b (h⁻¹ * k))
    (fun u => b (g⁻¹ * u) * a (u * k⁻¹)) fun h => ?_
  have h1 : g⁻¹ * (g * h⁻¹ * k) = h⁻¹ * k := by group
  have h2 : g * h⁻¹ * k * k⁻¹ = g * h⁻¹ := by group
  dsimp only [e, Equiv.coe_fn_mk]
  rw [h1, h2, mul_comm]

/-- The `X`-check matrix `[ leftRegMatrix a | rightRegMatrix b ]` of a 2BGA CSS code. -/
def twoBlockHX (a b : G → F2) : Matrix G (G ⊕ G) F2 :=
  twoBlockMatrixHX (leftRegMatrix a) (rightRegMatrix b)

/-- The `Z`-check matrix `[ (rightRegMatrix b)ᵀ | (leftRegMatrix a)ᵀ ]` of a 2BGA CSS code. -/
def twoBlockHZ (a b : G → F2) : Matrix G (G ⊕ G) F2 :=
  twoBlockMatrixHZ (leftRegMatrix a) (rightRegMatrix b)

/-- Unconditional CSS orthogonality `twoBlockHX a b * (twoBlockHZ a b)ᵀ = 0` for all `a, b : G → F2`
on any finite group `G` (Lin–Pryadko, 2023). -/
theorem twoBlockHX_mul_twoBlockHZ_transpose (a b : G → F2) :
    twoBlockHX a b * (twoBlockHZ a b)ᵀ = 0 :=
  twoBlockMatrixHX_mul_twoBlockMatrixHZ_transpose (leftRegMatrix_mul_rightRegMatrix a b)

/-- The Lin–Pryadko two-block group algebra (2BGA) CSS code over an arbitrary finite group `G`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/2bga> -/
def CSSCode.twoBlockGroupAlgebra (a b : G → F2) : CSSCode (G ⊕ G) :=
  CSSCode.ofCommuting (leftRegMatrix a) (rightRegMatrix b)
    (leftRegMatrix_mul_rightRegMatrix a b)

/-- A 2BGA code over a finite group `G` has `2 * |G|` physical qubits. -/
theorem card_twoBlockGroupAlgebra (G : Type*) [Fintype G] :
    Fintype.card (G ⊕ G) = 2 * Fintype.card G := by
  rw [Fintype.card_sum, two_mul]

/-- General (possibly non-abelian) logical-qubit count of a 2BGA code:
`k = finrank (ker L_a ∩ ker R_b) + finrank (ker L_aᵀ ∩ ker R_bᵀ)`. -/
theorem CSSCode.numLogical_twoBlockGroupAlgebra (a b : G → F2) :
    (CSSCode.twoBlockGroupAlgebra a b).toStabCode.numLogical =
      Module.finrank F2 ↥(LinearCode.ofCheck (leftRegMatrix a) ⊓
        LinearCode.ofCheck (rightRegMatrix b)) +
      Module.finrank F2 ↥(LinearCode.ofCheck (leftRegMatrix a)ᵀ ⊓
        LinearCode.ofCheck (rightRegMatrix b)ᵀ) :=
  CSSCode.numLogical_ofCommuting (leftRegMatrix a) (rightRegMatrix b)
    (leftRegMatrix_mul_rightRegMatrix a b)

/-! #### Exact LDPC row and column weights for 2BGA codes -/

/-- Every row of `leftRegMatrix a` has exact Hamming weight `hammingNorm a`. -/
theorem hammingNorm_row_leftRegMatrix (a : G → F2) (g : G) :
    hammingNorm ((leftRegMatrix a).row g) = hammingNorm a := by
  have h : (leftRegMatrix a).row g = a ∘ ((Equiv.inv G).trans (Equiv.mulLeft g)) := rfl
  rw [h, hammingNorm_comp_equiv]

/-- Every column of `leftRegMatrix a` has exact Hamming weight `hammingNorm a`. -/
theorem hammingNorm_col_leftRegMatrix (a : G → F2) (h : G) :
    hammingNorm ((leftRegMatrix a).col h) = hammingNorm a := by
  have hc : (leftRegMatrix a).col h = a ∘ Equiv.mulRight h⁻¹ := rfl
  rw [hc, hammingNorm_comp_equiv]

/-- Every row of `rightRegMatrix b` has exact Hamming weight `hammingNorm b`. -/
theorem hammingNorm_row_rightRegMatrix (b : G → F2) (g : G) :
    hammingNorm ((rightRegMatrix b).row g) = hammingNorm b := by
  have hr : (rightRegMatrix b).row g = b ∘ Equiv.mulLeft g⁻¹ := rfl
  rw [hr, hammingNorm_comp_equiv]

/-- Every column of `rightRegMatrix b` has exact Hamming weight `hammingNorm b`. -/
theorem hammingNorm_col_rightRegMatrix (b : G → F2) (h : G) :
    hammingNorm ((rightRegMatrix b).col h) = hammingNorm b := by
  have hc : (rightRegMatrix b).col h = b ∘ ((Equiv.inv G).trans (Equiv.mulRight h)) := rfl
  rw [hc, hammingNorm_comp_equiv]

/-- Every `X`-check (row of `twoBlockHX a b`) has exact weight `hammingNorm a + hammingNorm b`. -/
theorem hammingNorm_row_twoBlockHX (a b : G → F2) (g : G) :
    hammingNorm ((twoBlockHX a b).row g) = hammingNorm a + hammingNorm b := by
  rw [twoBlockHX, hammingNorm_row_twoBlockMatrixHX, hammingNorm_row_leftRegMatrix,
    hammingNorm_row_rightRegMatrix]

/-- Every `Z`-check (row of `twoBlockHZ a b`) has exact weight `hammingNorm a + hammingNorm b`. -/
theorem hammingNorm_row_twoBlockHZ (a b : G → F2) (g : G) :
    hammingNorm ((twoBlockHZ a b).row g) = hammingNorm a + hammingNorm b := by
  rw [twoBlockHZ, hammingNorm_row_twoBlockMatrixHZ, hammingNorm_col_rightRegMatrix,
    hammingNorm_col_leftRegMatrix, add_comm]

/-- Every left-block qubit participates in exactly `hammingNorm a` `X`-checks. -/
theorem hammingNorm_col_twoBlockHX_inl (a b : G → F2) (h : G) :
    hammingNorm ((twoBlockHX a b).col (Sum.inl h)) = hammingNorm a :=
  hammingNorm_col_leftRegMatrix a h

/-- Every right-block qubit participates in exactly `hammingNorm b` `X`-checks. -/
theorem hammingNorm_col_twoBlockHX_inr (a b : G → F2) (h : G) :
    hammingNorm ((twoBlockHX a b).col (Sum.inr h)) = hammingNorm b :=
  hammingNorm_col_rightRegMatrix b h

/-- Every left-block qubit participates in exactly `hammingNorm b` `Z`-checks. -/
theorem hammingNorm_col_twoBlockHZ_inl (a b : G → F2) (h : G) :
    hammingNorm ((twoBlockHZ a b).col (Sum.inl h)) = hammingNorm b :=
  hammingNorm_row_rightRegMatrix b h

/-- Every right-block qubit participates in exactly `hammingNorm a` `Z`-checks. -/
theorem hammingNorm_col_twoBlockHZ_inr (a b : G → F2) (h : G) :
    hammingNorm ((twoBlockHZ a b).col (Sum.inr h)) = hammingNorm a :=
  hammingNorm_row_leftRegMatrix a h

/-- Every physical qubit of a 2BGA code participates in exactly `hammingNorm a + hammingNorm b`
total checks (`X`-checks plus `Z`-checks). -/
theorem qubitCheckDegree_twoBlock (a b : G → F2) (q : G ⊕ G) :
    hammingNorm ((twoBlockHX a b).col q) + hammingNorm ((twoBlockHZ a b).col q) =
      hammingNorm a + hammingNorm b := by
  cases q with
  | inl h =>
    rw [hammingNorm_col_twoBlockHX_inl, hammingNorm_col_twoBlockHZ_inl]
  | inr h =>
    rw [hammingNorm_col_twoBlockHX_inr, hammingNorm_col_twoBlockHZ_inr, add_comm]

end GroupAlgebra

/-! ### Abelian 2BGA codes and Bravyi et al. Lemma 1 (multiplicative form) -/

section CommGroupAlgebra

variable {G : Type*} [CommGroup G]

/-- Over a commutative group, inversion conjugates `leftRegMatrix a` to its transpose. -/
theorem leftRegMatrix_transpose_eq_submatrix_inv (a : G → F2) :
    (leftRegMatrix a)ᵀ = (leftRegMatrix a).submatrix (Equiv.inv G) (Equiv.inv G) := by
  ext g h
  simp [mul_comm]

/-- Over a commutative group, inversion conjugates `rightRegMatrix b` to its transpose. -/
theorem rightRegMatrix_transpose_eq_submatrix_inv (b : G → F2) :
    (rightRegMatrix b)ᵀ = (rightRegMatrix b).submatrix (Equiv.inv G) (Equiv.inv G) := by
  ext g h
  simp [mul_comm]

variable [Fintype G]

omit [Fintype G] in
/-- Over a finite abelian group, `twoBlockHZ a b` and `twoBlockHX a b` have equal rank. -/
theorem rank_twoBlockHZ_eq_rank_twoBlockHX_comm [Finite G] (a b : G → F2) :
    (twoBlockHZ a b).rank = (twoBlockHX a b).rank :=
  rank_twoBlockMatrixHZ_eq_rank_twoBlockMatrixHX_of_submatrix (Equiv.inv G)
    (leftRegMatrix_transpose_eq_submatrix_inv a) (rightRegMatrix_transpose_eq_submatrix_inv b)

/-- **Bravyi et al. Lemma 1 (multiplicative abelian 2BGA form):**
for any finite abelian group `G`, the number of logical qubits of `CSSCode.twoBlockGroupAlgebra a b`
is `2 * finrank F2 (ofCheck (leftRegMatrix a) ⊓ ofCheck (rightRegMatrix b))`. -/
theorem CSSCode.numLogical_twoBlockGroupAlgebra_comm (a b : G → F2) :
    (CSSCode.twoBlockGroupAlgebra a b).toStabCode.numLogical =
      2 * Module.finrank F2 ↥(LinearCode.ofCheck (leftRegMatrix a) ⊓
        LinearCode.ofCheck (rightRegMatrix b)) :=
  CSSCode.numLogical_ofCommuting_of_submatrix (leftRegMatrix_mul_rightRegMatrix a b)
    (Equiv.inv G) (leftRegMatrix_transpose_eq_submatrix_inv a)
    (rightRegMatrix_transpose_eq_submatrix_inv b)

/-- Over a finite abelian group, `X`-distance and `Z`-distance of a 2BGA code coincide. -/
theorem CSSCode.xDistance_eq_zDistance_twoBlockGroupAlgebra_comm (a b : G → F2) :
    (CSSCode.twoBlockGroupAlgebra a b).xDistance =
      (CSSCode.twoBlockGroupAlgebra a b).zDistance :=
  CSSCode.xDistance_eq_zDistance_ofCommuting_of_submatrix (leftRegMatrix_mul_rightRegMatrix a b)
    (Equiv.inv G) (fun g => inv_inv g) (leftRegMatrix_transpose_eq_submatrix_inv a)
    (rightRegMatrix_transpose_eq_submatrix_inv b)

/-- Over a finite abelian group, the stabilizer distance of a 2BGA code equals its `X`-distance. -/
theorem CSSCode.distance_twoBlockGroupAlgebra_comm (a b : G → F2) :
    (CSSCode.twoBlockGroupAlgebra a b).toStabCode.distance =
      (CSSCode.twoBlockGroupAlgebra a b).xDistance :=
  CSSCode.distance_ofCommuting_of_submatrix (leftRegMatrix_mul_rightRegMatrix a b)
    (Equiv.inv G) (fun g => inv_inv g) (leftRegMatrix_transpose_eq_submatrix_inv a)
    (rightRegMatrix_transpose_eq_submatrix_inv b)

end CommGroupAlgebra

/-! ### Additive abelian two-block circulant codes (`AddCommGroup G`) -/

section AdditiveAbelian

variable {G : Type*} [AddCommGroup G]

/-- The group-circulant matrix of `a : G → F2` on an additive abelian group `G`:
`circMatrix a g h = a (g - h)`. -/
def circMatrix (a : G → F2) : Matrix G G F2 :=
  Matrix.of fun g h => a (g - h)

@[simp] theorem circMatrix_apply (a : G → F2) (g h : G) :
    circMatrix a g h = a (g - h) :=
  rfl

/-- The transpose of `circMatrix a` is `circMatrix (fun g => a (-g))`. -/
theorem circMatrix_transpose (a : G → F2) :
    (circMatrix a)ᵀ = circMatrix (fun g => a (-g)) := by
  ext g h
  simp [neg_sub]

/-- Negation conjugates `circMatrix a` to its transpose. -/
theorem circMatrix_transpose_eq_submatrix_neg (a : G → F2) :
    (circMatrix a)ᵀ = (circMatrix a).submatrix (Equiv.neg G) (Equiv.neg G) := by
  ext g h
  simp [sub_eq_add_neg, add_comm]

/-- Identification of `circMatrix a` with `leftRegMatrix` on `Multiplicative G`. -/
theorem circMatrix_eq_leftRegMatrix_multiplicative (a : G → F2) (g h : Multiplicative G) :
    circMatrix a (Multiplicative.toAdd g) (Multiplicative.toAdd h) =
      leftRegMatrix (a ∘ Multiplicative.toAdd) g h := by
  simp [circMatrix, leftRegMatrix, sub_eq_add_neg]

/-- Identification of `circMatrix b` with `rightRegMatrix` (with negated symbol) on
`Multiplicative G`. -/
theorem circMatrix_eq_rightRegMatrix_multiplicative (b : G → F2) (g h : Multiplicative G) :
    circMatrix b (Multiplicative.toAdd g) (Multiplicative.toAdd h) =
      rightRegMatrix (fun x => b (-(Multiplicative.toAdd x))) g h := by
  simp [circMatrix, rightRegMatrix, sub_eq_add_neg, add_comm]

variable [Fintype G]

/-- Any two group-circulant matrices on a finite additive abelian group commute. -/
theorem circMatrix_mul_comm (a b : G → F2) :
    circMatrix a * circMatrix b = circMatrix b * circMatrix a := by
  ext g k
  simp only [Matrix.mul_apply, circMatrix_apply]
  let e : G ≃ G :=
    { toFun := fun h => g - h + k
      invFun := fun u => g - u + k
      left_inv := fun h => by
        dsimp only
        rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_add, neg_neg]
        abel
      right_inv := fun u => by
        dsimp only
        rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_add, neg_neg]
        abel }
  refine Fintype.sum_equiv e (fun h => a (g - h) * b (h - k))
    (fun u => b (g - u) * a (u - k)) fun h => ?_
  have h1 : g - (g - h + k) = h - k := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_add, neg_neg, sub_eq_add_neg]
    abel
  have h2 : g - h + k - k = g - h := by abel
  dsimp only [e, Equiv.coe_fn_mk]
  rw [h1, h2, mul_comm]

/-- Every row of `circMatrix a` has exact Hamming weight `hammingNorm a`. -/
theorem hammingNorm_row_circMatrix (a : G → F2) (g : G) :
    hammingNorm ((circMatrix a).row g) = hammingNorm a := by
  have hr : (circMatrix a).row g = a ∘ Equiv.subLeft g := rfl
  rw [hr, hammingNorm_comp_equiv]

/-- Every column of `circMatrix a` has exact Hamming weight `hammingNorm a`. -/
theorem hammingNorm_col_circMatrix (a : G → F2) (h : G) :
    hammingNorm ((circMatrix a).col h) = hammingNorm a := by
  have hc : (circMatrix a).col h = a ∘ Equiv.subRight h := rfl
  rw [hc, hammingNorm_comp_equiv]

/-- The `X`-check matrix `[ circMatrix a | circMatrix b ]` of an additive abelian two-block code. -/
def circTwoBlockHX (a b : G → F2) : Matrix G (G ⊕ G) F2 :=
  twoBlockMatrixHX (circMatrix a) (circMatrix b)

/-- The `Z`-check matrix `[ (circMatrix b)ᵀ | (circMatrix a)ᵀ ]` of an additive abelian two-block
code. -/
def circTwoBlockHZ (a b : G → F2) : Matrix G (G ⊕ G) F2 :=
  twoBlockMatrixHZ (circMatrix a) (circMatrix b)

/-- Unconditional CSS orthogonality for additive abelian two-block circulant codes. -/
theorem circTwoBlockHX_mul_circTwoBlockHZ_transpose (a b : G → F2) :
    circTwoBlockHX a b * (circTwoBlockHZ a b)ᵀ = 0 :=
  twoBlockMatrixHX_mul_twoBlockMatrixHZ_transpose (circMatrix_mul_comm a b)

/-- The additive abelian two-block circulant CSS code on `G ⊕ G`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/abelian_2bga> -/
def CSSCode.abelianTwoBlock (a b : G → F2) : CSSCode (G ⊕ G) :=
  CSSCode.ofCommuting (circMatrix a) (circMatrix b) (circMatrix_mul_comm a b)

/-- **Bravyi et al. Lemma 1 (additive abelian form):**
`(CSSCode.abelianTwoBlock a b).toStabCode.numLogical =
2 * finrank F2 (ofCheck (circMatrix a) ⊓ ofCheck (circMatrix b))`. -/
theorem CSSCode.numLogical_abelianTwoBlock (a b : G → F2) :
    (CSSCode.abelianTwoBlock a b).toStabCode.numLogical =
      2 * Module.finrank F2 ↥(LinearCode.ofCheck (circMatrix a) ⊓
        LinearCode.ofCheck (circMatrix b)) :=
  CSSCode.numLogical_ofCommuting_of_submatrix (circMatrix_mul_comm a b) (Equiv.neg G)
    (circMatrix_transpose_eq_submatrix_neg a) (circMatrix_transpose_eq_submatrix_neg b)

/-- The `X`-distance and `Z`-distance of an additive abelian two-block code are equal. -/
theorem CSSCode.xDistance_eq_zDistance_abelianTwoBlock (a b : G → F2) :
    (CSSCode.abelianTwoBlock a b).xDistance = (CSSCode.abelianTwoBlock a b).zDistance :=
  CSSCode.xDistance_eq_zDistance_ofCommuting_of_submatrix (circMatrix_mul_comm a b) (Equiv.neg G)
    (fun g => neg_neg g) (circMatrix_transpose_eq_submatrix_neg a)
    (circMatrix_transpose_eq_submatrix_neg b)

/-- The stabilizer distance of an additive abelian two-block code equals its `X`-distance. -/
theorem CSSCode.distance_abelianTwoBlock (a b : G → F2) :
    (CSSCode.abelianTwoBlock a b).toStabCode.distance =
      (CSSCode.abelianTwoBlock a b).xDistance :=
  CSSCode.distance_ofCommuting_of_submatrix (circMatrix_mul_comm a b) (Equiv.neg G)
    (fun g => neg_neg g) (circMatrix_transpose_eq_submatrix_neg a)
    (circMatrix_transpose_eq_submatrix_neg b)

/-- Every `X`-check of `abelianTwoBlock a b` has weight `hammingNorm a + hammingNorm b`. -/
theorem hammingNorm_row_circTwoBlockHX (a b : G → F2) (g : G) :
    hammingNorm ((circTwoBlockHX a b).row g) = hammingNorm a + hammingNorm b := by
  rw [circTwoBlockHX, hammingNorm_row_twoBlockMatrixHX, hammingNorm_row_circMatrix,
    hammingNorm_row_circMatrix]

/-- Every `Z`-check of `abelianTwoBlock a b` has weight `hammingNorm a + hammingNorm b`. -/
theorem hammingNorm_row_circTwoBlockHZ (a b : G → F2) (g : G) :
    hammingNorm ((circTwoBlockHZ a b).row g) = hammingNorm a + hammingNorm b := by
  rw [circTwoBlockHZ, hammingNorm_row_twoBlockMatrixHZ, hammingNorm_col_circMatrix,
    hammingNorm_col_circMatrix, add_comm]

/-- Every qubit of `abelianTwoBlock a b` participates in `hammingNorm a + hammingNorm b` checks. -/
theorem qubitCheckDegree_circTwoBlock (a b : G → F2) (q : G ⊕ G) :
    hammingNorm ((circTwoBlockHX a b).col q) + hammingNorm ((circTwoBlockHZ a b).col q) =
      hammingNorm a + hammingNorm b := by
  cases q with
  | inl h =>
    rw [circTwoBlockHX, circTwoBlockHZ, hammingNorm_col_twoBlockMatrixHX_inl,
      hammingNorm_col_twoBlockMatrixHZ_inl, hammingNorm_col_circMatrix, hammingNorm_row_circMatrix]
  | inr h =>
    rw [circTwoBlockHX, circTwoBlockHZ, hammingNorm_col_twoBlockMatrixHX_inr,
      hammingNorm_col_twoBlockMatrixHZ_inr, hammingNorm_col_circMatrix, hammingNorm_row_circMatrix,
      add_comm]

end AdditiveAbelian

/-! ### Bivariate bicycle (BB) qLDPC codes (Bravyi et al., Nature 2024) -/

section BivariateBicycle

/-- Indicator function `G → F2` of a finite support set `S : Finset G`. -/
def finsetIndicator {G : Type*} [DecidableEq G] (S : Finset G) : G → F2 :=
  fun g => if g ∈ S then 1 else 0

@[simp] theorem finsetIndicator_apply {G : Type*} [DecidableEq G] (S : Finset G) (g : G) :
    finsetIndicator S g = if g ∈ S then 1 else 0 :=
  rfl

/-- The Hamming weight of `finsetIndicator S` is the cardinality `#S`. -/
theorem hammingNorm_finsetIndicator {G : Type*} [Fintype G] [DecidableEq G] (S : Finset G) :
    hammingNorm (finsetIndicator S) = #S := by
  rw [hammingNorm]
  congr 1
  ext g
  by_cases hg : g ∈ S <;> simp [hg]

/-- The binary bivariate polynomial in `F2[ZMod ℓ × ZMod m]` with monomial support `S`. -/
def bbPoly (ℓ m : ℕ) [NeZero ℓ] [NeZero m] (S : Finset (ZMod ℓ × ZMod m)) :
    ZMod ℓ × ZMod m → F2 :=
  finsetIndicator S

/-- The `X`-check matrix of the bivariate bicycle code on `ZMod ℓ × ZMod m` defined by
monomial supports `A` and `B`. -/
def bbHX (ℓ m : ℕ) [NeZero ℓ] [NeZero m] (A B : Finset (ZMod ℓ × ZMod m)) :
    Matrix (ZMod ℓ × ZMod m) ((ZMod ℓ × ZMod m) ⊕ (ZMod ℓ × ZMod m)) F2 :=
  circTwoBlockHX (bbPoly ℓ m A) (bbPoly ℓ m B)

/-- The `Z`-check matrix of the bivariate bicycle code on `ZMod ℓ × ZMod m` defined by
monomial supports `A` and `B`. -/
def bbHZ (ℓ m : ℕ) [NeZero ℓ] [NeZero m] (A B : Finset (ZMod ℓ × ZMod m)) :
    Matrix (ZMod ℓ × ZMod m) ((ZMod ℓ × ZMod m) ⊕ (ZMod ℓ × ZMod m)) F2 :=
  circTwoBlockHZ (bbPoly ℓ m A) (bbPoly ℓ m B)

/-- Unconditional CSS orthogonality for bivariate bicycle codes. -/
theorem bbHX_mul_bbHZ_transpose (ℓ m : ℕ) [NeZero ℓ] [NeZero m]
    (A B : Finset (ZMod ℓ × ZMod m)) :
    bbHX ℓ m A B * (bbHZ ℓ m A B)ᵀ = 0 :=
  circTwoBlockHX_mul_circTwoBlockHZ_transpose (bbPoly ℓ m A) (bbPoly ℓ m B)

/-- The bivariate bicycle (BB) CSS code on `(ZMod ℓ × ZMod m) ⊕ (ZMod ℓ × ZMod m)` defined by
bivariate polynomials with supports `A` and `B` (Bravyi et al., Nature 627, 778–782, 2024).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/qcga> -/
def CSSCode.bivariateBicycle (ℓ m : ℕ) [NeZero ℓ] [NeZero m]
    (A B : Finset (ZMod ℓ × ZMod m)) :
    CSSCode ((ZMod ℓ × ZMod m) ⊕ (ZMod ℓ × ZMod m)) :=
  CSSCode.abelianTwoBlock (bbPoly ℓ m A) (bbPoly ℓ m B)

/-- A bivariate bicycle code on `ZMod ℓ × ZMod m` has `2 * ℓ * m` physical qubits. -/
theorem card_bivariateBicycle (ℓ m : ℕ) [NeZero ℓ] [NeZero m] :
    Fintype.card ((ZMod ℓ × ZMod m) ⊕ (ZMod ℓ × ZMod m)) = 2 * ℓ * m := by
  rw [Fintype.card_sum, Fintype.card_prod, ZMod.card, ZMod.card]
  ring

/-- **Bravyi et al. Lemma 1 (bivariate bicycle codes):**
the number of logical qubits of `CSSCode.bivariateBicycle ℓ m A B` is
`2 * finrank F2 (ofCheck (circMatrix (bbPoly ℓ m A)) ⊓ ofCheck (circMatrix (bbPoly ℓ m B)))`. -/
theorem CSSCode.numLogical_bivariateBicycle (ℓ m : ℕ) [NeZero ℓ] [NeZero m]
    (A B : Finset (ZMod ℓ × ZMod m)) :
    (CSSCode.bivariateBicycle ℓ m A B).toStabCode.numLogical =
      2 * Module.finrank F2
        ↥(LinearCode.ofCheck (circMatrix (bbPoly ℓ m A)) ⊓
          LinearCode.ofCheck (circMatrix (bbPoly ℓ m B))) :=
  CSSCode.numLogical_abelianTwoBlock (bbPoly ℓ m A) (bbPoly ℓ m B)

/-- Every `X`-check of a bivariate bicycle code has exact weight `#A + #B`. -/
theorem hammingNorm_row_bbHX (ℓ m : ℕ) [NeZero ℓ] [NeZero m]
    (A B : Finset (ZMod ℓ × ZMod m)) (g : ZMod ℓ × ZMod m) :
    hammingNorm ((bbHX ℓ m A B).row g) = #A + #B := by
  rw [bbHX, hammingNorm_row_circTwoBlockHX, bbPoly, bbPoly, hammingNorm_finsetIndicator,
    hammingNorm_finsetIndicator]

/-- Every `Z`-check of a bivariate bicycle code has exact weight `#A + #B`. -/
theorem hammingNorm_row_bbHZ (ℓ m : ℕ) [NeZero ℓ] [NeZero m]
    (A B : Finset (ZMod ℓ × ZMod m)) (g : ZMod ℓ × ZMod m) :
    hammingNorm ((bbHZ ℓ m A B).row g) = #A + #B := by
  rw [bbHZ, hammingNorm_row_circTwoBlockHZ, bbPoly, bbPoly, hammingNorm_finsetIndicator,
    hammingNorm_finsetIndicator]

/-- Every left-block qubit of a bivariate bicycle code participates in `#A` `X`-checks. -/
theorem hammingNorm_col_bbHX_inl (ℓ m : ℕ) [NeZero ℓ] [NeZero m]
    (A B : Finset (ZMod ℓ × ZMod m)) (h : ZMod ℓ × ZMod m) :
    hammingNorm ((bbHX ℓ m A B).col (Sum.inl h)) = #A := by
  rw [bbHX, circTwoBlockHX, hammingNorm_col_twoBlockMatrixHX_inl, hammingNorm_col_circMatrix,
    bbPoly, hammingNorm_finsetIndicator]

/-- Every right-block qubit of a bivariate bicycle code participates in `#B` `X`-checks. -/
theorem hammingNorm_col_bbHX_inr (ℓ m : ℕ) [NeZero ℓ] [NeZero m]
    (A B : Finset (ZMod ℓ × ZMod m)) (h : ZMod ℓ × ZMod m) :
    hammingNorm ((bbHX ℓ m A B).col (Sum.inr h)) = #B := by
  rw [bbHX, circTwoBlockHX, hammingNorm_col_twoBlockMatrixHX_inr, hammingNorm_col_circMatrix,
    bbPoly, hammingNorm_finsetIndicator]

/-- Every left-block qubit of a bivariate bicycle code participates in `#B` `Z`-checks. -/
theorem hammingNorm_col_bbHZ_inl (ℓ m : ℕ) [NeZero ℓ] [NeZero m]
    (A B : Finset (ZMod ℓ × ZMod m)) (h : ZMod ℓ × ZMod m) :
    hammingNorm ((bbHZ ℓ m A B).col (Sum.inl h)) = #B := by
  rw [bbHZ, circTwoBlockHZ, hammingNorm_col_twoBlockMatrixHZ_inl, hammingNorm_row_circMatrix,
    bbPoly, hammingNorm_finsetIndicator]

/-- Every right-block qubit of a bivariate bicycle code participates in `#A` `Z`-checks. -/
theorem hammingNorm_col_bbHZ_inr (ℓ m : ℕ) [NeZero ℓ] [NeZero m]
    (A B : Finset (ZMod ℓ × ZMod m)) (h : ZMod ℓ × ZMod m) :
    hammingNorm ((bbHZ ℓ m A B).col (Sum.inr h)) = #A := by
  rw [bbHZ, circTwoBlockHZ, hammingNorm_col_twoBlockMatrixHZ_inr, hammingNorm_row_circMatrix,
    bbPoly, hammingNorm_finsetIndicator]

/-- Every physical qubit of a bivariate bicycle code participates in `#A + #B` total checks. -/
theorem qubitCheckDegree_bivariateBicycle (ℓ m : ℕ) [NeZero ℓ] [NeZero m]
    (A B : Finset (ZMod ℓ × ZMod m)) (q : (ZMod ℓ × ZMod m) ⊕ (ZMod ℓ × ZMod m)) :
    hammingNorm ((bbHX ℓ m A B).col q) + hammingNorm ((bbHZ ℓ m A B).col q) = #A + #B := by
  rw [bbHX, bbHZ, qubitCheckDegree_circTwoBlock, bbPoly, bbPoly, hammingNorm_finsetIndicator,
    hammingNorm_finsetIndicator]

/-- The `X`-distance and `Z`-distance of every bivariate bicycle code are equal. -/
theorem CSSCode.xDistance_eq_zDistance_bivariateBicycle (ℓ m : ℕ) [NeZero ℓ] [NeZero m]
    (A B : Finset (ZMod ℓ × ZMod m)) :
    (CSSCode.bivariateBicycle ℓ m A B).xDistance =
      (CSSCode.bivariateBicycle ℓ m A B).zDistance :=
  CSSCode.xDistance_eq_zDistance_abelianTwoBlock (bbPoly ℓ m A) (bbPoly ℓ m B)

/-- The stabilizer distance of every bivariate bicycle code equals its `X`-distance. -/
theorem CSSCode.distance_bivariateBicycle (ℓ m : ℕ) [NeZero ℓ] [NeZero m]
    (A B : Finset (ZMod ℓ × ZMod m)) :
    (CSSCode.bivariateBicycle ℓ m A B).toStabCode.distance =
      (CSSCode.bivariateBicycle ℓ m A B).xDistance :=
  CSSCode.distance_abelianTwoBlock (bbPoly ℓ m A) (bbPoly ℓ m B)

end BivariateBicycle

/-! ### Sparse bitmask certificates for 3-term abelian two-block codes -/

section SparseCertificates

private def boolToF2 (b : Bool) : F2 :=
  if b then 1 else 0

private theorem boolToF2_xor (a b : Bool) :
    boolToF2 (xor a b) = boolToF2 a + boolToF2 b := by
  cases a <;> cases b <;> decide

private theorem boolToF2_xor3 (a b c : Bool) :
    boolToF2 (xor (xor a b) c) = boolToF2 a + boolToF2 b + boolToF2 c := by
  rw [boolToF2_xor, boolToF2_xor]

/-- Action of a 3-term circulant matrix on a vector `v : G → F2`. -/
theorem circMatrix_triple_mulVec_apply {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {t₀ t₁ t₂ : G} (h01 : t₀ ≠ t₁) (h02 : t₀ ≠ t₂) (h12 : t₁ ≠ t₂) (v : G → F2) (g : G) :
    (circMatrix (finsetIndicator ({t₀, t₁, t₂} : Finset G)) *ᵥ v) g =
      v (g - t₀) + v (g - t₁) + v (g - t₂) := by
  simp only [Matrix.mulVec, dotProduct, circMatrix_apply, finsetIndicator_apply]
  have hsub : ∀ h : G, g - h ∈ ({t₀, t₁, t₂} : Finset G) ↔
      h ∈ ({g - t₀, g - t₁, g - t₂} : Finset G) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h0 | h1 | h2)
      · left; rw [← h0, sub_sub_cancel]
      · right; left; rw [← h1, sub_sub_cancel]
      · right; right; rw [← h2, sub_sub_cancel]
    · rintro (rfl | rfl | rfl) <;> simp
  have hsum : (∑ h : G, (if g - h ∈ ({t₀, t₁, t₂} : Finset G) then (1 : F2) else 0) * v h) =
      ∑ h ∈ ({g - t₀, g - t₁, g - t₂} : Finset G), v h := by
    rw [← Finset.sum_subset (Finset.subset_univ ({g - t₀, g - t₁, g - t₂} : Finset G))]
    · refine Finset.sum_congr rfl fun h hh => ?_
      simp [(hsub h).2 hh]
    · intro h _ hh
      have hn : g - h ∉ ({t₀, t₁, t₂} : Finset G) := fun hm => hh ((hsub h).1 hm)
      simp [hn]
  rw [hsum]
  have hd01 : g - t₀ ≠ g - t₁ := fun h => h01 (sub_right_injective h)
  have hd02 : g - t₀ ≠ g - t₂ := fun h => h02 (sub_right_injective h)
  have hd12 : g - t₁ ≠ g - t₂ := fun h => h12 (sub_right_injective h)
  rw [Finset.sum_insert (by simp [hd01, hd02]), Finset.sum_insert (by simp [hd12]),
    Finset.sum_singleton, add_assoc]

/-- Action of the transpose of a 3-term circulant matrix on a vector `v : G → F2`. -/
theorem circMatrix_triple_transpose_mulVec_apply {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {t₀ t₁ t₂ : G} (h01 : t₀ ≠ t₁) (h02 : t₀ ≠ t₂) (h12 : t₁ ≠ t₂)
    (v : G → F2) (g : G) :
    ((circMatrix (finsetIndicator ({t₀, t₁, t₂} : Finset G)))ᵀ *ᵥ v) g =
      v (g + t₀) + v (g + t₁) + v (g + t₂) := by
  have htr : (circMatrix (finsetIndicator ({t₀, t₁, t₂} : Finset G)))ᵀ =
      circMatrix (finsetIndicator ({-t₀, -t₁, -t₂} : Finset G)) := by
    rw [circMatrix_transpose]
    congr 1
    funext x
    simp only [finsetIndicator_apply, Finset.mem_insert, Finset.mem_singleton]
    have hiff : -x = t₀ ∨ -x = t₁ ∨ -x = t₂ ↔ x = -t₀ ∨ x = -t₁ ∨ x = -t₂ := by
      simp [neg_eq_iff_eq_neg]
    simp [hiff]
  rw [htr, circMatrix_triple_mulVec_apply (neg_injective.ne h01) (neg_injective.ne h02)
    (neg_injective.ne h12)]
  simp [sub_neg_eq_add]

/-- Soundness of a sparse bitmask certificate for `finrank F2 (ker A ∩ ker B) = k₀` on a
3-term abelian two-block code:
* `kMask` and `piv` certify `k₀` linearly independent vectors in `ker A ∩ ker B`,
* `sel` and `rMask` certify a right inverse of `r = n - k₀` rows of `[ A ; B ]` using bitwise XOR
  on the 3-element row supports. -/
theorem finrank_inf_ofCheck_triple_eq_of_bitmasks {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {n k₀ r : ℕ} (e : G ≃ Fin n) (hrk : r + k₀ = n)
    {a₀ a₁ a₂ b₀ b₁ b₂ : G}
    (ha01 : a₀ ≠ a₁) (ha02 : a₀ ≠ a₂) (ha12 : a₁ ≠ a₂)
    (hb01 : b₀ ≠ b₁) (hb02 : b₀ ≠ b₂) (hb12 : b₁ ≠ b₂)
    (kMask : Fin k₀ → ℕ) (piv : Fin k₀ → Fin n)
    (sel : Fin r → Fin n ⊕ Fin n) (rMask : Fin n → ℕ)
    (hpiv : ∀ i j : Fin k₀, (kMask i).testBit (piv j).val = decide (i = j))
    (hkerA : ∀ (i : Fin k₀) (u : Fin n),
      xor (xor ((kMask i).testBit (e (e.symm u - a₀)).val)
        ((kMask i).testBit (e (e.symm u - a₁)).val))
        ((kMask i).testBit (e (e.symm u - a₂)).val) = false)
    (hkerB : ∀ (i : Fin k₀) (u : Fin n),
      xor (xor ((kMask i).testBit (e (e.symm u - b₀)).val)
        ((kMask i).testBit (e (e.symm u - b₁)).val))
        ((kMask i).testBit (e (e.symm u - b₂)).val) = false)
    (hrinv : ∀ i : Fin r,
      (match sel i with
       | Sum.inl u =>
         (rMask (e (e.symm u - a₀)) ^^^ rMask (e (e.symm u - a₁))) ^^^ rMask (e (e.symm u - a₂))
       | Sum.inr u =>
         (rMask (e (e.symm u - b₀)) ^^^ rMask (e (e.symm u - b₁))) ^^^ rMask (e (e.symm u - b₂)))
      = 2 ^ i.val) :
    Module.finrank F2
      ↥(LinearCode.ofCheck (circMatrix (finsetIndicator ({a₀, a₁, a₂} : Finset G))) ⊓
        LinearCode.ofCheck (circMatrix (finsetIndicator ({b₀, b₁, b₂} : Finset G)))) = k₀ := by
  set A := circMatrix (finsetIndicator ({a₀, a₁, a₂} : Finset G))
  set B := circMatrix (finsetIndicator ({b₀, b₁, b₂} : Finset G))
  set W := LinearCode.ofCheck A ⊓ LinearCode.ofCheck B
  -- Lower bound `k₀ ≤ finrank F2 W` from the `k₀` linearly independent kernel vectors.
  let v : Fin k₀ → G → F2 := fun i g => boolToF2 ((kMask i).testBit (e g).val)
  have hvMem : ∀ i : Fin k₀, v i ∈ W := by
    intro i
    rw [Submodule.mem_inf, LinearCode.mem_ofCheck, LinearCode.mem_ofCheck]
    constructor
    · funext g
      rw [circMatrix_triple_mulVec_apply ha01 ha02 ha12]
      simp only [v, ← boolToF2_xor3, Pi.zero_apply]
      have h := hkerA i (e g)
      simp only [Equiv.symm_apply_apply] at h
      rw [h]
      rfl
    · funext g
      rw [circMatrix_triple_mulVec_apply hb01 hb02 hb12]
      simp only [v, ← boolToF2_xor3, Pi.zero_apply]
      have h := hkerB i (e g)
      simp only [Equiv.symm_apply_apply] at h
      rw [h]
      rfl
  have hvLI : LinearIndependent F2 (fun i : Fin k₀ => (⟨v i, hvMem i⟩ : W)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hval := congrFun (congrArg Subtype.val hc) (e.symm (piv j))
    simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
      smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, v, Equiv.apply_symm_apply] at hval
    have hterm : ∀ i : Fin k₀,
        c i * boolToF2 ((kMask i).testBit (piv j).val) = if i = j then c j else 0 := by
      intro i
      rw [hpiv i j]
      by_cases hij : i = j
      · subst hij; simp [boolToF2]
      · simp [hij, boolToF2]
    simp_rw [hterm] at hval
    simpa using hval
  have hlow : k₀ ≤ Module.finrank F2 W := by
    simpa [Fintype.card_fin] using hvLI.fintype_card_le_finrank
  -- Upper bound `finrank F2 W ≤ k₀` via the right inverse of `r` rows of `[ A ; B ]`.
  let M : Matrix (G ⊕ G) G F2 := Matrix.of (Sum.elim A B)
  have hofCheckM : LinearCode.ofCheck M = W := by
    ext x
    simp only [LinearCode.mem_ofCheck, W, Submodule.mem_inf]
    constructor
    · intro hx
      exact ⟨funext fun g => congrFun hx (Sum.inl g), funext fun g => congrFun hx (Sum.inr g)⟩
    · rintro ⟨hA, hB⟩
      funext q
      cases q with
      | inl g => exact congrFun hA g
      | inr g => exact congrFun hB g
  let Msub : Matrix (Fin r) G F2 := M.submatrix (Sum.map e.symm e.symm ∘ sel) id
  let R : Matrix G (Fin r) F2 := Matrix.of fun g k => boolToF2 ((rMask (e g)).testBit k.val)
  have hMR : Msub * R = 1 := by
    ext i k
    have hentry : (Msub * R) i k = (M *ᵥ R.col k) (Sum.map e.symm e.symm (sel i)) := by
      simp [Msub, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col]
    rw [hentry]
    have hbit := congrArg (fun m => m.testBit k.val) (hrinv i)
    rw [Nat.testBit_two_pow] at hbit
    have h1 : (1 : Matrix (Fin r) (Fin r) F2) i k = boolToF2 (decide (i.val = k.val)) := by
      by_cases hik : i = k
      · subst hik; simp [boolToF2]
      · have hne : i.val ≠ k.val := fun h => hik (Fin.ext h)
        simp [hik, hne, boolToF2]
    rw [h1, ← hbit]
    cases hsel : sel i with
    | inl u =>
      simp only [hsel] at hbit ⊢
      change (A *ᵥ R.col k) (e.symm u) = _
      rw [circMatrix_triple_mulVec_apply ha01 ha02 ha12]
      simp only [R, Matrix.col_apply, Matrix.of_apply, ← boolToF2_xor3]
      congr 1
      rw [Nat.testBit_xor, Nat.testBit_xor]
    | inr u =>
      simp only [hsel] at hbit ⊢
      change (B *ᵥ R.col k) (e.symm u) = _
      rw [circMatrix_triple_mulVec_apply hb01 hb02 hb12]
      simp only [R, Matrix.col_apply, Matrix.of_apply, ← boolToF2_xor3]
      congr 1
      rw [Nat.testBit_xor, Nat.testBit_xor]
  have hrle : r ≤ M.rank := by
    have h1 := Matrix.rank_eq_card_of_mul_eq_one hMR
    rw [Fintype.card_fin] at h1
    rw [← h1]
    exact Matrix.rank_submatrix_le M (Sum.map e.symm e.symm ∘ sel) id
  have hnull := LinearCode.finrank_ofCheck_add_rank M
  rw [hofCheckM, Fintype.card_congr e, Fintype.card_fin] at hnull
  omega

/-- Upper-bounding the `X`-distance of `CSSCode.ofCheck HX HZ h` by exhibiting an `X`-logical
candidate `x ∈ ker HZ` and an anticommuting `Z`-logical candidate `z ∈ ker HX` with `x ⬝ᵥ z = 1`. -/
theorem CSSCode.xDistance_le_of_anticomm {ρX ρZ ι : Type*} [Fintype ρX] [Fintype ρZ] [Fintype ι]
    {HX : Matrix ρX ι F2} {HZ : Matrix ρZ ι F2} (h : HX * HZᵀ = 0)
    {x z : ι → F2} (hx : HZ *ᵥ x = 0) (hz : HX *ᵥ z = 0) (hdot : x ⬝ᵥ z = 1) :
    (CSSCode.ofCheck HX HZ h).xDistance ≤ hammingNorm x := by
  have hxmem : x ∈ (CSSCode.ofCheck HX HZ h).C_Z.dual := by
    rw [CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
    exact hx
  have hxnot : x ∉ (CSSCode.ofCheck HX HZ h).C_X := by
    intro hmem
    have hzdual : z ∈ (CSSCode.ofCheck HX HZ h).C_X.dual := by
      rw [CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
      exact hz
    have h0 : x ⬝ᵥ z = 0 := LinearCode.mem_dual.1 hzdual x hmem
    rw [hdot] at h0
    exact one_ne_zero h0
  exact iInf_le (fun y : {y : ι → F2 // y ∈ (CSSCode.ofCheck HX HZ h).C_Z.dual ∧
      y ∉ (CSSCode.ofCheck HX HZ h).C_X} => (hammingNorm y.val : ℕ∞)) ⟨x, hxmem, hxnot⟩

/-- Row-major coordinate equivalence `(ZMod ℓ × ZMod m) ≃ Fin (ℓ * m)`. -/
def gridEquiv (ℓ m : ℕ) [NeZero ℓ] [NeZero m] : (ZMod ℓ × ZMod m) ≃ Fin (ℓ * m) where
  toFun p := ⟨p.1.val * m + p.2.val, by
    have h1 : p.1.val < ℓ := ZMod.val_lt p.1
    have h2 : p.2.val < m := ZMod.val_lt p.2
    have hle : (p.1.val + 1) * m ≤ ℓ * m := Nat.mul_le_mul_right m h1
    rw [Nat.add_mul, one_mul] at hle
    omega⟩
  invFun u := (((u.val / m : ℕ) : ZMod ℓ), ((u.val % m : ℕ) : ZMod m))
  left_inv p := by
    have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have h2 : p.2.val < m := ZMod.val_lt p.2
    ext
    · dsimp only
      have hdiv : (p.1.val * m + p.2.val) / m = p.1.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt h2, add_zero]
      rw [hdiv, ZMod.natCast_zmod_val]
    · dsimp only
      have hmod : (p.1.val * m + p.2.val) % m = p.2.val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h2]
      rw [hmod, ZMod.natCast_zmod_val]
  right_inv u := by
    have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have hlt : u.val < m * ℓ := lt_of_lt_of_eq u.isLt (Nat.mul_comm ℓ m)
    have hdiv : u.val / m < ℓ := Nat.div_lt_of_lt_mul hlt
    have hmod : u.val % m < m := Nat.mod_lt u.val hm
    apply Fin.ext
    dsimp only
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hdiv, Nat.mod_eq_of_lt hmod]
    simpa [mul_comm] using Nat.div_add_mod u.val m

end SparseCertificates

/-! ### Certified instance 1: the `[[18, 4, 4]]` weight-6 bivariate bicycle code -/

namespace BB18

/-- Support of `A = 1 + x + y` in `ZMod 3 × ZMod 3`. -/
def A : Finset (ZMod 3 × ZMod 3) :=
  {(0, 0), (1, 0), (0, 1)}

/-- Support of `B = 1 + x² + y²` in `ZMod 3 × ZMod 3`. -/
def B : Finset (ZMod 3 × ZMod 3) :=
  {(0, 0), (2, 0), (0, 2)}

/-- The `[[18, 4, 4]]` weight-6 bivariate bicycle CSS code.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_18_4_4> -/
def css : CSSCode ((ZMod 3 × ZMod 3) ⊕ (ZMod 3 × ZMod 3)) :=
  CSSCode.bivariateBicycle 3 3 A B

/-- The `[[18, 4, 4]]` code has `18` physical qubits. -/
theorem card_qubits :
    Fintype.card ((ZMod 3 × ZMod 3) ⊕ (ZMod 3 × ZMod 3)) = 18 := by
  simp

/-- Every `X`-check of `BB18` has exact weight `6`. -/
theorem checkWeight_X (g : ZMod 3 × ZMod 3) :
    hammingNorm ((bbHX 3 3 A B).row g) = 6 := by
  rw [hammingNorm_row_bbHX]
  decide

/-- Every `Z`-check of `BB18` has exact weight `6`. -/
theorem checkWeight_Z (g : ZMod 3 × ZMod 3) :
    hammingNorm ((bbHZ 3 3 A B).row g) = 6 := by
  rw [hammingNorm_row_bbHZ]
  decide

/-- Every physical qubit of `BB18` participates in `6` checks (`3` `X` and `3` `Z`). -/
theorem qubitCheckDegree (q : (ZMod 3 × ZMod 3) ⊕ (ZMod 3 × ZMod 3)) :
    hammingNorm ((bbHX 3 3 A B).col q) + hammingNorm ((bbHZ 3 3 A B).col q) = 6 := by
  rw [qubitCheckDegree_bivariateBicycle]
  decide

/-- `BB18` is a self-dual CSS code (`HX = HZ`, hence `C_X = C_Z`). -/
theorem isSelfDual : css.IsSelfDual := by
  have hB : circMatrix (bbPoly 3 3 B) = (circMatrix (bbPoly 3 3 A))ᵀ := by
    rw [circMatrix_transpose]
    congr 1
    funext g
    revert g
    decide
  have hEQ : bbHX 3 3 A B = bbHZ 3 3 A B := by
    ext g q
    cases q with
    | inl h =>
      have h1 := congrFun (congrFun (congrArg Matrix.transpose hB) g) h
      simpa [bbHX, bbHZ, circTwoBlockHX, circTwoBlockHZ] using h1.symm
    | inr h =>
      have h1 := congrFun (congrFun hB g) h
      simpa [bbHX, bbHZ, circTwoBlockHX, circTwoBlockHZ] using h1
  change LinearCode.ofGenerator (bbHX 3 3 A B) = LinearCode.ofGenerator (bbHZ 3 3 A B)
  rw [hEQ]

private def kMask : Fin 2 → ℕ := ![0xee, 0x173]

private def piv : Fin 2 → Fin 9 := ![7, 8]

private def sel : Fin 7 → Fin 9 ⊕ Fin 9 := fun i => Sum.inl ⟨i.val, by omega⟩

private def rMask : Fin 9 → ℕ := ![0x3c, 0x3e, 0x3a, 0x47, 0x69, 0x73, 0x7, 0x0, 0x0]

/-- `ker A ∩ ker B` for `BB18` has dimension `2`. -/
theorem finrank_ker_inf :
    Module.finrank F2
      ↥(LinearCode.ofCheck (circMatrix (bbPoly 3 3 A)) ⊓
        LinearCode.ofCheck (circMatrix (bbPoly 3 3 B))) = 2 := by
  exact finrank_inf_ofCheck_triple_eq_of_bitmasks (gridEquiv 3 3) (by omega : 7 + 2 = 9)
    (a₀ := (0, 0)) (a₁ := (1, 0)) (a₂ := (0, 1))
    (b₀ := (0, 0)) (b₁ := (2, 0)) (b₂ := (0, 2))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    kMask piv sel rMask (by decide) (by decide) (by decide) (by decide)

/-- `BB18` encodes exactly `4` logical qubits. -/
theorem numLogical : css.toStabCode.numLogical = 4 := by
  rw [css, CSSCode.numLogical_bivariateBicycle, finrank_ker_inf]

/-- Equivalence flattening the `18` qubits of `BB18` to `Fin 18`. -/
private def qubitEquiv : ((ZMod 3 × ZMod 3) ⊕ (ZMod 3 × ZMod 3)) ≃ Fin 18 :=
  (Equiv.sumCongr (gridEquiv 3 3) (gridEquiv 3 3)).trans finSumFinEquiv

/-- The `9 × 18` `Z`-check matrix of `BB18` indexed by `Fin 9` and `Fin 18`. -/
private def hzFin : Matrix (Fin 9) (Fin 18) F2 :=
  (bbHZ 3 3 A B).submatrix (gridEquiv 3 3).symm qubitEquiv.symm

/-- Column syndrome bitmasks of `hzFin` packed as 9-bit natural numbers. -/
private def hzCols : List ℕ :=
  List.ofFn fun j : Fin 18 => (SyndromePacking.bitmask 9).enc (hzFin.col j)

private theorem lowWeightCheck_hzCols :
    lowWeightCheck (fun s a c => (SyndromePacking.bitmask 9).add s
        ((SyndromePacking.bitmask 9).smul a c))
      (fun s => !(SyndromePacking.bitmask 9).isZero s) [1] hzCols 3
      ((SyndromePacking.bitmask 9).enc 0) false = true := by
  decide

/-- The classical minimum distance of `ker (bbHZ 3 3 A B)` is at least `4`. -/
theorem four_le_minDist_dual_C_Z :
    (4 : ℕ∞) ≤ ClassicalCode.minDist
      (css.C_Z.dual : Set ((ZMod 3 × ZMod 3) ⊕ (ZMod 3 × ZMod 3) → F2)) := by
  have hfin : ((3 + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (LinearCode.ofCheck hzFin : Set (Fin 18 → F2)) :=
    LinearCode.natCast_le_minDist_ofCheck_of_lowWeightCheck hzFin (SyndromePacking.bitmask 9)
      (by intro a; revert a; decide) rfl lowWeightCheck_hzCols
  change ((4 : ℕ) : ℕ∞) ≤ _
  rw [LinearCode.natCast_le_minDist_iff] at hfin ⊢
  intro x hx hx0
  have hxFin : x ∘ qubitEquiv.symm ∈ LinearCode.ofCheck hzFin := by
    rw [css, CSSCode.bivariateBicycle, CSSCode.abelianTwoBlock, CSSCode.ofCommuting,
      CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck] at hx
    rw [LinearCode.mem_ofCheck]
    funext i
    have hcomp : (hzFin *ᵥ (x ∘ qubitEquiv.symm)) i =
        (bbHZ 3 3 A B *ᵥ x) ((gridEquiv 3 3).symm i) := by
      simp only [hzFin, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
      exact Fintype.sum_equiv qubitEquiv.symm _ _ fun _ => rfl
    rw [hcomp, bbHZ, circTwoBlockHZ, hx]
    rfl
  have hx0Fin : x ∘ qubitEquiv.symm ≠ 0 := fun h =>
    hx0 (funext fun q => by simpa using congrFun h (qubitEquiv q))
  have hle := hfin (x ∘ qubitEquiv.symm) hxFin hx0Fin
  rwa [hammingNorm_comp_equiv] at hle

/-- Weight-4 `X`-logical representative of `BB18` supported on `inl {(0,0),(0,1),(1,0)}` and
`inr {(0,0)}`. -/
def logicalX : (ZMod 3 × ZMod 3) ⊕ (ZMod 3 × ZMod 3) → F2 :=
  Sum.elim (finsetIndicator {(0, 0), (0, 1), (1, 0)}) (finsetIndicator {(0, 0)})

/-- Weight-4 `Z`-logical representative of `BB18` anticommuting with `logicalX`. -/
def logicalZ : (ZMod 3 × ZMod 3) ⊕ (ZMod 3 × ZMod 3) → F2 :=
  Sum.elim (finsetIndicator {(0, 1), (0, 2), (1, 1)}) (finsetIndicator {(0, 1)})

/-- The `X`-distance of `BB18` is exactly `4`. -/
theorem xDistance : css.xDistance = 4 := by
  refine le_antisymm ?_ (four_le_minDist_dual_C_Z.trans css.minDist_dual_le_xDistance)
  have hle := CSSCode.xDistance_le_of_anticomm (bbHX_mul_bbHZ_transpose 3 3 A B)
    (x := logicalX) (z := logicalZ) (by decide) (by decide) (by decide)
  have hwt : hammingNorm logicalX = 4 := by decide
  rw [hwt] at hle
  exact hle

/-- The `Z`-distance of `BB18` is exactly `4`. -/
theorem zDistance : css.zDistance = 4 := by
  rw [css, ← CSSCode.xDistance_eq_zDistance_bivariateBicycle 3 3 A B]
  exact xDistance

/-- The stabilizer distance of `BB18` is exactly `4`, certifying `[[18, 4, 4]]`. -/
theorem distance : css.toStabCode.distance = 4 := by
  rw [css, CSSCode.distance_bivariateBicycle 3 3 A B]
  exact xDistance

end BB18

/-! ### Certified instance 2: the `[[144, 12, 12]]` gross code (Bravyi et al., Nature 2024) -/

namespace GrossCode

/-- Support of `A = x³ + y + y²` in `ZMod 12 × ZMod 6`. -/
def A : Finset (ZMod 12 × ZMod 6) :=
  {(3, 0), (0, 1), (0, 2)}

/-- Support of `B = y³ + x + x²` in `ZMod 12 × ZMod 6`. -/
def B : Finset (ZMod 12 × ZMod 6) :=
  {(0, 3), (1, 0), (2, 0)}

/-- The `[[144, 12, 12]]` gross code of Bravyi et al. (Nature 627, 778–782, 2024).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/gross> -/
def css : CSSCode ((ZMod 12 × ZMod 6) ⊕ (ZMod 12 × ZMod 6)) :=
  CSSCode.bivariateBicycle 12 6 A B

/-- The gross code has `144` physical qubits. -/
theorem card_qubits :
    Fintype.card ((ZMod 12 × ZMod 6) ⊕ (ZMod 12 × ZMod 6)) = 144 := by
  simp

/-- Every `X`-check of the gross code has exact weight `6`. -/
theorem checkWeight_X (g : ZMod 12 × ZMod 6) :
    hammingNorm ((bbHX 12 6 A B).row g) = 6 := by
  rw [hammingNorm_row_bbHX]
  decide

/-- Every `Z`-check of the gross code has exact weight `6`. -/
theorem checkWeight_Z (g : ZMod 12 × ZMod 6) :
    hammingNorm ((bbHZ 12 6 A B).row g) = 6 := by
  rw [hammingNorm_row_bbHZ]
  decide

/-- Every physical qubit of the gross code participates in `6` checks (`3` `X` and `3` `Z`). -/
theorem qubitCheckDegree (q : (ZMod 12 × ZMod 6) ⊕ (ZMod 12 × ZMod 6)) :
    hammingNorm ((bbHX 12 6 A B).col q) + hammingNorm ((bbHZ 12 6 A B).col q) = 6 := by
  rw [qubitCheckDegree_bivariateBicycle]
  decide

private def kMask : Fin 6 → ℕ :=
  ![0x1b6c06db01b6c06db, 0x2db40b6d02db40b6d, 0x14f9de89114f9de891,
    0x28553c7b928553c7b9, 0x4453e77a24453e77a2, 0x88a78ff0588a78ff05]

private def piv : Fin 6 → Fin 72 :=
  ![64, 65, 68, 69, 70, 71]

private def selList : List (Fin 72 ⊕ Fin 72) :=
  (List.range 56).map (fun i => Sum.inl ⟨i % 72, Nat.mod_lt i (by omega)⟩) ++
  [Sum.inl 60, Sum.inl 61, Sum.inl 66, Sum.inl 67,
   Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 6, Sum.inr 7]

private def sel : Fin 66 → Fin 72 ⊕ Fin 72 :=
  fun i => selList.get ⟨i.val, by
    have hlen : selList.length = 66 := by decide
    omega⟩

private def rMaskArr : List ℕ :=
  [0x3500003ffffaaad40, 0x500003ffffa95540, 0xa00003ffff56aa80, 0x19000fc002a000e40,
   0x3f00003f000a807c0, 0x1c000fc0fd5015b00, 0xfc0015000c00, 0x18000000fc0015600,
   0x2500003f03fabf940, 0x2500003f03fabfd40, 0x2500003f03fabf540, 0x3d000ffffd5aaab40,
   0x3f000540030000, 0x3f000540034000, 0x3f00054003c000, 0x3f00054002c000,
   0x3f00054000c000, 0x3f000a80018000, 0x230c0ffbfd5995cd1, 0x290c0fc402adff651,
   0x300c0004000fff811, 0xf0c003b00017ffd1, 0x130c0ffbfd596a4d1, 0x260c0fc402a380991,
   0x18300ec0fe6015a40, 0x3d300efffddaaa300, 0x18300ec0fea015e40, 0x3d300efffc5aaab00,
   0x300100030000040, 0x300ec0024000c40, 0xc04000cc0005000, 0xc3b000880039000,
   0xc04000fc0015000, 0xc3b000e80019000, 0xc04000c00001000, 0xc3b000900031000,
   0x35040000ffffead70, 0x5080000fff015561, 0xa040033fff16aab0, 0x19080fd802a800e61,
   0x3f04003c000b807f0, 0x1c080fc6fd5215b21, 0x100000000000000, 0x18200fc0fea015e40,
   0x2510033f02fabf540, 0x2520063f01fabf500, 0x251000ff03babf940, 0x3d200e7ffddaaa300,
   0x400000000000000, 0x800000fc0015000, 0x43300014000c000, 0x827000d4000d000,
   0x43c00044003c000, 0x839000880039000, 0x23000ffffd5a95cc1, 0x29000fff02aabf642,
   0x3000000000003f804, 0xf000000000ffffc8, 0x13000ffffd556a4d0, 0x26000fff02aa809a0,
   0x18000fc0fea015e40, 0x3d00003ffc0aaa7c0, 0x18000fc0fd5015b00, 0x3d00003ffffaaad40,
   0x0, 0x0, 0xfc0015000, 0xfc002a000, 0x0, 0x0, 0x0, 0x0]

private def rMask : Fin 72 → ℕ :=
  fun u => rMaskArr.get ⟨u.val, by
    have hlen : rMaskArr.length = 72 := by decide
    omega⟩

/-- `ker A ∩ ker B` for the gross code has exact dimension `6`. -/
theorem finrank_ker_inf :
    Module.finrank F2
      ↥(LinearCode.ofCheck (circMatrix (bbPoly 12 6 A)) ⊓
        LinearCode.ofCheck (circMatrix (bbPoly 12 6 B))) = 6 := by
  exact finrank_inf_ofCheck_triple_eq_of_bitmasks (gridEquiv 12 6) (by omega : 66 + 6 = 72)
    (a₀ := (3, 0)) (a₁ := (0, 1)) (a₂ := (0, 2))
    (b₀ := (0, 3)) (b₁ := (1, 0)) (b₂ := (2, 0))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    kMask piv sel rMask (by decide) (by decide) (by decide) (by decide)

/-- The gross code encodes exactly `12` logical qubits (Bravyi et al., Nature 2024, Table 1). -/
theorem numLogical : css.toStabCode.numLogical = 12 := by
  rw [css, CSSCode.numLogical_bivariateBicycle, finrank_ker_inf]

/-- The `X`-distance and `Z`-distance of the gross code are equal. -/
theorem xDistance_eq_zDistance : css.xDistance = css.zDistance :=
  CSSCode.xDistance_eq_zDistance_bivariateBicycle 12 6 A B

/-- The stabilizer distance of the gross code equals its `X`-distance. -/
theorem distance_eq_xDistance : css.toStabCode.distance = css.xDistance :=
  CSSCode.distance_bivariateBicycle 12 6 A B

/-- 72-bit support mask of a weight-12 `X`-logical operator on the right block of the gross code. -/
def logicalXMask : ℕ := 0x140033000140033

/-- 72-bit support mask of the left block of an anticommuting `Z`-logical operator. -/
def logicalZLeftMask : ℕ := 0xc000a000f00003

/-- 72-bit support mask of the right block of an anticommuting `Z`-logical operator. -/
def logicalZRightMask : ℕ := 0x249

/-- Binary vector on `ZMod 12 × ZMod 6` decoded from a 72-bit natural number mask. -/
private def maskVec (m : ℕ) : ZMod 12 × ZMod 6 → F2 :=
  fun g => boolToF2 (m.testBit (gridEquiv 12 6 g).val)

/-- Weight-12 `X`-logical representative of the gross code. -/
def logicalX : (ZMod 12 × ZMod 6) ⊕ (ZMod 12 × ZMod 6) → F2 :=
  Sum.elim 0 (maskVec logicalXMask)

/-- Anticommuting `Z`-logical representative of the gross code. -/
def logicalZ : (ZMod 12 × ZMod 6) ⊕ (ZMod 12 × ZMod 6) → F2 :=
  Sum.elim (maskVec logicalZLeftMask) (maskVec logicalZRightMask)

private theorem logicalX_mem_ker_bbHZ : bbHZ 12 6 A B *ᵥ logicalX = 0 := by
  have hcheck : ∀ u : Fin 72,
      xor (xor (logicalXMask.testBit (gridEquiv 12 6 ((gridEquiv 12 6).symm u + (3, 0))).val)
        (logicalXMask.testBit (gridEquiv 12 6 ((gridEquiv 12 6).symm u + (0, 1))).val))
        (logicalXMask.testBit (gridEquiv 12 6 ((gridEquiv 12 6).symm u + (0, 2))).val) = false := by
    decide
  funext g
  have h1 : (bbHZ 12 6 A B *ᵥ logicalX) g =
      ((circMatrix (bbPoly 12 6 A))ᵀ *ᵥ maskVec logicalXMask) g := by
    simp [bbHZ, circTwoBlockHZ, twoBlockMatrixHZ, logicalX, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type]
  rw [h1, bbPoly, A, circMatrix_triple_transpose_mulVec_apply (by decide) (by decide) (by decide)]
  simp only [maskVec, ← boolToF2_xor3, Pi.zero_apply]
  have hg := hcheck (gridEquiv 12 6 g)
  simp only [Equiv.symm_apply_apply] at hg
  rw [hg]
  rfl

private theorem logicalZ_mem_ker_bbHX : bbHX 12 6 A B *ᵥ logicalZ = 0 := by
  have hcheck : ∀ u : Fin 72,
      xor
        (xor (xor (logicalZLeftMask.testBit
            (gridEquiv 12 6 ((gridEquiv 12 6).symm u - (3, 0))).val)
          (logicalZLeftMask.testBit
            (gridEquiv 12 6 ((gridEquiv 12 6).symm u - (0, 1))).val))
          (logicalZLeftMask.testBit
            (gridEquiv 12 6 ((gridEquiv 12 6).symm u - (0, 2))).val))
        (xor (xor (logicalZRightMask.testBit
            (gridEquiv 12 6 ((gridEquiv 12 6).symm u - (0, 3))).val)
          (logicalZRightMask.testBit
            (gridEquiv 12 6 ((gridEquiv 12 6).symm u - (1, 0))).val))
          (logicalZRightMask.testBit
            (gridEquiv 12 6 ((gridEquiv 12 6).symm u - (2, 0))).val)) = false := by
    decide
  funext g
  have h1 : (bbHX 12 6 A B *ᵥ logicalZ) g =
      (circMatrix (bbPoly 12 6 A) *ᵥ maskVec logicalZLeftMask) g +
      (circMatrix (bbPoly 12 6 B) *ᵥ maskVec logicalZRightMask) g := by
    simp [bbHX, circTwoBlockHX, twoBlockMatrixHX, logicalZ, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type]
  rw [h1, bbPoly, bbPoly, A, B,
    circMatrix_triple_mulVec_apply (by decide) (by decide) (by decide),
    circMatrix_triple_mulVec_apply (by decide) (by decide) (by decide)]
  simp only [maskVec, ← boolToF2_xor, Pi.zero_apply]
  have hg := hcheck (gridEquiv 12 6 g)
  simp only [Equiv.symm_apply_apply] at hg
  rw [hg]
  rfl

private theorem logicalX_dotProduct_logicalZ : logicalX ⬝ᵥ logicalZ = 1 := by
  have hsum : logicalX ⬝ᵥ logicalZ =
      ∑ u : Fin 72, boolToF2 (logicalXMask.testBit u.val && logicalZRightMask.testBit u.val) := by
    simp only [dotProduct, Fintype.sum_sum_type, logicalX, logicalZ, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, maskVec]
    refine Fintype.sum_equiv (gridEquiv 12 6) _ _ fun g => ?_
    cases logicalXMask.testBit (gridEquiv 12 6 g).val <;>
      cases logicalZRightMask.testBit (gridEquiv 12 6 g).val <;> decide
  rw [hsum]
  have hand : logicalXMask &&& logicalZRightMask = 1 := by decide
  rw [Finset.sum_eq_single (0 : Fin 72)]
  · decide
  · intro u _ hu
    have h0 : (logicalXMask &&& logicalZRightMask).testBit u.val = false := by
      rw [hand, show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]
      have hne : (0 : ℕ) ≠ u.val := fun h => hu (Fin.ext h.symm)
      simp [hne]
    rw [Nat.testBit_and] at h0
    rw [h0]
    rfl
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The gross code has stabilizer distance at most `12`, witnessed by the explicit weight-12
logical operator `logicalX`. -/
theorem distance_le_twelve : css.toStabCode.distance ≤ 12 := by
  rw [distance_eq_xDistance]
  have hle := CSSCode.xDistance_le_of_anticomm (bbHX_mul_bbHZ_transpose 12 6 A B)
    logicalX_mem_ker_bbHZ logicalZ_mem_ker_bbHX logicalX_dotProduct_logicalZ
  have hwt : hammingNorm logicalX = 12 := by
    rw [logicalX, hammingNorm_sum_elim, hammingNorm_zero, zero_add]
    have hcomp : hammingNorm (maskVec logicalXMask) =
        ∑ u : Fin 72, if logicalXMask.testBit u.val then 1 else 0 := by
      have heq : maskVec logicalXMask =
          (fun u : Fin 72 => boolToF2 (logicalXMask.testBit u.val)) ∘ gridEquiv 12 6 := rfl
      rw [heq, hammingNorm_comp_equiv, hammingNorm, Finset.card_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      cases logicalXMask.testBit u.val <;> decide
    rw [hcomp]
    decide
  rw [hwt] at hle
  exact hle

end GrossCode
