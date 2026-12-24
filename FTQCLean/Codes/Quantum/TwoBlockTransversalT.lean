/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.BivariateBicycle
import FTQCLean.FT.Transversal
import FTQCLean.Classical.Certificate

/-!
# An abelian two-block code with a transversal non-Clifford gate

Hopkin et al. (arXiv:2605.19298v1, Section "Transversal gates") show that every abelian
two-block group-algebra (A2BGA) code is a compactification of a hypergraph-product code, recall
that the logical gates of hypergraph-product codes implementable by transversal gates are Clifford
when `d ≥ 3` (Fu et al., Theorem 39), and state:

> **Conjecture.** Any A2BGA code has transversal gates restricted to the Clifford group.

This file refutes the conjecture (`not_A2BGATransversalCliffordConjecture`). Let `G = ℤ₁₅` and
`a = 1 + x⁴ + x⁷ + x⁸ + x¹⁰ + x¹² + x¹³ + x¹⁴`, `b = 1 + x + ⋯ + x⁷`, both of weight `8`. The A2BGA
code with checks `H_X = [A | B]`, `H_Z = [Bᵀ | Aᵀ]` (`TwoBlockT15.css`) is a `[[30, 2, 3]]` code
(`TwoBlockT15.numLogical`, `TwoBlockT15.distance`). The transversal gate `T^{⊗15} ⊗ I^{⊗15}`,
with `T = R_{π/8}` on every qubit of the first block (`TwoBlockT15.tBlock`), preserves the code
space (`TwoBlockT15.tBlock_mulVec_mem_codeSpace`), and conjugation by it maps the logical Pauli
operator `X̄ = X^{lX}` to an operator that is not a multiple of any Pauli operator on the code
space (`TwoBlockT15.not_exists_pauli_conj_ofX_lX`). It acts as a logical `T†` (up to a global
phase) on a logical qubit: it fixes `|0̄⟩` and multiplies `|l̄X⟩` by `e^{-iπ/4}` relative to it.

**Why.** `a` is an m-sequence of period `15`, so the rows of `A` span the simplex code, whose words
have weight `0` or `8`. The first block of every `X`-stabilizer lies in this code, and the first
block of every `X`-logical candidate lies in the punctured Reed–Muller code `R*(1, 4)`, the
simplex code and its complement (weights `7` and `15`). So the weight of the first block is
constant modulo `8` on each coset of the stabilizers, as for the `[[15, 1, 3]]` Reed–Muller code.
Both inclusions are checked from matrix certificates (`Cz_mul_HZ`, `Amat_eq`, `RM_eq`).

## Main statements

* `TwoBlockT15.numLogical`, `TwoBlockT15.distance`: the code is `[[30, 2, 3]]`.
* `TwoBlockT15.tBlock_eq_diagonal`: the gate multiplies `|y⟩` by `e^{-15iπ/8} ω^{|y₁|}`.
* `TwoBlockT15.tBlock_mulVec_mem_codeSpace`: the gate preserves the code space.
* `TwoBlockT15.not_exists_pauli_conj_ofX_lX`: its logical action is not Clifford.
* `not_A2BGATransversalCliffordConjecture`: the conjecture, for codes of distance at least `3`,
  is false.

## Not proved here

Numerically, the same construction with `G = ℤ_{2^m - 1}`, `a` an m-sequence and `b = 1 + x`
gives `[[2(2^m - 1), 2]]` codes on which `diag(1, e^{2πi/2^{m-1}})` on the first block preserves
the code space, for `3 ≤ m ≤ 7`; this family is not formalized. Since `ℤ₁₅ ≅ ℤ₃ × ℤ₅`, the code is
also a bivariate bicycle code with polynomials in `xy`; that identification is not formalized
either. The code has check weight `16`; we did not look for a counterexample of smaller weight.
-/

open Matrix Finset

namespace TwoBlockT15

/-- The group `ℤ₁₅`. -/
abbrev G := ZMod 15

/-- A binary matrix from a list of row bit masks. -/
def bitMat (r c : ℕ) (rows : List ℕ) : Matrix (Fin r) (Fin c) F2 :=
  Matrix.of fun i j => if (rows.getD i 0).testBit j then 1 else 0

/-- `a = 1 + x⁴ + x⁷ + x⁸ + x¹⁰ + x¹² + x¹³ + x¹⁴`: an m-sequence of period `15`. -/
def aSet : Finset G := {0, 4, 7, 8, 10, 12, 13, 14}

/-- `b = 1 + x + ⋯ + x⁷`. -/
def bSet : Finset G := {0, 1, 2, 3, 4, 5, 6, 7}

/-- The code `[[30, 2, 3]]`. -/
def css : CSSCode (G ⊕ G) :=
  CSSCode.abelianTwoBlock (finsetIndicator aSet) (finsetIndicator bSet)

/-- Generator matrix of the punctured Reed–Muller code `R*(1, 4)`, in the cyclic order. -/
def Gr : Matrix (Fin 5) G F2 := bitMat 5 15 [6897, 13794, 27588, 19832, 32767]

/-- Check matrix of the same code. -/
def HR : Matrix (Fin 10) G F2 :=
  bitMat 10 15 [43, 86, 135, 270, 540, 1043, 2061, 4122, 8223, 16405]

def BR : Matrix G (Fin 10) F2 :=
  bitMat 15 10 [352, 704, 224, 448, 896, 609, 418, 836, 1000, 688, 0, 0, 0, 0, 0]

def BG : Matrix G (Fin 5) F2 :=
  bitMat 15 5 [30, 2, 4, 23, 31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def Cz : Matrix (Fin 10) G F2 :=
  bitMat 10 15 [11051, 10665, 1926, 3852, 7704, 5915, 1309, 2618, 16223, 10858]

def Dm : Matrix G (Fin 5) F2 :=
  bitMat 15 5 [15, 14, 12, 8, 1, 2, 4, 9, 3, 6, 13, 10, 5, 11, 7]

/-- Fourteen rows of `circMatrix b`. -/
def B14 : Matrix (Fin 14) G F2 :=
  bitMat 14 15 [32513, 32259, 31751, 30735, 28703, 24639, 16511, 255, 510, 1020, 2040, 4080, 8160,
    16320]

def B14inv : Matrix G (Fin 14) F2 :=
  bitMat 15 14 [16190, 16061, 15803, 15287, 14255, 12191, 8191, 192, 16062, 15805, 15291, 14263,
    12207, 8095, 0]

/-- The all-ones row. -/
def onesRow : Matrix (Fin 1) G F2 := Matrix.of fun _ _ => 1

def onesInv : Matrix G (Fin 1) F2 := Matrix.of fun g _ => if g = 0 then 1 else 0

/-- The matrices `A` and `B` of the code. -/
abbrev Amat : Matrix G G F2 := circMatrix (finsetIndicator aSet)
abbrev Bmat : Matrix G G F2 := circMatrix (finsetIndicator bSet)

/-- The `X`-check matrix `[A | B]`. -/
abbrev HX : Matrix G (G ⊕ G) F2 := twoBlockMatrixHX Amat Bmat
/-- The `Z`-check matrix `[Bᵀ | Aᵀ]`. -/
abbrev HZ : Matrix G (G ⊕ G) F2 := twoBlockMatrixHZ Amat Bmat

theorem HR_mul_BR : HR * BR = 1 := by decide
theorem Gr_mul_BG : Gr * BG = 1 := by decide
theorem HR_mul_Gr_transpose : HR * Grᵀ = 0 := by decide
theorem B14_mul_inv : B14 * B14inv = 1 := by decide
theorem onesRow_mul_inv : onesRow * onesInv = 1 := by decide
theorem B14_mul_onesRow_transpose : B14 * onesRowᵀ = 0 := by decide

/-- The rows of `HR` are combinations of the `Z`-checks supported on the first block. -/
theorem Cz_mul_HZ : Cz * HZ = Matrix.of fun i p => Sum.elim (HR i) 0 p := by decide

/-- Every row of `A` lies in the simplex code spanned by the first four rows of `Gr`. -/
theorem Amat_eq : Amat = Dm * Gr := by decide

theorem Dm_four (g : G) : Dm g 4 = 0 := by revert g; decide

/-- The fourteen rows of `B14` are rows of `B`. -/
theorem B14_eq :
    B14 = (Matrix.of fun (i : Fin 14) (g : G) => if g = (i : G) then (1 : F2) else 0) * Bmat := by
  decide

theorem weight_vecMul_Gr (e : Fin 5 → F2) :
    hammingNorm (e ᵥ* Gr) % 8 = if e 4 = 1 then 7 else 0 := by
  revert e; decide

/-! ### The first block of logical operators and of stabilizers -/

theorem css_C_X : css.C_X = LinearCode.ofGenerator HX := rfl
theorem css_C_Z : css.C_Z = LinearCode.ofGenerator HZ := rfl

/-- The first block of a vector on both blocks. -/
def proj1 (u : G ⊕ G → F2) : G → F2 := fun g => u (Sum.inl g)

theorem proj1_add (u v : G ⊕ G → F2) : proj1 (u + v) = proj1 u + proj1 v := rfl

theorem RM_eq : LinearCode.ofGenerator Gr = LinearCode.ofCheck HR :=
  LinearCode.ofGenerator_eq_ofCheck_of_mul_eq_one HR_mul_Gr_transpose HR_mul_BR Gr_mul_BG
    (by simp)

/-- The first block of an `X`-logical candidate lies in `R*(1, 4)`. -/
theorem exists_proj1_of_mem_dual {u : G ⊕ G → F2} (hu : u ∈ css.C_Z.dual) :
    ∃ e : Fin 5 → F2, e ᵥ* Gr = proj1 u := by
  rw [css_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck] at hu
  have h : HR *ᵥ proj1 u = 0 := by
    have h1 : (Cz * HZ) *ᵥ u = HR *ᵥ proj1 u := by
      rw [Cz_mul_HZ]
      funext i
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, proj1]
    rw [← h1, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero]
  have hmem : proj1 u ∈ LinearCode.ofGenerator Gr := by
    rw [RM_eq, LinearCode.mem_ofCheck]
    exact h
  exact LinearCode.mem_ofGenerator.1 hmem

/-- The first block of an `X`-stabilizer lies in the simplex code. -/
theorem exists_proj1_of_mem_C_X {s : G ⊕ G → F2} (hs : s ∈ css.C_X) :
    ∃ e : Fin 5 → F2, e 4 = 0 ∧ e ᵥ* Gr = proj1 s := by
  rw [css_C_X, LinearCode.mem_ofGenerator] at hs
  obtain ⟨c, rfl⟩ := hs
  refine ⟨c ᵥ* Dm, ?_, ?_⟩
  · simp [Matrix.vecMul, dotProduct, Dm_four]
  · rw [Matrix.vecMul_vecMul, ← Amat_eq]
    funext g
    simp [Matrix.vecMul, dotProduct, proj1]

/-- On every coset `u + C_X` of an `X`-logical candidate, the weight of the first block is
constant modulo `8`. -/
theorem weight_proj1_mod_eight {u s : G ⊕ G → F2} (hu : u ∈ css.C_Z.dual) (hs : s ∈ css.C_X) :
    hammingNorm (proj1 (u + s)) % 8 = hammingNorm (proj1 u) % 8 := by
  obtain ⟨e, he⟩ := exists_proj1_of_mem_dual hu
  obtain ⟨e', he'4, he'⟩ := exists_proj1_of_mem_C_X hs
  rw [proj1_add, ← he, ← he', ← Matrix.add_vecMul, weight_vecMul_Gr, weight_vecMul_Gr]
  simp [he'4]

/-! ### The transversal gate -/

/-- The single-qubit gates: `T = R_{π/8}` on every qubit of the first block and the identity on
every qubit of the second. -/
noncomputable def gates : G ⊕ G → Matrix F2 F2 ℂ :=
  Sum.elim (fun _ => Qubit.rot (Real.pi / 8)) (fun _ => 1)

theorem rot_mem_unitaryGroup (θ : ℝ) : Qubit.rot θ ∈ Matrix.unitaryGroup F2 ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Qubit.rot,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with a
  change star (Complex.exp ((-1 : ℂ) ^ (a.val + 1) * (θ : ℂ) * Complex.I)) *
      Complex.exp ((-1 : ℂ) ^ (a.val + 1) * (θ : ℂ) * Complex.I) = 1
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp [Complex.conj_ofReal, Complex.conj_I]

theorem gates_mem_unitaryGroup (q : G ⊕ G) : gates q ∈ Matrix.unitaryGroup F2 ℂ := by
  cases q with
  | inl _ => exact rot_mem_unitaryGroup _
  | inr _ => exact one_mem _

/-- The transversal gate `T^{⊗15} ⊗ I^{⊗15}`. -/
noncomputable def tBlock : Matrix ((G ⊕ G) → F2) ((G ⊕ G) → F2) ℂ := FT.transversal1 gates

/-- `ω = e^{iπ/4}`. -/
noncomputable def ω : ℂ := Complex.exp (↑(Real.pi / 4) * Complex.I)

/-- The global phase `e^{-15iπ/8}` of `tBlock`. -/
noncomputable def c0 : ℂ := Complex.exp (-((Fintype.card G : ℕ) : ℂ) * (Real.pi / 8) * Complex.I)

theorem ω_pow_eight : ω ^ 8 = 1 := by
  rw [ω, ← Complex.exp_natCast_mul, ← Complex.exp_two_pi_mul_I]
  congr 1
  push_cast
  ring

theorem ω_sq : ω ^ 2 = Complex.I := by
  rw [ω, ← Complex.exp_natCast_mul,
    show ((2 : ℕ) : ℂ) * (↑(Real.pi / 4) * Complex.I) = ↑Real.pi / 2 * Complex.I by push_cast; ring]
  exact Complex.exp_pi_div_two_mul_I

theorem ω_pow_mod (n : ℕ) : ω ^ n = ω ^ (n % 8) := by
  conv_lhs => rw [← Nat.div_add_mod n 8]
  rw [pow_add, pow_mul, ω_pow_eight, one_pow, one_mul]

theorem star_mul_self_exp (x : ℝ) :
    star (Complex.exp (x * Complex.I)) * Complex.exp (x * Complex.I) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp [Complex.conj_ofReal, Complex.conj_I]

theorem star_c0_mul : star c0 * c0 = 1 := by
  have h := star_mul_self_exp (-((Fintype.card G : ℕ) : ℝ) * (Real.pi / 8))
  rw [c0]
  convert h using 3 <;> push_cast <;> ring

theorem star_ω_mul : star ω * ω = 1 := star_mul_self_exp _

theorem star_ω : star ω = ω ^ 7 := by
  calc star ω = star ω * ω ^ 8 := by rw [ω_pow_eight, mul_one]
    _ = (star ω * ω) * ω ^ 7 := by ring
    _ = ω ^ 7 := by rw [star_ω_mul, one_mul]

/-- **Diagonal form.** `T^{⊗15} ⊗ I^{⊗15}` multiplies `|y⟩` by `e^{-15iπ/8} ω^{|y₁|}`, where `y₁`
is the first block of `y`. -/
theorem tBlock_eq_diagonal :
    tBlock = Matrix.diagonal fun y => c0 * ω ^ (hammingNorm (proj1 y) % 8) := by
  ext t s
  rw [tBlock, FT.transversal1, Matrix.piKron_apply, Matrix.diagonal_apply]
  by_cases hts : t = s
  · subst hts
    simp only [↓reduceIte]
    rw [Fintype.prod_sum_type]
    have h2 : ∏ g : G, gates (Sum.inr g) (t (Sum.inr g)) (t (Sum.inr g)) = 1 :=
      Finset.prod_eq_one fun g _ => Matrix.one_apply_eq _
    have h1 : ∏ g : G, gates (Sum.inl g) (t (Sum.inl g)) (t (Sum.inl g)) =
        Clifford.transversalT G (proj1 t) (proj1 t) := by
      rw [Clifford.transversalT, Matrix.piKron_apply]
      rfl
    rw [h2, mul_one, h1, Clifford.transversalT_eq_diagonal, Matrix.diagonal_apply_eq, ← ω_pow_mod,
      c0, ω, ← Complex.exp_natCast_mul]
    have h3 : (hammingNorm (proj1 t) : ℂ) * (↑Real.pi / 4) * Complex.I =
        ((hammingNorm (proj1 t) : ℕ) : ℂ) * (↑(Real.pi / 4) * Complex.I) := by
      push_cast
      ring
    rw [h3]
  · simp only [hts, ↓reduceIte]
    have hex : ∃ i, t i ≠ s i := by
      by_contra h
      push Not at h
      exact hts (funext h)
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases i with
    | inl g => simp [gates, Qubit.rot, hi]
    | inr g => simp [gates, Matrix.one_apply_ne hi]

/-- A diagonal phase that depends only on the weight of the first block modulo `8` multiplies
each coset state by a scalar. -/
theorem diagonal_mulVec_cosetState (f : ℕ → ℂ) {u : G ⊕ G → F2} (hu : u ∈ css.C_Z.dual) :
    Matrix.diagonal (fun y => f (hammingNorm (proj1 y) % 8)) *ᵥ css.cosetState u =
      f (hammingNorm (proj1 u) % 8) • css.cosetState u := by
  funext y
  rw [Matrix.mulVec_diagonal]
  simp only [Pi.smul_apply, smul_eq_mul, CSSCode.cosetState]
  split_ifs with h
  · have hw := weight_proj1_mod_eight hu h
    rw [add_sub_cancel] at hw
    rw [hw]
  · simp

theorem tBlock_mulVec_cosetState {u : G ⊕ G → F2} (hu : u ∈ css.C_Z.dual) :
    tBlock *ᵥ css.cosetState u = (c0 * ω ^ (hammingNorm (proj1 u) % 8)) • css.cosetState u := by
  rw [tBlock_eq_diagonal]
  exact diagonal_mulVec_cosetState (fun k => c0 * ω ^ k) hu

theorem tBlock_conjTranspose_mulVec_cosetState {u : G ⊕ G → F2} (hu : u ∈ css.C_Z.dual) :
    tBlockᴴ *ᵥ css.cosetState u =
      star (c0 * ω ^ (hammingNorm (proj1 u) % 8)) • css.cosetState u := by
  rw [tBlock_eq_diagonal, Matrix.diagonal_conjTranspose]
  exact diagonal_mulVec_cosetState (fun k => star (c0 * ω ^ k)) hu

/-- **The transversal gate preserves the code space.** -/
theorem tBlock_mulVec_mem_codeSpace {ψ : (G ⊕ G → F2) → ℂ}
    (hψ : ψ ∈ css.toStabCode.codeSpace) : tBlock *ᵥ ψ ∈ css.toStabCode.codeSpace := by
  rw [← CSSCode.span_cosetState_eq_codeSpace] at hψ ⊢
  induction hψ using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨u, hu, rfl⟩ := hφ
    rw [tBlock_mulVec_cosetState hu]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, hu, rfl⟩)
  | zero =>
    rw [Matrix.mulVec_zero]
    exact Submodule.zero_mem _
  | add φ₁ φ₂ _ _ h₁ h₂ =>
    rw [Matrix.mulVec_add]
    exact Submodule.add_mem _ h₁ h₂
  | smul c φ _ hφ =>
    rw [Matrix.mulVec_smul]
    exact Submodule.smul_mem _ c hφ

/-! ### The logical action is not Clifford -/

/-- An `X`-logical operator whose first block has weight `7`. -/
def lX : G ⊕ G → F2 :=
  Sum.elim (fun g => if (8665 : ℕ).testBit g.val then 1 else 0) (fun g => if g = 0 then 1 else 0)

theorem lX_mem : lX ∈ css.C_Z.dual := by
  rw [css_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  decide

theorem weight_lX : hammingNorm (proj1 lX) % 8 = 7 := by decide

theorem lX_add_lX : lX + lX = 0 := by decide

theorem weight_zero : hammingNorm (proj1 (0 : G ⊕ G → F2)) % 8 = 0 := by decide

theorem cosetState_zero_apply : css.cosetState 0 0 = 1 := by
  simp [CSSCode.cosetState, css.C_X.zero_mem]

/-- The Pauli operator `X̄ = X^{lX}` is a logical operator: it lies in the normalizer. -/
theorem ofX_lX_mem_normalizer : (Pauli.ofX lX : Pauli (G ⊕ G)) ∈ css.toStabCode.normalizer :=
  CSSCode.ofX_mem_normalizer_toStabCode_iff.2 lX_mem

/-- `T^{⊗15} ⊗ I^{⊗15}` conjugates `X̄` into an operator that maps `|0̄⟩` to `ω⁷ |l̄⟩`. -/
theorem conj_mulVec_cosetState_zero :
    (tBlock * Pauli.toMatrix (Pauli.ofX lX) * tBlockᴴ) *ᵥ css.cosetState 0 =
      ω ^ 7 • css.cosetState lX := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    tBlock_conjTranspose_mulVec_cosetState css.C_Z.dual.zero_mem, weight_zero, Matrix.mulVec_smul,
    CSSCode.toMatrix_ofX_mulVec_cosetState, zero_add, Matrix.mulVec_smul,
    tBlock_mulVec_cosetState lX_mem, weight_lX, smul_smul, pow_zero, mul_one, ← mul_assoc,
    star_c0_mul, one_mul]

/-- ... and maps `|l̄⟩` to `ω |0̄⟩`. -/
theorem conj_mulVec_cosetState_lX :
    (tBlock * Pauli.toMatrix (Pauli.ofX lX) * tBlockᴴ) *ᵥ css.cosetState lX =
      ω • css.cosetState 0 := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    tBlock_conjTranspose_mulVec_cosetState lX_mem, weight_lX, Matrix.mulVec_smul,
    CSSCode.toMatrix_ofX_mulVec_cosetState, lX_add_lX, Matrix.mulVec_smul,
    tBlock_mulVec_cosetState css.C_Z.dual.zero_mem, weight_zero, smul_smul, pow_zero, mul_one,
    star_mul, star_pow, star_ω, mul_assoc, star_c0_mul, mul_one, ← pow_mul, ω_pow_mod,
    show 7 * 7 % 8 = 1 from rfl, pow_one]

/-- **The logical action of `T^{⊗15} ⊗ I^{⊗15}` is not Clifford.** Conjugation by the gate maps
the logical Pauli operator `X̄` to an operator that agrees on the code space with no scalar
multiple of any Pauli operator. -/
theorem not_exists_pauli_conj_ofX_lX :
    ¬ ∃ (P : Pauli (G ⊕ G)) (c : ℂ), ∀ ψ ∈ css.toStabCode.codeSpace,
      (tBlock * Pauli.toMatrix (Pauli.ofX lX) * tBlockᴴ) *ᵥ ψ = c • (Pauli.toMatrix P *ᵥ ψ) := by
  rintro ⟨P, c, hP⟩
  set V := tBlock * Pauli.toMatrix (Pauli.ofX lX) * tBlockᴴ
  set X := Pauli.toMatrix (Pauli.ofX lX : Pauli (G ⊕ G))
  have h0 := CSSCode.cosetState_mem_codeSpace (C := css) css.C_Z.dual.zero_mem
  have hl := CSSCode.cosetState_mem_codeSpace lX_mem
  have hX0 : X *ᵥ css.cosetState 0 = css.cosetState lX := by
    rw [CSSCode.toMatrix_ofX_mulVec_cosetState, zero_add]
  have hXl : X *ᵥ css.cosetState lX = css.cosetState 0 := by
    rw [CSSCode.toMatrix_ofX_mulVec_cosetState, lX_add_lX]
  -- `P` commutes or anticommutes with `X̄`.
  obtain ⟨σ, hσ, hPX⟩ : ∃ σ : ℂ, σ ^ 2 = 1 ∧ Pauli.toMatrix P * X = σ • (X * Pauli.toMatrix P) := by
    rcases F2.eq_zero_or_eq_one (Symp.form P.toSymp (Pauli.ofX lX : Pauli (G ⊕ G)).toSymp) with
      h | h
    · exact ⟨1, one_pow _, by rw [one_smul]; exact Pauli.toMatrix_mul_eq_iff.2 h⟩
    · exact ⟨-1, by norm_num, by rw [neg_one_smul]; exact Pauli.toMatrix_mul_eq_neg_iff.2 h⟩
  have key : ω • css.cosetState 0 = (σ * ω ^ 7) • css.cosetState 0 := by
    calc ω • css.cosetState 0 = V *ᵥ (X *ᵥ css.cosetState 0) := by
          rw [hX0, conj_mulVec_cosetState_lX]
      _ = c • (Pauli.toMatrix P *ᵥ (X *ᵥ css.cosetState 0)) := hP _ (by rw [hX0]; exact hl)
      _ = σ • (X *ᵥ (c • (Pauli.toMatrix P *ᵥ css.cosetState 0))) := by
          rw [Matrix.mulVec_mulVec, hPX, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.mulVec_smul, smul_comm]
      _ = σ • (X *ᵥ (V *ᵥ css.cosetState 0)) := by rw [hP _ h0]
      _ = (σ * ω ^ 7) • css.cosetState 0 := by
          rw [conj_mulVec_cosetState_zero, Matrix.mulVec_smul, hXl, smul_smul]
  have hω : ω = σ * ω ^ 7 := by
    have := congrFun key 0
    simpa [cosetState_zero_apply] using this
  have hI : Complex.I = σ := by
    rw [← ω_sq, pow_two]
    nth_rewrite 1 [hω]
    rw [mul_assoc, ← pow_succ, ω_pow_eight, mul_one]
  have h1 := hσ
  rw [← hI, Complex.I_sq] at h1
  norm_num at h1

/-! ### Parameters: `[[30, 2, 3]]` -/

theorem ofCheck_inf_ofCheck :
    LinearCode.ofCheck Amat ⊓ LinearCode.ofCheck Bmat = LinearCode.ofGenerator onesRow := by
  have hB : LinearCode.ofGenerator onesRow = LinearCode.ofCheck B14 :=
    LinearCode.ofGenerator_eq_ofCheck_of_mul_eq_one B14_mul_onesRow_transpose B14_mul_inv
      onesRow_mul_inv (by simp)
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [hB, LinearCode.mem_ofCheck, B14_eq, ← Matrix.mulVec_mulVec,
      LinearCode.mem_ofCheck.1 hx.2, Matrix.mulVec_zero]
  · rw [LinearCode.ofGenerator, Submodule.span_le, Set.range_subset_iff]
    intro i
    refine ⟨LinearCode.mem_ofCheck.2 ?_, LinearCode.mem_ofCheck.2 ?_⟩ <;> revert i <;> decide

/-- **The code encodes two logical qubits.** -/
theorem numLogical : css.toStabCode.numLogical = 2 := by
  rw [css, CSSCode.numLogical_abelianTwoBlock, ofCheck_inf_ofCheck,
    LinearCode.finrank_ofGenerator_of_mul_eq_one onesRow_mul_inv, Fintype.card_fin]

/-- The `30` qubits in a row. -/
private def qubitEquiv : (G ⊕ G) ≃ Fin 30 := finSumFinEquiv

private def hzFin : Matrix (Fin 15) (Fin 30) F2 := HZ.submatrix id qubitEquiv.symm

private def hzCols : List ℕ :=
  List.ofFn fun j : Fin 30 => (SyndromePacking.bitmask 15).enc (hzFin.col j)

private theorem lowWeightCheck_hzCols :
    lowWeightCheck (fun s a c => (SyndromePacking.bitmask 15).add s
        ((SyndromePacking.bitmask 15).smul a c))
      (fun s => !(SyndromePacking.bitmask 15).isZero s) [1] hzCols 2
      ((SyndromePacking.bitmask 15).enc 0) false = true := by
  decide

/-- Every nonzero vector of the kernel of the `Z`-checks has weight at least `3`. -/
theorem three_le_minDist_dual_C_Z :
    (3 : ℕ∞) ≤ ClassicalCode.minDist (css.C_Z.dual : Set (G ⊕ G → F2)) := by
  have hfin : ((2 + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (LinearCode.ofCheck hzFin : Set (Fin 30 → F2)) :=
    LinearCode.natCast_le_minDist_ofCheck_of_lowWeightCheck hzFin (SyndromePacking.bitmask 15)
      (by intro a; revert a; decide) rfl lowWeightCheck_hzCols
  change ((3 : ℕ) : ℕ∞) ≤ _
  rw [LinearCode.natCast_le_minDist_iff] at hfin ⊢
  intro x hx hx0
  have hxFin : x ∘ qubitEquiv.symm ∈ LinearCode.ofCheck hzFin := by
    rw [css_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck] at hx
    rw [LinearCode.mem_ofCheck]
    funext i
    have hcomp : (hzFin *ᵥ (x ∘ qubitEquiv.symm)) i = (HZ *ᵥ x) i := by
      simp only [hzFin, Matrix.mulVec, dotProduct, Function.comp_apply]
      exact Fintype.sum_equiv qubitEquiv.symm _ _ fun _ => rfl
    rw [hcomp, hx]
    rfl
  have hx0Fin : x ∘ qubitEquiv.symm ≠ 0 := fun h =>
    hx0 (funext fun q => by simpa using congrFun h (qubitEquiv q))
  have hle := hfin (x ∘ qubitEquiv.symm) hxFin hx0Fin
  rwa [hammingNorm_comp_equiv] at hle

/-- A weight-`3` `X`-logical operator. -/
def logicalX3 : G ⊕ G → F2 := Sum.elim 0 (finsetIndicator {0, 1, 4})

/-- A `Z`-logical operator anticommuting with `logicalX3`. -/
def logicalZ3 : G ⊕ G → F2 :=
  Sum.elim (finsetIndicator {1, 2, 3}) (finsetIndicator {0, 1, 2, 4, 5, 8, 10})

/-- **The distance is `3`.** -/
theorem distance : css.toStabCode.distance = 3 := by
  rw [css, CSSCode.distance_abelianTwoBlock]
  refine le_antisymm ?_ (three_le_minDist_dual_C_Z.trans css.minDist_dual_le_xDistance)
  have hle := CSSCode.xDistance_le_of_anticomm
    (twoBlockMatrixHX_mul_twoBlockMatrixHZ_transpose (circMatrix_mul_comm
      (finsetIndicator aSet) (finsetIndicator bSet)))
    (x := logicalX3) (z := logicalZ3) (by decide) (by decide) (by decide)
  have hwt : hammingNorm logicalX3 = 3 := by decide
  rw [hwt] at hle
  exact hle

end TwoBlockT15

/-! ### The conjecture -/

namespace CSSCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A unitary `U` acts on the code space of `C` as a **logical Clifford gate**: conjugation by
`U` maps every logical Pauli operator (an element of the normalizer of the stabilizer) to an
operator that agrees on the code space with a scalar multiple of a Pauli operator. -/
def IsLogicalClifford (C : CSSCode ι) (U : Matrix (ι → F2) (ι → F2) ℂ) : Prop :=
  ∀ L ∈ C.toStabCode.normalizer, ∃ (P : Pauli ι) (c : ℂ), ∀ ψ ∈ C.toStabCode.codeSpace,
    (U * Pauli.toMatrix L * Uᴴ) *ᵥ ψ = c • (Pauli.toMatrix P *ᵥ ψ)

end CSSCode

/-- **The conjecture of Hopkin et al.** (arXiv:2605.19298, Section on transversal gates,
"Conjecture: Any A2BGA code has transversal gates restricted to the Clifford group."), for codes
of distance at least `3` as in the theorem of Fu et al. that motivates it: every transversal gate
`⨂ u_q` that preserves the code space of an abelian two-block group-algebra code acts on it as a
logical Clifford gate. -/
def A2BGATransversalCliffordConjecture : Prop :=
  ∀ (H : Type) [AddCommGroup H] [Fintype H] [DecidableEq H] (a b : H → F2)
    (u : H ⊕ H → Matrix F2 F2 ℂ), (∀ q, u q ∈ Matrix.unitaryGroup F2 ℂ) →
    3 ≤ (CSSCode.abelianTwoBlock a b).toStabCode.distance →
    (∀ ψ ∈ (CSSCode.abelianTwoBlock a b).toStabCode.codeSpace,
      FT.transversal1 u *ᵥ ψ ∈ (CSSCode.abelianTwoBlock a b).toStabCode.codeSpace) →
    (CSSCode.abelianTwoBlock a b).IsLogicalClifford (FT.transversal1 u)

/-- **The conjecture is false.** The `[[30, 2, 3]]` code `TwoBlockT15.css` on `ℤ₁₅` has the
transversal gate `T^{⊗15} ⊗ I^{⊗15}`, which preserves its code space and acts on it as a logical
non-Clifford gate. -/
theorem not_A2BGATransversalCliffordConjecture : ¬ A2BGATransversalCliffordConjecture := by
  intro h
  have := h TwoBlockT15.G (finsetIndicator TwoBlockT15.aSet) (finsetIndicator TwoBlockT15.bSet)
    TwoBlockT15.gates TwoBlockT15.gates_mem_unitaryGroup
    (by rw [show CSSCode.abelianTwoBlock _ _ = TwoBlockT15.css from rfl, TwoBlockT15.distance])
    (fun ψ hψ => TwoBlockT15.tBlock_mulVec_mem_codeSpace hψ) _
    TwoBlockT15.ofX_lX_mem_normalizer
  exact TwoBlockT15.not_exists_pauli_conj_ofX_lX this
