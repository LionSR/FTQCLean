/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.TwoBlockTransversalT

/-!
# An abelian two-block code with a transversal gate of the fourth level

The construction of `FTQCLean.Codes.Quantum.TwoBlockTransversalT` one step up. Let `G = ℤ₃₁`,
`a` the m-sequence of `x⁵ + x² + 1` (weight `16`) and `b = 1 + x + ⋯ + x¹⁵` (weight `16`). The
abelian two-block code `TwoBlockSqrtT31.css` is `[[62, 2, 3]]`, and the transversal gate
`√T^{⊗31} ⊗ I^{⊗31}`, with `√T = R_{π/16}` (a gate of the fourth level of the Clifford hierarchy),
preserves its code space. It fixes `|0̄⟩` and multiplies `|l̄⟩` by `e^{-iπ/8}` up to a global phase,
and its logical action is not Clifford (`TwoBlockSqrtT31.not_exists_pauli_conj_ofX_lX`).
`not_A2BGATransversalCliffordConjecture_sqrtT` is a second refutation of the conjecture of
Hopkin et al. (arXiv:2605.19298).

The first block of every `X`-logical candidate lies in the punctured Reed–Muller code `R*(1, 5)`
and that of every `X`-stabilizer in the simplex code, whose words have weight `0` or `16`, so the
weight of the first block is constant modulo `16` on each coset of the stabilizers.

## Not proved here

That the logical action lies in the fourth level of the hierarchy and not in the third: only the
eigenvalues on `|0̄⟩` and `|l̄⟩` and the failure of the Clifford property are proved.
-/

open Matrix Finset

namespace TwoBlockSqrtT31

/-- The group `ℤ₃₁`. -/
abbrev G := ZMod 31

/-- A binary matrix from a list of row bit masks. -/
def bitMat (r c : ℕ) (rows : List ℕ) : Matrix (Fin r) (Fin c) F2 :=
  Matrix.of fun i j => if (rows.getD i 0).testBit j then 1 else 0

/-- `a`: an m-sequence of period `31` (of `x⁵ + x² + 1`), of weight `16`. -/
def aSet : Finset G := {0, 5, 8, 10, 11, 14, 15, 16, 17, 18, 22, 23, 25, 26, 27, 29}

/-- `b = 1 + x + ⋯ + x¹⁵`. -/
def bSet : Finset G := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}

/-- The code `[[62, 2, 3]]`. -/
def css : CSSCode (G ⊕ G) :=
  CSSCode.abelianTwoBlock (finsetIndicator aSet) (finsetIndicator bSet)

/-- Generator matrix of the punctured Reed–Muller code `R*(1, 5)`, in the cyclic order. -/
def Gr : Matrix (Fin 6) G F2 :=
  bitMat 6 31 [377253537, 754507074, 1509014148, 631184296, 1262368592, 2147483647]

/-- Check matrix of the same code. -/
def HR : Matrix (Fin 25) G F2 :=
  bitMat 25 31 [123, 141, 282, 564, 1043, 2086, 4151, 8213, 16426, 32815, 65573, 131121, 262169,
    524338, 1048607, 2097214, 4194311, 8388622, 16777244, 33554488, 67108875, 134217750, 268435500,
    536870947, 1073741885]

def BR : Matrix G (Fin 25) F2 :=
  bitMat 31 25 [30932992, 6815744, 13631488, 27262976, 9961472, 19922944, 28835841, 11010050,
    22020100, 24641544, 19398672, 25690144, 13107264, 26214528, 16253184, 32506368, 3671040,
    7342080,
    14684160, 29368320, 5783552, 11567104, 23134208, 18481152, 32243712, 0, 0, 0, 0, 0, 0]

def BG : Matrix G (Fin 6) F2 :=
  bitMat 31 6 [62, 2, 4, 55, 16, 63, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0]

def Cz : Matrix (Fin 25) G F2 :=
  bitMat 25 31 [8061051, 9240717, 18481434, 36962868, 68355091, 136710182, 272044087, 538255381,
    1070972885, 3113006, 2359335, 3342389, 1900561, 3801122, 983103, 1966206, 4653191, 9306382,
    18612764, 37225528, 67831819, 135663638, 271327276, 539181091, 1069711298]

def Dm : Matrix G (Fin 6) F2 :=
  bitMat 31 6 [21, 10, 20, 8, 16, 1, 2, 4, 9, 18, 5, 11, 22, 12, 25, 19, 7, 15, 31, 30, 28, 24, 17,
    3, 6, 13, 27, 23, 14, 29, 26]

/-- Thirty rows of `circMatrix b`. -/
def B14 : Matrix (Fin 30) G F2 :=
  bitMat 30 31 [2147418113, 2147352579, 2147221511, 2146959375, 2146435103, 2145386559, 2143289471,
    2139095295, 2130706943, 2113930239, 2080376831, 2013270015, 1879056383, 1610629119, 1073774591,
    65535, 131070, 262140, 524280, 1048560, 2097120, 4194240, 8388480, 16776960, 33553920, 67107840,
    134215680, 268431360, 536862720, 1073725440]

def B14inv : Matrix G (Fin 30) F2 :=
  bitMat 31 30 [1073692670, 1073659901, 1073594363, 1073463287, 1073201135, 1072676831, 1071628223,
    1069531007, 1065336575, 1056947711, 1040169983, 1006614527, 939503615, 805281791, 536870911,
    49152, 1073659902, 1073594365, 1073463291, 1073201143, 1072676847, 1071628255, 1069531071,
    1065336703, 1056947967, 1040170495, 1006615551, 939505663, 805285887, 536846335, 0]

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

theorem HR_mul_BR : HR * BR = 1 := by decide +kernel
theorem Gr_mul_BG : Gr * BG = 1 := by decide +kernel
theorem HR_mul_Gr_transpose : HR * Grᵀ = 0 := by decide +kernel
theorem B14_mul_inv : B14 * B14inv = 1 := by decide +kernel
theorem onesRow_mul_inv : onesRow * onesInv = 1 := by decide +kernel
theorem B14_mul_onesRow_transpose : B14 * onesRowᵀ = 0 := by decide +kernel

/-- The rows of `HR` are combinations of the `Z`-checks supported on the first block. -/
theorem Cz_mul_HZ : Cz * HZ = Matrix.of fun i p => Sum.elim (HR i) 0 p := by decide +kernel

/-- Every row of `A` lies in the simplex code spanned by the first five rows of `Gr`. -/
theorem Amat_eq : Amat = Dm * Gr := by decide +kernel

theorem Dm_five (g : G) : Dm g 5 = 0 := by revert g; decide +kernel

/-- The rows of `B14` are rows of `B`. -/
theorem B14_eq :
    B14 = (Matrix.of fun (i : Fin 30) (g : G) => if g = (i : G) then (1 : F2) else 0) * Bmat := by
  decide +kernel

theorem weight_vecMul_Gr (e : Fin 6 → F2) :
    hammingNorm (e ᵥ* Gr) % 16 = if e 5 = 1 then 15 else 0 := by
  revert e; decide +kernel

/-! ### The first block of logical operators and of stabilizers -/

theorem css_C_X : css.C_X = LinearCode.ofGenerator HX := rfl
theorem css_C_Z : css.C_Z = LinearCode.ofGenerator HZ := rfl

/-- The first block of a vector on both blocks. -/
def proj1 (u : G ⊕ G → F2) : G → F2 := fun g => u (Sum.inl g)

theorem proj1_add (u v : G ⊕ G → F2) : proj1 (u + v) = proj1 u + proj1 v := rfl

theorem RM_eq : LinearCode.ofGenerator Gr = LinearCode.ofCheck HR :=
  LinearCode.ofGenerator_eq_ofCheck_of_mul_eq_one HR_mul_Gr_transpose HR_mul_BR Gr_mul_BG
    (by simp)

/-- The first block of an `X`-logical candidate lies in `R*(1, 5)`. -/
theorem exists_proj1_of_mem_dual {u : G ⊕ G → F2} (hu : u ∈ css.C_Z.dual) :
    ∃ e : Fin 6 → F2, e ᵥ* Gr = proj1 u := by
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
    ∃ e : Fin 6 → F2, e 5 = 0 ∧ e ᵥ* Gr = proj1 s := by
  rw [css_C_X, LinearCode.mem_ofGenerator] at hs
  obtain ⟨c, rfl⟩ := hs
  refine ⟨c ᵥ* Dm, ?_, ?_⟩
  · simp [Matrix.vecMul, dotProduct, Dm_five]
  · rw [Matrix.vecMul_vecMul, ← Amat_eq]
    funext g
    simp [Matrix.vecMul, dotProduct, proj1]

/-- On every coset `u + C_X` of an `X`-logical candidate, the weight of the first block is
constant modulo `16`. -/
theorem weight_proj1_mod_sixteen {u s : G ⊕ G → F2} (hu : u ∈ css.C_Z.dual) (hs : s ∈ css.C_X) :
    hammingNorm (proj1 (u + s)) % 16 = hammingNorm (proj1 u) % 16 := by
  obtain ⟨e, he⟩ := exists_proj1_of_mem_dual hu
  obtain ⟨e', he'4, he'⟩ := exists_proj1_of_mem_C_X hs
  rw [proj1_add, ← he, ← he', ← Matrix.add_vecMul, weight_vecMul_Gr, weight_vecMul_Gr]
  simp [he'4]

/-! ### The transversal gate -/

/-- The diagonal entries of `R_θ^{⊗ι}`. -/
theorem piKron_rot_apply_self {ι : Type*} [Fintype ι] (θ : ℝ) (t : ι → F2) :
    (Matrix.piKron fun _ : ι => Qubit.rot θ) t t =
      Complex.exp (-((Fintype.card ι : ℕ) : ℂ) * θ * Complex.I) *
        Complex.exp ((hammingNorm t : ℂ) * (2 * θ) * Complex.I) := by
  rw [Matrix.piKron_apply]
  simp only [Qubit.rot, Matrix.diagonal_apply_eq]
  have hfac : ∀ i : ι,
      Complex.exp ((-1 : ℂ) ^ ((t i).val + 1) * θ * Complex.I) =
        Complex.exp (-(θ : ℂ) * Complex.I + ((t i).val : ℂ) * (2 * θ) * Complex.I) := by
    intro i
    congr 1
    rcases F2.eq_zero_or_eq_one (t i) with h | h <;> rw [h]
    · simp only [show (0 : F2).val = 0 from rfl, zero_add, pow_one, Nat.cast_zero, zero_mul]
      ring
    · simp only [show (1 : F2).val = 1 from rfl, show (-1 : ℂ) ^ (1 + 1) = 1 by norm_num,
        Nat.cast_one, one_mul]
      ring
  simp_rw [hfac, ← Complex.exp_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, ← Complex.exp_add]
  congr 1
  have hw : (hammingNorm t : ℂ) = ∑ i, ((t i).val : ℂ) := by
    rw [hammingNorm, ← Nat.cast_sum]
    congr 1
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases F2.eq_zero_or_eq_one (t i) with h | h
    · simp [h]
    · simp [h, show (1 : F2).val = 1 from rfl]
  rw [hw]
  ring



/-- The single-qubit gates: `√T = R_{π/16}` on every qubit of the first block and the identity on
every qubit of the second. -/
noncomputable def gates : G ⊕ G → Matrix F2 F2 ℂ :=
  Sum.elim (fun _ => Qubit.rot (Real.pi / 16)) (fun _ => 1)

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

/-- The transversal gate `√T^{⊗31} ⊗ I^{⊗31}`. -/
noncomputable def tBlock : Matrix ((G ⊕ G) → F2) ((G ⊕ G) → F2) ℂ := FT.transversal1 gates

/-- `ω = e^{iπ/8}`. -/
noncomputable def ω : ℂ := Complex.exp (↑(Real.pi / 8) * Complex.I)

/-- The global phase `e^{-31iπ/16}` of `tBlock`. -/
noncomputable def c0 : ℂ :=
  Complex.exp (-((Fintype.card G : ℕ) : ℂ) * (Real.pi / 16) * Complex.I)

theorem ω_pow_sixteen : ω ^ 16 = 1 := by
  rw [ω, ← Complex.exp_natCast_mul, ← Complex.exp_two_pi_mul_I]
  congr 1
  push_cast
  ring

theorem ω_pow_four : ω ^ 4 = Complex.I := by
  rw [ω, ← Complex.exp_natCast_mul,
    show ((4 : ℕ) : ℂ) * (↑(Real.pi / 8) * Complex.I) = ↑Real.pi / 2 * Complex.I by push_cast; ring]
  exact Complex.exp_pi_div_two_mul_I

theorem ω_pow_mod (n : ℕ) : ω ^ n = ω ^ (n % 16) := by
  conv_lhs => rw [← Nat.div_add_mod n 16]
  rw [pow_add, pow_mul, ω_pow_sixteen, one_pow, one_mul]

theorem star_mul_self_exp (x : ℝ) :
    star (Complex.exp (x * Complex.I)) * Complex.exp (x * Complex.I) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp [Complex.conj_ofReal, Complex.conj_I]

theorem star_c0_mul : star c0 * c0 = 1 := by
  have h := star_mul_self_exp (-((Fintype.card G : ℕ) : ℝ) * (Real.pi / 16))
  rw [c0]
  convert h using 3 <;> push_cast <;> ring

theorem star_ω_mul : star ω * ω = 1 := star_mul_self_exp _

theorem star_ω : star ω = ω ^ 15 := by
  calc star ω = star ω * ω ^ 16 := by rw [ω_pow_sixteen, mul_one]
    _ = (star ω * ω) * ω ^ 15 := by ring
    _ = ω ^ 15 := by rw [star_ω_mul, one_mul]

/-- **Diagonal form.** `√T^{⊗31} ⊗ I^{⊗31}` multiplies `|y⟩` by `e^{-31iπ/16} ω^{|y₁|}`, where `y₁`
is the first block of `y`. -/
theorem tBlock_eq_diagonal :
    tBlock = Matrix.diagonal fun y => c0 * ω ^ (hammingNorm (proj1 y) % 16) := by
  ext t s
  rw [tBlock, FT.transversal1, Matrix.piKron_apply, Matrix.diagonal_apply]
  by_cases hts : t = s
  · subst hts
    simp only [↓reduceIte]
    rw [Fintype.prod_sum_type]
    have h2 : ∏ g : G, gates (Sum.inr g) (t (Sum.inr g)) (t (Sum.inr g)) = 1 :=
      Finset.prod_eq_one fun g _ => Matrix.one_apply_eq _
    have h1 : ∏ g : G, gates (Sum.inl g) (t (Sum.inl g)) (t (Sum.inl g)) =
        (Matrix.piKron fun _ : G => Qubit.rot (Real.pi / 16)) (proj1 t) (proj1 t) := by
      rw [Matrix.piKron_apply]
      rfl
    rw [h2, mul_one, h1, piKron_rot_apply_self, ← ω_pow_mod, c0, ω, ← Complex.exp_natCast_mul]
    have h3 : (hammingNorm (proj1 t) : ℂ) * (2 * ↑(Real.pi / 16)) * Complex.I =
        ((hammingNorm (proj1 t) : ℕ) : ℂ) * (↑(Real.pi / 8) * Complex.I) := by
      push_cast
      ring
    have h4 : -((Fintype.card G : ℕ) : ℂ) * ↑(Real.pi / 16) * Complex.I =
        -((Fintype.card G : ℕ) : ℂ) * (↑Real.pi / 16) * Complex.I := by
      push_cast
      ring
    rw [h3, h4]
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
    Matrix.diagonal (fun y => f (hammingNorm (proj1 y) % 16)) *ᵥ css.cosetState u =
      f (hammingNorm (proj1 u) % 16) • css.cosetState u := by
  funext y
  rw [Matrix.mulVec_diagonal]
  simp only [Pi.smul_apply, smul_eq_mul, CSSCode.cosetState]
  split_ifs with h
  · have hw := weight_proj1_mod_sixteen hu h
    rw [add_sub_cancel] at hw
    rw [hw]
  · simp

theorem tBlock_mulVec_cosetState {u : G ⊕ G → F2} (hu : u ∈ css.C_Z.dual) :
    tBlock *ᵥ css.cosetState u = (c0 * ω ^ (hammingNorm (proj1 u) % 16)) • css.cosetState u := by
  rw [tBlock_eq_diagonal]
  exact diagonal_mulVec_cosetState (fun k => c0 * ω ^ k) hu

theorem tBlock_conjTranspose_mulVec_cosetState {u : G ⊕ G → F2} (hu : u ∈ css.C_Z.dual) :
    tBlockᴴ *ᵥ css.cosetState u =
      star (c0 * ω ^ (hammingNorm (proj1 u) % 16)) • css.cosetState u := by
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

/-- An `X`-logical operator: the all-ones vector on the first block, of weight `31`. -/
def lX : G ⊕ G → F2 := Sum.elim (fun _ => 1) 0

theorem lX_mem : lX ∈ css.C_Z.dual := by
  rw [css_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  decide +kernel

theorem weight_lX : hammingNorm (proj1 lX) % 16 = 15 := by decide +kernel

theorem lX_add_lX : lX + lX = 0 := by decide +kernel

theorem weight_zero : hammingNorm (proj1 (0 : G ⊕ G → F2)) % 16 = 0 := by decide +kernel

theorem cosetState_zero_apply : css.cosetState 0 0 = 1 := by
  simp [CSSCode.cosetState, css.C_X.zero_mem]

/-- The Pauli operator `X̄ = X^{lX}` is a logical operator: it lies in the normalizer. -/
theorem ofX_lX_mem_normalizer : (Pauli.ofX lX : Pauli (G ⊕ G)) ∈ css.toStabCode.normalizer :=
  CSSCode.ofX_mem_normalizer_toStabCode_iff.2 lX_mem

/-- `√T^{⊗31} ⊗ I^{⊗31}` conjugates `X̄` into an operator that maps `|0̄⟩` to `ω¹⁵ |l̄⟩`. -/
theorem conj_mulVec_cosetState_zero :
    (tBlock * Pauli.toMatrix (Pauli.ofX lX) * tBlockᴴ) *ᵥ css.cosetState 0 =
      ω ^ 15 • css.cosetState lX := by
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
    show 15 * 15 % 16 = 1 from rfl, pow_one]

/-- **The logical action of `√T^{⊗31} ⊗ I^{⊗31}` is not Clifford.** Conjugation by the gate maps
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
  have key : ω • css.cosetState 0 = (σ * ω ^ 15) • css.cosetState 0 := by
    calc ω • css.cosetState 0 = V *ᵥ (X *ᵥ css.cosetState 0) := by
          rw [hX0, conj_mulVec_cosetState_lX]
      _ = c • (Pauli.toMatrix P *ᵥ (X *ᵥ css.cosetState 0)) := hP _ (by rw [hX0]; exact hl)
      _ = σ • (X *ᵥ (c • (Pauli.toMatrix P *ᵥ css.cosetState 0))) := by
          rw [Matrix.mulVec_mulVec, hPX, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.mulVec_smul, smul_comm]
      _ = σ • (X *ᵥ (V *ᵥ css.cosetState 0)) := by rw [hP _ h0]
      _ = (σ * ω ^ 15) • css.cosetState 0 := by
          rw [conj_mulVec_cosetState_zero, Matrix.mulVec_smul, hXl, smul_smul]
  have hω : ω = σ * ω ^ 15 := by
    have := congrFun key 0
    simpa [cosetState_zero_apply] using this
  have h2 : ω ^ 2 = σ := by
    rw [pow_two]
    nth_rewrite 1 [hω]
    rw [mul_assoc, ← pow_succ, ω_pow_sixteen, mul_one]
  have h4 : Complex.I = 1 := by
    rw [← ω_pow_four, show ω ^ 4 = (ω ^ 2) ^ 2 by ring, h2, hσ]
  simp [Complex.ext_iff] at h4

/-! ### Parameters: `[[62, 2, 3]]` -/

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
    refine ⟨LinearCode.mem_ofCheck.2 ?_, LinearCode.mem_ofCheck.2 ?_⟩ <;> revert i <;>
      decide +kernel

/-- **The code encodes two logical qubits.** -/
theorem numLogical : css.toStabCode.numLogical = 2 := by
  rw [css, CSSCode.numLogical_abelianTwoBlock, ofCheck_inf_ofCheck,
    LinearCode.finrank_ofGenerator_of_mul_eq_one onesRow_mul_inv, Fintype.card_fin]

/-- The `62` qubits in a row. -/
private def qubitEquiv : (G ⊕ G) ≃ Fin 62 := finSumFinEquiv

private def hzFin : Matrix (Fin 31) (Fin 62) F2 := HZ.submatrix id qubitEquiv.symm

private def hzCols : List ℕ :=
  List.ofFn fun j : Fin 62 => (SyndromePacking.bitmask 31).enc (hzFin.col j)

private theorem lowWeightCheck_hzCols :
    lowWeightCheck (fun s a c => (SyndromePacking.bitmask 31).add s
        ((SyndromePacking.bitmask 31).smul a c))
      (fun s => !(SyndromePacking.bitmask 31).isZero s) [1] hzCols 2
      ((SyndromePacking.bitmask 31).enc 0) false = true := by
  decide +kernel

/-- Every nonzero vector of the kernel of the `Z`-checks has weight at least `3`. -/
theorem three_le_minDist_dual_C_Z :
    (3 : ℕ∞) ≤ ClassicalCode.minDist (css.C_Z.dual : Set (G ⊕ G → F2)) := by
  have hfin : ((2 + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (LinearCode.ofCheck hzFin : Set (Fin 62 → F2)) :=
    LinearCode.natCast_le_minDist_ofCheck_of_lowWeightCheck hzFin (SyndromePacking.bitmask 31)
      (by intro a; revert a; decide +kernel) rfl lowWeightCheck_hzCols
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
def logicalX3 : G ⊕ G → F2 := Sum.elim 0 (finsetIndicator {0, 1, 18})

/-- A `Z`-logical operator anticommuting with `logicalX3`. -/
def logicalZ3 : G ⊕ G → F2 :=
  Sum.elim (finsetIndicator {0, 3})
    (finsetIndicator {0, 1, 2, 5, 9, 11, 13, 14, 15, 16, 18, 19, 21, 24, 25})

/-- **The distance is `3`.** -/
theorem distance : css.toStabCode.distance = 3 := by
  rw [css, CSSCode.distance_abelianTwoBlock]
  refine le_antisymm ?_ (three_le_minDist_dual_C_Z.trans css.minDist_dual_le_xDistance)
  have hle := CSSCode.xDistance_le_of_anticomm
    (twoBlockMatrixHX_mul_twoBlockMatrixHZ_transpose (circMatrix_mul_comm
      (finsetIndicator aSet) (finsetIndicator bSet)))
    (x := logicalX3) (z := logicalZ3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hwt : hammingNorm logicalX3 = 3 := by decide +kernel
  rw [hwt] at hle
  exact hle

end TwoBlockSqrtT31


/-- **A second counterexample** to the conjecture of Hopkin et al. (arXiv:2605.19298), with a
transversal gate from the fourth level of the Clifford hierarchy. -/
theorem not_A2BGATransversalCliffordConjecture_sqrtT : ¬ A2BGATransversalCliffordConjecture := by
  intro h
  have := h TwoBlockSqrtT31.G (finsetIndicator TwoBlockSqrtT31.aSet)
    (finsetIndicator TwoBlockSqrtT31.bSet) TwoBlockSqrtT31.gates
    TwoBlockSqrtT31.gates_mem_unitaryGroup
    (by rw [show CSSCode.abelianTwoBlock _ _ = TwoBlockSqrtT31.css from rfl,
      TwoBlockSqrtT31.distance])
    (fun ψ hψ => TwoBlockSqrtT31.tBlock_mulVec_mem_codeSpace hψ) _
    TwoBlockSqrtT31.ofX_lX_mem_normalizer
  exact TwoBlockSqrtT31.not_exists_pauli_conj_ofX_lX this
