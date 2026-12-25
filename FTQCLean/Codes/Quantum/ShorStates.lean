/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Repetition
import FTQCLean.Codes.Quantum.Small

/-!
# The logical states of Shor's nine-qubit code

Shor's code stores a qubit in nine qubits, arranged in three blocks of three, with logical basis
`|0_L⟩ = (|000⟩ + |111⟩)^{⊗3} / (2√2)` and `|1_L⟩ = (|000⟩ - |111⟩)^{⊗3} / (2√2)`. These two
states are orthonormal and span the code space of the stabilizer `Shor913.code` of the library.
Consequently the code corrects every error on a single qubit, and every error whose Kraus
operators are linear combinations of single-qubit errors.

The qubit `(b, k)` is qubit `k` of block `b`; the notes number the qubits `1, …, 9` block by
block.

Source: R. Trivedi, *NAT3045: Quantum error correction and fault tolerance* (Summer 2026),
Part 1, Section 1.2 (the logical states and the remark closing the section), and Section 2.1
(the example after Definition 2.4) and Section 2.3 (the example after Definition 2.9).

## Main definitions

* `Shor913.blockState a`: the three-qubit state `|000⟩ + (-1)^a |111⟩`.
* `Shor913.logicalState a`: `|0_L⟩` for `a = 0` and `|1_L⟩` for `a = 1`.
* `Shor913.codeSpan`: the span of `|0_L⟩` and `|1_L⟩`.

## Main statements

* `Shor913.star_logicalState_dotProduct`: `|0_L⟩`, `|1_L⟩` are orthonormal.
* `Shor913.logicalState_mem_codeSpace`, `Shor913.codeSpan_eq_codeSpace`: they lie in and span
  the code space of the stabilizer of Shor's code.
* `Shor913.corrects_siteErrors`, `Shor913.corrects_pauli_weight_le_one`: Shor's code corrects
  every single-qubit error and every linear combination of single-qubit errors.
* `Shor913.toMatrix_Z_mulVec_eq`: `Z₁ ψ = Z₂ ψ` on the code, the example of degeneracy.
-/

open Matrix

namespace Shor913

open Pauli

/-- The three-qubit state `|000⟩ + (-1)^a |111⟩`, not normalized (Trivedi, NAT3045 (2026),
Part 1, Section 1.2). -/
def blockState (a : F2) : (Fin 3 → F2) → ℂ :=
  Pi.single 0 1 + ((-1 : ℂ) ^ a.val) • Pi.single 1 1

/-- The normalization `1 / (2 √2)` of the logical states. -/
noncomputable def normConst : ℂ :=
  ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹

/-- The logical states of Shor's code: `|0_L⟩ = (|000⟩ + |111⟩)^{⊗3} / (2√2)` for `a = 0` and
`|1_L⟩ = (|000⟩ - |111⟩)^{⊗3} / (2√2)` for `a = 1` (Trivedi, NAT3045 (2026), Part 1,
Section 1.2). The amplitude of a configuration `t` is the product over the blocks `b` of the
amplitudes of the block configurations `k ↦ t (b, k)`. -/
noncomputable def logicalState (a : F2) : (Fin 3 × Fin 3 → F2) → ℂ :=
  fun t ↦ normConst * ∏ b, blockState a fun k ↦ t (b, k)

/-- The span of `|0_L⟩` and `|1_L⟩`, Shor's code as the notes define it (Trivedi, NAT3045
(2026), Part 1, Section 1.2). -/
noncomputable def codeSpan : QCode (Fin 3 × Fin 3 → F2) :=
  Submodule.span ℂ (Set.range logicalState)

/-! ### The block states -/

/-- The block configurations `000` and `111` differ. -/
private theorem zero_ne_one_block : (0 : Fin 3 → F2) ≠ 1 := by
  decide

/-- Flipping the three bits of a block multiplies `|000⟩ + (-1)^a |111⟩` by `(-1)^a`. -/
theorem blockState_add_one (a : F2) (x : Fin 3 → F2) :
    blockState a (x + 1) = (-1 : ℂ) ^ a.val * blockState a x := by
  have hs : (-1 : ℂ) ^ a.val * (-1) ^ a.val = 1 := by
    rw [← mul_pow]
    simp
  have h0 : x + 1 = 0 ↔ x = 1 := by
    rw [add_eq_zero_iff_eq_neg, show -(1 : Fin 3 → F2) = 1 by decide]
  have h1 : x + 1 = 1 ↔ x = 0 := by
    rw [add_eq_right]
  simp only [blockState, Pi.add_apply, Pi.smul_apply, Pi.single_apply, h0, h1, smul_eq_mul]
  by_cases hx0 : x = 0
  · simp [hx0]
  · by_cases hx1 : x = 1
    · simp only [hx1, ite_true, mul_one, show ¬ (1 : Fin 3 → F2) = 0 from zero_ne_one_block.symm,
        ite_false, mul_zero, add_zero, zero_add]
      linear_combination -hs
    · simp [hx0, hx1]

/-- Flipping the three bits of a block by `c` multiplies the block state by `(-1)^(a c)`. -/
theorem blockState_add_const (a c : F2) (x : Fin 3 → F2) :
    blockState a (x + fun _ ↦ c) = (-1 : ℂ) ^ (a.val * c.val) * blockState a x := by
  have h01 : ∀ y : F2, y = 0 ∨ y = 1 := by decide
  rcases h01 c with rfl | rfl
  · simp [show (fun _ : Fin 3 ↦ (0 : F2)) = 0 from rfl]
  · rw [show (fun _ : Fin 3 ↦ (1 : F2)) = 1 from rfl, blockState_add_one, ZMod.val_one, mul_one]

/-- The block state vanishes off `|000⟩` and `|111⟩`. -/
theorem eq_zero_or_eq_one_of_blockState_ne_zero {a : F2} {x : Fin 3 → F2}
    (h : blockState a x ≠ 0) : x = 0 ∨ x = 1 := by
  by_contra hx
  push Not at hx
  exact h (by simp [blockState, hx.1, hx.2])

/-- The inner product of two block states: `2` for equal signs and `0` otherwise. -/
theorem star_blockState_dotProduct (a a' : F2) :
    star (blockState a) ⬝ᵥ blockState a' = if a = a' then 2 else 0 := by
  have h01 : star (Pi.single (0 : Fin 3 → F2) (1 : ℂ)) ⬝ᵥ Pi.single 1 1 = 0 := by
    rw [star_single_dotProduct_single, ite_eq_right zero_ne_one_block]
  have h10 : star (Pi.single (1 : Fin 3 → F2) (1 : ℂ)) ⬝ᵥ Pi.single 0 1 = 0 := by
    rw [star_single_dotProduct_single, ite_eq_right zero_ne_one_block.symm]
  simp only [blockState, star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, h01, h10, star_single_dotProduct_single, ite_true, zero_add, smul_eq_mul,
    mul_one, star_pow, star_neg, star_one]
  have hF2 : ∀ x : F2, x = 0 ∨ x = 1 := by decide
  rcases hF2 a with rfl | rfl <;> rcases hF2 a' with rfl | rfl <;> norm_num [ZMod.val_one]

/-! ### Orthonormality -/

/-- `|1 / (2 √2)|² · 8 = 1`. -/
private theorem star_normConst_mul_normConst : star normConst * normConst * 8 = 1 := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : (2 * Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  rw [normConst, ← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_eq_one]
  field_simp
  nlinarith [h2]

/-- **`|0_L⟩` and `|1_L⟩` are orthonormal** (Trivedi, NAT3045 (2026), Part 1, Section 1.2). -/
theorem star_logicalState_dotProduct (a a' : F2) :
    star (logicalState a) ⬝ᵥ logicalState a' = if a = a' then 1 else 0 := by
  have hsum : (∑ t : Fin 3 × Fin 3 → F2,
      (∏ b, star (blockState a fun k ↦ t (b, k))) * ∏ b, blockState a' fun k ↦ t (b, k)) =
      ∏ _b : Fin 3, (if a = a' then (2 : ℂ) else 0) := by
    rw [← (Equiv.curry (Fin 3) (Fin 3) F2).symm.sum_comp]
    calc _ = ∑ g : Fin 3 → Fin 3 → F2, ∏ b, star (blockState a (g b)) * blockState a' (g b) :=
          Finset.sum_congr rfl fun g _ ↦ (Finset.prod_mul_distrib).symm
      _ = ∏ b : Fin 3, ∑ x, star (blockState a x) * blockState a' x :=
          (Fintype.prod_sum fun _ x ↦ star (blockState a x) * blockState a' x).symm
      _ = _ := Finset.prod_congr rfl fun b _ ↦ star_blockState_dotProduct a a'
  simp only [dotProduct, logicalState, Pi.star_apply, star_mul, star_prod]
  simp_rw [show ∀ x y z w : ℂ, y * x * (z * w) = (z * y) * (x * w) from fun _ _ _ _ ↦ by ring]
  rw [← Finset.mul_sum, hsum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  by_cases h : a = a'
  · simp only [h, ite_true]
    linear_combination star_normConst_mul_normConst
  · simp [h]

/-! ### The code space -/

/-- The `Z` checks of Shor's code vanish on configurations that are constant on each block. -/
private theorem HZ_row_dotProduct_blockConst (c : Fin 3 → F2) (j : Fin 3 × Fin 2) :
    HZ.row j ⬝ᵥ (fun p ↦ c p.1) = 0 := by
  revert c j
  decide

/-- **`|0_L⟩` and `|1_L⟩` are codewords** of the stabilizer `Shor913.code`: they are fixed by
the six `Z` checks and the two `X` checks (Trivedi, NAT3045 (2026), Part 1, Section 1.2). -/
theorem logicalState_mem_codeSpace (a : F2) : logicalState a ∈ code.codeSpace := by
  refine (CSSCode.ofCheck_isGeneratedBy HX HZ HX_mul_transpose_HZ).mem_codeSpace_iff.2 ?_
  have hs : (-1 : ℂ) ^ a.val * (-1) ^ a.val = 1 := by
    rw [← mul_pow]
    simp
  rintro (i | j) <;> funext t
  · rw [CSSCode.checkGenerators_inl, toMatrix_ofX_mulVec_apply]
    have hb : ∀ b : Fin 3, (fun k ↦ (t + HX.row i) (b, k)) =
        (fun k ↦ t (b, k)) + fun _ ↦ HX.row i (b, 0) := fun b ↦ by
      funext k
      fin_cases i <;> simp [HX]
    have hprod : ∏ b, blockState a (fun k ↦ (t + HX.row i) (b, k)) =
        ∏ b, ((-1 : ℂ) ^ (a.val * (HX.row i (b, 0)).val) * blockState a fun k ↦ t (b, k)) :=
      Finset.prod_congr rfl fun b _ ↦ by rw [hb b, blockState_add_const]
    have hr : ∏ b : Fin 3, (-1 : ℂ) ^ (a.val * (HX.row i (b, 0)).val) = 1 := by
      have h2 : ∀ i, ∑ b : Fin 3, (HX.row i (b, 0)).val = 2 := by decide
      rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, h2, pow_mul, sq, hs]
    simp only [logicalState]
    rw [hprod, Finset.prod_mul_distrib, hr, one_mul]
  · rw [CSSCode.checkGenerators_inr, toMatrix_ofZ_mulVec_apply]
    by_cases h0 : logicalState a t = 0
    · rw [h0, mul_zero]
    · have hblock : ∀ b, blockState a (fun k ↦ t (b, k)) ≠ 0 := fun b hb ↦
        h0 (by rw [logicalState, Finset.prod_eq_zero (Finset.mem_univ b) hb, mul_zero])
      have ht : t = fun p ↦ t (p.1, 0) := by
        funext ⟨b, k⟩
        rcases eq_zero_or_eq_one_of_blockState_ne_zero (hblock b) with h | h
        · exact (congrFun h k).trans (congrFun h 0).symm
        · exact (congrFun h k).trans (congrFun h 0).symm
      have hz : HZ.row j ⬝ᵥ t = 0 := by
        rw [ht]
        exact HZ_row_dotProduct_blockConst (fun b ↦ t (b, 0)) j
      rw [hz]
      simp

/-- **`|0_L⟩` and `|1_L⟩` span the code space** of the stabilizer `Shor913.code` (Trivedi,
NAT3045 (2026), Part 1, Section 1.2): the code defined by the logical states of the notes is
the code of the stabilizer of the library. -/
theorem codeSpan_eq_codeSpace : codeSpan = code.codeSpace := by
  have hli : LinearIndependent ℂ logicalState := by
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    have h := congrArg (star (logicalState a) ⬝ᵥ ·) hg
    simp only [dotProduct_sum, dotProduct_smul, star_logicalState_dotProduct, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      dotProduct_zero] at h
    exact h
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [codeSpan, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact logicalState_mem_codeSpace a
  · rw [codeSpan, finrank_span_eq_card hli, code.finrank_codeSpace, numLogical_code]
    rfl

/-- Shor's code, spanned by `|0_L⟩` and `|1_L⟩`, has distance `3`: it is a `[[9, 1, 3]]` code
(Trivedi, NAT3045 (2026), Part 1, Section 2.3, the example after Definition 2.9). -/
theorem distance_codeSpan :
    QCode.distance (X := fun _ : Fin 3 × Fin 3 ↦ F2) codeSpan = 3 := by
  rw [codeSpan_eq_codeSpace, StabCode.distance_codeSpace, distance_code]

/-- **Shor's code corrects every single-qubit error** (Trivedi, NAT3045 (2026), Part 1,
Section 1.2 and the remark closing it): the Knill–Laflamme conditions hold for all errors on at
most one qubit, that is, for every linear combination of `1` and the operators `X_i`, `Y_i`,
`Z_i`. Hence it corrects every channel whose Kraus operators are such combinations. -/
theorem corrects_siteErrors :
    QCode.Corrects codeSpan
      (ManyBody.weightAtMostOperators (fun _ : Fin 3 × Fin 3 ↦ F2) 1 :
        Set (Matrix (Fin 3 × Fin 3 → F2) (Fin 3 × Fin 3 → F2) ℂ)) := by
  rw [codeSpan_eq_codeSpace]
  exact QCode.distGE_iff_corrects_siteErrors.1 (StabCode.distGE_codeSpace_iff.2 distGE_code)

/-- Shor's code corrects every Pauli error on at most one qubit (Trivedi, NAT3045 (2026),
Part 1, Section 1.2: protection against single-qubit `X`, `Z` and `Y` errors). -/
theorem corrects_pauli_weight_le_one :
    QCode.Corrects codeSpan (toMatrix '' {P : Pauli (Fin 3 × Fin 3) | P.weight ≤ 1}) :=
  QCode.corrects_siteErrors_iff_pauli.1 corrects_siteErrors

/-- Phase flips on two qubits of the same block act in the same way on Shor's code,
`Z₁ ψ = Z₂ ψ`, which makes the code degenerate (Trivedi, NAT3045 (2026), Part 1, the example
after Definition 2.4). -/
theorem toMatrix_Z_mulVec_eq (b : Fin 3) (k : Fin 2) {ψ : (Fin 3 × Fin 3 → F2) → ℂ}
    (hψ : ψ ∈ codeSpan) :
    toMatrix (Pauli.Z (b, k.castSucc)) *ᵥ ψ = toMatrix (Pauli.Z (b, k.succ)) *ᵥ ψ := by
  rw [codeSpan_eq_codeSpace] at hψ
  have hg : toMatrix (ofZ (HZ.row (b, k))) *ᵥ ψ = ψ :=
    (CSSCode.ofCheck_isGeneratedBy HX HZ HX_mul_transpose_HZ).mem_codeSpace_iff.1 hψ (.inr (b, k))
  have hZ : ∀ (b : Fin 3) (k : Fin 2), (Pauli.Z (b, k.castSucc) : Pauli (Fin 3 × Fin 3)) =
      Pauli.Z (b, k.succ) * ofZ (HZ.row (b, k)) := by
    decide
  rw [hZ, map_mul, ← mulVec_mulVec, hg]

end Shor913
