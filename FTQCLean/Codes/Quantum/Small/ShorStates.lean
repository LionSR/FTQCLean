/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Small.Repetition
import FTQCLean.Codes.Quantum.Small.CanonicalCodes

/-!
# The codewords of the nine-qubit code

The nine-qubit code of §2.3 stores a qubit in nine qubits, arranged in three blocks of three,
with encoded basis `|0̄⟩ = (|000⟩ + |111⟩)^{⊗3} / (2√2)` and
`|1̄⟩ = (|000⟩ - |111⟩)^{⊗3} / (2√2)` (eqs. (2.16)–(2.17)). These two states are orthonormal
and span the code space of the stabilizer of Table 3.1 (§3.1), `Shor913.code` of the library.
Consequently the code space is two-dimensional, the code corrects every error on a single qubit,
and, as the last sentence of §2.3 says, one `X` error and one `Z` error on any pair of qubits.
A phase error on one block moves the code space to a subspace orthogonal to it, and the subspaces
for different blocks are orthogonal to each other. Phase errors on two qubits of one block act in
the same way on the code (eqs. (2.64)–(2.65)).

The qubit `(b, k)` is qubit `k` of block `b`; the book numbers the qubits `1, …, 9` block by
block, so its `Z₁`, `Z₂` are `Pauli.Z (0, 0)`, `Pauli.Z (0, 1)`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), §2.3, eqs. (2.16)–(2.17), §2.5.2, eqs. (2.64)–(2.65), §3.1, Table 3.1.

## Main definitions

* `Shor913.blockState a`: the three-qubit state `|000⟩ + (-1)^a |111⟩`.
* `Shor913.logicalState a`: `|0̄⟩` for `a = 0` and `|1̄⟩` for `a = 1`.
* `Shor913.codeSpan`: the span of `|0̄⟩` and `|1̄⟩`.

## Main statements

* `Shor913.star_logicalState_dotProduct`: `|0̄⟩`, `|1̄⟩` are orthonormal.
* `Shor913.logicalState_mem_codeSpace`, `Shor913.codeSpan_eq_codeSpace`: they lie in and span
  the code space of the stabilizer of Table 3.1.
* `Shor913.finrank_codeSpan`: the code space is two-dimensional.
* `Shor913.corrects_siteErrors`, `Shor913.corrects_pauli_weight_le_one`: the code corrects
  every single-qubit error, in particular the errors `I, Xᵢ, Yᵢ, Zᵢ`.
* `CSSCode.correctsPaulis_of_xDistGE_of_zDistGE`, `Shor913.corrects_one_X_one_Z`: one `X`
  error and one `Z` error on any pair of qubits are corrected.
* `Shor913.star_dotProduct_toMatrix_Z_mulVec`, `Shor913.star_toMatrix_Z_mulVec_dotProduct`: the
  orthogonality of the erroneous code spaces.
* `Shor913.toMatrix_Z_mulVec_eq`: `Z₁ ψ = Z₂ ψ` on the code (eqs. (2.64)–(2.65)).
-/

open Matrix

/-- **A CSS code with `X`- and `Z`-distance at least `2t + 1` corrects `t` bit flips together
with `t` phase flips**, on any qubits: the product `E⁻¹ F` of two such errors has `X`-part and
`Z`-part of weight at most `2t` each (Gottesman, §2.3, last sentence, for the nine-qubit code). -/
theorem CSSCode.correctsPaulis_of_xDistGE_of_zDistGE {ι : Type*} [Fintype ι]
    (C : CSSCode ι) {t : ℕ} (hX : C.XDistGE (2 * t + 1)) (hZ : C.ZDistGE (2 * t + 1)) :
    C.toStabCode.CorrectsPaulis
      {P : Pauli ι | hammingNorm P.x ≤ t ∧ hammingNorm P.z ≤ t} := by
  rintro E ⟨hEx, hEz⟩ F ⟨hFx, hFz⟩ hN
  rw [CSSCode.mem_normalizer_toStabCode] at hN
  rw [CSSCode.mem_hat_toStabCode, GenPauli.x_toSymp, GenPauli.z_toSymp]
  have hx : hammingNorm (E⁻¹ * F).x < 2 * t + 1 := by
    rw [GenPauli.mul_x, Pauli.inv_x]
    have := hammingNorm_add_le E.x F.x
    omega
  have hz : hammingNorm (E⁻¹ * F).z < 2 * t + 1 := by
    rw [GenPauli.mul_z, Pauli.inv_z]
    have := hammingNorm_add_le E.z F.z
    omega
  exact ⟨hX _ hN.1 hx, hZ _ hN.2 hz⟩

namespace Shor913

open Pauli

/-- The three-qubit state `|000⟩ + (-1)^a |111⟩`, not normalized, the block factor of the
codewords of the nine-qubit code (Gottesman, §2.3, eqs. (2.16)–(2.17)). -/
def blockState (a : F2) : (Fin 3 → F2) → ℂ :=
  Pi.single 0 1 + ((-1 : ℂ) ^ a.val) • Pi.single 1 1

/-- The normalization `1 / (2 √2)` of the codewords. -/
noncomputable def normConst : ℂ :=
  ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹

/-- **Eqs. (2.16)–(2.17)** (Gottesman, §2.3): the codewords of the nine-qubit code,
`|0̄⟩ = (|000⟩ + |111⟩)^{⊗3} / (2√2)` for `a = 0` and `|1̄⟩ = (|000⟩ - |111⟩)^{⊗3} / (2√2)` for
`a = 1`. The amplitude of a configuration `t` is the product over the blocks `b` of the
amplitudes of the block configurations `k ↦ t (b, k)`. -/
noncomputable def logicalState (a : F2) : (Fin 3 × Fin 3 → F2) → ℂ :=
  fun t ↦ normConst * ∏ b, blockState a fun k ↦ t (b, k)

/-- The nine-qubit code as §2.3 defines it: the span of `|0̄⟩` and `|1̄⟩` (Gottesman, §2.3,
eqs. (2.16)–(2.17)). -/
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

/-- **`|0̄⟩` and `|1̄⟩` are orthonormal** (Gottesman, §2.3, eqs. (2.16)–(2.17)). -/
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

/-- **`|0̄⟩` and `|1̄⟩` are codewords** of the stabilizer `Shor913.code`: they are fixed by
the six `Z` checks and the two `X` checks of Table 3.1 (Gottesman, §3.1). -/
theorem logicalState_mem_codeSpace (a : F2) : logicalState a ∈ code.codeSpace := by
  refine (CSSCode.ofCheck_isGeneratedBy HX HZ HX_mul_transpose_HZ).mem_codeSpace_iff.2 ?_
  have hs : (-1 : ℂ) ^ a.val * (-1) ^ a.val = 1 := by
    rw [← mul_pow]
    simp
  rintro (i | j) <;> funext t
  · rw [CSSCode.checkGenerators_inl, Pauli.toMatrix_ofX_mulVec_apply]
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

/-- **The span of eqs. (2.16)–(2.17) is a stabilizer code** (Gottesman, §3.1): `|0̄⟩` and `|1̄⟩`
span the code space of the stabilizer generated by the eight operators of Table 3.1. -/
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

/-- **The code space of the nine-qubit code is two-dimensional** (Gottesman, §2.3). -/
theorem finrank_codeSpan : Module.finrank ℂ codeSpan = 2 := by
  rw [codeSpan_eq_codeSpace, code.finrank_codeSpace, numLogical_code]
  rfl

/-- The nine-qubit code, spanned by `|0̄⟩` and `|1̄⟩`, has distance `3`: it is a `[[9, 1, 3]]`
code (Gottesman, §2.3 and §3.1). -/
theorem distance_codeSpan :
    QCode.distance (X := fun _ : Fin 3 × Fin 3 ↦ F2) codeSpan = 3 := by
  rw [codeSpan_eq_codeSpace, StabCode.distance_codeSpace, distance_code]

/-- **The nine-qubit code corrects every single-qubit error** (Gottesman, §2.3 with §2.4): the
error-correction conditions hold for all errors on at most one qubit, that is, for every linear
combination of `I` and the operators `Xᵢ`, `Yᵢ`, `Zᵢ`. -/
theorem corrects_siteErrors :
    QCode.Corrects codeSpan
      (siteErrors (fun _ : Fin 3 × Fin 3 ↦ F2) 1 :
        Set (Matrix (Fin 3 × Fin 3 → F2) (Fin 3 × Fin 3 → F2) ℂ)) := by
  rw [codeSpan_eq_codeSpace]
  exact QCode.distGE_iff_corrects_siteErrors.1 (StabCode.distGE_codeSpace_iff.2 distGE_code)

/-- **The nine-qubit code corrects the error set `{I, Xᵢ, Yᵢ, Zᵢ}`** (Gottesman, §2.3): it
corrects every Pauli error on at most one qubit, with any phase. -/
theorem corrects_pauli_weight_le_one :
    QCode.Corrects codeSpan (toMatrix '' {P : Pauli (Fin 3 × Fin 3) | P.weight ≤ 1}) :=
  QCode.corrects_siteErrors_iff_pauli.1 corrects_siteErrors

/-- **One `X` error and one `Z` error on any pair of qubits** (Gottesman, §2.3, last sentence):
the nine-qubit code corrects the Pauli errors whose `X`-part and `Z`-part each act on at most
one qubit, the two qubits being arbitrary. -/
theorem corrects_one_X_one_Z :
    QCode.Corrects codeSpan
      (toMatrix '' {P : Pauli (Fin 3 × Fin 3) | hammingNorm P.x ≤ 1 ∧ hammingNorm P.z ≤ 1}) := by
  rw [codeSpan_eq_codeSpace, code, StabCode.corrects_codeSpace_iff]
  exact css.correctsPaulis_of_xDistGE_of_zDistGE
    (CSSCode.le_xDistance_iff.1 (by rw [xDistance_eq]; rfl))
    (CSSCode.le_zDistance_iff.1 (by rw [zDistance_eq]; rfl))

/-- **Eqs. (2.64)–(2.65)** (Gottesman, §2.5.2): phase flips on two neighbouring qubits of the
same block act in the same way on the whole nine-qubit code, `Z₁ ψ = Z₂ ψ`; this makes the code
degenerate. -/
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

/-! ### Orthogonality of the erroneous code spaces -/

/-- The `X` checks of Table 3.1 see a phase flip on the block of the qubit: the `X`-syndrome of
`Z_p` is the column `p` of `HX`, which is nonzero. -/
private theorem HX_mulVec_Z_ne_zero (p : Fin 3 × Fin 3) :
    HX *ᵥ (Pauli.Z p : Pauli (Fin 3 × Fin 3)).z ≠ HX *ᵥ (1 : Pauli (Fin 3 × Fin 3)).z := by
  revert p
  decide

/-- Phase flips on different blocks have different `X`-syndromes. -/
private theorem HX_mulVec_Z_ne {p q : Fin 3 × Fin 3} (h : p.1 ≠ q.1) :
    HX *ᵥ (Pauli.Z p : Pauli (Fin 3 × Fin 3)).z ≠ HX *ᵥ (Pauli.Z q : Pauli (Fin 3 × Fin 3)).z := by
  revert p q
  decide

/-- Two Pauli errors with different `X`-syndromes move the nine-qubit code to orthogonal
subspaces (Gottesman, §2.3, with the syndrome decomposition of §3.1). -/
private theorem star_toMatrix_mulVec_dotProduct_eq_zero {P Q : Pauli (Fin 3 × Fin 3)}
    (h : HX *ᵥ P.z ≠ HX *ᵥ Q.z) {ψ φ : (Fin 3 × Fin 3 → F2) → ℂ} (hψ : ψ ∈ codeSpan)
    (hφ : φ ∈ codeSpan) : star (toMatrix P *ᵥ ψ) ⬝ᵥ (toMatrix Q *ᵥ φ) = 0 := by
  have hgen := CSSCode.ofCheck_isGeneratedBy HX HZ HX_mul_transpose_HZ
  have hcode : codeSpan = Pauli.syndromeSpace (CSSCode.checkGenerators HX HZ) 0 := by
    rw [codeSpan_eq_codeSpace, hgen.syndromeSpace_zero]
    rfl
  rw [hcode] at hψ hφ
  refine star_dotProduct_eq_zero_of_mem_syndromeSpace hgen.isHermitian ?_
    (toMatrix_mulVec_mem_syndromeSpace P hψ) (toMatrix_mulVec_mem_syndromeSpace Q hφ)
  rw [zero_add, zero_add, CSSCode.syndrome_checkGenerators, CSSCode.syndrome_checkGenerators]
  exact fun hs ↦ h (funext fun i ↦ by simpa using congrFun hs (Sum.inl i))

/-- **A phase error moves the code space to an orthogonal subspace** (Gottesman, §2.3): for
every qubit `p` and codewords `ψ`, `φ`, the state `Z_p φ` is orthogonal to `ψ`. -/
theorem star_dotProduct_toMatrix_Z_mulVec (p : Fin 3 × Fin 3) {ψ φ : (Fin 3 × Fin 3 → F2) → ℂ}
    (hψ : ψ ∈ codeSpan) (hφ : φ ∈ codeSpan) : star ψ ⬝ᵥ (toMatrix (Pauli.Z p) *ᵥ φ) = 0 := by
  have h := star_toMatrix_mulVec_dotProduct_eq_zero (HX_mulVec_Z_ne_zero p).symm hψ hφ
  rwa [map_one, one_mulVec] at h

/-- **The erroneous code spaces of different blocks are orthogonal** (Gottesman, §2.3): for
qubits `p`, `q` in different blocks and codewords `ψ`, `φ`, the states `Z_p ψ` and `Z_q φ` are
orthogonal. -/
theorem star_toMatrix_Z_mulVec_dotProduct {p q : Fin 3 × Fin 3} (h : p.1 ≠ q.1)
    {ψ φ : (Fin 3 × Fin 3 → F2) → ℂ} (hψ : ψ ∈ codeSpan) (hφ : φ ∈ codeSpan) :
    star (toMatrix (Pauli.Z p) *ᵥ ψ) ⬝ᵥ (toMatrix (Pauli.Z q) *ᵥ φ) = 0 :=
  star_toMatrix_mulVec_dotProduct_eq_zero (HX_mulVec_Z_ne h) hψ hφ

end Shor913
