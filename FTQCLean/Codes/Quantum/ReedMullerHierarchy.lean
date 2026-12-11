/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ReedMullerTriorthogonal

/-!
# Quantum Reed–Muller codes with transversal gates from every level of the Clifford hierarchy

For `m ≥ 3` let `QRM(m)` be the punctured quantum Reed–Muller code on the `2^m - 1` nonzero points
of `𝔽₂^m`, with `C_X = R*(1, m)⁰` (the simplex code) and `C_Z = R*(m - 2, m)⁰`
(`QRMHierarchy.code`). It encodes one qubit and has distance `3`. For `m = 3` it is the Steane
code and for `m = 4` the `[[15, 1, 3]]` code `QRM15`.

**Theorem.** If `ζ^{2^{m-1}} = 1`, the transversal diagonal gate `diag(1, ζ)^{⊗ (2^m - 1)}` fixes
`|0̄⟩` (`QRMHierarchy.diagonal_mulVec_cosetState_zero`), multiplies `|1̄⟩` by `ζ^{2^{m-1} - 1}`
(`QRMHierarchy.diagonal_mulVec_cosetState_one`), and preserves the code space
(`QRMHierarchy.diagonal_mem_codeSpace`). For `ζ = e^{2πi/2^{m-1}}` it implements the logical
inverse of the level-`(m - 1)` gate `diag(1, ζ)`. For `m = 3, 4` these are `S†` and `T†`.

The proof is weight divisibility. Every `X`-stabilizer has weight `0` or `2^{m-1}`: it is the
puncture of a word of `R(1, m)` vanishing at the origin, whose weight McEliece's theorem makes a
multiple of `2^{m-1}` (`QRMHierarchy.two_pow_dvd_hammingNorm`). The other coset `1 + C_X` has
weights `2^m - 1 - wt(x) ≡ -1 (mod 2^{m-1})`.

## References

* E. Knill, R. Laflamme and W. Zurek, *Threshold accuracy for quantum computation* (1996).
* A. J. Landahl and C. Cesare, *Complex instruction set computing architecture for performing
  accurate quantum Z rotations with less magic*, arXiv:1302.3240 (2013).
* B. Zeng, A. Cross and I. Chuang, *Transversality versus universality for additive quantum
  codes*, IEEE Trans. Inf. Theory 57 (2011).
-/

open Finset Matrix

namespace QRMHierarchy

open PuncturedRMTriorthogonal

variable {m : ℕ}

/-- The quantum Reed–Muller code `QRM(m)`, `m ≥ 3`: `C_X = R*(1, m)⁰`, `C_Z = R*(m - 2, m)⁰`. -/
def code (hm : 3 ≤ m) : CSSCode (Qubit m) := puncturedQuantumReedMuller 1 (m - 2) m (by omega)

/-- Every word of the simplex code `R*(1, m)⁰` has weight divisible by `2^{m-1}`. -/
theorem two_pow_dvd_hammingNorm {x : Qubit m → ZMod 2} (hx : x ∈ puncturedReedMullerEven 1 m) :
    2 ^ (m - 1) ∣ hammingNorm x := by
  obtain ⟨g, hg, hg0, rfl⟩ := exists_of_mem_puncturedReedMullerEven hx
  rw [hammingNorm_subtype_of_zero g hg0]
  have := ReedMuller.two_pow_dvd_hammingNorm le_rfl hg
  simpa using this

/-- The words of the other coset `1 + R*(1, m)⁰` have weight `≡ -1 (mod 2^{m-1})`. -/
theorem hammingNorm_one_add (hm : 1 ≤ m) {x : Qubit m → ZMod 2}
    (hx : x ∈ puncturedReedMullerEven 1 m) :
    ∃ k, hammingNorm (1 + x) = 2 ^ (m - 1) * k + (2 ^ (m - 1) - 1) := by
  obtain ⟨a, ha⟩ := two_pow_dvd_hammingNorm hx
  have hsum := hammingNorm_one_add_add_hammingNorm x
  rw [card_qubit_eq, ha] at hsum
  set N := 2 ^ (m - 1)
  have h2m : 2 ^ m = 2 * N := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  have hN : 1 ≤ N := Nat.one_le_two_pow
  rw [h2m] at hsum
  clear_value N
  rcases a with _ | _ | a
  · exact ⟨1, by omega⟩
  · exact ⟨0, by omega⟩
  · exfalso
    have : N * (a + 1 + 1) = N * a + 2 * N := by ring
    omega

theorem dual_C_Z (hm : 3 ≤ m) : (code hm).C_Z.dual = puncturedReedMuller 1 m := by
  have := dual_puncturedReedMullerEven (m - 2) 1
  rw [show m - 2 + 1 + 1 = m by omega] at this
  exact this

/-- The code space is spanned by `|0̄⟩` and `|1̄⟩`. -/
theorem span_cosetState_eq_codeSpace (hm : 3 ≤ m) :
    Submodule.span ℂ ({(code hm).cosetState 0, (code hm).cosetState 1} : Set _) =
      (code hm).toStabCode.codeSpace := by
  rw [← CSSCode.span_cosetState_eq_codeSpace]
  congr 1
  ext ψ
  simp only [Set.mem_image, SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, Submodule.zero_mem _, rfl⟩
    · refine ⟨1, ?_, rfl⟩
      rw [dual_C_Z]
      exact (mem_puncturedReedMuller_iff_mem_even_or_one_add).2
        (Or.inr ⟨0, Submodule.zero_mem _, by simp⟩)
  · rintro ⟨u, hu, rfl⟩
    rw [dual_C_Z, mem_puncturedReedMuller_iff_mem_even_or_one_add] at hu
    rcases hu with hu | ⟨x, hx, rfl⟩
    · left
      exact CSSCode.cosetState_eq_of_sub_mem (by rw [sub_zero]; exact hu)
    · right
      exact CSSCode.cosetState_eq_of_sub_mem (by rw [add_sub_cancel_left]; exact hx)

/-- For `m ≥ 4`, `QRM(m)` is the `r = 1` punctured Reed–Muller triorthogonal code. -/
theorem code_eq_triorthogonal (hm : 4 ≤ m) :
    code (by omega) = (triorthogonal (m := m) (r := 1) le_rfl (by omega)).toCSSCode := by
  have hX := C_X_eq (m := m) (r := 1) le_rfl (by omega)
  have hZ := dual_C_Z_eq (m := m) (r := 1) le_rfl (by omega)
  ext1
  · rw [hX]
    rfl
  · have h : (code (by omega : 3 ≤ m)).C_Z.dual =
        (triorthogonal (m := m) (r := 1) le_rfl (by omega)).toCSSCode.C_Z.dual := by
      rw [dual_C_Z, hZ]
    have := congrArg LinearCode.dual h
    rwa [LinearCode.dual_dual, LinearCode.dual_dual] at this

/-- `QRM(m)` encodes one qubit with distance `3`, for `m ≥ 4`. -/
theorem numLogical_distance (hm : 4 ≤ m) :
    (code (by omega : 3 ≤ m)).toStabCode.numLogical = 1 ∧
      (code (by omega : 3 ≤ m)).toStabCode.distance = 3 := by
  rw [code_eq_triorthogonal hm]
  exact ⟨numLogical _ _, by simpa using distance_eq (m := m) (r := 1) le_rfl (by omega)⟩

variable (hm : 3 ≤ m) {ζ : ℂ} (hζ : ζ ^ 2 ^ (m - 1) = 1)
include hm hζ

/-- The transversal gate `diag(1, ζ)^{⊗ n}` fixes `|0̄⟩` when `ζ^{2^{m-1}} = 1`. -/
theorem diagonal_mulVec_cosetState_zero :
    Matrix.diagonal (fun y : Qubit m → F2 => ζ ^ hammingNorm y) *ᵥ (code hm).cosetState 0 =
      (code hm).cosetState 0 := by
  classical
  ext y
  simp only [Matrix.mulVec_diagonal, CSSCode.cosetState, sub_zero]
  split_ifs with hy
  · obtain ⟨c, hc⟩ := two_pow_dvd_hammingNorm hy
    rw [hc, pow_mul, hζ, one_pow, mul_one]
  · rw [mul_zero]

/-- The transversal gate `diag(1, ζ)^{⊗ n}` multiplies `|1̄⟩` by `ζ^{2^{m-1} - 1}`: for
`ζ = e^{2πi/2^{m-1}}` it acts as the logical inverse of `diag(1, ζ)`. -/
theorem diagonal_mulVec_cosetState_one :
    Matrix.diagonal (fun y : Qubit m → F2 => ζ ^ hammingNorm y) *ᵥ (code hm).cosetState 1 =
      ζ ^ (2 ^ (m - 1) - 1) • (code hm).cosetState 1 := by
  classical
  ext y
  simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, CSSCode.cosetState]
  split_ifs with hy
  · have hy1 : y = 1 + (y - 1) := by abel
    obtain ⟨k, hk⟩ := hammingNorm_one_add (by omega) hy
    rw [hy1, hk, pow_add, pow_mul, hζ, one_pow, one_mul, mul_one]
  · simp

/-- The transversal gate `diag(1, ζ)^{⊗ n}` preserves the code space when `ζ^{2^{m-1}} = 1`. -/
theorem diagonal_mem_codeSpace {ψ : (Qubit m → F2) → ℂ} (hψ : ψ ∈ (code hm).toStabCode.codeSpace) :
    Matrix.diagonal (fun y : Qubit m → F2 => ζ ^ hammingNorm y) *ᵥ ψ ∈
      (code hm).toStabCode.codeSpace := by
  rw [← span_cosetState_eq_codeSpace] at hψ ⊢
  induction hψ using Submodule.span_induction with
  | mem φ hφ =>
    rcases hφ with rfl | rfl
    · rw [diagonal_mulVec_cosetState_zero hm hζ]
      exact Submodule.subset_span (Set.mem_insert _ _)
    · rw [diagonal_mulVec_cosetState_one hm hζ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
  | zero =>
    rw [Matrix.mulVec_zero]
    exact Submodule.zero_mem _
  | add φ₁ φ₂ _ _ h₁ h₂ =>
    rw [Matrix.mulVec_add]
    exact Submodule.add_mem _ h₁ h₂
  | smul c φ _ hφ =>
    rw [Matrix.mulVec_smul]
    exact Submodule.smul_mem _ c hφ

end QRMHierarchy
