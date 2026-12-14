/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Crypto.VerifiableSharingGentle
import FTQCLean.Crypto.MultipartyComputation

/-!
# Verifiable quantum secret sharing: the CSS consistency projector of the doubled code

Gottesman's book, Chapter 21 (verifiable quantum secret sharing; the chapter text lists section
titles only), after Crépeau, Gottesman and Smith (STOC 2002).
`FTQCLean.Crypto.VerifiableSharingGentle` proves that a sharing passing the two consistency
checks is binding, `δ(D (M σ), D σ) ≤ 2 √(ε_X + ε_Z)`, for a **CSS code** given with an
isometry `V` such that `V V† = Π_X Π_Z`. For the doubly encoded polynomial sharing of VQSS it
only had a binding statement for an abstract projector `Π` in the error-encoded space
(`QCode.exists_decoder_doubled_binding`), because the CSS presentation of the doubled code was
not derived (and does not hold for an arbitrary choice of encoders). This file derives it.

## Main results

**Label encoders** (`VQSS.IsLabelEncoder`). An encoder whose basis state `s` is `a` times the
indicator of the words `x ∈ C` with label `lab x = s`, where the labels are constant and distinct
exactly on the cosets of a subspace `D ≤ C`, has columns proportional to coset states.

* `VQSS.fourierDiag_dual_mulVec_eq_self_iff`: the Fourier-frame projector onto `D^⊥` fixes
  exactly the `D`-invariant states.
* `VQSS.IsLabelEncoder.mul_conjTranspose_eq`: an isometric label encoder has
  `W W† = Π_C · Π_{D^⊥}` (bit-frame projector onto `C`, Fourier-frame projector onto `D^⊥`).
* `VQSS.labelMat_isometry`: the label encoder with `a = |D|^{-1/2}` is an isometry.
* `VQSS.IsLabelEncoder.doubled`: if the block encoder `W` is a label encoder of `(C, λ)` with a
  linear label `λ`, the doubled encoder `(⨂ W) W` is a label encoder of the **doubled code**
  `VQSS.doubledCode C λ` (every block in `C`, the vector of block secrets in `C`) with the label
  `λ ∘ (block secrets)`.

**The polynomial code.**

* `PolynomialSharing.isShare_iff`: with a recombination vector `r`, `x` shares `s` iff `x` is a
  Reed-Solomon word of dimension `k` with `∑ rᵢ xᵢ = s`.
* `FieldStabCode.shareEncoder`: the normalized share encoder `|s⟩ ↦ |D|^{-1/2} ∑_{x shares s} |x⟩`
  of the code space of the polynomial code `(n, k, 1)` (Gottesman, Definition 8.9, eq. (8.67)).
* `FieldStabCode.shareMat_doubled_mul_conjTranspose`: **the CSS presentation of the doubled
  code**, `W₂ W₂† = Π_X Π_Z` with `C_X = FieldStabCode.doubledCX` (blocks and block secrets in
  the Reed-Solomon code) and `C_Z = FieldStabCode.doubledCZ` (the dual of the doubled sharings of
  `0`), for the doubled share encoder `W₂ = (⨂ W) W`.
* `FieldStabCode.exists_vqss_doubled_css` (**binding with the explicit consistency checks**):
  for `n ≥ 4 t + 1`, one decoder `D` recovers honest secrets after any operation of `t`
  cheaters, and for every set `B` of at most `t` cheaters (honest sites: outside their blocks
  and columns), every cheaters' channel and every state of the `n²` shares,
  `δ(D (M σ), D σ) ≤ 2 √(ε_X + ε_Z)`, with `ε_X`, `ε_Z` the failure weights of the explicit
  consistency projectors of `doubledCX` and `doubledCZ` on the honest sites. It holds over
  every finite field (the prime subfield is found inside the proof).

## Restrictions

* The CSS presentation is for the specific share encoders; for other encoders of the same code
  spaces the doubled code is in general not CSS.
* The cheaters' channel acts on the shares only (no entangled environment in the trace-distance
  statement, as in `VQSS.traceDistance_map_map_le_of_consistent`).

## References

* C. Crépeau, D. Gottesman, A. Smith, *Secure multi-party quantum computation*, STOC 2002,
  arXiv:quant-ph/0206138.
* Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Section 21.3
  (title only); Definition 8.9 and eqs. (8.66)–(8.67) (polynomial codes and their codewords).
-/

open Matrix Finset
open scoped ComplexOrder

namespace VQSS

/-! ### Fourier-frame projectors onto dual codes are averages of shifts -/

section FourierDual

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι]
  [DecidableEq ι] {ψ : AddChar F ℂ}

omit [Fintype F] [DecidableEq F] in
/-- A nontrivial character takes a value different from one on some multiple of every nonzero
element. -/
theorem exists_addChar_mul_ne_one (hψ : ψ ≠ 1) {t : F} (ht : t ≠ 0) :
    ∃ c : F, ψ (c * t) ≠ 1 := by
  obtain ⟨a, ha⟩ := AddChar.ne_one_iff.1 hψ
  exact ⟨a / t, by rwa [div_mul_cancel₀ _ ht]⟩

omit [DecidableEq F] in
/-- **The Fourier transform of a `D`-invariant state is supported on `D^⊥`.** -/
theorem fourierMat_mulVec_eq_zero_of_invariant (hψ : ψ ≠ 1) {D : Submodule F (ι → F)}
    {v : (ι → F) → ℂ} (hinv : ∀ d ∈ D, ∀ x, v (x + d) = v x) {y : ι → F}
    (hy : y ∉ LinearCode.dual D) : (fourierMat ψ *ᵥ v) y = 0 := by
  rw [LinearCode.mem_dual] at hy
  push Not at hy
  obtain ⟨d, hd, hdy⟩ := hy
  obtain ⟨c, hc⟩ := exists_addChar_mul_ne_one hψ hdy
  have hshift : ∑ x, ψ (y ⬝ᵥ x) * v x = ψ (c * (d ⬝ᵥ y)) * ∑ x, ψ (y ⬝ᵥ x) * v x := by
    calc ∑ x, ψ (y ⬝ᵥ x) * v x = ∑ x, ψ (y ⬝ᵥ (x + c • d)) * v (x + c • d) :=
          (Equiv.sum_comp (Equiv.addRight (c • d)) fun x => ψ (y ⬝ᵥ x) * v x).symm
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hinv _ (D.smul_mem c hd), dotProduct_add, AddChar.map_add_eq_mul, dotProduct_smul,
            smul_eq_mul, dotProduct_comm y d]
          ring
  have h0 : ∑ x, ψ (y ⬝ᵥ x) * v x = 0 := by
    have h1 : (1 - ψ (c * (d ⬝ᵥ y))) * ∑ x, ψ (y ⬝ᵥ x) * v x = 0 := by
      rw [sub_mul, one_mul, ← hshift, sub_self]
    exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 (Ne.symm hc))
  change ∑ x, fourierMat ψ y x * v x = 0
  simp only [fourierMat, mul_assoc, ← Finset.mul_sum, h0, mul_zero]

omit [DecidableEq F] in
/-- **A state whose Fourier transform is supported on `D^⊥` is `D`-invariant.** -/
theorem invariant_of_fourierMat_mulVec (hψ : ψ ≠ 1) {D : Submodule F (ι → F)}
    {v : (ι → F) → ℂ} (hv : ∀ y, y ∉ LinearCode.dual D → (fourierMat ψ *ᵥ v) y = 0) :
    ∀ d ∈ D, ∀ x, v (x + d) = v x := by
  classical
  intro d hd x
  have hv' : v = (fourierMat ψ)ᴴ *ᵥ (fourierMat ψ *ᵥ v) := by
    rw [mulVec_mulVec, conjTranspose_fourierMat_mul hψ, one_mulVec]
  have hterm : ∀ (z : ι → F) (y : ι → F), y ∈ LinearCode.dual D ∨
      (fourierMat ψ *ᵥ v) y = 0 →
      (fourierMat ψ)ᴴ (z + d) y * (fourierMat ψ *ᵥ v) y =
        (fourierMat ψ)ᴴ z y * (fourierMat ψ *ᵥ v) y := by
    intro z y hy
    rcases hy with hy | hy
    · have hdy : d ⬝ᵥ y = 0 := LinearCode.mem_dual.1 hy d hd
      simp only [conjTranspose_apply, fourierMat, dotProduct_add, dotProduct_comm y d, hdy,
        add_zero]
    · rw [hy, mul_zero, mul_zero]
  rw [hv']
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun y _ => hterm x y ?_
  by_cases hy : y ∈ LinearCode.dual D
  · exact Or.inl hy
  · exact Or.inr (hv y hy)

open Classical in
/-- **The Fourier-frame projector onto `D^⊥` fixes exactly the `D`-invariant states.** -/
theorem fourierDiag_dual_mulVec_eq_self_iff (hψ : ψ ≠ 1) (D : Submodule F (ι → F))
    (v : (ι → F) → ℂ) :
    fourierDiag ψ (fun y => y ∈ LinearCode.dual D) *ᵥ v = v ↔
      ∀ d ∈ D, ∀ x, v (x + d) = v x := by
  have hdiag : ∀ w : (ι → F) → ℂ, diagProj (fun y => y ∈ LinearCode.dual D) *ᵥ w = w ↔
      ∀ y, y ∉ LinearCode.dual D → w y = 0 := fun w => by
    rw [diagProj, funext_iff]
    simp only [mulVec_diagonal]
    refine ⟨fun h y hy => ?_, fun h y => ?_⟩
    · have := h y
      rw [ite_eq_right hy, zero_mul] at this
      exact this.symm
    · by_cases hy : y ∈ LinearCode.dual D
      · rw [ite_eq_left hy, one_mul]
      · rw [ite_eq_right hy, zero_mul, h y hy]
  have hiff : fourierDiag ψ (fun y => y ∈ LinearCode.dual D) *ᵥ v = v ↔
      diagProj (fun y => y ∈ LinearCode.dual D) *ᵥ (fourierMat ψ *ᵥ v) =
        fourierMat ψ *ᵥ v := by
    constructor
    · intro h
      conv_rhs => rw [← h]
      rw [fourierDiag, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        fourierMat_mul_conjTranspose hψ, Matrix.one_mul]
    · intro h
      rw [fourierDiag, ← mulVec_mulVec, ← mulVec_mulVec, h, mulVec_mulVec,
        conjTranspose_fourierMat_mul hψ, one_mulVec]
  rw [hiff, hdiag]
  exact ⟨invariant_of_fourierMat_mulVec hψ, fun h y hy =>
    fourierMat_mulVec_eq_zero_of_invariant hψ h hy⟩

end FourierDual

/-! ### Label encoders of CSS codes -/

section Label

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι]
  [DecidableEq ι] {ψ : AddChar F ℂ} {K : Type} [Fintype K] [DecidableEq K]

open Classical in
/-- A **label encoder** of the code `(C, D)`: the word `x ∈ C` with label `lab x = s` has
amplitude `a` in the encoded basis state `s`, every other word amplitude `0`. When the labels
of the words of `C` are constant exactly on the cosets of `D`, its columns are multiples of the
coset states `|γ + D⟩`. -/
@[nolint unusedArguments]
def IsLabelEncoder (C : Submodule F (ι → F)) (lab : (ι → F) → K) (a : ℂ)
    (W : Matrix (ι → F) K ℂ) : Prop :=
  ∀ x s, W x s = if x ∈ C ∧ lab x = s then a else 0

omit [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι] in
open Classical in
theorem IsLabelEncoder.mulVec_apply {C : Submodule F (ι → F)} {lab : (ι → F) → K} {a : ℂ}
    {W : Matrix (ι → F) K ℂ} (hW : IsLabelEncoder C lab a W) (φ : K → ℂ)
    (x : ι → F) : (W *ᵥ φ) x = if x ∈ C then a * φ (lab x) else 0 := by
  have hW' : ∀ x s, W x s = if x ∈ C ∧ lab x = s then a else 0 := hW
  simp only [mulVec, dotProduct, hW' x, ite_mul, zero_mul]
  by_cases hx : x ∈ C
  · simp only [hx, true_and, ite_true]
    rw [Finset.sum_ite_eq]
    simp
  · simp only [hx, false_and, ite_false, Finset.sum_const_zero]

omit [DecidableEq F] [Fintype K] in
open Classical in
/-- The normalization of an isometric label encoder: `|a|² |D| = 1`. -/
theorem IsLabelEncoder.normSq_mul_card {C D : Submodule F (ι → F)} {lab : (ι → F) → K}
    (hlab : ∀ x ∈ C, ∀ x' ∈ C, (lab x = lab x' ↔ x - x' ∈ D)) (hDC : D ≤ C) {a : ℂ}
    {W : Matrix (ι → F) K ℂ} (hWa : IsLabelEncoder C lab a W) (hW : Wᴴ * W = 1) :
    star a * a * ((univ.filter (· ∈ D)).card : ℂ) = 1 := by
  have h := congrFun (congrFun hW (lab 0)) (lab 0)
  rw [Matrix.mul_apply, one_apply_eq] at h
  have hWa' : ∀ x s, W x s = if x ∈ C ∧ lab x = s then a else 0 := hWa
  have hiff : ∀ x, (x ∈ C ∧ lab x = lab 0) ↔ x ∈ D := fun x => by
    constructor
    · rintro ⟨hx, hl⟩
      simpa using (hlab x hx 0 C.zero_mem).1 hl
    · intro hx
      exact ⟨hDC hx, (hlab x (hDC hx) 0 C.zero_mem).2 (by simpa using hx)⟩
  simp only [conjTranspose_apply, hWa', hiff] at h
  rw [← h]
  simp only [apply_ite star, star_zero, ite_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.sum_congr rfl fun x hx => by
    rw [ite_eq_left (mem_filter.1 hx).2], Finset.sum_const, nsmul_eq_mul]
  ring

open Classical in
/-- **An isometric label encoder realizes the CSS projector** `Π_X Π_Z` of the code
`(C_X, C_Z) = (C, D^⊥)`, for any subspace `D ≤ C` on whose cosets in `C` the labels are
constant and distinct: `W W† = Π_C · (Fourier-frame projector onto D^⊥)`. -/
theorem IsLabelEncoder.mul_conjTranspose_eq (hψ : ψ ≠ 1) {C D : Submodule F (ι → F)}
    (hDC : D ≤ C) {lab : (ι → F) → K}
    (hlab : ∀ x ∈ C, ∀ x' ∈ C, (lab x = lab x' ↔ x - x' ∈ D)) {a : ℂ}
    {W : Matrix (ι → F) K ℂ} (hWa : IsLabelEncoder C lab a W) (hW : Wᴴ * W = 1) :
    W * Wᴴ = diagProj (fun x => x ∈ C) * fourierDiag ψ (fun y => y ∈ LinearCode.dual D) := by
  have hcss : ∀ u : ι → F, (∀ y ∈ LinearCode.dual D, y ⬝ᵥ u = 0) → u ∈ C := fun u hu => by
    have hu' : u ∈ LinearCode.dual (LinearCode.dual D) := LinearCode.mem_dual.2 hu
    rw [LinearCode.dual_dual] at hu'
    exact hDC hu'
  have hnorm := hWa.normSq_mul_card hlab hDC hW
  have hWa' : ∀ x s, W x s = if x ∈ C ∧ lab x = s then a else 0 := hWa
  refine mul_conjTranspose_eq_of_range (diagProj_mul_self _) (fourierDiag_mul_self hψ _)
    (conjTranspose_diagProj _) (conjTranspose_fourierDiag _)
    (diagProj_mul_fourierDiag_comm hψ C _ hcss) hW fun v => ?_
  rw [fourierDiag_dual_mulVec_eq_self_iff hψ]
  have hdiagC : diagProj (fun x => x ∈ C) *ᵥ v = v ↔ ∀ x, x ∉ C → v x = 0 := by
    rw [diagProj, funext_iff]
    simp only [mulVec_diagonal]
    refine ⟨fun h x hx => ?_, fun h x => ?_⟩
    · have := h x
      rw [ite_eq_right hx, zero_mul] at this
      exact this.symm
    · by_cases hx : x ∈ C
      · rw [ite_eq_left hx, one_mul]
      · rw [ite_eq_right hx, zero_mul, h x hx]
  rw [hdiagC]
  constructor
  · rintro ⟨hsupp, hinv⟩
    refine ⟨Wᴴ *ᵥ v, funext fun x => ?_⟩
    rw [hWa.mulVec_apply]
    by_cases hx : x ∈ C
    · rw [ite_eq_left hx]
      have hsum : (Wᴴ *ᵥ v) (lab x) = star a * ∑ x' ∈ univ.filter (fun x' => x' - x ∈ D), v x' := by
        simp only [mulVec, dotProduct, conjTranspose_apply, hWa', apply_ite star, star_zero,
          ite_mul, zero_mul]
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext x'
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hx', hl⟩
          exact (hlab x' hx' x hx).1 hl
        · intro h
          have hx' : x' ∈ C := by simpa using C.add_mem (hDC h) hx
          exact ⟨hx', (hlab x' hx' x hx).2 h⟩
      have hcount : ∑ x' ∈ univ.filter (fun x' => x' - x ∈ D), v x' =
          ((univ.filter (· ∈ D)).card : ℂ) * v x := by
        rw [Finset.sum_filter, ← Equiv.sum_comp (Equiv.addRight x)]
        simp only [Equiv.coe_addRight, add_sub_cancel_right]
        rw [← Finset.sum_filter]
        rw [Finset.sum_congr rfl fun d hd => by rw [add_comm, hinv d (mem_filter.1 hd).2 x],
          Finset.sum_const, nsmul_eq_mul]
      rw [hsum, hcount, ← mul_assoc, ← mul_assoc, mul_comm a, hnorm, one_mul]
    · rw [ite_eq_right hx, hsupp x hx]
  · rintro ⟨φ, rfl⟩
    refine ⟨fun x hx => by rw [hWa.mulVec_apply, ite_eq_right hx], fun d hd x => ?_⟩
    rw [hWa.mulVec_apply, hWa.mulVec_apply]
    by_cases hx : x ∈ C
    · have hxd : x + d ∈ C := C.add_mem hx (hDC hd)
      rw [ite_eq_left hx, ite_eq_left hxd, (hlab (x + d) hxd x hx).2 (by simpa using hd)]
    · have hxd : x + d ∉ C := fun h => hx (by simpa using C.sub_mem h (hDC hd))
      rw [ite_eq_right hx, ite_eq_right hxd]

omit [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι] in
/-- **Linear labels**: for a linear functional `λ`, the labels are constant and distinct on the
cosets of `C ∩ ker λ` in `C`. -/
theorem label_iff_of_linear {C : Submodule F (ι → F)} (lam : (ι → F) →ₗ[F] F) {x x' : ι → F}
    (hx : x ∈ C) (hx' : x' ∈ C) : lam x = lam x' ↔ x - x' ∈ C ⊓ LinearMap.ker lam := by
  rw [Submodule.mem_inf, LinearMap.mem_ker, map_sub, sub_eq_zero]
  exact ⟨fun h => ⟨C.sub_mem hx hx', h⟩, fun h => h.2⟩

end Label

/-! ### Normalized label encoders -/

section LabelMat

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι]
  [DecidableEq ι] {K : Type} [Fintype K] [DecidableEq K]

open Classical in
/-- The label encoder with amplitude `a`. -/
noncomputable def labelMat (C : Submodule F (ι → F)) (lab : (ι → F) → K) (a : ℂ) :
    Matrix (ι → F) K ℂ :=
  of fun x s => if x ∈ C ∧ lab x = s then a else 0

omit [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι] [Fintype K] in
theorem isLabelEncoder_labelMat (C : Submodule F (ι → F)) (lab : (ι → F) → K) (a : ℂ) :
    IsLabelEncoder C lab a (labelMat C lab a) := fun _ _ => rfl

omit [DecidableEq F] [Fintype K] in
open Classical in
/-- Every label has `|D|` words: the fiber of `lab x₀` in `C` is the coset `x₀ + D`. -/
theorem card_filter_label_eq {C D : Submodule F (ι → F)} {lab : (ι → F) → K}
    (hlab : ∀ x ∈ C, ∀ x' ∈ C, (lab x = lab x' ↔ x - x' ∈ D)) (hDC : D ≤ C) {x₀ : ι → F}
    (hx₀ : x₀ ∈ C) :
    (univ.filter fun x => x ∈ C ∧ lab x = lab x₀).card = (univ.filter (· ∈ D)).card := by
  refine Finset.card_nbij' (fun x => x - x₀) (fun d => d + x₀) (fun x hx => ?_) (fun d hd => ?_)
    (fun x _ => sub_add_cancel x x₀) (fun d _ => add_sub_cancel_right d x₀)
  · obtain ⟨hx, hl⟩ := (mem_filter.1 hx).2
    exact mem_filter.2 ⟨mem_univ _, (hlab x hx x₀ hx₀).1 hl⟩
  · have hd' : d ∈ D := (mem_filter.1 hd).2
    have hdx : d + x₀ ∈ C := C.add_mem (hDC hd') hx₀
    exact mem_filter.2 ⟨mem_univ _, hdx, (hlab _ hdx x₀ hx₀).2 (by simpa using hd')⟩

omit [DecidableEq F] [Fintype K] in
open Classical in
/-- **The normalized label encoder is an isometry** when every label occurs in `C`: the columns
are the coset states `|γ + D⟩ / √|D|` of distinct cosets. -/
theorem labelMat_isometry {C D : Submodule F (ι → F)} {lab : (ι → F) → K}
    (hlab : ∀ x ∈ C, ∀ x' ∈ C, (lab x = lab x' ↔ x - x' ∈ D)) (hDC : D ≤ C)
    (hsurj : ∀ s, ∃ x ∈ C, lab x = s) :
    (labelMat C lab (((√((univ.filter (· ∈ D)).card : ℝ))⁻¹ : ℝ) : ℂ))ᴴ *
        labelMat C lab (((√((univ.filter (· ∈ D)).card : ℝ))⁻¹ : ℝ) : ℂ) = 1 := by
  set N : ℕ := (univ.filter (· ∈ D)).card with hN
  have hNpos : (0 : ℝ) < N := by
    exact_mod_cast Finset.card_pos.2 ⟨0, mem_filter.2 ⟨mem_univ _, D.zero_mem⟩⟩
  have hnorm : star (((√(N : ℝ))⁻¹ : ℝ) : ℂ) * (((√(N : ℝ))⁻¹ : ℝ) : ℂ) * (N : ℂ) = 1 := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hNpos.le, inv_mul_cancel₀ hNpos.ne',
      Complex.ofReal_one]
  ext s s'
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [conjTranspose_apply, labelMat, of_apply, apply_ite star, star_zero, ite_mul,
    zero_mul, mul_ite, mul_zero]
  by_cases hss : s = s'
  · subst hss
    obtain ⟨x₀, hx₀, rfl⟩ := hsurj s
    simp only [ite_true]
    rw [← Finset.sum_filter, Finset.sum_congr rfl fun x hx => ite_eq_left (mem_filter.1 hx).2,
      Finset.sum_const, nsmul_eq_mul,
      card_filter_label_eq hlab hDC hx₀, ← hN, mul_comm]
    exact hnorm
  · rw [ite_eq_right hss]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases h : x ∈ C ∧ lab x = s'
    · rw [ite_eq_left h, ite_eq_right fun h' => hss (h'.2.symm.trans h.2)]
    · rw [ite_eq_right h]

end LabelMat

/-! ### The doubled code of a label encoder -/

section Doubled

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι]
  [DecidableEq ι]

/-- The share vector of the block `i` of a doubled sharing (the row `i`). -/
def rowMap (i : ι) : ((Σ _ : ι, ι) → F) →ₗ[F] (ι → F) :=
  LinearMap.funLeft F F fun j : ι => (⟨i, j⟩ : Σ _ : ι, ι)

/-- The secrets of all blocks, read with the linear label `λ` of the block code. -/
def rowSecrets (lam : (ι → F) →ₗ[F] F) : ((Σ _ : ι, ι) → F) →ₗ[F] (ι → F) :=
  LinearMap.pi fun i => lam ∘ₗ rowMap i

/-- **The `X` code of a doubled sharing**: every block is a word of `C` and the vector of the
block secrets is a word of `C`. -/
def doubledCode (C : Submodule F (ι → F)) (lam : (ι → F) →ₗ[F] F) :
    Submodule F ((Σ _ : ι, ι) → F) :=
  (⨅ i, C.comap (rowMap i)) ⊓ C.comap (rowSecrets lam)

/-- The secret of a doubled sharing: the label of the vector of the block secrets. -/
def doubledLabel (lam : (ι → F) →ₗ[F] F) : ((Σ _ : ι, ι) → F) →ₗ[F] F :=
  lam ∘ₗ rowSecrets lam

omit [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι] in
theorem mem_doubledCode {C : Submodule F (ι → F)} {lam : (ι → F) →ₗ[F] F}
    {z : (Σ _ : ι, ι) → F} :
    z ∈ doubledCode C lam ↔ (∀ i, (fun j => z ⟨i, j⟩) ∈ C) ∧
      (fun i => lam fun j => z ⟨i, j⟩) ∈ C := by
  simp only [doubledCode, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap]
  rfl

open Classical in
/-- **The doubled encoder of a label encoder is a label encoder**: if the block encoder `W` has
amplitude `a` on the words of `C` with linear label `λ`, then `(⨂ W) W` (the top level encoded
by `W`, every share encoded again by `W`) has amplitude `a ^ (n + 1)` on the words of the
doubled code with the doubled label. -/
theorem IsLabelEncoder.doubled {C : Submodule F (ι → F)} {lam : (ι → F) →ₗ[F] F} {a : ℂ}
    {W : Matrix (ι → F) F ℂ} (hW : IsLabelEncoder C lam a W) :
    IsLabelEncoder (doubledCode C lam) (doubledLabel lam) (a ^ (Fintype.card ι + 1))
      (sigmaKron (fun _ : ι => W) * W) := by
  have hW' : ∀ x s, W x s = if x ∈ C ∧ lam x = s then a else 0 := hW
  intro z s
  rw [Matrix.mul_apply]
  simp only [sigmaKron, submatrix_apply, piKronecker_apply, id]
  set σ : ι → F := fun i => lam fun j => z ⟨i, j⟩ with hσ
  have hrow : ∀ i, (Equiv.piCurry fun _ _ => F) z i = fun j => z ⟨i, j⟩ := fun _ => rfl
  rw [Finset.sum_eq_single σ]
  · simp only [hrow, hW']
    by_cases hz : ∀ i, (fun j => z ⟨i, j⟩) ∈ C
    · have hprod : ∏ i, (if (fun j => z ⟨i, j⟩) ∈ C ∧ lam (fun j => z ⟨i, j⟩) = σ i then a
          else 0) = a ^ Fintype.card ι := by
        rw [Finset.prod_congr rfl fun i _ => ite_eq_left ⟨hz i, rfl⟩, Finset.prod_const,
          Finset.card_univ]
      rw [hprod]
      have hiff : (σ ∈ C ∧ lam σ = s) ↔ (z ∈ doubledCode C lam ∧ doubledLabel lam z = s) := by
        rw [mem_doubledCode]
        exact ⟨fun h => ⟨⟨hz, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
      by_cases h : σ ∈ C ∧ lam σ = s
      · rw [ite_eq_left h, ite_eq_left (hiff.1 h), pow_succ]
      · rw [ite_eq_right h, ite_eq_right fun h' => h (hiff.2 h'), mul_zero]
    · push Not at hz
      obtain ⟨i, hi⟩ := hz
      have hnot : z ∉ doubledCode C lam := fun h => hi ((mem_doubledCode.1 h).1 i)
      rw [Finset.prod_eq_zero (mem_univ i) (ite_eq_right fun h => hi h.1), zero_mul,
        ite_eq_right fun h => hnot h.1]
  · intro x _ hx
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ σ i := by
      by_contra h
      push Not at h
      exact hx (funext h)
    refine mul_eq_zero_of_left (Finset.prod_eq_zero (mem_univ i) ?_) _
    rw [hrow, hW', ite_eq_right]
    rintro ⟨_, h⟩
    exact hi h.symm
  · intro h
    exact absurd (mem_univ σ) h

end Doubled

end VQSS

/-! ### The polynomial code as a label encoder -/

namespace PolynomialSharing

open Polynomial VQSS

section ShareEncoder

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι]
  [DecidableEq ι] {α : ι → F} {k : ℕ}

omit [Fintype F] [DecidableEq F] [DecidableEq ι] in
/-- The **recombination functional** `x ↦ ∑ᵢ rᵢ xᵢ`: with Lagrange coefficients `r` it reads the
secret of a share vector. -/
def recombLin (r : ι → F) : (ι → F) →ₗ[F] F where
  toFun x := ∑ i, r i * x i
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

omit [Fintype F] [DecidableEq F] [DecidableEq ι] in
theorem recombLin_apply (r x : ι → F) : recombLin r x = ∑ i, r i * x i := rfl

omit [Fintype F] [DecidableEq F] [DecidableEq ι] in
/-- **Share vectors are the Reed-Solomon words with the right secret**: for a recombination
vector `r`, `x` shares `s` iff `x` is a Reed-Solomon word of dimension `k` with `∑ rᵢ xᵢ = s`. -/
theorem isShare_iff {r : ι → F} (hr : IsRecombination α k r) {s : F} {x : ι → F} :
    IsShare α k s x ↔ x ∈ reedSolomon α k ∧ recombLin r x = s := by
  constructor
  · rintro ⟨f, hf, hf0, hfx⟩
    refine ⟨mem_reedSolomon.2 ⟨f, mem_degreeLT.1 hf, hfx⟩, ?_⟩
    rw [recombLin_apply, ← hf0, ← hr f hf]
    exact Finset.sum_congr rfl fun i _ => by rw [hfx i]
  · rintro ⟨hx, hs⟩
    obtain ⟨f, hf, hfx⟩ := mem_reedSolomon.1 hx
    refine ⟨f, mem_degreeLT.2 hf, ?_, hfx⟩
    rw [← hs, recombLin_apply, ← hr f (mem_degreeLT.2 hf)]
    exact Finset.sum_congr rfl fun i _ => by rw [hfx i]

omit [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι] in
/-- The constant word `(s, …, s)` shares `s`. -/
theorem isShare_const (hk : 1 ≤ k) (s : F) : IsShare α k s fun _ => s :=
  ⟨C s, mem_degreeLT.2 ((degree_C_le).trans_lt (by exact_mod_cast hk)), eval_C, fun _ => eval_C⟩

/-- The code `C ∩ ker λ` of the share vectors of `0`. -/
noncomputable abbrev zeroShares (α : ι → F) (k : ℕ) (r : ι → F) : Submodule F (ι → F) :=
  reedSolomon α k ⊓ LinearMap.ker (recombLin r)

open Classical in
/-- The normalization `|D|^{-1/2}` of the share encoder, `D` the share vectors of `0`. -/
noncomputable def shareNorm (α : ι → F) (k : ℕ) (r : ι → F) : ℂ :=
  (((√((univ.filter (· ∈ zeroShares α k r)).card : ℝ))⁻¹ : ℝ) : ℂ)

omit [DecidableEq F] in
theorem shareNorm_ne_zero (α : ι → F) (k : ℕ) (r : ι → F) : shareNorm α k r ≠ 0 := by
  classical
  have hpos : (0 : ℝ) < (univ.filter (· ∈ zeroShares α k r)).card := by
    exact_mod_cast Finset.card_pos.2 ⟨0, mem_filter.2 ⟨mem_univ _, (zeroShares α k r).zero_mem⟩⟩
  rw [shareNorm, Ne, Complex.ofReal_eq_zero, inv_eq_zero, Real.sqrt_eq_zero hpos.le]
  exact hpos.ne'

/-- **The normalized share encoder** of the polynomial code with threshold `k`:
`|s⟩ ↦ |D|^{-1/2} ∑_{x shares s} |x⟩`. -/
noncomputable def shareMat (α : ι → F) (k : ℕ) (r : ι → F) : Matrix (ι → F) F ℂ :=
  labelMat (reedSolomon α k) (recombLin r) (shareNorm α k r)

theorem shareMat_isometry (hk : 1 ≤ k) {r : ι → F} (hr : IsRecombination α k r) :
    (shareMat α k r)ᴴ * shareMat α k r = 1 := by
  refine labelMat_isometry (fun x hx x' hx' => label_iff_of_linear _ hx hx') inf_le_left
    fun s => ⟨fun _ => s, ((isShare_iff hr).1 (isShare_const hk s)).1,
      ((isShare_iff hr).1 (isShare_const hk s)).2⟩

theorem isLabelEncoder_shareMat (α : ι → F) (k : ℕ) (r : ι → F) :
    IsLabelEncoder (reedSolomon α k) (recombLin r) (shareNorm α k r) (shareMat α k r) :=
  isLabelEncoder_labelMat _ _ _

/-- The columns of the share encoder are the normalized basis codewords (8.67). -/
theorem col_shareMat (hα : Function.Injective α) (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι)
    {r : ι → F} (hr : IsRecombination α k r) (s : F) :
    (shareMat α k r).col s = shareNorm α k r • LinearCode.polyCodeword α k 1 fun _ => s := by
  classical
  funext x
  rw [col_apply, Pi.smul_apply, smul_eq_mul, isLabelEncoder_shareMat α k r x s]
  change _ = _ * shareState α k s x
  by_cases h : IsShare α k s x
  · rw [ite_eq_left ((isShare_iff hr).1 h), shareState_apply_of_isShare hα hk h, mul_one]
  · rw [ite_eq_right fun h' => h ((isShare_iff hr).2 h'), shareState_apply_of_not_isShare hk1 h,
      mul_zero]

end ShareEncoder

end PolynomialSharing

namespace FieldStabCode

open QCode VQSS PolynomialSharing

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod p) F] {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → F}

/-- **The normalized share encoder of the polynomial code** `(n, k, 1)` (Gottesman,
Definition 8.9, eq. (8.67)): an encoder of its code space whose basis state `s` is the uniform
superposition of the share vectors of `s`. -/
noncomputable def shareEncoder (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) {r : ι → F} (hr : IsRecombination α k r) :
    Encoder (polynomialCode (p := p) α h0 k 1 hk1).codeSpace F where
  toMatrix := shareMat α k r
  isometry := shareMat_isometry hk1 hr
  range_eq := by
    rw [Matrix.range_mulVecLin, ← span_polyCodeword (p := p) hα h0 hk1 hk]
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨s, rfl⟩
      rw [col_shareMat hα hk1 hk hr]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨β, rfl⟩
      have hβ : β = fun _ => β 0 := funext fun j => by rw [Subsingleton.elim j 0]
      have hcol := col_shareMat (r := r) hα hk1 hk hr (β 0)
      rw [hβ, ← inv_smul_smul₀ (shareNorm_ne_zero α k r) (LinearCode.polyCodeword α k 1 _),
        ← hcol]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem shareEncoder_toMatrix (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) {r : ι → F} (hr : IsRecombination α k r) :
    (shareEncoder (p := p) hα h0 hk1 hk hr).toMatrix = shareMat α k r := rfl

/-- The `X` code of the doubled polynomial sharing: every block is a Reed-Solomon word of
dimension `k`, and so is the vector of the block secrets. -/
noncomputable abbrev doubledCX (α : ι → F) (k : ℕ) (r : ι → F) : Submodule F ((Σ _ : ι, ι) → F) :=
  doubledCode (reedSolomon α k) (recombLin r)

/-- The `Z` code of the doubled polynomial sharing: the dual of its doubled sharings of `0`. -/
noncomputable abbrev doubledCZ (α : ι → F) (k : ℕ) (r : ι → F) : Submodule F ((Σ _ : ι, ι) → F) :=
  LinearCode.dual (doubledCX α k r ⊓ LinearMap.ker (doubledLabel (recombLin r)))

omit [Fact p.Prime] [Algebra (ZMod p) F] in
open Classical in
/-- **The doubled share encoder realizes the CSS projector of the doubled code**:
`W W† = Π_X Π_Z` for the CSS code `(C_X, C_Z)` with `C_X = doubledCX` (blocks and block secrets
in the Reed-Solomon code) and `C_Z = doubledCZ` (the dual of the doubled sharings of `0`). -/
theorem shareMat_doubled_mul_conjTranspose {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {k : ℕ}
    (hk1 : 1 ≤ k) {r : ι → F} (hr : IsRecombination α k r) :
    (sigmaKron (fun _ : ι => shareMat α k r) * shareMat α k r) *
        (sigmaKron (fun _ : ι => shareMat α k r) * shareMat α k r)ᴴ =
      diagProj (fun x => x ∈ doubledCX α k r) *
        fourierDiag ψ (fun y => y ∈ doubledCZ α k r) := by
  refine (isLabelEncoder_shareMat α k r).doubled.mul_conjTranspose_eq hψ inf_le_left
    (fun x hx x' hx' => label_iff_of_linear _ hx hx') ?_
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (shareMat α k r),
    sigmaKron_isometry fun _ => shareMat_isometry hk1 hr, Matrix.one_mul]
  exact shareMat_isometry hk1 hr

/-- The doubled share encoder: the secret is shared with the share encoder, and every share is
shared again with it. -/
noncomputable abbrev doubledShareMat (α : ι → F) (k : ℕ) (r : ι → F) :
    Matrix ((Σ _ : ι, ι) → F) F ℂ :=
  sigmaKron (fun _ : ι => shareMat α k r) * shareMat α k r

theorem doubled_shareEncoder_toMatrix (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) {r : ι → F} (hr : IsRecombination α k r) :
    ((shareEncoder (p := p) hα h0 hk1 hk hr).doubled
        (shareEncoder (p := p) hα h0 hk1 hk hr)).toMatrix = doubledShareMat α k r := rfl

omit [Fact p.Prime] [Algebra (ZMod p) F] in
open Classical in
/-- **Verifiable quantum secret sharing with the doubled polynomial code: binding with the CSS
consistency checks** (Crépeau-Gottesman-Smith 2002). Take `n ≥ 4 t + 1` players with distinct
nonzero nodes, the polynomial code `(n, 2 t + 1, 1)` at both levels with its normalized share
encoder, and a recombination vector `r`. There is one decoding channel `D` that

* recovers every secret from its doubled sharing after any operation of `t` cheaters
  (`QCode.exists_decoder_doubled`), and
* for **every** set `B` of at most `t` cheaters (honest sites: outside their blocks and
  columns), every channel `M` of the cheaters and **every** state `σ` of the `n²` shares,
  moves the decoded state by at most `δ(D (M σ), D σ) ≤ 2 √(ε_X + ε_Z)`, where `ε_X` is the
  weight of `σ` on words that do not agree with the explicit doubled code `doubledCX` on the
  honest sites and `ε_Z` the same in the Fourier frame for `doubledCZ`.

The two consistency projectors are those of the CSS presentation `W W† = Π_X Π_Z` of the doubled
code (`FieldStabCode.shareMat_doubled_mul_conjTranspose`), so `ε_X` and `ε_Z` are exactly the
quantities bounded by the two-basis checks of the verification
(`VQSS.average_afterRounds_bad_or_fourierBad_le` on the `n²` sites). -/
theorem exists_vqss_doubled_css (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0) {t : ℕ}
    (hn : 4 * t + 1 ≤ Fintype.card ι) {r : ι → F} (hr : IsRecombination α (2 * t + 1) r)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    ∃ D : KrausFamily ((Σ _ : ι, ι) → F) F, D.IsTP ∧
      (∀ N : KrausFamily ((Σ _ : ι, ι) → F) ((Σ _ : ι, ι) → F), N.IsTP →
        (∀ i, N.op i ∈ Submodule.span ℂ (cheaterErrors ι F t)) →
        ∀ ρ : Matrix F F ℂ,
          D.map (N.map (doubledShareMat α (2 * t + 1) r * ρ *
            (doubledShareMat α (2 * t + 1) r)ᴴ)) = ρ) ∧
      ∀ B : Finset ι, B.card ≤ t →
        ∀ M : KrausFamily ((Σ _ : ι, ι) → F) ((Σ _ : ι, ι) → F), M.IsTP →
          (∀ i, ManyBody.IsSupportedOn (M.op i) (rowsCols B B)) →
          ∀ σ : Matrix ((Σ _ : ι, ι) → F) ((Σ _ : ι, ι) → F) ℂ, σ.PosSemidef → σ.trace = 1 →
            traceDistance (D.map (M.map σ)) (D.map σ) ≤
              2 * √((diagProj (fun x => ¬ AgreesOn (doubledCX α (2 * t + 1) r)
                  (rowsCols B B)ᶜ x) * σ).trace.re +
                ((fourierMat ψ)ᴴ * diagProj (fun y => ¬ AgreesOn (doubledCZ α (2 * t + 1) r)
                  (rowsCols B B)ᶜ y) * fourierMat ψ * σ).trace.re) := by
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  let : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  have hk1 : 1 ≤ 2 * t + 1 := by omega
  have hkn : 2 * t + 1 ≤ Fintype.card ι := by omega
  set U := shareEncoder (p := ringChar F) hα h0 hk1 hkn hr
  have hd := distGE_polynomialCode_vqss (p := ringChar F) hα h0 hn
  obtain ⟨D, hD⟩ := ((U.doubled U).isQECC_iff (𝓔 := cheaterErrors ι F t)).mpr
    (corrects_doubled hd U hd)
  have hV := shareMat_doubled_mul_conjTranspose (α := α) hψ hk1 hr
  refine ⟨D, hD.isTP, fun N hN hmem ρ => hD.map_map_eq (U.doubled U).isometry hN hmem ρ,
    fun B hB M hM hMs σ hσ hσ1 => ?_⟩
  set H : Finset (Σ _ : ι, ι) := (rowsCols B B)ᶜ with hHdef
  have hHc : Hᶜ = rowsCols B B := compl_compl _
  have hPH := conjTranspose_consistentProj hψ _ _ H hV
  have hPP := consistentProj_mul_self hψ _ _ H hV
  have hdec : ∀ E : Matrix ((Σ _ : ι, ι) → F) ((Σ _ : ι, ι) → F) ℂ, ManyBody.IsSupportedOn E Hᶜ →
      ∀ l, ∃ a : ℂ, D.op l * E * doubledShareMat α (2 * t + 1) r = a • 1 :=
    fun E hE l => hD.exists_scalar ⟨B, B, hB, hB, hHc ▸ hE⟩ l
  have hbind := map_map_conj_eq_map_conj hψ _ _ H hV hD.isTP hdec hM
    (fun i => hHc ▸ hMs i) σ
  have hge := re_trace_consistentProj_ge hψ _ _ H hV hσ
  rw [hσ1, Complex.one_re] at hge
  refine (traceDistance_map_map_le hD.isTP hM hσ hσ1 hPH hPP hbind).trans ?_
  gcongr
  linarith

end FieldStabCode
