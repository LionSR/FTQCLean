/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Distance
import Mathlib.Order.Zorn

/-!
# Maximal sets of detectable and of correctable errors

Gottesman (Section 2.5.5, p. 39) remarks that a code has a unique maximal set of detectable
errors but no unique maximal set of correctable errors. A code detects a set of errors when
every member is detectable, and the detectable operators form one subspace
`QCode.detectable Q`: it is the largest detected set and the only maximal one. The
error-correction conditions ask instead that `Eᴴ F` is detectable for every pair `E, F` of
errors. On a code of dimension at least two the singletons `{1}` and `{U}` are corrected for
the reflection `U = 1 - 2 |ψ⟩⟨ψ|` through a unit codeword `ψ`, but `{1, U}` is not, because `U`
is not detectable. Maximal corrected sets exist by the maximal principle for chains, since the
conditions only involve pairs of errors, and the two singletons lie in different maximal sets.
On a code of dimension at most one every operator is detectable and every set of errors is
corrected.

## Main statements

* `QCode.isGreatest_detects`, `QCode.maximal_detects_iff`: the detectable operators form the
  largest detected set, and the only maximal one.
* `QCode.exists_maximal_corrects`: every corrected set lies in a maximal corrected set.
* `QCode.exists_unitary_notMem_detectable`: a code of dimension at least two has a unitary
  that is not detectable.
* `QCode.exists_maximal_corrects_ne`: a code of dimension at least two has two different
  maximal corrected sets.
* `QCode.exists_isGreatest_corrects_iff`: a largest corrected set exists exactly when the code
  has dimension at most one.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March
2026), Section 2.5.5, p. 39 (the paragraph before Definition 2.7).
-/

open Matrix

namespace QCode

variable {n : Type*} [Fintype n]

/-- **The unique maximal set of detectable errors** (Gottesman, Section 2.5.5, p. 39): the
detectable operators form the largest set of errors that the code detects. -/
theorem isGreatest_detects (Q : QCode n) :
    IsGreatest {𝓔 | Detects Q 𝓔} (detectable Q : Set (Matrix n n ℂ)) :=
  ⟨fun _ h ↦ h, fun _ h ↦ h⟩

/-- A maximal set of detected errors is the set of all detectable operators (Gottesman,
Section 2.5.5, p. 39). -/
theorem maximal_detects_iff {Q : QCode n} {𝓔 : Set (Matrix n n ℂ)} :
    Maximal (Detects Q) 𝓔 ↔ 𝓔 = detectable Q := by
  constructor
  · intro h
    exact h.1.antisymm (h.2 (show Detects Q (detectable Q : Set (Matrix n n ℂ)) from subset_rfl)
      h.1)
  · rintro rfl
    exact ⟨subset_rfl, fun _ h _ ↦ h⟩

/-- Every set of errors corrected by `Q` lies in a maximal corrected set. The error-correction
conditions involve only pairs of errors, so the union of a chain of corrected sets is corrected,
and the maximal principle for chains applies. -/
theorem exists_maximal_corrects {m : Type*} [Fintype m] {Q : QCode n} {𝓔 : Set (Matrix m n ℂ)}
    (h : Corrects Q 𝓔) : ∃ 𝓜, 𝓔 ⊆ 𝓜 ∧ Maximal (Corrects Q) 𝓜 := by
  have hchain : ∀ c ⊆ {𝓕 : Set (Matrix m n ℂ) | Corrects Q 𝓕}, IsChain (· ⊆ ·) c →
      c.Nonempty → ∃ ub ∈ {𝓕 : Set (Matrix m n ℂ) | Corrects Q 𝓕}, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hc' _
    refine ⟨⋃₀ c, fun E hE F hF ↦ ?_, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    obtain ⟨s, hs, hEs⟩ := hE
    obtain ⟨t, ht, hFt⟩ := hF
    rcases hc'.total hs ht with hst | hts
    · exact hc ht E (hst hEs) F hFt
    · exact hc hs E hEs F (hts hFt)
  exact zorn_subset_nonempty _ hchain 𝓔 h

/-- On a code of dimension at least two a reflection through a codeword is a unitary that is
not detectable: `U = 1 - 2 |ψ⟩⟨ψ|` for a unit codeword `ψ` has `⟨ψ, U ψ⟩ = -1` while
`⟨φ, U φ⟩ = 1` for a unit codeword `φ` orthogonal to `ψ`. -/
theorem exists_unitary_notMem_detectable [DecidableEq n] {Q : QCode n}
    (hQ : 2 ≤ Module.finrank ℂ Q) : ∃ U : Matrix n n ℂ, Uᴴ * U = 1 ∧ U ∉ detectable Q := by
  obtain ⟨V, hV, hQV⟩ := Submodule.exists_isometry_range_eq Q
  let j₀ : Fin (Module.finrank ℂ Q) := ⟨0, by omega⟩
  let j₁ : Fin (Module.finrank ℂ Q) := ⟨1, by omega⟩
  have hj : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  have hmem : ∀ x, V *ᵥ x ∈ Q := fun x ↦ hQV.le (LinearMap.mem_range_self V.mulVecLin x)
  set P := V * single j₀ j₀ (1 : ℂ) * Vᴴ with hP
  have hPh : Pᴴ = P := by simp [hP, conjTranspose_mul, Matrix.mul_assoc]
  have hVPV : Vᴴ * P * V = single j₀ j₀ 1 := by
    rw [hP, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hV, Matrix.one_mul, Matrix.mul_assoc, hV,
      Matrix.mul_one]
  have hPP : P * P = P := by
    calc P * P = V * (single j₀ j₀ 1 * (Vᴴ * V) * single j₀ j₀ 1) * Vᴴ := by
          simp only [hP, Matrix.mul_assoc]
      _ = P := by rw [hV, Matrix.mul_one, single_mul_single_same, mul_one]
  refine ⟨1 - (2 : ℂ) • P, ?_, fun hU ↦ ?_⟩
  · rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, hPh, star_ofNat]
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hPP]
    module
  obtain ⟨c, hc⟩ := hU
  have hform : ∀ j, star (V *ᵥ Pi.single j 1) ⬝ᵥ ((1 - (2 : ℂ) • P) *ᵥ (V *ᵥ Pi.single j 1)) =
      (1 - (2 : ℂ) • single j₀ j₀ (1 : ℂ)) j j := by
    intro j
    rw [← star_dotProduct_conjTranspose_mul_mul_mulVec, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, hV, Matrix.mul_smul, Matrix.smul_mul, hVPV,
      star_single_dotProduct_mulVec_single]
  have hnorm : ∀ j, star (V *ᵥ Pi.single j 1) ⬝ᵥ (V *ᵥ Pi.single j (1 : ℂ)) = 1 := by
    intro j
    rw [star_mulVec_dotProduct_mulVec_of_isometry hV, dotProduct_single]
    simp
  have h₀ := hc _ (hmem (Pi.single j₀ 1)) _ (hmem (Pi.single j₀ 1))
  have h₁ := hc _ (hmem (Pi.single j₁ 1)) _ (hmem (Pi.single j₁ 1))
  have e₀ : (1 - (2 : ℂ) • single j₀ j₀ (1 : ℂ)) j₀ j₀ = -1 := by
    rw [Matrix.sub_apply, one_apply_eq, Matrix.smul_apply, single_apply_same]
    norm_num
  have e₁ : (1 - (2 : ℂ) • single j₀ j₀ (1 : ℂ)) j₁ j₁ = 1 := by
    rw [Matrix.sub_apply, one_apply_eq, Matrix.smul_apply, single_apply_of_row_ne hj]
    simp
  rw [hform, hnorm, e₀] at h₀
  rw [hform, hnorm, e₁] at h₁
  have h : (-1 : ℂ) = 1 := by linear_combination h₀ - h₁
  norm_num at h

/-- **There is no unique maximal set of correctable errors** (Gottesman, Section 2.5.5,
p. 39): a code of dimension at least two has two different maximal sets of corrected errors.
The singletons `{1}` and `{U}` of a unitary `U` that is not detectable are corrected, and no
corrected set contains both. -/
theorem exists_maximal_corrects_ne {Q : QCode n} (hQ : 2 ≤ Module.finrank ℂ Q) :
    ∃ 𝓔₁ 𝓔₂ : Set (Matrix n n ℂ), Maximal (Corrects Q) 𝓔₁ ∧ Maximal (Corrects Q) 𝓔₂ ∧
      𝓔₁ ≠ 𝓔₂ := by
  classical
  obtain ⟨U, hU, hUQ⟩ := exists_unitary_notMem_detectable hQ
  have h₁ : Corrects Q {(1 : Matrix n n ℂ)} := by
    rintro E rfl F rfl
    simpa using one_mem_detectable Q
  have h₂ : Corrects Q {U} := by
    rintro E rfl F rfl
    rw [hU]
    exact one_mem_detectable Q
  obtain ⟨𝓔₁, hs₁, hm₁⟩ := exists_maximal_corrects h₁
  obtain ⟨𝓔₂, hs₂, hm₂⟩ := exists_maximal_corrects h₂
  refine ⟨𝓔₁, 𝓔₂, hm₁, hm₂, ?_⟩
  rintro rfl
  have h := hm₁.1 1 (hs₁ rfl) U (hs₂ rfl)
  rw [conjTranspose_one, Matrix.one_mul] at h
  exact hUQ h

/-- A largest set of corrected errors exists exactly when the code has dimension at most one,
and then it is the set of all operators (Gottesman, Section 2.5.5, p. 39). -/
theorem exists_isGreatest_corrects_iff {Q : QCode n} :
    (∃ 𝓔₀ : Set (Matrix n n ℂ), IsGreatest {𝓔 | Corrects Q 𝓔} 𝓔₀) ↔
      Module.finrank ℂ Q ≤ 1 := by
  classical
  refine ⟨fun ⟨𝓔₀, h𝓔₀, hgr⟩ ↦ not_lt.mp fun hQ ↦ ?_, fun hQ ↦
    ⟨Set.univ, fun _ _ _ _ ↦ mem_detectable_of_finrank_le_one hQ _,
      fun _ _ ↦ Set.subset_univ _⟩⟩
  obtain ⟨U, hU, hUQ⟩ := exists_unitary_notMem_detectable hQ
  have h₁ : (1 : Matrix n n ℂ) ∈ 𝓔₀ :=
    hgr (show Corrects Q {(1 : Matrix n n ℂ)} by
      rintro E rfl F rfl
      simpa using one_mem_detectable Q) rfl
  have h₂ : U ∈ 𝓔₀ :=
    hgr (show Corrects Q {U} by
      rintro E rfl F rfl
      rw [hU]
      exact one_mem_detectable Q) rfl
  have h := h𝓔₀ 1 h₁ U h₂
  rw [conjTranspose_one, Matrix.one_mul] at h
  exact hUQ h

end QCode
