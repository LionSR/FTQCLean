/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Spectral bounds for families of generators, and their amplification

Let `G` be a finite group and `a : ι → G` a finite family of elements, repetitions allowed. The
right Cayley operator of `a` sends `w : G → ℝ` to `g ↦ ∑ᵢ w (g aᵢ)`. The family has **spectral
bound** `L` (`CayleyFamily.SpectralBound`) if this operator multiplies the sum of squares of every
mean-zero function by at most `L`.

Spectral bounds multiply under products of families (`CayleyFamily.SpectralBound.mul`). So the
family of all words of length `k` has the bound `L ^ k` (`CayleyFamily.SpectralBound.words`), with
`|ι| ^ k` elements. If `L < |ι|²`, the ratio of the norm to the degree falls below any `c > 0` at a
length `k` that depends only on `|ι|`, `L` and `c` (`CayleyFamily.exists_length`): an expander
family of bounded degree gives one with an arbitrarily small ratio. Families, unlike subsets of
`G`, need no hypothesis that the products are distinct.

The same holds for the left operators `g ↦ ∑ᵢ w (aᵢ g)` (`CayleyFamily.LeftSpectralBound`), which
are conjugate to the right operators of the inverse family.
-/

open Finset

namespace CayleyFamily

variable {G ι κ : Type*} [Group G] [Fintype G] [Fintype ι] [Fintype κ]

/-- The right Cayley operator of the family `a` multiplies the sum of squares of every mean-zero
function by at most `L`. -/
def SpectralBound (a : ι → G) (L : ℝ) : Prop :=
  ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, (∑ i, w (g * a i)) ^ 2 ≤ L * ∑ g, w g ^ 2

/-- The left Cayley operator of the family `a` multiplies the sum of squares of every mean-zero
function by at most `L`. -/
def LeftSpectralBound (a : ι → G) (L : ℝ) : Prop :=
  ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, (∑ i, w (a i * g)) ^ 2 ≤ L * ∑ g, w g ^ 2

/-- The left operator of a family is conjugate, by `g ↦ g⁻¹`, to the right operator of the family
of inverses. -/
theorem leftSpectralBound_iff {a : ι → G} {L : ℝ} :
    LeftSpectralBound a L ↔ SpectralBound (fun i => (a i)⁻¹) L := by
  have key : ∀ f : G → ℝ, ∑ g, f g⁻¹ = ∑ g, f g := fun f => Equiv.sum_comp (Equiv.inv G) f
  constructor <;> intro h w hw
  · have := h (fun g => w g⁻¹) ((key w).trans hw)
    simp only [mul_inv_rev] at this
    rw [key fun g => w g ^ 2, key fun g => (∑ i, w (g * (a i)⁻¹)) ^ 2] at this
    exact this
  · have := h (fun g => w g⁻¹) ((key w).trans hw)
    simp only [mul_inv_rev, inv_inv] at this
    rw [key fun g => w g ^ 2, key fun g => (∑ i, w (a i * g)) ^ 2] at this
    exact this

omit [Fintype ι] in
theorem sum_mul_right_eq (w : G → ℝ) (b : G) : ∑ g, w (g * b) = ∑ g, w g :=
  Equiv.sum_comp (Equiv.mulRight b) w

/-- **Spectral bounds multiply under products of families.** -/
theorem SpectralBound.mul {a : ι → G} {b : κ → G} {L M : ℝ} (hL : 0 ≤ L)
    (ha : SpectralBound a L) (hb : SpectralBound b M) :
    SpectralBound (fun i : ι × κ => a i.1 * b i.2) (L * M) := by
  intro w hw
  have h0 : ∑ g, ∑ j, w (g * b j) = 0 := by
    rw [sum_comm]
    simp only [sum_mul_right_eq, hw, sum_const_zero]
  calc ∑ g, (∑ i : ι × κ, w (g * (a i.1 * b i.2))) ^ 2
      = ∑ g, (∑ i, ∑ j, w (g * a i * b j)) ^ 2 := by
        simp only [Fintype.sum_prod_type, mul_assoc]
    _ ≤ L * ∑ g, (∑ j, w (g * b j)) ^ 2 := ha _ h0
    _ ≤ L * (M * ∑ g, w g ^ 2) := mul_le_mul_of_nonneg_left (hb w hw) hL
    _ = L * M * ∑ g, w g ^ 2 := (mul_assoc _ _ _).symm

/-- A spectral bound does not depend on the labels. -/
theorem SpectralBound.of_equiv {a : ι → G} {b : κ → G} {L : ℝ} (h : SpectralBound a L)
    (e : κ ≃ ι) (he : ∀ k, b k = a (e k)) : SpectralBound b L := by
  intro w hw
  have key : ∀ g, ∑ k, w (g * b k) = ∑ i, w (g * a i) := fun g => by
    simp only [he]
    exact Equiv.sum_comp e fun i => w (g * a i)
  simp only [key]
  exact h w hw

/-- For a family closed under inverses, the left and the right operators have the same bounds. -/
theorem SpectralBound.left {a : ι → G} {L : ℝ} (h : SpectralBound a L) (e : ι ≃ ι)
    (he : ∀ i, (a i)⁻¹ = a (e i)) : LeftSpectralBound a L :=
  leftSpectralBound_iff.2 (h.of_equiv e he)

/-- A family without repetitions has the spectral bound of the set of its values. -/
theorem SpectralBound.of_finset {a : ι → G} (ha : Function.Injective a) {A : Finset G}
    (hA : ∀ x, x ∈ A ↔ ∃ i, a i = x) {L : ℝ}
    (h : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, (∑ x : A, w (g * x)) ^ 2 ≤ L * ∑ g, w g ^ 2) :
    SpectralBound a L := by
  classical
  have hA' : A = univ.image a := by ext x; simp [hA]
  intro w hw
  have key : ∀ g, ∑ x : A, w (g * x) = ∑ i, w (g * a i) := fun g => by
    rw [sum_coe_sort A fun x => w (g * x), hA', sum_image ha.injOn]
  simpa only [key] using h w hw

/-- The product `a (u 0) ⋯ a (u (k - 1))` of a word `u` of length `k` in the family `a`. -/
def word (a : ι → G) (k : ℕ) (u : Fin k → ι) : G := (List.ofFn fun i => a (u i)).prod

/-- **Amplification**: the words of length `k` have the spectral bound `L ^ k`. -/
theorem SpectralBound.words {a : ι → G} {L : ℝ} (hL : 0 ≤ L) (ha : SpectralBound a L) (k : ℕ) :
    SpectralBound (word a k) (L ^ k) := by
  induction k with
  | zero =>
    intro w _
    simp [word]
  | succ k ih =>
    rw [pow_succ']
    refine (ha.mul hL ih).of_equiv (Fin.consEquiv fun _ => ι).symm fun u => ?_
    simp [word, List.ofFn_succ, Fin.consEquiv, Fin.tail]

omit [Fintype G] [Fintype ι] in
/-- The words in the inverses are the inverses of the reversed words. -/
theorem word_inv (a : ι → G) (k : ℕ) (u : Fin k → ι) :
    (word a k u)⁻¹ = word (fun i => (a i)⁻¹) k (u ∘ Fin.rev) := by
  rw [word, List.prod_inv_reverse, List.map_ofFn, word]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn, Function.comp]
  congr 3
  ext
  simp only [Fin.val_rev]
  omega

omit [Fintype G] [Fintype ι] in
/-- If a family is closed under inverses, so is the family of its words of length `k`. -/
theorem word_symm {a : ι → G} (e : ι ≃ ι) (he : ∀ i, (a i)⁻¹ = a (e i)) (k : ℕ)
    (u : Fin k → ι) : (word a k u)⁻¹ = word a k (Equiv.arrowCongr Fin.revPerm e u) := by
  rw [word_inv]
  simp only [he]
  rfl

/-- **Amplification for left operators.** -/
theorem LeftSpectralBound.words {a : ι → G} {L : ℝ} (hL : 0 ≤ L) (ha : LeftSpectralBound a L)
    (k : ℕ) : LeftSpectralBound (word a k) (L ^ k) := by
  rw [leftSpectralBound_iff] at ha ⊢
  refine (ha.words hL k).of_equiv (Equiv.arrowCongr Fin.revPerm (Equiv.refl ι)) fun u => ?_
  rw [word_inv]
  rfl

/-- **The length of the words.** If `L < d ^ 2` and `c > 0`, then `L ^ k ≤ (c d ^ k) ^ 2` for some
`k ≥ 1` which depends only on `d`, `L` and `c`. With `d = |ι|`, the family of words of length `k`
has degree `Δ = d ^ k` and norm at most `c Δ` on mean-zero functions. -/
theorem exists_length {d L c : ℝ} (hd : 0 < d) (hL : 0 ≤ L) (hLd : L < d ^ 2) (hc : 0 < c) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ m ≥ k, L ^ m ≤ (c * d ^ m) ^ 2 := by
  have hd2 : 0 < d ^ 2 := by positivity
  have hr0 : 0 ≤ L / d ^ 2 := by positivity
  have hr1 : L / d ^ 2 < 1 := (div_lt_one hd2).2 hLd
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (pow_pos hc 2) hr1
  refine ⟨k + 1, by omega, fun m hm => ?_⟩
  have h : (L / d ^ 2) ^ m ≤ c ^ 2 :=
    (pow_le_pow_of_le_one hr0 hr1.le (by omega : k ≤ m)).trans hk.le
  rw [div_pow, div_le_iff₀ (by positivity)] at h
  calc L ^ m ≤ c ^ 2 * (d ^ 2) ^ m := h
    _ = (c * d ^ m) ^ 2 := by ring

end CayleyFamily
