/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Pauli.Matrix.Qubit
import QICLean.Analysis.Real.ComplexSqrt

/-!
# Cat states

The `n`-qubit cat state `|cat⟩ = (|0⋯0⟩ + |1⋯1⟩) / √2` is the resource state of Shor's
fault-tolerant syndrome measurement. Its sign-flipped companion is
`|cat⁻⟩ = (|0⋯0⟩ − |1⋯1⟩) / √2`; we write `catState ι s` for `(|0⋯0⟩ + (−1)^s |1⋯1⟩) / √2`, so
that `|cat⟩ = catState ι 0` and `|cat⁻⟩ = catState ι 1`.

We prove that the cat state is stabilized by `X^{⊗n}` and by every `Z_i Z_j`, and that these
operators determine it: a vector fixed by all of them is a multiple of `|cat⟩`. We also record
the effect of a single-qubit error on the cat state as in the notes: a `Z` error at any qubit
turns `|cat⟩` into `|cat⁻⟩` (so `Z_i |cat⟩ = Z_j |cat⟩`), an `X` error gives `X_i |cat⟩`, and a
`Y` error gives `i X_i |cat⁻⟩`.

This is the one definition of the cat state in the library: the state `Gadget.catState w` of
`FTQCLean.FT.Gadgets`, used with the cat-state stabilizer `Gadget.catStab w` of Gottesman's
Section 11.1, is `catState (Fin w) 0`.

Source: R. Trivedi, NAT3045 lecture notes (2026), Part 3, §2.2 (the stabilizers
`S_cat = {Z₁Z₂, …, Z_{n−1}Z_n, X₁⋯X_n}` and the list of single errors on `|cat⟩`).

## Main definitions

* `FT.catState ι s`: the state `(|0⋯0⟩ + (−1)^s |1⋯1⟩) / √2`.

## Main statements

* `Pauli.toMatrix_mulVec_apply`: the action of a Pauli matrix on an arbitrary vector.
* `FT.catState_apply_zero`, `FT.catState_apply_one`, `FT.catState_apply_of_ne`: the entries.
* `FT.star_catState_dotProduct`: the cat state is normalized.
* `FT.toMatrix_ofX_one_mulVec_catState`, `FT.toMatrix_Z_mul_Z_mulVec_catState`: the stabilizers
  `X^{⊗n}` and `Z_i Z_j`.
* `FT.eq_smul_catState_of_forall`: the stabilizers determine the cat state.
* `FT.toMatrix_Z_mulVec_catState`, `FT.toMatrix_Z_mulVec_catState_eq`,
  `FT.toMatrix_Y_mulVec_catState`: single `Z` and `Y` errors on the cat state.
-/

open Matrix

namespace Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of a Pauli operator `i^k X^x Z^z` sends a vector `v` to the vector
`t ↦ i^k (−1)^(z · (t + x)) v (t + x)`. -/
theorem toMatrix_mulVec_apply (P : Pauli ι) (v : (ι → F2) → ℂ) (t : ι → F2) :
    (toMatrix P *ᵥ v) t =
      Complex.I ^ P.phase.val * (-1) ^ (P.z ⬝ᵥ (t + P.x)).val * v (t + P.x) := by
  rw [mulVec, dotProduct, Finset.sum_eq_single (t + P.x)]
  · rw [toMatrix_apply, ite_eq_left ((by rw [add_assoc, F2.vec_add_self, add_zero]))]
  · intro s _ hs
    rw [toMatrix_apply, ite_eq_right (fun h => hs (by
      rw [h, add_assoc, F2.vec_add_self, add_zero])), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `X` at qubit `j` acts on a vector by flipping the bit `j` of its argument. -/
theorem toMatrix_X_mulVec_apply (j : ι) (v : (ι → F2) → ℂ) (t : ι → F2) :
    (toMatrix (X j) *ᵥ v) t = v (t + Pi.single j 1) := by
  rw [toMatrix_mulVec_apply]
  simp

/-- `Z` at qubit `j` acts on a vector by the sign of the bit `j`. -/
theorem toMatrix_Z_mulVec_apply (j : ι) (v : (ι → F2) → ℂ) (t : ι → F2) :
    (toMatrix (Z j) *ᵥ v) t = (-1) ^ (t j).val * v t := by
  rw [toMatrix_mulVec_apply]
  simp [single_dotProduct]

/-- `Y = i X Z` on vectors. -/
theorem toMatrix_Y_mulVec (j : ι) (v : (ι → F2) → ℂ) :
    toMatrix (Y j) *ᵥ v = Complex.I • (toMatrix (X j) *ᵥ (toMatrix (Z j) *ᵥ v)) := by
  rw [Y_eq, map_mul, map_mul, toMatrix_scalar, ← mulVec_mulVec, ← mulVec_mulVec, smul_mulVec,
    one_mulVec, show (1 : ZMod 4).val = 1 from rfl, pow_one]

end Pauli

namespace FT

open Pauli

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The cat state `(|0⋯0⟩ + (−1)^s |1⋯1⟩) / √2` on the qubits `ι`; `catState ι 0` is `|cat⟩`
and `catState ι 1` is `|cat⁻⟩` (Trivedi, NAT3045 (2026), Part 3, §2.2). -/
noncomputable def catState (s : F2) : (ι → F2) → ℂ := fun t =>
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
    ((if t = 0 then 1 else 0) + (-1 : ℂ) ^ s.val * (if t = 1 then 1 else 0))

variable {ι}

private theorem neg_one_pow_val_add_one (s : F2) :
    (-1 : ℂ) ^ (s + 1).val = -(-1) ^ s.val := by
  rcases F2.eq_zero_or_eq_one s with rfl | rfl
  · simp [show (0 + 1 : F2) = 1 from rfl, show (1 : F2).val = 1 from rfl]
  · simp [show (1 + 1 : F2) = 0 from rfl, show (1 : F2).val = 1 from rfl]

private theorem neg_one_pow_val_mul_self (s : F2) :
    (-1 : ℂ) ^ s.val * (-1) ^ s.val = 1 := by
  rw [← mul_pow]; norm_num

omit [DecidableEq ι] in
/-- The value of the cat state at `0⋯0`. -/
theorem catState_apply_zero [Nonempty ι] (s : F2) :
    catState ι s 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  simp [catState, (zero_ne_one : (0 : ι → F2) ≠ 1)]

omit [DecidableEq ι] in
/-- The value of the cat state at `1⋯1`. -/
theorem catState_apply_one [Nonempty ι] (s : F2) :
    catState ι s 1 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (-1) ^ s.val := by
  simp [catState, (zero_ne_one : (0 : ι → F2) ≠ 1).symm]

omit [DecidableEq ι] in
/-- The cat state vanishes away from `0⋯0` and `1⋯1`. -/
theorem catState_apply_of_ne {s : F2} {t : ι → F2} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    catState ι s t = 0 := by
  simp [catState, h0, h1]

private theorem sqrt_two_ne_zero : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'

/-- The cat state is normalized (Trivedi, NAT3045 (2026), Part 3, §2.2). -/
theorem star_catState_dotProduct [Nonempty ι] (s : F2) :
    star (catState ι s) ⬝ᵥ catState ι s = 1 := by
  have h01 : (0 : ι → F2) ≠ 1 := zero_ne_one
  rw [dotProduct, Finset.sum_eq_add (0 : ι → F2) 1 h01 (fun t _ ht => by
      rw [Pi.star_apply, catState_apply_of_ne ht.1 ht.2, mul_zero]) (by simp) (by simp)]
  have hc : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hs : star ((-1 : ℂ) ^ s.val) = (-1) ^ s.val := by simp
  rw [Pi.star_apply, Pi.star_apply, catState_apply_zero, catState_apply_one, star_mul', hc, hs]
  have h := neg_one_pow_val_mul_self s
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 2⁻¹ :=
    Complex.invSqrtTwo_mul_self
  calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (-1) ^ s.val * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (-1) ^ s.val)
      = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (1 + (-1) ^ s.val * (-1) ^ s.val) := by ring
    _ = 1 := by rw [h, h2]; norm_num

omit [Fintype ι] [DecidableEq ι] in
private theorem vec_add_one_eq_zero_iff (t : ι → F2) : t + 1 = 0 ↔ t = 1 := by
  rw [add_eq_zero_iff_eq_neg, show (-1 : ι → F2) = 1 from funext fun _ => rfl]

omit [Fintype ι] [DecidableEq ι] in
private theorem vec_add_one_eq_one_iff (t : ι → F2) : t + 1 = 1 ↔ t = 0 :=
  add_eq_right

/-- `X^{⊗n} |cat_s⟩ = (−1)^s |cat_s⟩`; in particular `X^{⊗n}` stabilizes `|cat⟩`
(Trivedi, NAT3045 (2026), Part 3, §2.2). -/
theorem toMatrix_ofX_one_mulVec_catState [Nonempty ι] (s : F2) :
    toMatrix (ofX 1 : Pauli ι) *ᵥ catState ι s = (-1 : ℂ) ^ s.val • catState ι s := by
  funext t
  rw [toMatrix_mulVec_apply]
  simp only [GenPauli.ofX_phase, GenPauli.ofX_z, GenPauli.ofX_x, zero_dotProduct,
    show (0 : ZMod 4).val = 0 from rfl, show (0 : F2).val = 0 from rfl, pow_zero, one_mul,
    Pi.smul_apply, smul_eq_mul]
  by_cases ht0 : t = 0
  · rw [ht0, zero_add, catState_apply_one, catState_apply_zero]; ring
  · by_cases ht1 : t = 1
    · rw [ht1, F2.vec_add_self, catState_apply_one, catState_apply_zero]
      linear_combination (-((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * neg_one_pow_val_mul_self s
    · rw [catState_apply_of_ne ht0 ht1, catState_apply_of_ne
        (fun h => ht1 ((vec_add_one_eq_zero_iff t).1 h))
        (fun h => ht0 ((vec_add_one_eq_one_iff t).1 h)), mul_zero]

/-- `Z` at qubit `j` turns `|cat_s⟩` into `|cat_{s+1}⟩`: a single `Z` error on `|cat⟩` gives
`|cat⁻⟩` (Trivedi, NAT3045 (2026), Part 3, §2.2). -/
theorem toMatrix_Z_mulVec_catState (j : ι) (s : F2) :
    toMatrix (Z j) *ᵥ catState ι s = catState ι (s + 1) := by
  have : Nonempty ι := ⟨j⟩
  funext t
  rw [toMatrix_Z_mulVec_apply]
  by_cases ht0 : t = 0
  · rw [ht0, catState_apply_zero, catState_apply_zero]; simp
  · by_cases ht1 : t = 1
    · rw [ht1, catState_apply_one, catState_apply_one, neg_one_pow_val_add_one]
      simp [show (1 : F2).val = 1 from rfl]
    · rw [catState_apply_of_ne ht0 ht1, catState_apply_of_ne ht0 ht1, mul_zero]

/-- A `Z` error has the same effect on the cat state at every qubit: `Z_j |cat⟩ = Z_i |cat⟩`
(Trivedi, NAT3045 (2026), Part 3, §2.2, verification of the cat state). -/
theorem toMatrix_Z_mulVec_catState_eq (i j : ι) (s : F2) :
    toMatrix (Z j) *ᵥ catState ι s = toMatrix (Z i) *ᵥ catState ι s := by
  rw [toMatrix_Z_mulVec_catState, toMatrix_Z_mulVec_catState]

/-- `Z_i Z_j` stabilizes every cat state (Trivedi, NAT3045 (2026), Part 3, §2.2). -/
theorem toMatrix_Z_mul_Z_mulVec_catState (i j : ι) (s : F2) :
    toMatrix (Z i * Z j) *ᵥ catState ι s = catState ι s := by
  rw [map_mul, ← mulVec_mulVec, toMatrix_Z_mulVec_catState, toMatrix_Z_mulVec_catState,
    add_assoc, show (1 + 1 : F2) = 0 from rfl, add_zero]

/-- A single `Y` error on `|cat_s⟩` gives `i X_j |cat_{s+1}⟩`; for `s = 0` this is `X_j |cat⁻⟩`
up to the phase `i` (Trivedi, NAT3045 (2026), Part 3, §2.2). -/
theorem toMatrix_Y_mulVec_catState (j : ι) (s : F2) :
    toMatrix (Y j) *ᵥ catState ι s = Complex.I • (toMatrix (X j) *ᵥ catState ι (s + 1)) := by
  rw [toMatrix_Y_mulVec, toMatrix_Z_mulVec_catState]

/-- The stabilizers `Z_i Z_j` and `X^{⊗n}` determine the cat state: every vector fixed by all of
them is a multiple of `|cat⟩` (Trivedi, NAT3045 (2026), Part 3, §2.2: `|cat⟩` is the stabilizer
state of `S_cat`). -/
theorem eq_smul_catState_of_forall [Nonempty ι] {v : (ι → F2) → ℂ}
    (hZ : ∀ i j, toMatrix (Z i * Z j) *ᵥ v = v) (hX : toMatrix (ofX 1 : Pauli ι) *ᵥ v = v) :
    ∃ c : ℂ, v = c • catState ι 0 := by
  have hsupp : ∀ t : ι → F2, t ≠ 0 → t ≠ 1 → v t = 0 := by
    intro t ht0 ht1
    have : ∃ i j, t i ≠ t j := by
      by_contra h
      push Not at h
      obtain ⟨i, hi⟩ : ∃ i, t i ≠ 0 := by
        by_contra h'
        push Not at h'
        exact ht0 (funext h')
      refine ht1 (funext fun j => ?_)
      rw [← h i j]
      exact F2.eq_one_of_ne_zero hi
    obtain ⟨i, j, hij⟩ := this
    have h := congrFun (hZ i j) t
    rw [map_mul, ← mulVec_mulVec, toMatrix_Z_mulVec_apply, toMatrix_Z_mulVec_apply] at h
    have hsign : (-1 : ℂ) ^ (t i).val * (-1) ^ (t j).val = -1 := by
      rcases F2.eq_zero_or_eq_one (t i) with hi | hi <;>
        rcases F2.eq_zero_or_eq_one (t j) with hj | hj <;>
          simp_all [show (1 : F2).val = 1 from rfl]
    have : v t = -v t := by
      calc v t = (-1) ^ (t i).val * ((-1) ^ (t j).val * v t) := h.symm
        _ = -v t := by rw [← mul_assoc, hsign, neg_one_mul]
    linear_combination this / 2
  have h10 : v 1 = v 0 := by
    have h := congrFun hX 0
    rw [toMatrix_mulVec_apply] at h
    simpa using h
  refine ⟨((Real.sqrt 2 : ℝ) : ℂ) * v 0, funext fun t => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases ht0 : t = 0
  · rw [ht0, catState_apply_zero]; field_simp [sqrt_two_ne_zero]
  · by_cases ht1 : t = 1
    · rw [ht1, catState_apply_one, h10, show (0 : F2).val = 0 from rfl, pow_zero, mul_one]
      field_simp [sqrt_two_ne_zero]
    · rw [catState_apply_of_ne ht0 ht1, hsupp t ht0 ht1, mul_zero]

end FT
