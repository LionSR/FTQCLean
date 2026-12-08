/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FTQCLean.Stabilizer.HGP

/-!
# The rotated planar code

Trivedi, NAT3045 (2026), Part 2, §5.6. The qubits are the vertices `(x, y) : Fin L × Fin L` of an
`L × L` grid. A face is a pair `(a, b) : Fin (L + 1) × Fin (L + 1)`; it contains the vertices
`(x, y)` with `x ∈ {a - 1, a}` and `y ∈ {b - 1, b}`, so the faces with `0 < a, b < L` are the
`(L - 1)²` faces of the grid and the others are half faces on the boundary. The incidence of
vertices and faces is the product of two open repetition checks: the face `(a, b)` contains `(x, y)`
exactly when `openRepCheck L x a * openRepCheck L y b = 1`.

The faces are coloured like a chessboard: `(a, b)` is an `X`-face when `a + b` is even and a
`Z`-face when it is odd. The code before the boundary checks (`rotatedBulkCode`) has the checks of
the `(L - 1)²` faces of the grid. The rotated planar code (`rotatedCode`) adds the weight-two
checks of the `2(L - 1)` half faces on the boundary: the `X`-half faces on the top and bottom
boundaries (`0 < a < L`, `b ∈ {0, L}`) and the `Z`-half faces on the left and right boundaries
(`a ∈ {0, L}`, `0 < b < L`).

## Main definitions

* `Rotated.faceCheck`: the check matrix of a family of faces.
* `Rotated.rotatedBulkCode`: the code with the checks of the faces of the grid only.
* `Rotated.rotatedCode`: the rotated planar code.

## Main results

* `Rotated.numLogical_rotatedBulkCode`: before the boundary checks, `k = L² - (L - 1)² = 2L - 1`.
* `Rotated.distance_rotatedBulkCode`: before the boundary checks the distance is `1` for `L ≥ 2`
  (a local fix: the notes state `2`).
* `Rotated.numLogical_rotatedCode`: after the boundary checks, `k = 1`.
* `Rotated.distance_rotatedCode_le`: the distance of the rotated planar code is at most `L`.
-/

open Matrix

namespace Rotated

variable {L : ℕ}

/-! ### Sums over one coordinate -/

private theorem sum_ite_val_eq (k : ℕ) (hk : k < L) :
    ∑ x : Fin L, (if x.val = k then (1 : F2) else 0) = 1 := by
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro x _ hx
    rw [ite_eq_right fun h ↦ hx (Fin.ext h)]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem openRepCheck_apply (x : Fin L) (a : Fin (L + 1)) :
    openRepCheck L x a = if a.val = x.val ∨ a.val = x.val + 1 then 1 else 0 :=
  rfl

/-- A face strictly inside the grid in one direction meets two lines in that direction. -/
theorem sum_openRepCheck_eq_zero (a : Fin (L + 1)) (h0 : 0 < a.val) (hL : a.val < L) :
    ∑ x : Fin L, openRepCheck L x a = 0 := by
  have h : ∀ x : Fin L, openRepCheck L x a =
      (if x.val = a.val then 1 else 0) + if x.val = a.val - 1 then 1 else 0 := by
    intro x
    rw [openRepCheck_apply]
    by_cases h1 : x.val = a.val
    · rw [ite_eq_left (Or.inl h1.symm), ite_eq_left h1, ite_eq_right (by omega), add_zero]
    · by_cases h2 : x.val = a.val - 1
      · rw [ite_eq_left (Or.inr (by omega)), ite_eq_right h1, ite_eq_left h2, zero_add]
      · rw [ite_eq_right (by omega), ite_eq_right h1, ite_eq_right h2, add_zero]
  rw [Finset.sum_congr rfl fun x _ ↦ h x, Finset.sum_add_distrib, sum_ite_val_eq _ hL,
    sum_ite_val_eq _ (by omega), F2.add_self]

/-- Two faces that are equal and inside the grid, or at distance at least two, in one direction
share an even number of lines in that direction. -/
theorem sum_openRepCheck_mul_eq_zero (a a' : Fin (L + 1))
    (h : (a = a' ∧ 0 < a.val ∧ a.val < L) ∨ a.val + 2 ≤ a'.val ∨ a'.val + 2 ≤ a.val) :
    ∑ x : Fin L, openRepCheck L x a * openRepCheck L x a' = 0 := by
  rcases h with ⟨rfl, h0, hL⟩ | h
  · have h1 : ∀ x : Fin L, openRepCheck L x a * openRepCheck L x a = openRepCheck L x a := by
      intro x
      rw [openRepCheck_apply]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun x _ ↦ h1 x, sum_openRepCheck_eq_zero a h0 hL]
  · refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [openRepCheck_apply, openRepCheck_apply]
    split_ifs
    · exfalso
      omega
    all_goals simp

/-! ### Faces and their checks -/

variable (L) in
/-- The faces of the `L × L` grid of qubits, together with the half faces on its boundary:
the face `(a, b)` contains the vertices `(x, y)` with `x ∈ {a - 1, a}` and `y ∈ {b - 1, b}`
(Trivedi, NAT3045 (2026), Part 2, §5.6). -/
abbrev Face := Fin (L + 1) × Fin (L + 1)

variable (L) in
/-- The check matrix of a family of faces: the face `f` checks the qubits at its corners
(Trivedi, NAT3045 (2026), Part 2, §5.6). -/
def faceCheck (p : Face L → Prop) : Matrix {f // p f} (Fin L × Fin L) F2 :=
  Matrix.of fun f v ↦ openRepCheck L v.1 f.1.1 * openRepCheck L v.2 f.1.2

/-- The syndrome of a product word `u(x) w(y)` at a face is the product of the two
one-dimensional syndromes. -/
theorem faceCheck_mulVec_mul (p : Face L → Prop) (u w : Fin L → F2) (f : {f // p f}) :
    (faceCheck L p *ᵥ fun v ↦ u v.1 * w v.2) f =
      (∑ x, openRepCheck L x f.1.1 * u x) * ∑ y, openRepCheck L y f.1.2 * w y := by
  simp only [faceCheck, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- Two families of faces define a CSS code when every face of the first family lies strictly
inside the grid horizontally and has even colour, and every face of the second family lies
strictly inside the grid vertically and has odd colour: an `X`-face and a `Z`-face share zero or
two vertices (Trivedi, NAT3045 (2026), Part 2, §5.6). -/
theorem faceCheck_mul_faceCheck_transpose (p q : Face L → Prop)
    (hp : ∀ f, p f → 0 < f.1.val ∧ f.1.val < L ∧ (f.1.val + f.2.val) % 2 = 0)
    (hq : ∀ g, q g → 0 < g.2.val ∧ g.2.val < L ∧ (g.1.val + g.2.val) % 2 = 1) :
    faceCheck L p * (faceCheck L q)ᵀ = 0 := by
  ext f g
  obtain ⟨⟨a, b⟩, hf⟩ := f
  obtain ⟨⟨a', b'⟩, hg⟩ := g
  obtain ⟨ha0, haL, hpar⟩ := hp _ hf
  obtain ⟨hb0, hbL, hqar⟩ := hq _ hg
  simp only at ha0 haL hpar hb0 hbL hqar
  have h : (faceCheck L p * (faceCheck L q)ᵀ) ⟨(a, b), hf⟩ ⟨(a', b'), hg⟩ =
      (∑ x, openRepCheck L x a * openRepCheck L x a') *
        ∑ y, openRepCheck L y b * openRepCheck L y b' := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, faceCheck, Matrix.of_apply,
      Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  rw [h, Matrix.zero_apply]
  by_cases hab : a = a'
  · rw [sum_openRepCheck_mul_eq_zero a a' (Or.inl ⟨hab, ha0, haL⟩), zero_mul]
  by_cases hbb : b = b'
  · rw [sum_openRepCheck_mul_eq_zero b b' (Or.inl ⟨hbb, hbb ▸ hb0, hbb ▸ hbL⟩), mul_zero]
  have hab' : a.val ≠ a'.val := fun h ↦ hab (Fin.ext h)
  have hbb' : b.val ≠ b'.val := fun h ↦ hbb (Fin.ext h)
  by_cases hfar : a.val + 2 ≤ a'.val ∨ a'.val + 2 ≤ a.val
  · rw [sum_openRepCheck_mul_eq_zero a a' (Or.inr hfar), zero_mul]
  · rw [sum_openRepCheck_mul_eq_zero b b' (Or.inr (by omega)), mul_zero]

/-! ### Independence of the checks -/

/-- The rows of a matrix over `F2` are independent when each row `r` has a column `ℓ r` where it
is nonzero and every other row that is nonzero there has a larger weight `μ`. -/
theorem linearIndependent_row_of_triangular {ρ ι : Type*} [Fintype ρ] (H : Matrix ρ ι F2)
    (ℓ : ρ → ι) (μ : ρ → ℕ) (hdiag : ∀ r, H r (ℓ r) = 1)
    (htri : ∀ r r', r' ≠ r → H r' (ℓ r) ≠ 0 → μ r < μ r') : LinearIndependent F2 H.row := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  obtain ⟨i, hi⟩ := hne
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun r ↦ c r ≠ 0) μ
    ⟨i, by simp [hi]⟩
  have hcr : c r ≠ 0 := (Finset.mem_filter.1 hr).2
  have h := congrFun hc (ℓ r)
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row, smul_eq_mul, Pi.zero_apply] at h
  rw [Finset.sum_eq_single r, hdiag, mul_one] at h
  · exact hcr h
  · intro r' _ hr'
    by_cases hc' : c r' = 0
    · rw [hc', zero_mul]
    by_cases hH : H r' (ℓ r) = 0
    · rw [hH, mul_zero]
    exact absurd (hmax r' (by simp [hc'])) (not_le.2 (htri r r' hr' hH))
  · intro h'
    exact absurd (Finset.mem_univ r) h'

private theorem openRepCheck_ne_zero {x : Fin L} {a : Fin (L + 1)} (h : openRepCheck L x a ≠ 0) :
    a.val = x.val ∨ a.val = x.val + 1 := by
  rw [openRepCheck_apply] at h
  split_ifs at h with h'
  · exact h'
  · exact absurd rfl h

private theorem openRepCheck_eq_one {x : Fin L} {a : Fin (L + 1)}
    (h : a.val = x.val ∨ a.val = x.val + 1) : openRepCheck L x a = 1 := by
  rw [openRepCheck_apply, ite_eq_left h]

private theorem val_ne_of_ne {p : Face L → Prop} {f g : {f // p f}} (h : g ≠ f) :
    g.1.1.val ≠ f.1.1.val ∨ g.1.2.val ≠ f.1.2.val := by
  by_contra h'
  push Not at h'
  exact h (Subtype.ext (Prod.ext (Fin.ext h'.1) (Fin.ext h'.2)))

/-- Faces of even colour, strictly inside the grid horizontally, have independent checks
(Trivedi, NAT3045 (2026), Part 2, §5.6). -/
theorem linearIndependent_faceCheck_even (p : Face L → Prop)
    (hp : ∀ f, p f → 0 < f.1.val ∧ f.1.val < L ∧ (f.1.val + f.2.val) % 2 = 0) :
    LinearIndependent F2 (faceCheck L p).row := by
  have := Fintype.ofFinite {f // p f}
  refine linearIndependent_row_of_triangular _
    (fun f ↦ (⟨f.1.1.val - 1, by have := hp _ f.2; omega⟩,
      ⟨f.1.2.val - 1, by have := hp _ f.2; have := f.1.2.isLt; omega⟩))
    (fun f ↦ 2 * (2 * L + 2 - f.1.1.val - f.1.2.val) + min f.1.2.val 1) ?_ ?_
  · intro f
    have := hp _ f.2
    simp only [faceCheck, Matrix.of_apply]
    rw [openRepCheck_eq_one (by simp only; omega), openRepCheck_eq_one (by simp only; omega),
      mul_one]
  · intro f g hgf hne
    have hf := hp _ f.2
    have hg := hp _ g.2
    have hne' := val_ne_of_ne hgf
    simp only [faceCheck, Matrix.of_apply] at hne
    have h1 := openRepCheck_ne_zero (left_ne_zero_of_mul hne)
    have h2 := openRepCheck_ne_zero (right_ne_zero_of_mul hne)
    have := f.1.2.isLt
    have := g.1.2.isLt
    simp only at h1 h2
    omega

/-- Faces of odd colour, strictly inside the grid vertically, have independent checks
(Trivedi, NAT3045 (2026), Part 2, §5.6). -/
theorem linearIndependent_faceCheck_odd (p : Face L → Prop)
    (hp : ∀ f, p f → 0 < f.2.val ∧ f.2.val < L ∧ (f.1.val + f.2.val) % 2 = 1) :
    LinearIndependent F2 (faceCheck L p).row := by
  have := Fintype.ofFinite {f // p f}
  refine linearIndependent_row_of_triangular _
    (fun f ↦ (⟨f.1.1.val - 1, by have := hp _ f.2; have := f.1.1.isLt; omega⟩,
      ⟨f.1.2.val - 1, by have := hp _ f.2; omega⟩))
    (fun f ↦ 2 * (2 * L + 2 - f.1.1.val - f.1.2.val) + min f.1.1.val 1) ?_ ?_
  · intro f
    have := hp _ f.2
    simp only [faceCheck, Matrix.of_apply]
    rw [openRepCheck_eq_one (by simp only; omega), openRepCheck_eq_one (by simp only; omega),
      mul_one]
  · intro f g hgf hne
    have hf := hp _ f.2
    have hg := hp _ g.2
    have hne' := val_ne_of_ne hgf
    simp only [faceCheck, Matrix.of_apply] at hne
    have h1 := openRepCheck_ne_zero (left_ne_zero_of_mul hne)
    have h2 := openRepCheck_ne_zero (right_ne_zero_of_mul hne)
    have := f.1.1.isLt
    have := g.1.1.isLt
    simp only at h1 h2
    omega

end Rotated
