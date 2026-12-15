/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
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

For odd `L = 2m + 1` the rotated surface code with its exact distance `2m + 1` is
`rotatedSurfaceCode m` of `FTQCLean.Codes.Quantum.SurfaceCodes`. This file keeps the presentation
of the notes for every `L`, as a product of open repetition checks, because it also contains the
code before the boundary checks. The local fix on the distance of that code is recorded in
`docs/paper-gaps/trivedi_rotated_bulk_distance.tex`.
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

/-- A face strictly inside the grid in one direction meets two lines in that direction.
Used for Trivedi, NAT3045 (2026), Part 2, §5.6. -/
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
share an even number of lines in that direction. Used for Trivedi, NAT3045 (2026), Part 2, §5.6. -/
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
  Matrix.of fun f v ↦ openRepCheck L v.1 f.val.1 * openRepCheck L v.2 f.val.2

/-- The syndrome of a product word `u(x) w(y)` at a face is the product of the two
one-dimensional syndromes. Used for Trivedi, NAT3045 (2026), Part 2, §5.6. -/
theorem faceCheck_mulVec_mul (p : Face L → Prop) (u w : Fin L → F2) (f : {f // p f}) :
    (faceCheck L p *ᵥ fun v ↦ u v.1 * w v.2) f =
      (∑ x, openRepCheck L x f.val.1 * u x) * ∑ y, openRepCheck L y f.val.2 * w y := by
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
is nonzero and every other row that is nonzero there has a larger weight `μ`.
Used for Trivedi, NAT3045 (2026), Part 2, §5.6. -/
theorem linearIndependent_row_of_triangular {ρ ι : Type*} [Finite ρ] (H : Matrix ρ ι F2)
    (ℓ : ρ → ι) (μ : ρ → ℕ) (hdiag : ∀ r, H r (ℓ r) = 1)
    (htri : ∀ r r', r' ≠ r → H r' (ℓ r) ≠ 0 → μ r < μ r') : LinearIndependent F2 H.row := by
  classical
  cases nonempty_fintype ρ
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
    g.val.1.val ≠ f.val.1.val ∨ g.val.2.val ≠ f.val.2.val := by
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
    (fun f ↦ (⟨f.val.1.val - 1, by have := hp _ f.property; omega⟩,
      ⟨f.val.2.val - 1, by have := hp _ f.property; have := f.val.2.isLt; omega⟩))
    (fun f ↦ 2 * (2 * L + 2 - f.val.1.val - f.val.2.val) + min f.val.2.val 1) ?_ ?_
  · intro f
    have := hp _ f.property
    simp only [faceCheck, Matrix.of_apply]
    rw [openRepCheck_eq_one (by simp only; omega), openRepCheck_eq_one (by simp only; omega),
      mul_one]
  · intro f g hgf hne
    have hf := hp _ f.property
    have hg := hp _ g.property
    have hne' := val_ne_of_ne hgf
    simp only [faceCheck, Matrix.of_apply] at hne
    have h1 := openRepCheck_ne_zero (left_ne_zero_of_mul hne)
    have h2 := openRepCheck_ne_zero (right_ne_zero_of_mul hne)
    have := f.val.2.isLt
    have := g.val.2.isLt
    simp only at h1 h2
    omega

/-- Faces of odd colour, strictly inside the grid vertically, have independent checks
(Trivedi, NAT3045 (2026), Part 2, §5.6). -/
theorem linearIndependent_faceCheck_odd (p : Face L → Prop)
    (hp : ∀ f, p f → 0 < f.2.val ∧ f.2.val < L ∧ (f.1.val + f.2.val) % 2 = 1) :
    LinearIndependent F2 (faceCheck L p).row := by
  have := Fintype.ofFinite {f // p f}
  refine linearIndependent_row_of_triangular _
    (fun f ↦ (⟨f.val.1.val - 1, by have := hp _ f.property; have := f.val.1.isLt; omega⟩,
      ⟨f.val.2.val - 1, by have := hp _ f.property; omega⟩))
    (fun f ↦ 2 * (2 * L + 2 - f.val.1.val - f.val.2.val) + min f.val.1.val 1) ?_ ?_
  · intro f
    have := hp _ f.property
    simp only [faceCheck, Matrix.of_apply]
    rw [openRepCheck_eq_one (by simp only; omega), openRepCheck_eq_one (by simp only; omega),
      mul_one]
  · intro f g hgf hne
    have hf := hp _ f.property
    have hg := hp _ g.property
    have hne' := val_ne_of_ne hgf
    simp only [faceCheck, Matrix.of_apply] at hne
    have h1 := openRepCheck_ne_zero (left_ne_zero_of_mul hne)
    have h2 := openRepCheck_ne_zero (right_ne_zero_of_mul hne)
    have := f.val.1.isLt
    have := g.val.1.isLt
    simp only at h1 h2
    omega

/-! ### The two codes -/

variable (L) in
/-- The `X`-faces of the rotated planar code: the faces of even colour with `0 < a < L`, namely
the faces of the grid of even colour and the `X`-half faces on the top and bottom boundaries
(Trivedi, NAT3045 (2026), Part 2, §5.6). -/
def IsXFace (f : Face L) : Prop :=
  0 < f.1.val ∧ f.1.val < L ∧ (f.1.val + f.2.val) % 2 = 0

variable (L) in
/-- The `Z`-faces of the rotated planar code: the faces of odd colour with `0 < b < L`, namely
the faces of the grid of odd colour and the `Z`-half faces on the left and right boundaries
(Trivedi, NAT3045 (2026), Part 2, §5.6). -/
def IsZFace (f : Face L) : Prop :=
  0 < f.2.val ∧ f.2.val < L ∧ (f.1.val + f.2.val) % 2 = 1

variable (L) in
/-- The `X`-faces of the grid, without the boundary half faces (Trivedi, NAT3045 (2026), Part 2,
§5.6). -/
def IsXBulkFace (f : Face L) : Prop :=
  IsXFace L f ∧ 0 < f.2.val ∧ f.2.val < L

variable (L) in
/-- The `Z`-faces of the grid, without the boundary half faces (Trivedi, NAT3045 (2026), Part 2,
§5.6). -/
def IsZBulkFace (f : Face L) : Prop :=
  IsZFace L f ∧ 0 < f.1.val ∧ f.1.val < L

instance : DecidablePred (IsXFace L) := fun _ ↦ by unfold IsXFace; infer_instance
instance : DecidablePred (IsZFace L) := fun _ ↦ by unfold IsZFace; infer_instance
instance : DecidablePred (IsXBulkFace L) := fun _ ↦ by unfold IsXBulkFace; infer_instance
instance : DecidablePred (IsZBulkFace L) := fun _ ↦ by unfold IsZBulkFace; infer_instance

variable (L) in
/-- The code on the `L × L` grid with the checks of its `(L - 1)²` faces only, before the
boundary checks are added (Trivedi, NAT3045 (2026), Part 2, §5.6). -/
def rotatedBulkCode : CSSCode (Fin L × Fin L) :=
  CSSCode.ofCheck (faceCheck L (IsXBulkFace L)) (faceCheck L (IsZBulkFace L))
    (faceCheck_mul_faceCheck_transpose _ _ (fun _ h ↦ h.1) (fun _ h ↦ h.1))

variable (L) in
/-- The rotated planar code: the checks of the faces of the grid together with the weight-two
checks of the `2(L - 1)` boundary half faces (Trivedi, NAT3045 (2026), Part 2, §5.6).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/rotated_surface> -/
def rotatedCode : CSSCode (Fin L × Fin L) :=
  CSSCode.ofCheck (faceCheck L (IsXFace L)) (faceCheck L (IsZFace L))
    (faceCheck_mul_faceCheck_transpose _ _ (fun _ h ↦ h) (fun _ h ↦ h))

/-! ### Counting the checks -/

private theorem sum_range_ite_Ioo :
    ∑ k ∈ Finset.range (L + 1), (if 0 < k ∧ k < L then 1 else 0 : ℕ) = L - 1 := by
  have h : (Finset.range (L + 1)).filter (fun k ↦ 0 < k ∧ k < L) = Finset.Ioo 0 L := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]
    omega
  rw [← Finset.sum_filter, h, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Ioo]
  omega

private theorem sum_fin_ite_Ioo :
    ∑ a : Fin (L + 1), (if 0 < a.val ∧ a.val < L then 1 else 0 : ℕ) = L - 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ if 0 < k ∧ k < L then 1 else 0 : ℕ → ℕ)]
  exact sum_range_ite_Ioo

private theorem card_subtype_eq_sum (p : Face L → Prop) [DecidablePred p] :
    Fintype.card {f // p f} = ∑ f : Face L, if p f then 1 else 0 := by
  rw [Fintype.card_subtype, Finset.card_filter]

/-- The rotated planar code has `L² - 1` checks: `(L - 1)²` faces and `2(L - 1)` half faces
(Trivedi, NAT3045 (2026), Part 2, §5.6). -/
theorem card_xFace_add_card_zFace (hL : 1 ≤ L) :
    Fintype.card {f // IsXFace L f} + Fintype.card {f // IsZFace L f} + 1 = L ^ 2 := by
  have hswap : Fintype.card {f // IsZFace L f} =
      Fintype.card {f : Face L // IsZFace L f.swap} :=
    Fintype.card_congr (Equiv.subtypeEquiv (Equiv.prodComm _ _) fun _ ↦ Iff.rfl).symm
  rw [hswap, card_subtype_eq_sum, card_subtype_eq_sum, ← Finset.sum_add_distrib]
  have h : ∀ f : Face L, ((if IsXFace L f then 1 else 0) + if IsZFace L f.swap then 1 else 0) =
      (if 0 < f.1.val ∧ f.1.val < L then 1 else 0 : ℕ) := by
    intro f
    simp only [IsXFace, IsZFace, Prod.fst_swap, Prod.snd_swap]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl fun f _ ↦ h f, Fintype.sum_prod_type]
  change (∑ x : Fin (L + 1), ∑ _y : Fin (L + 1),
    (if 0 < x.val ∧ x.val < L then 1 else 0 : ℕ)) + 1 = L ^ 2
  have hc : ∀ x : Fin (L + 1), ∑ _y : Fin (L + 1),
      (if 0 < x.val ∧ x.val < L then 1 else 0 : ℕ) =
        (L + 1) * if 0 < x.val ∧ x.val < L then 1 else 0 := fun x ↦ by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Finset.sum_congr rfl fun x _ ↦ hc x, ← Finset.mul_sum, sum_fin_ite_Ioo]
  obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by omega⟩
  simp only [add_tsub_cancel_right]
  ring

private theorem ite_bulk (a b L : ℕ) :
    ((if (0 < a ∧ a < L ∧ (a + b) % 2 = 0) ∧ 0 < b ∧ b < L then 1 else 0) +
      (if (0 < b ∧ b < L ∧ (a + b) % 2 = 1) ∧ 0 < a ∧ a < L then 1 else 0) : ℕ) =
      if (0 < a ∧ a < L) ∧ 0 < b ∧ b < L then 1 else 0 := by
  by_cases h1 : 0 < a ∧ a < L
  · by_cases h2 : 0 < b ∧ b < L
    · rcases Nat.mod_two_eq_zero_or_one (a + b) with h3 | h3 <;> simp [h1, h2, h3]
    · simp only [h2, and_false, ite_false]
      rw [ite_eq_right (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Before the boundary checks there are `(L - 1)²` checks, one for each face of the grid
(Trivedi, NAT3045 (2026), Part 2, §5.6). -/
theorem card_xBulkFace_add_card_zBulkFace :
    Fintype.card {f // IsXBulkFace L f} + Fintype.card {f // IsZBulkFace L f} =
      (L - 1) ^ 2 := by
  rw [card_subtype_eq_sum, card_subtype_eq_sum, ← Finset.sum_add_distrib]
  have h : ∀ f : Face L,
      ((if IsXBulkFace L f then 1 else 0) + if IsZBulkFace L f then 1 else 0) =
      (if 0 < f.1.val ∧ f.1.val < L then 1 else 0 : ℕ) *
        if 0 < f.2.val ∧ f.2.val < L then 1 else 0 := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    rw [ite_zero_mul_ite_zero, mul_one]
    exact ite_bulk a b L
  rw [Finset.sum_congr rfl fun f _ ↦ h f, Fintype.sum_prod_type]
  change ∑ x : Fin (L + 1), ∑ y : Fin (L + 1),
    (if 0 < x.val ∧ x.val < L then 1 else 0 : ℕ) * (if 0 < y.val ∧ y.val < L then 1 else 0) = _
  simp only [← Finset.mul_sum, ← Finset.sum_mul, sum_fin_ite_Ioo]
  ring

/-- **Rotated planar code.** After the boundary checks, the rotated planar code encodes one
logical qubit: `k = L² - (L - 1)² - 2(L - 1) = 1` (Trivedi, NAT3045 (2026), Part 2, §5.6). -/
theorem numLogical_rotatedCode (hL : 1 ≤ L) : (rotatedCode L).toStabCode.numLogical = 1 := by
  have h := CSSCode.numLogical_ofCheck_add (faceCheck L (IsXFace L)) (faceCheck L (IsZFace L))
    (faceCheck_mul_faceCheck_transpose _ _ (fun _ h ↦ h) (fun _ h ↦ h))
  rw [(linearIndependent_faceCheck_even (IsXFace L) fun _ h ↦ h).rank_matrix,
    (linearIndependent_faceCheck_odd (IsZFace L) fun _ h ↦ h).rank_matrix, Fintype.card_prod,
    Fintype.card_fin] at h
  have hc := card_xFace_add_card_zFace hL
  change (rotatedCode L).toStabCode.numLogical + _ + _ = _ at h
  rw [sq] at hc
  omega

/-- Before the boundary checks the code encodes `k = L² - (L - 1)² = 2L - 1` logical qubits
(Trivedi, NAT3045 (2026), Part 2, §5.6). -/
theorem numLogical_rotatedBulkCode (hL : 1 ≤ L) :
    (rotatedBulkCode L).toStabCode.numLogical = 2 * L - 1 := by
  have h := CSSCode.numLogical_ofCheck_add (faceCheck L (IsXBulkFace L))
    (faceCheck L (IsZBulkFace L))
    (faceCheck_mul_faceCheck_transpose _ _ (fun _ h ↦ h.1) (fun _ h ↦ h.1))
  rw [(linearIndependent_faceCheck_even (IsXBulkFace L) fun _ h ↦ h.1).rank_matrix,
    (linearIndependent_faceCheck_odd (IsZBulkFace L) fun _ h ↦ h.1).rank_matrix, Fintype.card_prod,
    Fintype.card_fin] at h
  have hc := card_xBulkFace_add_card_zBulkFace (L := L)
  change (rotatedBulkCode L).toStabCode.numLogical + _ + _ = _ at h
  obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by omega⟩
  simp only [add_tsub_cancel_right] at hc
  have : (M + 1) * (M + 1) = M ^ 2 + 2 * M + 1 := by ring
  omega

/-! ### Logical operators and distance -/

/-- An `X`-type logical candidate that anticommutes with a `Z`-type one bounds the `X`-distance
by its weight. Used for Trivedi, NAT3045 (2026), Part 2, §5.6. -/
private theorem xDistance_le_of_dotProduct_ne_zero {ι : Type*} [Fintype ι] (C : CSSCode ι)
    {x z : ι → F2} (hx : x ∈ C.C_Z.dual) (hz : z ∈ C.C_X.dual) (hxz : x ⬝ᵥ z ≠ 0) :
    C.xDistance ≤ hammingNorm x :=
  iInf_le (fun y : {y : ι → F2 // y ∈ C.C_Z.dual ∧ y ∉ C.C_X} ↦ (hammingNorm y.val : ℕ∞))
    ⟨x, hx, fun hX ↦ hxz (LinearCode.mem_dual.1 hz x hX)⟩

private theorem one_le_xDistance {ι : Type*} [Fintype ι] (C : CSSCode ι) : 1 ≤ C.xDistance := by
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, CSSCode.le_xDistance_iff]
  intro x _ hw
  rw [Nat.lt_one_iff, hammingNorm_eq_zero] at hw
  rw [hw]
  exact C.C_X.zero_mem

private theorem one_le_zDistance {ι : Type*} [Fintype ι] (C : CSSCode ι) : 1 ≤ C.zDistance := by
  rw [← CSSCode.xDistance_dual]
  exact one_le_xDistance C.dual

private theorem mem_dual_ofCheck_C_Z {ρX ρZ : Type*} [Fintype ρX] [Fintype ρZ]
    {HX : Matrix ρX (Fin L × Fin L) F2} {HZ : Matrix ρZ (Fin L × Fin L) F2} {h : HX * HZᵀ = 0}
    {x : Fin L × Fin L → F2} (hx : HZ *ᵥ x = 0) : x ∈ (CSSCode.ofCheck HX HZ h).C_Z.dual := by
  rw [CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  exact hx

private theorem mem_dual_ofCheck_C_X {ρX ρZ : Type*} [Fintype ρX] [Fintype ρZ]
    {HX : Matrix ρX (Fin L × Fin L) F2} {HZ : Matrix ρZ (Fin L × Fin L) F2} {h : HX * HZᵀ = 0}
    {z : Fin L × Fin L → F2} (hz : HX *ᵥ z = 0) : z ∈ (CSSCode.ofCheck HX HZ h).C_X.dual := by
  rw [CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  exact hz

variable (L) in
/-- The indicator of the line `x = 0` or `y = 0` of the grid.
Used for Trivedi, NAT3045 (2026), Part 2, §5.6. -/
private def lineInd (x : Fin L) : F2 := if x.val = 0 then 1 else 0

/-- A word that is constant in the direction where every check lies strictly inside the grid is
in the kernel of the checks. Used for Trivedi, NAT3045 (2026), Part 2, §5.6. -/
private theorem faceCheck_mulVec_const_right (p : Face L → Prop)
    (hp : ∀ g, p g → 0 < g.2.val ∧ g.2.val < L) (u : Fin L → F2) :
    faceCheck L p *ᵥ (fun v ↦ u v.1 * 1) = 0 := by
  funext g
  have h := faceCheck_mulVec_mul p u (fun _ ↦ 1) g
  beta_reduce at h
  rw [h]
  simp only [mul_one]
  rw [sum_openRepCheck_eq_zero _ (hp _ g.property).1 (hp _ g.property).2, mul_zero, Pi.zero_apply]

private theorem faceCheck_mulVec_const_left (p : Face L → Prop)
    (hp : ∀ f, p f → 0 < f.1.val ∧ f.1.val < L) (w : Fin L → F2) :
    faceCheck L p *ᵥ (fun v ↦ 1 * w v.2) = 0 := by
  funext f
  have h := faceCheck_mulVec_mul p (fun _ ↦ 1) w f
  beta_reduce at h
  rw [h]
  simp only [mul_one]
  rw [sum_openRepCheck_eq_zero _ (hp _ f.property).1 (hp _ f.property).2, zero_mul, Pi.zero_apply]

private theorem dotProduct_lineInd (hL : 1 ≤ L) (u w : Fin L → F2) (hu : u ⟨0, hL⟩ = 1)
    (hw : w ⟨0, hL⟩ = 1) :
    (fun v : Fin L × Fin L ↦ lineInd L v.1 * w v.2) ⬝ᵥ (fun v ↦ u v.1 * lineInd L v.2) = 1 := by
  simp only [dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single ⟨0, hL⟩, Finset.sum_eq_single ⟨0, hL⟩]
  · simp [lineInd, hu, hw]
  · intro y _ hy
    have : y.val ≠ 0 := fun h ↦ hy (Fin.ext h)
    simp [lineInd, this]
  · simp
  · intro x _ hx
    have : x.val ≠ 0 := fun h ↦ hx (Fin.ext h)
    simp [lineInd, this]
  · simp

private theorem hammingNorm_lineInd_mul_one (hL : 1 ≤ L) :
    hammingNorm (fun v : Fin L × Fin L ↦ lineInd L v.1 * 1) = L := by
  have h : (Finset.univ.filter fun v : Fin L × Fin L ↦ lineInd L v.1 * 1 ≠ 0) =
      {⟨0, hL⟩} ×ˢ Finset.univ := by
    ext ⟨x, y⟩
    simp only [lineInd, mul_one, ne_eq, ite_eq_right_iff, Classical.not_imp, one_ne_zero,
      not_false_eq_true, and_true, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, Finset.mem_singleton, Fin.ext_iff]
  rw [hammingNorm, h, Finset.card_product, Finset.card_singleton, Finset.card_univ,
    Fintype.card_fin, one_mul]

private theorem hammingNorm_one_mul_lineInd (hL : 1 ≤ L) :
    hammingNorm (fun v : Fin L × Fin L ↦ 1 * lineInd L v.2) = L := by
  have h : (Finset.univ.filter fun v : Fin L × Fin L ↦ 1 * lineInd L v.2 ≠ 0) =
      Finset.univ ×ˢ {⟨0, hL⟩} := by
    ext ⟨x, y⟩
    simp only [lineInd, one_mul, ne_eq, ite_eq_right_iff, Classical.not_imp, one_ne_zero,
      not_false_eq_true, and_true, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, Finset.mem_singleton, Fin.ext_iff]
  rw [hammingNorm, h, Finset.card_product, Finset.card_singleton, Finset.card_univ,
    Fintype.card_fin, mul_one]

/-- The `X`-distance of the rotated planar code is at most `L`: the column of `X` along the left
boundary is a logical operator (Trivedi, NAT3045 (2026), Part 2, §5.6). -/
theorem xDistance_rotatedCode_le (hL : 1 ≤ L) : (rotatedCode L).xDistance ≤ L := by
  have hx := mem_dual_ofCheck_C_Z (h := faceCheck_mul_faceCheck_transpose (IsXFace L)
    (IsZFace L) (fun _ h ↦ h) (fun _ h ↦ h))
    (faceCheck_mulVec_const_right (IsZFace L) (fun _ h ↦ ⟨h.1, h.2.1⟩) (lineInd L))
  have hz := mem_dual_ofCheck_C_X (h := faceCheck_mul_faceCheck_transpose (IsXFace L)
    (IsZFace L) (fun _ h ↦ h) (fun _ h ↦ h))
    (faceCheck_mulVec_const_left (IsXFace L) (fun _ h ↦ ⟨h.1, h.2.1⟩) (lineInd L))
  refine (xDistance_le_of_dotProduct_ne_zero (rotatedCode L) hx hz ?_).trans ?_
  · have h := dotProduct_lineInd hL (fun _ ↦ 1) (fun _ ↦ 1) rfl rfl
    rw [h]
    exact one_ne_zero
  · rw [hammingNorm_lineInd_mul_one hL]

/-- The `Z`-distance of the rotated planar code is at most `L`: the row of `Z` along the top
boundary is a logical operator (Trivedi, NAT3045 (2026), Part 2, §5.6). -/
theorem zDistance_rotatedCode_le (hL : 1 ≤ L) : (rotatedCode L).zDistance ≤ L := by
  have hx := mem_dual_ofCheck_C_Z (h := faceCheck_mul_faceCheck_transpose (IsXFace L)
    (IsZFace L) (fun _ h ↦ h) (fun _ h ↦ h))
    (faceCheck_mulVec_const_right (IsZFace L) (fun _ h ↦ ⟨h.1, h.2.1⟩) (lineInd L))
  have hz := mem_dual_ofCheck_C_X (h := faceCheck_mul_faceCheck_transpose (IsXFace L)
    (IsZFace L) (fun _ h ↦ h) (fun _ h ↦ h))
    (faceCheck_mulVec_const_left (IsXFace L) (fun _ h ↦ ⟨h.1, h.2.1⟩) (lineInd L))
  rw [← CSSCode.xDistance_dual]
  refine (xDistance_le_of_dotProduct_ne_zero (rotatedCode L).dual hz hx ?_).trans ?_
  · have h := dotProduct_lineInd hL (fun _ ↦ 1) (fun _ ↦ 1) rfl rfl
    rw [dotProduct_comm, h]
    exact one_ne_zero
  · rw [hammingNorm_one_mul_lineInd hL]

/-- The distance of the rotated planar code is at most `L` (Trivedi, NAT3045 (2026), Part 2,
§5.6; the notes state that it equals `L`, so that the code is `[[L², 1, L]]`; the lower bound is
not formalized here). -/
theorem distance_rotatedCode_le (hL : 1 ≤ L) : (rotatedCode L).toStabCode.distance ≤ L := by
  rw [CSSCode.distance_toStabCode]
  exact min_le_of_left_le (xDistance_rotatedCode_le hL)

private theorem sum_openRepCheck_mul_lineInd (hL : 1 ≤ L) (a : Fin (L + 1)) :
    ∑ x, openRepCheck L x a * lineInd L x = if a.val ≤ 1 then 1 else 0 := by
  rw [Finset.sum_eq_single ⟨0, hL⟩]
  · simp only [openRepCheck_apply, lineInd, ite_true, mul_one, zero_add]
    exact if_congr (by omega) rfl rfl
  · intro x _ hx
    have : x.val ≠ 0 := fun h ↦ hx (Fin.ext h)
    simp [lineInd, this]
  · simp

/-- **Local fix (distance before the boundary checks, Part 2, §5.6):** the notes state that the
code with the checks of the `(L - 1)²` faces only has distance `2`. A corner qubit lies in a
single face, so the single-qubit operator of the other type at that corner commutes with every
check; it anticommutes with the row of `Z` along the top boundary, which also commutes with every
check, so it is a logical operator of weight `1`. The distance is `1` (Trivedi, NAT3045 (2026),
Part 2, §5.6). Recorded in `docs/paper-gaps/trivedi_rotated_bulk_distance.tex`. -/
theorem distance_rotatedBulkCode (hL : 1 ≤ L) : (rotatedBulkCode L).toStabCode.distance = 1 := by
  have hz := mem_dual_ofCheck_C_X (h := faceCheck_mul_faceCheck_transpose (IsXBulkFace L)
    (IsZBulkFace L) (fun _ h ↦ h.1) (fun _ h ↦ h.1))
    (faceCheck_mulVec_const_left (IsXBulkFace L) (fun _ h ↦ ⟨h.1.1, h.1.2.1⟩) (lineInd L))
  have hx : (fun v : Fin L × Fin L ↦ lineInd L v.1 * lineInd L v.2) ∈
      (rotatedBulkCode L).C_Z.dual := by
    refine mem_dual_ofCheck_C_Z ?_
    funext g
    rw [faceCheck_mulVec_mul, sum_openRepCheck_mul_lineInd hL,
      sum_openRepCheck_mul_lineInd hL, Pi.zero_apply]
    obtain ⟨⟨hb0, hbL, hpar⟩, ha0, haL⟩ := g.property
    by_cases ha : g.val.1.val ≤ 1
    · rw [ite_eq_right (by omega : ¬ g.val.2.val ≤ 1), mul_zero]
    · rw [ite_eq_right ha, zero_mul]
  have hxz := dotProduct_lineInd hL (fun _ ↦ 1) (lineInd L) rfl (by simp [lineInd])
  beta_reduce at hxz
  have hle := xDistance_le_of_dotProduct_ne_zero (rotatedBulkCode L) hx hz
    (by rw [hxz]; exact one_ne_zero)
  have hw : hammingNorm (fun v : Fin L × Fin L ↦ lineInd L v.1 * lineInd L v.2) = 1 := by
    have h : (Finset.univ.filter fun v : Fin L × Fin L ↦ lineInd L v.1 * lineInd L v.2 ≠ 0) =
        {(⟨0, hL⟩, ⟨0, hL⟩)} := by
      ext ⟨x, y⟩
      simp only [lineInd, mul_ite, mul_one, mul_zero, ne_eq, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
      split_ifs <;> simp_all
    rw [hammingNorm, h, Finset.card_singleton]
  rw [hw, Nat.cast_one] at hle
  rw [CSSCode.distance_toStabCode, le_antisymm hle (one_le_xDistance _)]
  exact min_eq_left (one_le_zDistance _)

/-! ### The distance of the rotated planar code -/

/-- In a CSS code with one logical qubit, an `X`-type candidate `x` that commutes with one
`Z`-type logical operator `z₀` is a stabilizer. Used for Trivedi, NAT3045 (2026), Part 2, §5.6. -/
theorem _root_.CSSCode.mem_C_X_of_numLogical_eq_one {ι : Type*} [Fintype ι] (C : CSSCode ι)
    (hk : C.toStabCode.numLogical = 1) {z₀ : ι → F2} (hz₀ : z₀ ∈ C.C_X.dual) (hz₀' : z₀ ∉ C.C_Z)
    {x : ι → F2} (hx : x ∈ C.C_Z.dual) (hxz : x ⬝ᵥ z₀ = 0) : x ∈ C.C_X := by
  have hz0 : z₀ ≠ 0 := fun h ↦ hz₀' (h ▸ C.C_Z.zero_mem)
  have hinf : C.C_Z ⊓ Submodule.span F2 {z₀} = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    obtain ⟨hw1, hw2⟩ := Submodule.mem_inf.1 hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw2
    rcases F2.eq_zero_or_eq_one c with rfl | rfl
    · simp
    · exact absurd (by simpa using hw1) hz₀'
  have hW : C.C_Z ⊔ Submodule.span F2 {z₀} = C.C_X.dual := by
    refine Submodule.eq_of_le_of_finrank_eq
      (sup_le C.C_Z_le_C_X_dual (Submodule.span_singleton_le_iff_mem _ _ |>.2 hz₀)) ?_
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq C.C_Z (Submodule.span F2 {z₀})
    rw [hinf, finrank_bot, add_zero, finrank_span_singleton hz0] at h1
    have h2 := LinearCode.finrank_dual_add_finrank C.C_X
    have h3 := C.numLogical_toStabCode_add
    omega
  rw [← LinearCode.dual_dual C.C_X, ← hW, LinearCode.mem_dual]
  intro w hw
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
  rw [add_dotProduct, smul_dotProduct, dotProduct_comm z₀, hxz, smul_zero, add_zero]
  exact LinearCode.mem_dual.1 hx a ha

variable (L) in
/-- The indicator of the line through `j`. Used for Trivedi, NAT3045 (2026), Part 2, §5.6. -/
private def lineAt (j : Fin L) (y : Fin L) : F2 := if y = j then 1 else 0

private theorem dotProduct_lineAt_lineAt (i j : Fin L) :
    (fun v : Fin L × Fin L ↦ lineAt L i v.1 * 1) ⬝ᵥ (fun v ↦ 1 * lineAt L j v.2) = 1 := by
  rw [dotProduct, Finset.sum_eq_single (i, j)]
  · simp [lineAt]
  · rintro ⟨x, y⟩ _ hv
    by_cases hx : x = i
    · have hy : y ≠ j := fun hy ↦ hv (by rw [hx, hy])
      simp [lineAt, hy]
    · simp [lineAt, hx]
  · simp

private theorem le_hammingNorm_of_forall_row {x : Fin L × Fin L → F2}
    (h : ∀ j : Fin L, ∃ i, x (i, j) ≠ 0) : L ≤ hammingNorm x := by
  choose f hf using h
  have := Finset.card_le_card_of_injOn (fun j ↦ (f j, j)) (s := Finset.univ)
    (t := Finset.univ.filter fun v ↦ x v ≠ 0) (fun j _ ↦ by simp [hf j])
    (fun j _ k _ hjk ↦ (Prod.ext_iff.1 hjk).2)
  rwa [Finset.card_univ, Fintype.card_fin] at this

private theorem le_hammingNorm_of_forall_col {x : Fin L × Fin L → F2}
    (h : ∀ i : Fin L, ∃ j, x (i, j) ≠ 0) : L ≤ hammingNorm x := by
  choose f hf using h
  have := Finset.card_le_card_of_injOn (fun i ↦ (i, f i)) (s := Finset.univ)
    (t := Finset.univ.filter fun v ↦ x v ≠ 0) (fun i _ ↦ by simp [hf i])
    (fun i _ k _ hik ↦ (Prod.ext_iff.1 hik).1)
  rwa [Finset.card_univ, Fintype.card_fin] at this

private theorem exists_ne_zero_of_dotProduct_ne_zero {x z : Fin L × Fin L → F2}
    (h : x ⬝ᵥ z ≠ 0) : ∃ v, x v ≠ 0 ∧ z v ≠ 0 := by
  obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨v, left_ne_zero_of_mul hv, right_ne_zero_of_mul hv⟩

private theorem rotated_hX (i : Fin L) :
    (fun v : Fin L × Fin L ↦ lineAt L i v.1 * 1) ∈ (rotatedCode L).C_Z.dual :=
  mem_dual_ofCheck_C_Z (faceCheck_mulVec_const_right (IsZFace L) (fun _ h ↦ ⟨h.1, h.2.1⟩) _)

private theorem rotated_hZ (j : Fin L) :
    (fun v : Fin L × Fin L ↦ 1 * lineAt L j v.2) ∈ (rotatedCode L).C_X.dual :=
  mem_dual_ofCheck_C_X (faceCheck_mulVec_const_left (IsXFace L) (fun _ h ↦ ⟨h.1, h.2.1⟩) _)

/-- The `X`-distance of the rotated planar code is `L`: an `X`-type logical operator must
anticommute with the row of `Z` along every row of the grid, so it meets every row (Trivedi,
NAT3045 (2026), Part 2, §5.6). -/
theorem xDistance_rotatedCode (hL : 1 ≤ L) : (rotatedCode L).xDistance = L := by
  refine le_antisymm (xDistance_rotatedCode_le hL) ?_
  rw [CSSCode.le_xDistance_iff]
  intro x hx hw
  by_contra hX
  refine absurd (le_hammingNorm_of_forall_row fun j ↦ ?_) (not_le.2 hw)
  have hzC : (fun v : Fin L × Fin L ↦ 1 * lineAt L j v.2) ∉ (rotatedCode L).C_Z := by
    intro hC
    have h0 := LinearCode.mem_dual.1 (rotated_hX ⟨0, hL⟩) _ hC
    rw [dotProduct_comm, dotProduct_lineAt_lineAt] at h0
    exact one_ne_zero h0
  have hxz : x ⬝ᵥ (fun v : Fin L × Fin L ↦ 1 * lineAt L j v.2) ≠ 0 := fun h ↦
    hX ((rotatedCode L).mem_C_X_of_numLogical_eq_one (numLogical_rotatedCode hL)
      (rotated_hZ j) hzC hx h)
  obtain ⟨⟨i, j'⟩, hv, hz⟩ := exists_ne_zero_of_dotProduct_ne_zero hxz
  have hj : j' = j := by
    by_contra hne
    simp [lineAt, hne] at hz
  exact ⟨i, hj ▸ hv⟩

/-- The `Z`-distance of the rotated planar code is `L`: a `Z`-type logical operator must
anticommute with the column of `X` along every column of the grid (Trivedi, NAT3045 (2026),
Part 2, §5.6). -/
theorem zDistance_rotatedCode (hL : 1 ≤ L) : (rotatedCode L).zDistance = L := by
  refine le_antisymm (zDistance_rotatedCode_le hL) ?_
  rw [CSSCode.le_zDistance_iff]
  intro z hz hw
  by_contra hZ
  refine absurd (le_hammingNorm_of_forall_col fun i ↦ ?_) (not_le.2 hw)
  have hxC : (fun v : Fin L × Fin L ↦ lineAt L i v.1 * 1) ∉ (rotatedCode L).C_X := by
    intro hC
    have h0 := LinearCode.mem_dual.1 (rotated_hZ ⟨0, hL⟩) _ hC
    rw [dotProduct_lineAt_lineAt] at h0
    exact one_ne_zero h0
  have hzx : z ⬝ᵥ (fun v : Fin L × Fin L ↦ lineAt L i v.1 * 1) ≠ 0 := fun h ↦
    hZ ((rotatedCode L).dual.mem_C_X_of_numLogical_eq_one
      (by rw [CSSCode.numLogical_dual, numLogical_rotatedCode hL]) (rotated_hX i) hxC hz h)
  obtain ⟨⟨i', j⟩, hv, hx⟩ := exists_ne_zero_of_dotProduct_ne_zero hzx
  have hi : i' = i := by
    by_contra hne
    simp [lineAt, hne] at hx
  exact ⟨j, hi ▸ hv⟩

/-- **The rotated planar code is `[[L², 1, L]]`.** Its distance is `L` (Trivedi, NAT3045 (2026),
Part 2, §5.6); with `numLogical_rotatedCode`, it is an `[[L², 1, L]]` code. -/
theorem distance_rotatedCode (hL : 1 ≤ L) : (rotatedCode L).toStabCode.distance = L := by
  rw [CSSCode.distance_toStabCode, xDistance_rotatedCode hL, zDistance_rotatedCode hL, min_self]

end Rotated
