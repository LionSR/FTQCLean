/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Enumerators.WeylMatrix
import FTQCLean.Quantum.Code.Qudit.HammingBound

/-!
# Displacements on a Hamming sphere

Zhang and Chen, *The first and second linear programming bounds for quantum codes and
their spectral improvement*, arXiv:2611.35732v2, Supplemental Material, Section II B,
eq. (13) and the inequalities following it.

A matrix bound on a sphere supplies two estimates for the test of eq. (8). Above, one
can replace every entry of the matrix by one, which leaves an intersection of two
spheres. Below, one can retain the contribution of the constant matrix to the Fourier
transform, which gives the square of a Krawtchouk polynomial.

The all-ones matrix also gives the quantum Hamming bound for pure codes, by taking a
ball instead of a sphere.
-/

open Matrix Finset Module

namespace QuditPauli

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : Type*} [Fintype A] {u : A ↪ Symp ι (ZMod d)} {J : Matrix A A ℝ}
variable {t : ℕ} {L : ℝ}

omit [NeZero d] [DecidableEq ι] [Fintype A] in
theorem LayerBound.entry_le_one [Finite A] (h : LayerBound u J t L) (i j : A) : J i j ≤ 1 := by
  classical
  let := Fintype.ofFinite A
  have he : J j i = J i j :=
    congrArg (fun M => M i j) h.posSemidef.isHermitian.isSymm
  have hp := h.posSemidef.dotProduct_mulVec_nonneg
    (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))
  have hz : 0 ≤ J i i - J j i - (J i j - J j j) := by
    simpa [mulVec_sub, sub_dotProduct, dotProduct_sub, single_dotProduct, mulVec_single]
      using hp
  rw [h.diag, h.diag, he] at hz
  linarith

omit [NeZero d] [DecidableEq ι] in
theorem LayerBound.displacementTest_le (h : LayerBound u J t L) (x : Symp ι (ZMod d)) :
    displacementTest u J x ≤ displacementTest u (Matrix.of fun _ _ => 1) x := by
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_)
    (by positivity)
  split
  · exact h.entry_le_one i j
  · exact le_rfl

omit [NeZero d] [DecidableEq ι] [Fintype A] in
/-- The all-ones matrix bounds a set of diameter less than `t`. -/
theorem layerBound_of_diameter (hd : ∀ i j, Symp.weight (u j - u i) < t) :
    LayerBound u (Matrix.of fun _ _ => 1) t 1 := by
  refine ⟨one_pos, fun _ => rfl, ?_, fun i j h => (h.not_gt (hd i j)).elim⟩
  rw [inv_one, sub_self]
  exact .zero

/-- In a pure code of distance at least `t` the translates by a set of labels of
diameter less than `t` are orthogonal. Their total dimension cannot exceed `d^n`.
This is the all-ones case of Zhang–Chen, Supplemental Material, eq. (9). -/
theorem finrank_mul_card_le_of_diameter {Q : QCode (ι → ZMod d)} (hQ : Q ≠ ⊥)
    (hp : Q.IsQuditPure t) (hd : ∀ i j, Symp.weight (u j - u i) < t) :
    finrank ℂ Q * Fintype.card A ≤ d ^ Fintype.card ι := by
  rcases isEmpty_or_nonempty A with he | he
  · simp
  have h := layerBound_of_diameter hd
  have hk := (le_div_iff₀ h.origin_pos).mp (h.finrank_le_of_pure hQ hp)
  have hc := card_div_le_layerSpectrum_zero u _ h.lower
  rw [div_one] at hc
  exact_mod_cast (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (finrank ℂ Q))).trans hk

/-- The Hamming sphere of Weyl labels of weight `w`. -/
abbrev sphere (ι : Type*) [Fintype ι] (d w : ℕ) :=
  {v : Symp ι (ZMod d) // Symp.weight v = w}

/-- Inclusion of the sphere in the Weyl alphabet. -/
def sphereEmbedding (ι : Type*) [Fintype ι] (d w : ℕ) :
    sphere ι d w ↪ Symp ι (ZMod d) :=
  Function.Embedding.subtype _

theorem card_sphere (w : ℕ) :
    Fintype.card (sphere ι d w) = (d ^ 2 - 1) ^ w * (Fintype.card ι).choose w := by
  rw [Fintype.card_subtype]
  exact_mod_cast card_weight_eq (ι := ι) (d := d) w

/-- The normalized size of the intersection of two spheres with displacement `x`
(Zhang–Chen, Supplemental Material, eq. (13), `c_w`). -/
noncomputable def sphereOverlap (w : ℕ) (x : Symp ι (ZMod d)) : ℝ :=
  (Fintype.card (sphere ι d w) : ℝ)⁻¹ *
    (#{v : Symp ι (ZMod d) | Symp.weight v = w ∧ Symp.weight (v + x) = w} : ℝ)

/-- The normalized Krawtchouk polynomial on a sphere
(Zhang–Chen, Supplemental Material, eq. (13), `p_w`). -/
noncomputable def sphereCharacterAt (ι : Type*) [Fintype ι] [DecidableEq ι] (d : ℕ)
    [NeZero d] (w j : ℕ) : ℝ :=
  (Fintype.card (sphere ι d w) : ℝ)⁻¹ *
    (krawtchouk (d ^ 2 - 1) (Fintype.card ι) w j : ℝ)

/-- The normalized Krawtchouk polynomial at the weight of a Weyl label. -/
noncomputable def sphereCharacter (w : ℕ) (x : Symp ι (ZMod d)) : ℝ :=
  sphereCharacterAt ι d w (Symp.weight x)

theorem displacementTest_sphere_ones (w : ℕ) (x : Symp ι (ZMod d)) :
    displacementTest (sphereEmbedding ι d w) (Matrix.of fun _ _ => 1) x =
      sphereOverlap w x := by
  unfold displacementTest sphereOverlap
  congr 1
  have he (i : sphere ι d w) :
      ∑ j : sphere ι d w, (if (j.val - i.val) = x then (1 : ℝ) else 0) =
        if Symp.weight (i.val + x) = w then (1 : ℝ) else 0 := by
    rw [← sum_subtype (s := univ.filter (fun y : Symp ι (ZMod d) => Symp.weight y = w))
      (fun _ => by simp) (fun y => if y - i.val = x then (1 : ℝ) else 0)]
    simp [sub_eq_iff_eq_add, add_comm x]
  change ∑ i : sphere ι d w, ∑ j : sphere ι d w,
    (if j.val - i.val = x then (1 : ℝ) else 0) = _
  simp_rw [he]
  rw [← sum_subtype (s := univ.filter (fun y : Symp ι (ZMod d) => Symp.weight y = w))
    (fun _ => by simp) (fun y => if Symp.weight (y + x) = w then (1 : ℝ) else 0)]
  simp [filter_filter]

/-- Equation (13) of Zhang–Chen, Supplemental Material, with the commutation characters. -/
theorem sphereCharacter_eq (w : ℕ) (x : Symp ι (ZMod d)) :
    (sphereCharacter w x : ℂ) = (Fintype.card (sphere ι d w) : ℂ)⁻¹ *
      ∑ v : sphere ι d w, phaseChar d (Symp.form v.val x) := by
  unfold sphereCharacter sphereCharacterAt
  rw [← sum_subtype (s := univ.filter (fun y : Symp ι (ZMod d) => Symp.weight y = w))
    (fun _ => by simp) (fun y => phaseChar d (Symp.form y x)), sum_phaseChar_form]
  push_cast
  rfl


variable {w : ℕ} {S : Matrix (sphere ι d w) (sphere ι d w) ℝ}

/-- The intersection estimate for the numerator following eq. (13) in
Zhang–Chen, Supplemental Material. -/
theorem LayerBound.displacementTest_le_sphereOverlap
    (h : LayerBound (sphereEmbedding ι d w) S t L) (x : Symp ι (ZMod d)) :
    displacementTest (sphereEmbedding ι d w) S x ≤ sphereOverlap w x :=
  (h.displacementTest_le x).trans_eq (displacementTest_sphere_ones w x)

/-- The Krawtchouk estimate for the denominator following eq. (13) in
Zhang–Chen, Supplemental Material. No symmetry of the matrix under permutations
of the coordinates is required. -/
theorem LayerBound.sphereCharacter_sq_le_layerSpectrum
    (h : LayerBound (sphereEmbedding ι d w) S t L) (x : Symp ι (ZMod d)) :
    (Fintype.card (sphere ι d w) : ℝ) / L * sphereCharacter w x ^ 2 ≤
      layerSpectrum (sphereEmbedding ι d w) S x := by
  have he : ∑ v : sphere ι d w, phaseChar d (Symp.form x v.val) =
      (krawtchouk (d ^ 2 - 1) (Fintype.card ι) w (Symp.weight x) : ℂ) := by
    simp_rw [phaseChar_form_swap x, ← star_sum]
    rw [← sum_subtype (s := univ.filter (fun y : Symp ι (ZMod d) => Symp.weight y = w))
      (fun _ => by simp) (fun y => phaseChar d (Symp.form y x)), sum_phaseChar_form]
    simp
  have hu := characterForm_lower (sphereEmbedding ι d w) S h.lower x
  simp only [sphereEmbedding, Function.Embedding.coe_subtype, he, Complex.normSq_intCast] at hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr (Nat.cast_nonneg _)))
  rcases eq_or_ne (Fintype.card (sphere ι d w) : ℝ) 0 with hc | hc
  · simp [hc]
  · unfold sphereCharacter sphereCharacterAt
    rw [div_eq_mul_inv]
    field_simp
    exact le_rfl

end QuditPauli

open QuditPauli

namespace QCode

/-- The quantum Hamming bound for a pure qudit code, from Zhang–Chen,
Supplemental Material, eq. (9), with the radius-`t` ball as the set of labels. -/
theorem IsQuditPure.quditHammingBound {d : ℕ} [NeZero d] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {Q : QCode (ι → ZMod d)} {t : ℕ}
    (hp : Q.IsQuditPure (2 * t + 1)) (hQ : Q ≠ ⊥) :
    finrank ℂ Q * quditVolume d t (Fintype.card ι) ≤ d ^ Fintype.card ι := by
  let u := Function.Embedding.subtype (fun v : Symp ι (ZMod d) => Symp.weight v ≤ t)
  have he : Fintype.card {v : Symp ι (ZMod d) // Symp.weight v ≤ t} =
      quditVolume d t (Fintype.card ι) := by
    rw [Fintype.card_subtype]
    simpa [quditVolume] using card_ball (ι := ι) (d := d) t
  rw [← he]
  apply finrank_mul_card_le_of_diameter (u := u) hQ hp
  intro i j
  rw [sub_eq_add_neg, two_mul]
  refine Nat.lt_succ_of_le ((Symp.weight_add_le _ _).trans ?_)
  rw [Symp.weight_neg]
  exact Nat.add_le_add j.property i.property

end QCode
