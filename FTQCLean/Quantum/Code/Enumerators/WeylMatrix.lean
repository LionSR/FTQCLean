/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Enumerators.WeylBound

/-!
# From a matrix on a weight layer to a quantum code bound

Zhang and Chen, *The first and second linear programming bounds for quantum codes and
their spectral improvement*, arXiv:2611.35732v2, eqs. (4)–(5) and Supplemental Material,
Section II A, eqs. (7)–(9).

Suppose a real matrix `J`, indexed by a set of Weyl labels, has diagonal one, is
nonpositive at distances at least `t` and dominates the constant matrix of entry `1/L`
in positive semidefinite order. One obtains a test on the whole group by summing `J` along
each displacement. Its Fourier transform is a quadratic form in a character restricted to the
index set. In particular it is nonnegative.

The paper uses a weight layer. We take an embedding of a finite type of indices into the
Weyl labels, so the same proof applies to a layer or to any subset.
-/

open Matrix Finset Module
open scoped ComplexOrder

namespace QuditPauli

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : Type*} [Fintype A] (u : A ↪ Symp ι (ZMod d)) (J : Matrix A A ℝ)

/-- The displacement test in eq. (8) of Zhang–Chen, Supplemental Material.
Taking a sum over ordered pairs also covers displacements with no representations. -/
noncomputable def displacementTest (x : Symp ι (ZMod d)) : ℝ :=
  (Fintype.card A : ℝ)⁻¹ * ∑ i, ∑ j, if u j - u i = x then J i j else 0

/-- Pair the test with any function of a displacement by summing over the endpoints. -/
theorem sum_displacementTest_mul (f : Symp ι (ZMod d) → ℝ) :
    ∑ x, displacementTest u J x * f x =
      (Fintype.card A : ℝ)⁻¹ * ∑ i, ∑ j, J i j * f (u j - u i) := by
  simp only [displacementTest, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp [ite_mul]

omit [NeZero d] [DecidableEq ι] in
theorem displacementTest_zero [Nonempty A] (hdiag : ∀ i, J i i = 1) :
    displacementTest u J 0 = 1 := by
  classical
  have hc : (Fintype.card A : ℝ) ≠ 0 := by positivity
  simp [displacementTest, sub_eq_zero, u.injective.eq_iff, hdiag, hc]

omit [NeZero d] [DecidableEq ι] in
theorem displacementTest_neg (hJ : J.IsSymm) (x : Symp ι (ZMod d)) :
    displacementTest u J (-x) = displacementTest u J x := by
  unfold displacementTest
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have h : J j i = J i j := congrArg (fun M => M i j) hJ
  simp only [h, ← neg_eq_iff_eq_neg, neg_sub]

omit [NeZero d] [DecidableEq ι] in
theorem displacementTest_nonpos {t : ℕ}
    (hfar : ∀ i j, t ≤ Symp.weight (u j - u i) → J i j ≤ 0)
    {x : Symp ι (ZMod d)} (hx : t ≤ Symp.weight x) :
    displacementTest u J x ≤ 0 := by
  unfold displacementTest
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (sum_nonpos fun i _ =>
    sum_nonpos fun j _ => ?_)
  split
  · next he => exact hfar i j (he.symm ▸ hx)
  · exact le_rfl

/-- The real part of the quadratic form `e† J e`, split into the real and imaginary parts
of the character vector `e`. -/
noncomputable def characterForm (x : Symp ι (ZMod d)) : ℝ :=
  let v := fun i => phaseChar d (Symp.form x (u i))
  let a := fun i => (v i).re
  let b := fun i => (v i).im
  a ⬝ᵥ J *ᵥ a + b ⬝ᵥ J *ᵥ b

/-- The matrix evaluation of the transform (Zhang–Chen, Supplemental Material, eq. (8)). -/
theorem weylFourier_displacementTest (x : Symp ι (ZMod d)) :
    weylFourier (displacementTest u J) x =
      (((d : ℝ) ^ Fintype.card ι) ^ 2)⁻¹ *
        ((Fintype.card A : ℝ)⁻¹ * characterForm u J x) := by
  unfold weylFourier
  congr 1
  have he (y) : (phaseChar d (Symp.form y x)).re * displacementTest u J y =
      displacementTest u J y * (phaseChar d (Symp.form x y)).re := by
    rw [phaseChar_form_re_comm, mul_comm]
  simp_rw [he]
  rw [sum_displacementTest_mul]
  congr 1
  simp only [characterForm, dotProduct, mulVec, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [map_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, ← GenPauli.star_addChar,
    Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

omit [DecidableEq ι] in
theorem characterForm_nonneg (hJ : J.PosSemidef) (x : Symp ι (ZMod d)) :
    0 ≤ characterForm u J x := by
  have h (r : A → ℝ) : 0 ≤ r ⬝ᵥ J *ᵥ r := by
    simpa using hJ.dotProduct_mulVec_nonneg r
  exact add_nonneg (h _) (h _)

theorem weylFourier_displacementTest_nonneg (hJ : J.PosSemidef) (x : Symp ι (ZMod d)) :
    0 ≤ weylFourier (displacementTest u J) x := by
  rw [weylFourier_displacementTest]
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (characterForm_nonneg u J hJ x))

omit [DecidableEq ι] in
/-- Lower bound supplied by the constant matrix in eq. (7) of Zhang–Chen,
Supplemental Material. -/
theorem characterForm_lower {L : ℝ} (hJ : (J - Matrix.of (fun _ _ => L⁻¹)).PosSemidef)
    (x : Symp ι (ZMod d)) :
    L⁻¹ * Complex.normSq (∑ i, phaseChar d (Symp.form x (u i))) ≤ characterForm u J x := by
  have h (r : A → ℝ) : L⁻¹ * (∑ i, r i) ^ 2 ≤ r ⬝ᵥ J *ᵥ r := by
    have hr := hJ.dotProduct_mulVec_nonneg r
    rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hr
    have he : star r = r := by ext; simp
    rw [he] at hr
    refine le_of_eq_of_le ?_ hr
    simp only [dotProduct, mulVec, Matrix.of_apply, pow_two, Finset.mul_sum, Finset.sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [Complex.normSq_apply, Complex.re_sum, Complex.im_sum, mul_add, ← sq, ← sq]
  exact add_le_add (h _) (h _)

/-- The nonnormalized spectrum `g` of a layer matrix (Zhang–Chen, Supplemental Material,
eq. (8)). Its value at zero is the constant `κ` used in eq. (9). -/
noncomputable def layerSpectrum (x : Symp ι (ZMod d)) : ℝ :=
  (Fintype.card A : ℝ)⁻¹ * characterForm u J x

theorem layerSpectrum_eq (x : Symp ι (ZMod d)) :
    layerSpectrum u J x =
      ((d : ℝ) ^ Fintype.card ι) ^ 2 * weylFourier (displacementTest u J) x := by
  have hD : 0 < (d : ℝ) ^ Fintype.card ι := pow_pos (by exact_mod_cast NeZero.pos d) _
  rw [weylFourier_displacementTest, mul_inv_cancel_left₀ (pow_ne_zero 2 hD.ne')]
  rfl

omit [DecidableEq ι] in
/-- The bound `κ ≥ |A|/L` following eq. (8) of Zhang–Chen, Supplemental Material. -/
theorem card_div_le_layerSpectrum_zero [Nonempty A] {L : ℝ}
    (hJ : (J - Matrix.of (fun _ _ => L⁻¹)).PosSemidef) :
    (Fintype.card A : ℝ) / L ≤ layerSpectrum u J 0 := by
  have h := characterForm_lower u J hJ 0
  have hc : (Fintype.card A : ℝ) ≠ 0 := by positivity
  simp only [map_zero, LinearMap.zero_apply, AddChar.map_zero_eq_one, sum_const, card_univ,
    nsmul_eq_mul, mul_one, Complex.normSq_natCast] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (Nat.cast_nonneg _)))
  rw [div_eq_mul_inv]
  field_simp
  exact le_rfl

omit [Fintype A] in
/-- A constant positive semidefinite lower bound on `J` implies positivity of `J`. -/
theorem posSemidef_of_sub_const {L : ℝ} (hL : 0 < L)
    (hJ : (J - Matrix.of (fun _ _ => L⁻¹)).PosSemidef) : J.PosSemidef := by
  have hc : (Matrix.of (fun _ _ : A => L⁻¹)).PosSemidef := by
    have e : Matrix.of (fun _ _ : A => L⁻¹) =
        L⁻¹ • vecMulVec (fun _ => (1 : ℝ)) (star (fun _ => (1 : ℝ))) := by
      ext
      simp [vecMulVec_apply]
    rw [e]
    exact (posSemidef_vecMulVec_self_star _).smul (inv_nonneg.mpr hL.le)
  simpa only [sub_add_cancel] using hJ.add hc

omit [DecidableEq ι] in
theorem layerSpectrum_zero_pos [Nonempty A] {L : ℝ} (hL : 0 < L)
    (hJ : (J - Matrix.of (fun _ _ => L⁻¹)).PosSemidef) :
    0 < layerSpectrum u J 0 :=
  lt_of_lt_of_le (by positivity) (card_div_le_layerSpectrum_zero u J hJ)

theorem weylFourier_displacementTest_zero_pos (hk : 0 < layerSpectrum u J 0) :
    0 < weylFourier (displacementTest u J) 0 := by
  rw [layerSpectrum_eq] at hk
  exact pos_of_mul_pos_right hk (sq_nonneg _)

/-- Pairing a displacement test with a real function on the Weyl labels. -/
theorem sum_displacementTest_mul_eq_sum_layerSpectrum_mul
    (hJ : J.IsSymm) (f : Symp ι (ZMod d) → ℝ) :
    ∑ x, displacementTest u J x * f x =
      ∑ x, layerSpectrum u J x * weylFourier f x := by
  have hD : 0 < (d : ℝ) ^ Fintype.card ι := pow_pos (by exact_mod_cast NeZero.pos d) _
  simp_rw [layerSpectrum_eq, mul_assoc]
  rw [← mul_sum, sum_mul_weylFourier]
  simp_rw [weylFourier_weylFourier (displacementTest_neg u J hJ), mul_assoc,
    ← mul_sum, mul_inv_cancel_left₀ (pow_ne_zero 2 hD.ne')]

/-- **The classical linear programming bound on the Weyl alphabet.**
Zhang–Chen, Supplemental Material, eq. (4), for the alphabet `ZMod d × ZMod d`.
The code is a set of labels given by the embedding `u`. -/
theorem card_le_of_weylFourier {t : ℕ}
    (hd : ∀ i j, i ≠ j → t ≤ Symp.weight (u j - u i))
    {f : Symp ι (ZMod d) → ℝ} (hpos : ∀ x, 0 ≤ weylFourier f x)
    (hzero : 0 < weylFourier f 0) (hfar : ∀ x, t ≤ Symp.weight x → f x ≤ 0) :
    (Fintype.card A : ℝ) ≤ f 0 / weylFourier f 0 := by
  rcases isEmpty_or_nonempty A with he | he
  · have hp : 0 ≤ f 0 := by
      rw [← sum_weylFourier f]
      exact sum_nonneg fun x _ => hpos x
    simpa using div_nonneg hp hzero.le
  let I : Matrix A A ℝ := Matrix.of (fun _ _ => (1 : ℝ))
  have hi : (I - Matrix.of (fun _ _ => (1 : ℝ)⁻¹)).PosSemidef := by
    rw [inv_one, show Matrix.of (fun _ _ : A => (1 : ℝ)) = I from rfl, sub_self]
    exact .zero
  have hI := posSemidef_of_sub_const I one_pos hi
  have ha (x) : 0 ≤ layerSpectrum u I x :=
    mul_nonneg (by positivity) (characterForm_nonneg u I hI x)
  rw [le_div_iff₀ hzero]
  have hk : (Fintype.card A : ℝ) ≤ layerSpectrum u I 0 := by
    simpa using card_div_le_layerSpectrum_zero u I hi
  refine (mul_le_mul_of_nonneg_right hk hzero.le).trans ?_
  refine le_trans (single_le_sum (f := fun x => layerSpectrum u I x * weylFourier f x)
    (fun x _ => mul_nonneg (ha x) (hpos x)) (mem_univ 0)) ?_
  rw [← sum_displacementTest_mul_eq_sum_layerSpectrum_mul u I hI.isHermitian.isSymm,
    sum_displacementTest_mul]
  simp only [I, of_apply, one_mul]
  have ht (i) : ∑ j, f (u j - u i) ≤ f 0 := by
    have hu : ∑ j, f (u j - u i) ≤ ∑ j ∈ ({i} : Finset A), f (u j - u i) := by
      refine sum_le_sum_of_subset_of_nonpos (subset_univ _) fun j _ h => hfar _ (hd i j ?_)
      exact fun he => h (mem_singleton.mpr he.symm)
    simpa using hu
  rw [inv_mul_le_iff₀ (by positivity : 0 < (Fintype.card A : ℝ))]
  simpa using sum_le_sum (s := univ) (fun i _ => ht i)

/-- A bound on a set of labels (Zhang–Chen, Supplemental Material, eq. (7)).
The positive semidefinite condition implies the symmetry of the real matrix. -/
structure LayerBound (t : ℕ) (L : ℝ) : Prop where
  pos : 0 < L
  diag : ∀ i, J i i = 1
  lower : (J - Matrix.of (fun _ _ => L⁻¹)).PosSemidef
  far : ∀ i j, t ≤ Symp.weight (u j - u i) → J i j ≤ 0

namespace LayerBound

variable {u J} {t : ℕ} {L : ℝ} (h : LayerBound u J t L)
include h

omit [NeZero d] [DecidableEq ι] [Fintype A] in
theorem posSemidef : J.PosSemidef :=
  posSemidef_of_sub_const J h.pos h.lower

omit [DecidableEq ι] in
theorem origin_pos [Nonempty A] : 0 < layerSpectrum u J 0 :=
  layerSpectrum_zero_pos u J h.pos h.lower

variable {C : Type*} [Fintype C]

omit [NeZero d] [DecidableEq ι] [Fintype A] in
/-- A classical code contained in the layer has at most `L` words
(Zhang–Chen, Supplemental Material, following eq. (7)). -/
theorem card_le (w : C → A)
    (hd : ∀ i j, i ≠ j → t ≤ Symp.weight (u (w j) - u (w i))) :
    (Fintype.card C : ℝ) ≤ L := by
  rcases isEmpty_or_nonempty C with hc | hc
  · simpa using h.pos.le
  classical
  have hc' : 0 < (Fintype.card C : ℝ) := by positivity
  have hl := (h.lower.submatrix w).dotProduct_mulVec_nonneg (fun _ => (1 : ℝ))
  have hr : (Fintype.card C : ℝ) * ((Fintype.card C : ℝ) * L⁻¹) ≤
      ∑ i, ∑ j, J (w i) (w j) := by
    simpa [dotProduct, mulVec, sum_sub_distrib, sub_nonneg] using hl
  have hu (i) : ∑ j, J (w i) (w j) ≤ 1 := by
    have hu' : ∑ j, J (w i) (w j) ≤ ∑ j ∈ ({i} : Finset C), J (w i) (w j) := by
      exact sum_le_sum_of_subset_of_nonpos (subset_univ _)
        fun j _ hj => h.far _ _ (hd i j fun e => hj (mem_singleton.mpr e.symm))
    simpa [h.diag] using hu'
  have hb : ∑ i, ∑ j, J (w i) (w j) ≤ (Fintype.card C : ℝ) := by
    simpa using sum_le_sum (s := univ) (fun i _ => hu i)
  have he := le_of_mul_le_mul_left ((hr.trans hb).trans (mul_one _).symm.le) hc'
  rwa [← div_eq_mul_inv, div_le_iff₀ h.pos, one_mul] at he

variable [Nonempty A]

omit [DecidableEq ι] in
/-- The classical bound from a layer matrix, on the full Weyl alphabet
(Zhang–Chen, Supplemental Material, eq. (9)). -/
theorem card_le_of_dist (v : C ↪ Symp ι (ZMod d))
    (hd : ∀ i j, i ≠ j → t ≤ Symp.weight (v j - v i)) :
    (Fintype.card C : ℝ) ≤ ((d : ℝ) ^ Fintype.card ι) ^ 2 / layerSpectrum u J 0 := by
  classical
  have h0 := weylFourier_displacementTest_zero_pos u J h.origin_pos
  refine (card_le_of_weylFourier v hd
    (weylFourier_displacementTest_nonneg u J h.posSemidef) h0
    (fun _ => displacementTest_nonpos u J h.far)).trans_eq ?_
  have hD : 0 < (d : ℝ) ^ Fintype.card ι := pow_pos (by exact_mod_cast NeZero.pos d) _
  rw [displacementTest_zero u J h.diag, layerSpectrum_eq]
  field_simp

variable {Q : QCode (ι → ZMod d)}

/-- The pure quantum bound from a layer matrix
(Zhang–Chen, Supplemental Material, eq. (9)). -/
theorem finrank_le_of_pure (hQ : Q ≠ ⊥) (hp : Q.IsQuditPure t) :
    (finrank ℂ Q : ℝ) ≤ (d : ℝ) ^ Fintype.card ι / layerSpectrum u J 0 := by
  have h0 := weylFourier_displacementTest_zero_pos u J h.origin_pos
  refine (hp.finrank_le_of_weylFourier hQ
    (weylFourier_displacementTest_nonneg u J h.posSemidef) h0
    (fun _ => displacementTest_nonpos u J h.far)).trans_eq ?_
  have hD : 0 < (d : ℝ) ^ Fintype.card ι := pow_pos (by exact_mod_cast NeZero.pos d) _
  rw [displacementTest_zero u J h.diag, layerSpectrum_eq]
  field_simp

/-- **The quantum bound from a layer matrix.** Every feasible multiplier `b` in
Zhang–Chen, Supplemental Material, eq. (9), gives the dimension bound `K ≤ D b`.
This form applies to degenerate codes. -/
theorem finrank_le (hQ : Q ≠ ⊥) (hd : QCode.DistGE (X := fun _ : ι => ZMod d) Q t)
    {b : ℝ} (hnear : ∀ x, Symp.weight x < t →
      displacementTest u J x ≤ b * layerSpectrum u J x) :
    (finrank ℂ Q : ℝ) ≤ (d : ℝ) ^ Fintype.card ι * b := by
  have h0 := weylFourier_displacementTest_zero_pos u J h.origin_pos
  refine (QCode.finrank_le_of_weylFourier (M := b * ((d : ℝ) ^ Fintype.card ι) ^ 2)
    hQ hd (weylFourier_displacementTest_nonneg u J h.posSemidef) h0
    (fun _ => displacementTest_nonpos u J h.far) ?_).trans_eq ?_
  · intro x hx
    rw [mul_assoc, ← layerSpectrum_eq]
    exact hnear x hx
  · have hD : 0 < (d : ℝ) ^ Fintype.card ι := pow_pos (by exact_mod_cast NeZero.pos d) _
    field_simp

/-- The criterion for obtaining the pure-code bound at every code of distance at
least `t` (Zhang–Chen, Supplemental Material, after eq. (9)). -/
theorem finrank_le_of_comparison (hQ : Q ≠ ⊥)
    (hd : QCode.DistGE (X := fun _ : ι => ZMod d) Q t)
    (hnear : ∀ x, Symp.weight x < t →
      layerSpectrum u J 0 * displacementTest u J x ≤ layerSpectrum u J x) :
    (finrank ℂ Q : ℝ) ≤ (d : ℝ) ^ Fintype.card ι / layerSpectrum u J 0 := by
  rw [div_eq_mul_inv]
  exact h.finrank_le hQ hd fun x hx => (le_inv_mul_iff₀ h.origin_pos).mpr (hnear x hx)

end LayerBound

end QuditPauli
