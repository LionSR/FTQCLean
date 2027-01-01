/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Enumerators.WeylSphere

/-!
# Hamming adjacency and the Fourier bound

Zhang and Chen, *The first and second linear programming bounds for quantum codes and
their spectral improvement*, arXiv:2611.35732v2, Supplemental Material, Sections II B and
III B, eqs. (14) and (32).

Averaging a function over the neighbors of a word is dual to multiplication by a
linear function of the weight. This gives two ways to construct Fourier tests.
In eq. (14) one adds the contributions from two consecutive weights to prevent a
zero of a Krawtchouk polynomial from spoiling the bound. In eq. (32) one starts with
a function which increases by a specified factor under adjacency, pointwise.
-/

open Matrix Finset Module

namespace QuditPauli

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Number of neighbors of a label, viewed as a real number. -/
noncomputable def weylDegree (ι : Type*) [Fintype ι] (d : ℕ) : ℝ :=
  ((d ^ 2 - 1 : ℕ) : ℝ) * (Fintype.card ι : ℝ)

omit [NeZero d] [DecidableEq ι] in
theorem weylDegree_nonneg : 0 ≤ weylDegree ι d := by
  unfold weylDegree
  positivity

/-- Average over the neighbors of a Weyl label (Zhang–Chen, Supplemental Material, `T`). -/
noncomputable def weylNeighborMean (f : Symp ι (ZMod d) → ℝ) (x : Symp ι (ZMod d)) : ℝ :=
  (weylDegree ι d)⁻¹ * ∑ z : Symp ι (ZMod d) with Symp.weight z = 1, f (x - z)

/-- The normalized degree-one Krawtchouk polynomial, denoted by `t_H` in
Zhang–Chen, Supplemental Material, before eq. (14). -/
noncomputable def weylMultiplier (x : Symp ι (ZMod d)) : ℝ :=
  (weylDegree ι d)⁻¹ *
    (krawtchouk (d ^ 2 - 1) (Fintype.card ι) 1 (Symp.weight x) : ℝ)

omit [NeZero d] [DecidableEq ι] in
theorem weylMultiplier_eq (hd : 1 < d) [Nonempty ι] (x : Symp ι (ZMod d)) :
    weylMultiplier x = 1 - (d : ℝ) ^ 2 * Symp.weight x / weylDegree ι d := by
  have ha : 1 < d ^ 2 := one_lt_pow₀ hd (by decide)
  have hc : 0 < (d : ℝ) ^ 2 - 1 := sub_pos.mpr (by exact_mod_cast ha)
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  simp only [weylMultiplier, weylDegree, krawtchouk, sum_range_succ, range_zero, sum_empty,
    zero_add, pow_zero, pow_one, Nat.sub_zero, Nat.sub_self, Nat.choose_zero_right,
    Nat.choose_one_right, one_mul, mul_one]
  push_cast [Nat.cast_sub ha.le, Nat.cast_sub (Symp.weight_le_card x)]
  field_simp
  ring

omit [NeZero d] [DecidableEq ι] in
theorem abs_weylMultiplier_le_one (hd : 1 < d) [Nonempty ι] (x : Symp ι (ZMod d)) :
    |weylMultiplier x| ≤ 1 := by
  rw [weylMultiplier_eq hd]
  have ha : 1 < d ^ 2 := one_lt_pow₀ hd (by decide)
  have hc : 0 < weylDegree ι d := by
    unfold weylDegree
    have := Nat.sub_pos_of_lt ha
    positivity
  rw [abs_le]
  constructor
  · have he : (d : ℝ) ^ 2 * Symp.weight x / weylDegree ι d ≤ 2 := by
      rw [div_le_iff₀ hc, weylDegree, ← mul_assoc]
      gcongr
      · exact_mod_cast (show d ^ 2 ≤ 2 * (d ^ 2 - 1) by omega)
      · exact Symp.weight_le_card x
    linarith
  · exact sub_le_self _ (by positivity)

theorem weylNeighborMean_nonneg {f : Symp ι (ZMod d) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (x : Symp ι (ZMod d)) : 0 ≤ weylNeighborMean f x :=
  mul_nonneg (inv_nonneg.mpr weylDegree_nonneg) (sum_nonneg fun _ _ => hf _)

/-- The adjacency relation from Zhang–Chen, Supplemental Material, before eq. (14).
Averaging takes a Fourier coefficient to the mean of the coefficients at its neighbors. -/
theorem weylNeighborMean_weylFourier (f : Symp ι (ZMod d) → ℝ) (x : Symp ι (ZMod d)) :
    weylNeighborMean (weylFourier f) x = weylFourier (fun y => weylMultiplier y * f y) x := by
  have he (y : Symp ι (ZMod d)) :
      ∑ z : Symp ι (ZMod d) with Symp.weight z = 1, (phaseChar d (Symp.form y (x - z))).re =
        (phaseChar d (Symp.form y x)).re *
          (krawtchouk (d ^ 2 - 1) (Fintype.card ι) 1 (Symp.weight y) : ℝ) := by
    simp_rw [map_sub, sub_eq_add_neg, ← Symp.form_swap, AddChar.map_add_eq_mul]
    rw [← Complex.re_sum, ← mul_sum, sum_phaseChar_form]
    simp
  unfold weylNeighborMean weylFourier weylMultiplier
  rw [← mul_sum, sum_comm, mul_left_comm]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_mul, he]
  ring

/-- The Fourier transform of the test used to deduce eq. (32) of Zhang–Chen,
Supplemental Material. -/
theorem weylFourier_multiplier_sub_mul (f : Symp ι (ZMod d) → ℝ)
    (s : ℝ) (x : Symp ι (ZMod d)) :
    weylFourier (fun y => (weylMultiplier y - s) * f y) x =
      weylNeighborMean (weylFourier f) x - s * weylFourier f x := by
  rw [weylNeighborMean_weylFourier]
  simp only [weylFourier, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- Adding the two neighboring contributions of eq. (14) of Zhang–Chen,
Supplemental Material. The last summand is the indicator of the zero label. -/
noncomputable def adjacentTest (f : Symp ι (ZMod d) → ℝ) (x : Symp ι (ZMod d)) : ℝ :=
  (1 + weylMultiplier x) * f x + if x = 0 then 1 else 0

theorem weylFourier_adjacentTest (f : Symp ι (ZMod d) → ℝ) (x : Symp ι (ZMod d)) :
    weylFourier (adjacentTest f) x = weylFourier f x + weylNeighborMean (weylFourier f) x +
      (((d : ℝ) ^ Fintype.card ι) ^ 2)⁻¹ := by
  rw [weylNeighborMean_weylFourier]
  simp only [weylFourier, adjacentTest, add_mul, one_mul, mul_add, sum_add_distrib]
  simp [mul_ite, AddChar.map_zero_eq_one]

/-- Every nonzero coordinate can be removed by exactly one of the one-letter changes.
Keeping just those neighbors gives the lower bound used in eq. (14). -/
theorem le_weylNeighborMean {f : Symp ι (ZMod d) → ℝ} (hf : ∀ y, 0 ≤ f y)
    (x : Symp ι (ZMod d)) {c : ℝ} (hc : ∀ y, Symp.weight y = Symp.weight x - 1 → c ≤ f y) :
    (Symp.weight x : ℝ) / weylDegree ι d * c ≤ weylNeighborMean f x := by
  let v (i : ι) := Symp.restrict ({i} : Set ι) x
  have he {i : ι} (hi : i ∈ Symp.support x) : Symp.support (v i) = {i} := by
    ext j
    by_cases h : j = i
    · subst j
      simpa [v] using hi
    · simp [v, h]
  have hw (i : ι) : Symp.support (x - v i) = (Symp.support x).erase i := by
    ext j
    by_cases h : j = i
    · simp [v, h]
    · simp [v, h]
  have hinj : Set.InjOn v ↑(Symp.support x) := by
    intro i hi j hj hij
    simpa [he hi, he hj] using congrArg Symp.support hij
  have hsub : (Symp.support x).image v ⊆
      univ.filter (fun z : Symp ι (ZMod d) => Symp.weight z = 1) := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [Symp.weight, he hi, card_singleton]
  unfold weylNeighborMean
  rw [div_eq_mul_inv, mul_comm (Symp.weight x : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr weylDegree_nonneg)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun z => f (x - z))
    hsub (fun _ _ _ => hf _))
  rw [sum_image hinj]
  have ht (i : ι) (hi : i ∈ Symp.support x) : c ≤ f (x - v i) := by
    apply hc
    rw [Symp.weight, hw, card_erase_of_mem hi]
    rfl
  simpa [Symp.weight] using sum_le_sum ht

variable {t w : ℕ} {S : Matrix (sphere ι d w) (sphere ι d w) ℝ}
  {L : ℝ}

/-- The overlap at zero is one whenever the sphere is nonempty. -/
theorem sphereOverlap_zero [Nonempty (sphere ι d w)] :
    sphereOverlap (ι := ι) (d := d) w 0 = 1 := by
  rw [← displacementTest_sphere_ones]
  exact displacementTest_zero _ _ fun _ => rfl

theorem sphereOverlap_nonneg (w : ℕ) (x : Symp ι (ZMod d)) : 0 ≤ sphereOverlap w x := by
  unfold sphereOverlap
  positivity

variable [Nonempty ι]

omit [NeZero d] [DecidableEq ι] in
theorem adjacentTest_nonpos (hd : 1 < d) {f : Symp ι (ZMod d) → ℝ}
    (ht : 0 < t) (hfar : ∀ x, t ≤ Symp.weight x → f x ≤ 0) {x : Symp ι (ZMod d)}
    (hx : t ≤ Symp.weight x) : adjacentTest f x ≤ 0 := by
  have hn : x ≠ 0 := by
    rintro rfl
    exact ht.not_ge (by simpa using hx)
  rw [adjacentTest, ite_eq_right hn, add_zero]
  have hw := (abs_le.mp (abs_weylMultiplier_le_one hd x)).1
  exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (hfar x hx)

/-- The upper estimate in Zhang–Chen, Supplemental Material, eq. (14). -/
theorem LayerBound.adjacentTest_le_three_mul (hd : 1 < d)
    [Nonempty (sphere ι d w)] (h : LayerBound (sphereEmbedding ι d w) S t L)
    (x : Symp ι (ZMod d)) :
    adjacentTest (displacementTest (sphereEmbedding ι d w) S) x ≤ 3 * sphereOverlap w x := by
  obtain ⟨hu, hv⟩ := abs_le.mp (abs_weylMultiplier_le_one hd x)
  have hc : (if x = 0 then (1 : ℝ) else 0) ≤ sphereOverlap w x := by
    split
    · next he => rw [he, sphereOverlap_zero]
    · exact sphereOverlap_nonneg _ _
  unfold adjacentTest
  have he := mul_le_mul_of_nonneg_left (h.displacementTest_le_sphereOverlap x)
    (show 0 ≤ 1 + weylMultiplier x by linarith)
  have he' := mul_le_mul_of_nonneg_right hv (sphereOverlap_nonneg w x)
  linarith

omit [Nonempty ι] in
/-- The lower estimate in Zhang–Chen, Supplemental Material, eq. (14). At weight zero
the coefficient of the preceding weight is zero. -/
theorem LayerBound.le_weylFourier_adjacentTest
    (h : LayerBound (sphereEmbedding ι d w) S t L) (x : Symp ι (ZMod d)) :
    1 + (Fintype.card (sphere ι d w) : ℝ) / L *
      (sphereCharacter w x ^ 2 + (Symp.weight x : ℝ) / weylDegree ι d *
        sphereCharacterAt ι d w (Symp.weight x - 1) ^ 2) ≤
      ((d : ℝ) ^ Fintype.card ι) ^ 2 *
        weylFourier (adjacentTest (displacementTest (sphereEmbedding ι d w) S)) x := by
  let u := sphereEmbedding ι d w
  have hp (y) : 0 ≤ layerSpectrum u S y :=
    mul_nonneg (by positivity) (characterForm_nonneg u S h.posSemidef y)
  have hn := le_weylNeighborMean hp x
    (c := (Fintype.card (sphere ι d w) : ℝ) / L *
      sphereCharacterAt ι d w (Symp.weight x - 1) ^ 2) (fun y hy => by
        rw [← hy]
        exact h.sphereCharacter_sq_le_layerSpectrum y)
  have hb (g : Symp ι (ZMod d) → ℝ) (r : ℝ) :
      r * weylNeighborMean g x = weylNeighborMean (fun y => r * g y) x := by
    rw [weylNeighborMean, weylNeighborMean, mul_left_comm, mul_sum]
  have hD : 0 < (d : ℝ) ^ Fintype.card ι := pow_pos (by exact_mod_cast NeZero.pos d) _
  rw [weylFourier_adjacentTest, mul_add, mul_add, mul_inv_cancel₀ (pow_ne_zero 2 hD.ne'),
    mul_add, hb, ← layerSpectrum_eq, add_comm _ 1,
    mul_left_comm _ ((Symp.weight x : ℝ) / weylDegree ι d)]
  simp_rw [← layerSpectrum_eq]
  exact add_le_add le_rfl (add_le_add (h.sphereCharacter_sq_le_layerSpectrum x) hn)

omit [Nonempty ι] in
theorem weylFourier_adjacentTest_pos {f : Symp ι (ZMod d) → ℝ}
    (hf : ∀ x, 0 ≤ weylFourier f x) (x : Symp ι (ZMod d)) :
    0 < weylFourier (adjacentTest f) x := by
  have hD : 0 < (d : ℝ) ^ Fintype.card ι := pow_pos (by exact_mod_cast NeZero.pos d) _
  rw [weylFourier_adjacentTest]
  exact add_pos_of_nonneg_of_pos (add_nonneg (hf x) (weylNeighborMean_nonneg hf x))
    (by positivity)

/-- **The finite bound using two neighboring weights.** This is the application of
eq. (3) to eq. (14) in Zhang–Chen, Supplemental Material, Section II B. The multiplier
`b` may be chosen by checking real inequalities on the labels below the distance. -/
theorem LayerBound.finrank_le_of_sphereOverlap (hd : 1 < d)
    [Nonempty (sphere ι d w)] (h : LayerBound (sphereEmbedding ι d w) S t L)
    {Q : QCode (ι → ZMod d)} (hQ : Q ≠ ⊥) (ht : 0 < t)
    (hdist : QCode.DistGE (X := fun _ : ι => ZMod d) Q t) {b : ℝ} (hb : 0 ≤ b)
    (hnear : ∀ x : Symp ι (ZMod d), Symp.weight x < t →
      3 * sphereOverlap w x ≤ b * (1 + (Fintype.card (sphere ι d w) : ℝ) / L *
        (sphereCharacter w x ^ 2 + (Symp.weight x : ℝ) / weylDegree ι d *
          sphereCharacterAt ι d w (Symp.weight x - 1) ^ 2))) :
    (finrank ℂ Q : ℝ) ≤ (d : ℝ) ^ Fintype.card ι * b := by
  have hp := weylFourier_adjacentTest_pos
    (weylFourier_displacementTest_nonneg (sphereEmbedding ι d w) S h.posSemidef)
  refine (QCode.finrank_le_of_weylFourier (M := b * ((d : ℝ) ^ Fintype.card ι) ^ 2)
    hQ hdist (fun x => (hp x).le) (hp 0) ?_ ?_).trans_eq ?_
  · exact fun _ => adjacentTest_nonpos hd ht (fun _ => displacementTest_nonpos _ _ h.far)
  · intro x hx
    rw [mul_assoc]
    exact (h.adjacentTest_le_three_mul hd x).trans
      ((hnear x hx).trans (mul_le_mul_of_nonneg_left (h.le_weylFourier_adjacentTest x) hb))
  · have hD : 0 < (d : ℝ) ^ Fintype.card ι := pow_pos (by exact_mod_cast NeZero.pos d) _
    field_simp

end QuditPauli

open QuditPauli

namespace QCode

/-- **The spectral criterion for the first bound.** Zhang–Chen, Supplemental Material,
eq. (32). Let `ν` be the Fourier transform of `Ψ`. A lower bound `Tν ≥ Λν` and an upper
bound `Ψ ≤ bν` below the distance give a bound for an arbitrary quantum code. Using
an inequality in place of the maximum of ratios allows simultaneous zeros. -/
theorem finrank_le_of_weylNeighborMean {d : ℕ} [NeZero d] {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (hd : 1 < d)
    {Q : QCode (ι → ZMod d)} {t : ℕ} (hQ : Q ≠ ⊥)
    (hdist : DistGE (X := fun _ : ι => ZMod d) Q t)
    {Ψ : Symp ι (ZMod d) → ℝ} {ν : Symp ι (ZMod d) → ℝ} (he : weylFourier Ψ = ν)
    (hΨ : ∀ x, 0 ≤ Ψ x) (hν : ∀ x, 0 ≤ ν x) (h0 : 0 < ν 0)
    {s Λ b : ℝ} (hs : s ≤ 1) (hΛ : s < Λ) (hb : 0 ≤ b)
    (hadj : ∀ x, Λ * ν x ≤ weylNeighborMean ν x)
    (hfar : ∀ x : Symp ι (ZMod d), t ≤ Symp.weight x → weylMultiplier x ≤ s)
    (hnear : ∀ x, Symp.weight x < t → Ψ x ≤ b * ν x) :
    (finrank ℂ Q : ℝ) ≤ (1 - s) * b / (Λ - s) / (d : ℝ) ^ Fintype.card ι := by
  let f := fun y => (weylMultiplier y - s) * Ψ y
  have hl (x) : (Λ - s) * ν x ≤ weylFourier f x := by
    unfold f
    rw [weylFourier_multiplier_sub_mul, he, sub_mul]
    exact sub_le_sub (hadj x) le_rfl
  have hp : 0 < Λ - s := sub_pos.mpr hΛ
  have hm : 0 ≤ (1 - s) * b / (Λ - s) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hs) hb) hp.le
  refine finrank_le_of_weylFourier hQ hdist
    (fun x => (mul_nonneg hp.le (hν x)).trans (hl x))
    ((mul_pos hp h0).trans_le (hl 0)) ?_ ?_
  · exact fun x hx => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hfar x hx)) (hΨ x)
  intro x hx
  calc
    f x ≤ (1 - s) * Ψ x := mul_le_mul_of_nonneg_right
      (sub_le_sub (abs_le.mp (abs_weylMultiplier_le_one hd x)).2 le_rfl) (hΨ x)
    _ ≤ (1 - s) * (b * ν x) :=
      mul_le_mul_of_nonneg_left (hnear x hx) (sub_nonneg.mpr hs)
    _ = (1 - s) * b / (Λ - s) * ((Λ - s) * ν x) := by
      rw [← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ hp.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (hl x) hm

end QCode
