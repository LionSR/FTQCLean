/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Bosonic.GKPHexagonal

/-!
# The hexagonal code is the best single-mode GKP qubit code

A GKP code on one mode with `d ≥ 2` logical levels always has a nontrivial logical vector of
squared length at most `2 / (√3 d)`, so its distance is at most `√(2 / (√3 d))`. For `d = 2` the
bound is `3^{-1/4}`, the distance of the hexagonal code (`GKP.hexCode_distGE`): among single-mode
qubit GKP codes, the hexagonal code has the largest distance. The hexagonal code is from
arXiv:quant-ph/0008040v3, §III; the bound and its proof are the library's statement.

The proof is the Lagrange–Gauss reduction behind Hermite's constant `γ₂ = 2/√3`. Write `Δ` for
the symplectic area `ω(g₁, g₂)` of the generators, so `|Δ| = d`. Among all integer bases `u, v`
of the stabilizer lattice (pairs with `ω(u, v) = ±Δ`), take one minimizing `|u|² + |v|²`; there
are finitely many candidates below any bound, by Cramer's rule. Minimality against `v ↦ v ± u` and
`u ↦ u ± v` gives `2 |⟨u, v⟩| ≤ min(|u|², |v|²)`, and the identity
`|u|² |v|² = ⟨u, v⟩² + ω(u, v)²` gives `min(|u|², |v|²) ≤ (2/√3) |Δ|`. For the shorter vector `w`,
the vector `w / Δ` lies in the symplectic dual but not in the lattice (its form with the other
basis vector is `±1`, while the form takes values in `Δ ℤ` on the lattice), and has squared
length at most `2 / (√3 d)`.

## Main statements

* `GKP.Code.abs_delta`: on one mode, `|ω(g₁, g₂)|` is the number of logical levels.
* `GKP.Code.exists_isLogical_pnorm_sq_le`: a nontrivial logical vector of squared length at most
  `2 / (√3 d)`.
* `GKP.Code.le_of_distGE`: the distance of a single-mode code is at most `√(2 / (√3 d))`.
* `GKP.Code.le_of_distGE_of_numLevels_eq_two`: a single-mode qubit code has distance at most
  `3^{-1/4}`.
* `GKP.hexCode_distGE_optimal`: the hexagonal code attains this bound.
-/

open Matrix

namespace GKP

namespace Code

variable (C : Code Unit)

/-! ### Coordinates on one mode -/

/-- The symplectic form of one mode in coordinates. -/
theorem form_eq_coord (u v : Symp Unit ℝ) :
    Symp.form u v = u (Sum.inr ()) * v (Sum.inl ()) - u (Sum.inl ()) * v (Sum.inr ()) := by
  conv_lhs => rw [eq_mode u, eq_mode v]
  rw [form_mode]

/-- The squared length in coordinates. -/
noncomputable def nsq (y : Symp Unit ℝ) : ℝ := y (Sum.inl ()) ^ 2 + y (Sum.inr ()) ^ 2

/-- The Euclidean inner product in coordinates. -/
noncomputable def ip (u v : Symp Unit ℝ) : ℝ :=
  u (Sum.inl ()) * v (Sum.inl ()) + u (Sum.inr ()) * v (Sum.inr ())

theorem pnorm_sq_eq_nsq (y : Symp Unit ℝ) : pnorm y ^ 2 = nsq y := by
  rw [eq_mode y, pnorm_sq_mode]; rfl

/-- Lagrange's identity on the plane: `ω(u, v)² + ⟨u, v⟩² = |u|² |v|²`. -/
theorem form_sq_add_ip_sq (u v : Symp Unit ℝ) :
    Symp.form u v ^ 2 + ip u v ^ 2 = nsq u * nsq v := by
  rw [form_eq_coord, ip, nsq, nsq]; ring

/-- The symplectic area `Δ = ω(g₁, g₂)` of the generators. -/
noncomputable def delta : ℝ := Symp.form (C.gen (Sum.inl ())) (C.gen (Sum.inr ()))

/-- The integer combination `a g₁ + b g₂` of the generators. -/
noncomputable def comb (a b : ℤ) : Symp Unit ℝ :=
  (a : ℝ) • C.gen (Sum.inl ()) + (b : ℝ) • C.gen (Sum.inr ())

theorem comb_apply (a b : ℤ) (k : Unit ⊕ Unit) :
    C.comb a b k = a * C.gen (Sum.inl ()) k + b * C.gen (Sum.inr ()) k := by
  simp [comb]

theorem comb_mem (a b : ℤ) : C.comb a b ∈ C.carrier := by
  rw [comb, Int.cast_smul_eq_zsmul ℝ a, Int.cast_smul_eq_zsmul ℝ b]
  exact C.carrier.add_mem (C.carrier.smul_mem a (Submodule.subset_span ⟨_, rfl⟩))
    (C.carrier.smul_mem b (Submodule.subset_span ⟨_, rfl⟩))

theorem form_comb (a b c e : ℤ) :
    Symp.form (C.comb a b) (C.comb c e) = (a * e - b * c) * C.delta := by
  rw [form_eq_coord, delta, form_eq_coord]
  simp only [comb_apply]
  ring

/-! ### The number of levels of a single-mode code -/

/-- On one mode the integer Gram matrix is a multiple of `J`. -/
theorem gramInt_eq_smul_J :
    C.gramInt = C.gramInt (Sum.inr ()) (Sum.inl ()) • J Unit ℤ := by
  have hdiag : ∀ i, C.gramInt i i = 0 := fun i => by
    have h := C.form_gen i i
    rw [form_eq_coord] at h
    have : (C.gramInt i i : ℝ) = 0 := by rw [← h]; ring
    exact_mod_cast this
  have hanti := congrFun (congrFun C.gramInt_transpose (Sum.inl ())) (Sum.inr ())
  simp only [transpose_apply, Matrix.neg_apply] at hanti
  ext i j
  rcases i with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rcases j with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;>
    simp [J, Matrix.smul_apply, hdiag, hanti]

/-- The number of levels of a single-mode code is `|A₂₁|`. -/
theorem numLevels_eq_natAbs :
    C.numLevels = (C.gramInt (Sum.inr ()) (Sum.inl ())).natAbs := by
  have h1 := C.numLevels_sq
  rw [relIndex_eq, gramInt_eq_smul_J, Matrix.det_smul, Matrix.det_J, mul_one] at h1
  have hcard : Fintype.card (Unit ⊕ Unit) = 2 := rfl
  rw [hcard, Int.natAbs_pow] at h1
  exact (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) two_ne_zero).1 h1

theorem delta_eq : C.delta = (C.gramInt (Sum.inl ()) (Sum.inr ()) : ℝ) := C.form_gen _ _

/-- **The symplectic area is the number of levels**: `|ω(g₁, g₂)| = d` on one mode. -/
theorem abs_delta : |C.delta| = C.numLevels := by
  have hanti := congrFun (congrFun C.gramInt_transpose (Sum.inl ())) (Sum.inr ())
  simp only [transpose_apply, Matrix.neg_apply] at hanti
  rw [delta_eq, numLevels_eq_natAbs, hanti, Int.natAbs_neg, Nat.cast_natAbs, Int.cast_abs]

theorem delta_ne_zero : C.delta ≠ 0 := by
  intro h
  have := C.abs_delta
  rw [h, abs_zero] at this
  have h1 := C.one_le_numLevels
  have : (C.numLevels : ℝ) = 0 := this.symm
  exact absurd (by exact_mod_cast this : C.numLevels = 0) (by omega)

/-! ### A reduced basis -/

/-- The objective `|u|² + |v|²` of a pair of combinations of the generators. -/
noncomputable def obj (z : ℤ × ℤ × ℤ × ℤ) : ℝ :=
  nsq (C.comb z.1 z.2.1) + nsq (C.comb z.2.2.1 z.2.2.2)

/-- The determinant of the coefficient matrix of a pair. -/
def cdet (z : ℤ × ℤ × ℤ × ℤ) : ℤ := z.1 * z.2.2.2 - z.2.1 * z.2.2.1

/-- Cramer's rule bounds the coefficients: `a² Δ² ≤ |a g₁ + b g₂|² |g₂|²`. -/
theorem sq_mul_delta_sq_le_left (a b : ℤ) :
    (a : ℝ) ^ 2 * C.delta ^ 2 ≤ nsq (C.comb a b) * nsq (C.comb 0 1) := by
  have h := form_sq_add_ip_sq (C.comb a b) (C.comb 0 1)
  rw [form_comb] at h
  push_cast at h
  nlinarith [sq_nonneg (ip (C.comb a b) (C.comb 0 1))]

theorem sq_mul_delta_sq_le_right (a b : ℤ) :
    (b : ℝ) ^ 2 * C.delta ^ 2 ≤ nsq (C.comb 1 0) * nsq (C.comb a b) := by
  have h := form_sq_add_ip_sq (C.comb 1 0) (C.comb a b)
  rw [form_comb] at h
  push_cast at h
  nlinarith [sq_nonneg (ip (C.comb 1 0) (C.comb a b))]

theorem nsq_nonneg (y : Symp Unit ℝ) : 0 ≤ nsq y := by
  rw [nsq]; positivity

/-- A coefficient of a combination of squared length at most `F` is bounded independently of
the combination. -/
theorem abs_coeff_le (F : ℝ) {a b : ℤ} (h : nsq (C.comb a b) ≤ F) :
    (a : ℝ) ^ 2 ≤ F * (nsq (C.comb 1 0) + nsq (C.comb 0 1)) / C.delta ^ 2 ∧
    (b : ℝ) ^ 2 ≤ F * (nsq (C.comb 1 0) + nsq (C.comb 0 1)) / C.delta ^ 2 := by
  have hΔ : 0 < C.delta ^ 2 := pow_pos (abs_pos.2 C.delta_ne_zero) 2 |>.trans_eq (sq_abs _)
  have h1 := nsq_nonneg (C.comb 1 0)
  have h2 := nsq_nonneg (C.comb 0 1)
  have h0 := nsq_nonneg (C.comb a b)
  constructor
  · rw [le_div_iff₀ hΔ]
    nlinarith [C.sq_mul_delta_sq_le_left a b]
  · rw [le_div_iff₀ hΔ]
    nlinarith [C.sq_mul_delta_sq_le_right a b]

theorem int_mem_Icc_of_sq_le {a : ℤ} {K : ℕ} (h : (a : ℝ) ^ 2 ≤ K) :
    a ∈ Set.Icc (-(K : ℤ)) K := by
  have h' : a ^ 2 ≤ K := by exact_mod_cast h
  have h1 := Int.le_self_sq a
  have h2 := Int.le_self_sq (-a)
  rw [neg_sq] at h2
  exact ⟨by omega, by omega⟩

theorem two_mul_abs_le {x y : ℝ} (h1 : 2 * x ≤ y) (h2 : -(2 * x) ≤ y) : 2 * |x| ≤ y := by
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

/-- **A reduced basis exists**: a pair `u, v` of combinations of the generators with
`ω(u, v) = ±Δ` and `2 |⟨u, v⟩| ≤ min(|u|², |v|²)`. -/
theorem exists_reduced : ∃ z : ℤ × ℤ × ℤ × ℤ, (cdet z = 1 ∨ cdet z = -1) ∧
    2 * |ip (C.comb z.1 z.2.1) (C.comb z.2.2.1 z.2.2.2)| ≤ nsq (C.comb z.1 z.2.1) ∧
    2 * |ip (C.comb z.1 z.2.1) (C.comb z.2.2.1 z.2.2.2)| ≤ nsq (C.comb z.2.2.1 z.2.2.2) := by
  set F0 := C.obj (1, 0, 0, 1)
  set T : Set (ℤ × ℤ × ℤ × ℤ) := {z | (cdet z = 1 ∨ cdet z = -1) ∧ C.obj z ≤ F0}
  set K : ℕ := ⌈F0 * (nsq (C.comb 1 0) + nsq (C.comb 0 1)) / C.delta ^ 2⌉₊
  have hbox : T ⊆ Set.Icc (-(K : ℤ)) K ×ˢ Set.Icc (-(K : ℤ)) K ×ˢ Set.Icc (-(K : ℤ)) K ×ˢ
      Set.Icc (-(K : ℤ)) K := by
    rintro ⟨a, b, c, e⟩ ⟨-, hF⟩
    simp only [obj] at hF
    have hu := C.abs_coeff_le F0 (a := a) (b := b)
      (by linarith [nsq_nonneg (C.comb c e)])
    have hv := C.abs_coeff_le F0 (a := c) (b := e)
      (by linarith [nsq_nonneg (C.comb a b)])
    have hK := Nat.le_ceil (F0 * (nsq (C.comb 1 0) + nsq (C.comb 0 1)) / C.delta ^ 2)
    exact ⟨int_mem_Icc_of_sq_le (hu.1.trans hK), int_mem_Icc_of_sq_le (hu.2.trans hK),
      int_mem_Icc_of_sq_le (hv.1.trans hK), int_mem_Icc_of_sq_le (hv.2.trans hK)⟩
  have hfin : T.Finite := ((Set.finite_Icc _ _).prod ((Set.finite_Icc _ _).prod
    ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)))).subset hbox
  obtain ⟨z, hzT, hmin⟩ := Set.exists_min_image T C.obj hfin
    ⟨(1, 0, 0, 1), Or.inl (by simp [cdet]), le_rfl⟩
  have hmin' : ∀ z', cdet z' = cdet z → C.obj z ≤ C.obj z' := by
    intro z' hz'
    by_cases h : C.obj z' ≤ F0
    · exact hmin z' ⟨hz' ▸ hzT.1, h⟩
    · exact (hzT.2.trans (le_of_not_ge h))
  obtain ⟨a, b, c, e⟩ := z
  refine ⟨(a, b, c, e), hzT.1, ?_, ?_⟩ <;> simp only at hmin' ⊢
  · -- moves `v ↦ v ± u` would shorten `v`
    have h1 := hmin' (a, b, c - a, e - b) (by simp [cdet]; ring)
    have h2 := hmin' (a, b, c + a, e + b) (by simp [cdet]; ring)
    simp only [obj, nsq, comb_apply] at h1 h2
    push_cast at h1 h2
    apply two_mul_abs_le <;> simp only [nsq, ip, comb_apply] <;> nlinarith [h1, h2]
  · -- moves `u ↦ u ± v` would shorten `u`
    have h1 := hmin' (a - c, b - e, c, e) (by simp [cdet]; ring)
    have h2 := hmin' (a + c, b + e, c, e) (by simp [cdet]; ring)
    simp only [obj, nsq, comb_apply] at h1 h2
    push_cast at h1 h2
    apply two_mul_abs_le <;> simp only [nsq, ip, comb_apply] <;> nlinarith [h1, h2]

/-- In a reduced basis, `(3/4) |u|² |v|² ≤ Δ²`. -/
theorem nsq_mul_nsq_le {u v : Symp Unit ℝ} (hform : Symp.form u v ^ 2 = C.delta ^ 2)
    (hu : 2 * |ip u v| ≤ nsq u) (hv : 2 * |ip u v| ≤ nsq v) :
    3 * (nsq u * nsq v) ≤ 4 * C.delta ^ 2 := by
  have h := form_sq_add_ip_sq u v
  have hip : 4 * ip u v ^ 2 ≤ nsq u * nsq v := by
    have := mul_le_mul hu hv (by positivity) (nsq_nonneg u)
    nlinarith [sq_abs (ip u v)]
  nlinarith

/-! ### Short logical vectors -/

/-- A basis vector divided by `Δ` is a nontrivial logical vector, once `d ≥ 2`. -/
theorem isLogical_smul_comb (hC : 2 ≤ C.numLevels) {a b c e : ℤ}
    (hdet : a * e - b * c = 1 ∨ a * e - b * c = -1) :
    C.IsLogical (C.delta⁻¹ • C.comb a b) := by
  have hΔ := C.delta_ne_zero
  refine ⟨?_, fun hL => ?_⟩
  · rw [Code.carrier, Lattice.mem_symplecticDual_carrier]
    rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
    · refine ⟨b, ?_⟩
      change Symp.form (C.gen (Sum.inl ())) _ = _
      rw [form_eq_coord]
      have hd : C.delta = _ := form_eq_coord _ _
      simp only [Pi.smul_apply, smul_eq_mul, comb_apply]
      field_simp
      rw [hd]; ring
    · refine ⟨-a, ?_⟩
      change Symp.form (C.gen (Sum.inr ())) _ = _
      rw [form_eq_coord]
      have hd : C.delta = _ := form_eq_coord _ _
      simp only [Pi.smul_apply, smul_eq_mul, comb_apply]
      field_simp
      rw [hd]; push_cast; ring
  · -- the form with the partner `c g₁ + e g₂` is `±1`, but it lies in `A₁₂ ℤ` on the lattice
    obtain ⟨k, hk⟩ := C.exists_form_eq_mul_of_dvd (C.gramInt (Sum.inl ()) (Sum.inr ()))
      (fun i j => by
        rw [gramInt_eq_smul_J]
        rcases i with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rcases j with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;>
          simp [J, Matrix.smul_apply]) hL (C.comb_mem c e)
    have hval : Symp.form (C.delta⁻¹ • C.comb a b) (C.comb c e) = ((a * e - b * c : ℤ) : ℝ) := by
      rw [map_smul, LinearMap.smul_apply, form_comb, smul_eq_mul]
      push_cast
      field_simp
    rw [hval, ← delta_eq] at hk
    rw [delta_eq] at hk
    have hk' : a * e - b * c = C.gramInt (Sum.inl ()) (Sum.inr ()) * k := by exact_mod_cast hk
    have hdvd : (C.gramInt (Sum.inl ()) (Sum.inr ())).natAbs ∣ 1 := by
      have : C.gramInt (Sum.inl ()) (Sum.inr ()) ∣ 1 ∨ C.gramInt (Sum.inl ()) (Sum.inr ()) ∣ -1 :=
        hdet.imp (fun h => ⟨k, by linarith⟩) (fun h => ⟨k, by linarith⟩)
      rcases this with h | h
      · exact Int.natAbs_dvd_natAbs.2 h
      · simpa using Int.natAbs_dvd_natAbs.2 h
    have hanti := congrFun (congrFun C.gramInt_transpose (Sum.inl ())) (Sum.inr ())
    simp only [transpose_apply, Matrix.neg_apply] at hanti
    have hlev := C.numLevels_eq_natAbs
    rw [hanti, Int.natAbs_neg] at hlev
    rw [← hlev] at hdvd
    have := Nat.le_of_dvd one_pos hdvd
    omega

theorem pnorm_sq_smul_comb (a b : ℤ) :
    pnorm (C.delta⁻¹ • C.comb a b) ^ 2 = nsq (C.comb a b) / C.delta ^ 2 := by
  rw [pnorm_sq_eq_nsq, nsq, nsq]
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

/-- **Short logical vectors.** A single-mode GKP code with `d ≥ 2` levels has a nontrivial
logical vector of squared length at most `2 / (√3 d)`. -/
theorem exists_isLogical_pnorm_sq_le (hC : 2 ≤ C.numLevels) :
    ∃ y, C.IsLogical y ∧ pnorm y ^ 2 ≤ 2 / (Real.sqrt 3 * C.numLevels) := by
  obtain ⟨⟨a, b, c, e⟩, hdet, hu, hv⟩ := C.exists_reduced
  simp only at hu hv
  have hform : Symp.form (C.comb a b) (C.comb c e) ^ 2 = C.delta ^ 2 := by
    rw [form_comb]
    rcases hdet with h | h <;> simp only [cdet] at h <;>
      [rw [show (a : ℝ) * e - b * c = 1 by exact_mod_cast h]; rw [show (a : ℝ) * e - b * c = -1
        by exact_mod_cast h]] <;> ring
  have key := C.nsq_mul_nsq_le hform hu hv
  have hΔ : C.delta ^ 2 = (C.numLevels : ℝ) ^ 2 := by rw [← C.abs_delta, sq_abs]
  have hd : (0 : ℝ) < C.numLevels := by exact_mod_cast (show 0 < C.numLevels by omega)
  have hs := sqrt_three_pos
  have hs2 := sq_sqrt_three
  -- the shorter basis vector, divided by `Δ`
  have hbound : ∀ w : Symp Unit ℝ, nsq w ^ 2 ≤ nsq (C.comb a b) * nsq (C.comb c e) →
      nsq w / C.delta ^ 2 ≤ 2 / (Real.sqrt 3 * C.numLevels) := by
    intro w hw
    rw [hΔ, div_le_div_iff₀ (by positivity) (by positivity)]
    have hw0 := nsq_nonneg w
    -- `3 nsq(w)² ≤ 4 d²`, so `√3 nsq(w) ≤ 2 d`
    have h3 : 3 * nsq w ^ 2 ≤ 4 * (C.numLevels : ℝ) ^ 2 := by nlinarith
    have h4 : Real.sqrt 3 * nsq w ≤ 2 * C.numLevels := by
      nlinarith [sq_nonneg (Real.sqrt 3 * nsq w - 2 * C.numLevels),
        sq_nonneg (Real.sqrt 3 * nsq w + 2 * C.numLevels)]
    nlinarith
  rcases le_total (nsq (C.comb a b)) (nsq (C.comb c e)) with h | h
  · refine ⟨C.delta⁻¹ • C.comb a b, C.isLogical_smul_comb hC hdet, ?_⟩
    rw [pnorm_sq_smul_comb]
    exact hbound _ (by rw [sq]; exact mul_le_mul_of_nonneg_left h (nsq_nonneg _))
  · have hdet' : c * b - e * a = 1 ∨ c * b - e * a = -1 := by
      simp only [cdet] at hdet
      rcases hdet with h | h
      · right; linarith
      · left; linarith
    refine ⟨C.delta⁻¹ • C.comb c e, C.isLogical_smul_comb hC hdet', ?_⟩
    rw [pnorm_sq_smul_comb]
    refine hbound _ ?_
    rw [sq, mul_comm (nsq (C.comb a b))]
    exact mul_le_mul_of_nonneg_left h (nsq_nonneg _)

/-- **Distance bound for single-mode GKP codes**: a code on one mode with `d ≥ 2` levels has
distance at most `√(2 / (√3 d))`. -/
theorem le_of_distGE (hC : 2 ≤ C.numLevels) {δ : ℝ} (h : C.DistGE δ) :
    δ ≤ Real.sqrt (2 / (Real.sqrt 3 * C.numLevels)) := by
  obtain ⟨y, ⟨hy, hyL⟩, hlen⟩ := C.exists_isLogical_pnorm_sq_le hC
  exact (h y hy hyL).trans (Real.le_sqrt_of_sq_le hlen)

/-- **The hexagonal code is optimal**: every single-mode GKP qubit code has distance at most
`3^{-1/4}`, the distance of the hexagonal code (`GKP.hexCode_distGE`). -/
theorem le_of_distGE_of_numLevels_eq_two (hC : C.numLevels = 2) {δ : ℝ} (h : C.DistGE δ) :
    δ ≤ (Real.sqrt (Real.sqrt 3))⁻¹ := by
  have := C.le_of_distGE hC.ge h
  rwa [hC, show (2 : ℝ) / (Real.sqrt 3 * ((2 : ℕ) : ℝ)) = (Real.sqrt 3)⁻¹ by
    push_cast; field_simp, Real.sqrt_inv] at this

end Code

/-- **The hexagonal code has the largest distance among single-mode GKP qubit codes**: it has
distance `3^{-1/4}`, and no single-mode qubit code has distance larger than that. -/
theorem hexCode_distGE_optimal :
    hexCode.numLevels = 2 ∧ hexCode.DistGE (Real.sqrt (Real.sqrt 3))⁻¹ ∧
      ∀ C : Code Unit, C.numLevels = 2 → ∀ δ : ℝ, C.DistGE δ → δ ≤ (Real.sqrt (Real.sqrt 3))⁻¹ :=
  ⟨hexCode_numLevels, hexCode_distGE,
    fun C hC _ h => C.le_of_distGE_of_numLevels_eq_two hC h⟩

end GKP
