/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.GaussianMemory

/-!
# A Gaussian field with power-law correlations

* `integral_field_mul`: the correlation function of the field of `GaussianMemory.lean`.
* `ballWeights`: the field of every scale is an average over a ball in space-time.
* `ball_covariance_ge`: **the correlations of this field decay not faster than the power `r^(-2δ)`**
  of the distance `r` in space and time, up to the size of the system.

So `gaussian_memory` holds for a field that violates the criterion `D + z < 2δ` of H. K. Ng and
J. Preskill, arXiv:0810.4953, and E. Novais, E. Mucciolo and H. Baranger, arXiv:0710.1624, if
`2δ ≤ 3`: here `D = 2`, and space and time have the same scaling, `z = 1`.
-/

open Finset MeasureTheory ProbabilityTheory

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Slot)

variable {L T J : ℕ} [NeZero L]

/-! ### The correlation function -/

theorem memLp_var (c : Fin J × (Fin T × Slot L)) :
    MemLp (fun x : Var L T J → ℝ => x (.inr c)) 2 (fieldLaw L T J) := by
  have hp : MeasurePreserving (fun x : Var L T J → ℝ => x (.inr c)) (fieldLaw L T J)
      (gaussianReal 0 1) := measurePreserving_eval varLaw (.inr c)
  exact (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving hp

/-- The Gaussian variables are orthonormal. -/
theorem integral_var_mul (c c' : Fin J × (Fin T × Slot L)) :
    ∫ x : Var L T J → ℝ, x (.inr c) * x (.inr c') ∂fieldLaw L T J = if c = c' then 1 else 0 := by
  have hp : ∀ c : Fin J × (Fin T × Slot L), MeasurePreserving
      (fun x : Var L T J → ℝ => x (.inr c)) (fieldLaw L T J) (gaussianReal 0 1) := fun c =>
    measurePreserving_eval varLaw (.inr c)
  have hmean : ∀ c : Fin J × (Fin T × Slot L),
      ∫ x : Var L T J → ℝ, x (.inr c) ∂fieldLaw L T J = 0 := fun c => by
    have h := integral_map (μ := fieldLaw L T J) (hp c).measurable.aemeasurable
      (f := fun y : ℝ => y) (by fun_prop)
    rw [(hp c).map_eq, integral_id_gaussianReal] at h
    exact h.symm
  split_ifs with h
  · subst h
    have h1 : Var[fun x : Var L T J → ℝ => x (.inr c); fieldLaw L T J] = 1 := by
      have h2 := variance_id_map (μ := fieldLaw L T J) (hp c).measurable.aemeasurable
      rw [(hp c).map_eq, variance_id_gaussianReal] at h2
      simpa using h2.symm
    rw [variance_eq_sub (memLp_var c), hmean c] at h1
    simpa [pow_two] using h1
  · have hind : iIndepFun (fun (ξ : Var L T J) (x : Var L T J → ℝ) => x ξ) (fieldLaw L T J) :=
      iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
    have h1 := (hind.indepFun (i := .inr c) (j := .inr c')
      (by simpa using h)).integral_fun_mul_eq_mul_integral (hp c).measurable.aestronglyMeasurable
        (hp c').measurable.aestronglyMeasurable
    rw [h1, hmean, zero_mul]

/-- **The correlation function of the field.** -/
theorem integral_field_mul (K : ScaleWeights L T J) (lam δ : ℝ) (l l' : Fin T × Slot L) :
    ∫ x, K.field lam δ l x * K.field lam δ l' x ∂fieldLaw L T J =
      ∑ i : Fin J, (lam * ((128 : ℝ) ^ (-δ)) ^ (i : ℕ)) ^ 2 * ∑ c, K.w i l c * K.w i l' c := by
  classical
  let a : Fin T × Slot L → Fin J × (Fin T × Slot L) → ℝ := fun l c =>
    lam * ((128 : ℝ) ^ (-δ)) ^ (c.1 : ℕ) * K.w c.1 l c.2
  have hf : ∀ l x, K.field lam δ l x = ∑ c, a l c * x (.inr c) := by
    intro l x
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => by
      rw [ScaleWeights.part, mul_sum]
      exact sum_congr rfl fun c _ => by ring
  have hint : ∀ c c' : Fin J × (Fin T × Slot L), Integrable
      (fun x : Var L T J → ℝ => a l c * a l' c' * (x (.inr c) * x (.inr c'))) (fieldLaw L T J) :=
    fun c c' => ((memLp_var c).integrable_mul (memLp_var c')).const_mul _
  calc _ = ∫ x, ∑ c, ∑ c', a l c * a l' c' * (x (.inr c) * x (.inr c')) ∂fieldLaw L T J := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [hf, sum_mul_sum]
        exact sum_congr rfl fun c _ => sum_congr rfl fun c' _ => by ring
    _ = ∑ c, ∑ c', a l c * a l' c' * if c = c' then 1 else 0 := by
        rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun c' _ => hint c c']
        refine sum_congr rfl fun c _ => ?_
        rw [integral_finsetSum _ fun c' _ => hint c c']
        exact sum_congr rfl fun c' _ => by rw [integral_const_mul, integral_var_mul]
    _ = ∑ c, a l c * a l' c := sum_congr rfl fun c _ => by simp
    _ = _ := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun c _ => by ring

/-! ### Averages over balls -/

/-- The bound for the number of locations in a ball. -/
def ballCard (ρ : ℕ) : ℕ := 256 * (ρ + 1) ^ 3

theorem card_ball_le (l : Fin T × Slot L) (ρ : ℕ)
    [DecidablePred fun c : Fin T × Slot L => Nr₂ ρ (placeOf l) (placeOf c)] :
    #{c : Fin T × Slot L | Nr₂ ρ (placeOf l) (placeOf c)} ≤ ballCard ρ :=
  (card_le_card fun _ hc => mem_filter.2 ⟨mem_univ _, ptDist_le (mem_filter.1 hc).2⟩).trans
    (card_locDist_le l ρ)

/-- A ball that is smaller than the system has at least `(n + 1)³` locations. -/
theorem le_card_ball (l : Fin T × Slot L) {n : ℕ} (hT : 2 * n + 1 ≤ T) (hL : n < L)
    [DecidablePred fun c : Fin T × Slot L => Nr₂ n (placeOf l) (placeOf c)] :
    (n + 1) ^ 3 ≤ #{c : Fin T × Slot L | Nr₂ n (placeOf l) (placeOf c)} := by
  classical
  -- the times go up in the first half and down in the second half
  let t : ℕ → ℕ := fun a => if (l.1 : ℕ) + n < T then l.1 + a else l.1 - a
  have ht : ∀ a ≤ n, t a < T ∧ t a ≤ l.1 + n ∧ (l.1 : ℕ) ≤ t a + n := fun a ha => by
    have := l.1.isLt
    simp only [t]; split_ifs <;> omega
  have hT0 : 0 < T := by omega
  let φ : ℕ × ℕ × ℕ → Fin T × Slot L := fun p =>
    (⟨t p.1 % T, Nat.mod_lt _ hT0⟩, .prep (.inl (.inr (faceAt
      ![siteAt l.2.anchor 0 + (p.2.1 : ZMod L), siteAt l.2.anchor 1 + (p.2.2 : ZMod L)]))))
  have hplace : ∀ p, placeOf (φ p) = (t p.1 % T, siteAt l.2.anchor 0 + (p.2.1 : ZMod L),
      siteAt l.2.anchor 1 + (p.2.2 : ZMod L)) := fun p => by
    have h : siteAt (.inl (.inr (faceAt ![siteAt l.2.anchor 0 + (p.2.1 : ZMod L),
        siteAt l.2.anchor 1 + (p.2.2 : ZMod L)])) : Toric.Extraction.Wire L) = _ :=
      faceAt.symm_apply_apply _
    change ((t p.1 % T, _, _) : Pt₂ L) = _
    exact Prod.ext rfl (Prod.ext (congrFun h 0) (congrFun h 1))
  calc (n + 1) ^ 3 = #(range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1)) := by
        rw [card_product, card_product, card_range]; ring
    _ ≤ _ := by
        refine card_le_card_of_injOn φ (fun p hp => ?_) fun p hp p' hp' h => ?_
        · simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at hp
          obtain ⟨h1, h2, h3⟩ := ht p.1 (by omega)
          refine mem_filter.2 ⟨mem_univ _, ?_⟩
          rw [hplace, Nat.mod_eq_of_lt h1]
          exact ⟨h3, h2, ⟨p.2.1, by rw [Nat.abs_cast]; exact_mod_cast by omega, by push_cast; rfl⟩,
            p.2.2, by rw [Nat.abs_cast]; exact_mod_cast by omega, by push_cast; rfl⟩
        · simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at hp hp'
          have h1 := congrArg placeOf h
          rw [hplace, hplace, Nat.mod_eq_of_lt (ht p.1 (by omega)).1,
            Nat.mod_eq_of_lt (ht p'.1 (by omega)).1] at h1
          obtain ⟨h2, h3⟩ := Prod.mk.inj h1
          obtain ⟨h3, h4⟩ := Prod.mk.inj h3
          have h3 := add_left_cancel h3
          have h4 := add_left_cancel h4
          rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at h3 h4
          have := l.1.isLt
          refine Prod.ext ?_ (Prod.ext h3 h4)
          simp only [t] at h2
          split_ifs at h2 <;> omega

open Classical in
/-- **The field of every scale is an average over a ball.** -/
noncomputable def ballWeights (L T J : ℕ) [NeZero L] : ScaleWeights L T J where
  w i l c :=
    if Nr₂ (causeRange i) (placeOf l) (placeOf c) then (√(ballCard (causeRange i)))⁻¹ else 0
  sum_sq_le i l := by
    have h0 : (0 : ℝ) < ballCard (causeRange i) := by unfold ballCard; positivity
    have h1 : ∀ c : Fin T × Slot L, (if Nr₂ (causeRange i) (placeOf l) (placeOf c) then
        (√(ballCard (causeRange i)))⁻¹ else 0) ^ 2 =
        if Nr₂ (causeRange i) (placeOf l) (placeOf c) then (ballCard (causeRange i) : ℝ)⁻¹
          else 0 := fun c => by
      split_ifs
      · rw [inv_pow, Real.sq_sqrt h0.le]
      · norm_num
    simp only [h1]
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_one h0]
    exact_mod_cast card_ball_le l _
  range i l c h := by
    by_contra hno
    exact h (ite_eq_right hno)

/-- **The correlations decay not faster than the power `r^(-2δ)`.** For two locations at a distance
of at most `d` in space and time, and a system with more than `1024 (d + 1)` sites, rounds, and
`128^J > 1024 (d + 1)`. -/
theorem ball_covariance_ge {lam δ : ℝ} (hδ : 0 < δ) {l l' : Fin T × Slot L} {d : ℕ}
    (hd : Nr₂ d (placeOf l) (placeOf l')) (hT : 1024 * (d + 1) ≤ T) (hL : 1024 * (d + 1) ≤ L)
    (hJ : 1024 * (d + 1) < 128 ^ J) :
    lam ^ 2 / 2048 * (1024 * ((d : ℝ) + 1)) ^ (-(2 * δ)) ≤
      ∫ x, (ballWeights L T J).field lam δ l x * (ballWeights L T J).field lam δ l' x
        ∂fieldLaw L T J := by
  classical
  -- the scale of the distance
  obtain ⟨i, hi1, hi2⟩ : ∃ i, d ≤ 16 * 128 ^ i ∧ 128 ^ (i + 1) ≤ 1024 * (d + 1) := by
    have hex : ∃ i, d ≤ 16 * 128 ^ i := ⟨d, (Nat.lt_pow_self (by norm_num)).le.trans
      (Nat.le_mul_of_pos_left _ (by norm_num))⟩
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h]; omega
    · have h1 := Nat.find_min hex (Nat.sub_lt h one_pos)
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
      rw [hk] at h1 ⊢
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at h1 ⊢
      have : 128 ^ (k + 1 + 1) = 16384 * 128 ^ k := by ring
      omega
  have hiJ : i + 1 < J := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (hi2.trans_lt hJ)
  set j : Fin J := ⟨i + 1, hiJ⟩
  set n := 16 * 128 ^ i with hn
  have hρ : causeRange (i + 1) = 2 * n := by rw [causeRange, hn]; ring
  have hp : 128 ^ (i + 1) = 8 * n := by rw [hn]; ring
  rw [integral_field_mul]
  have hw0 : ∀ i l c, 0 ≤ (ballWeights L T J).w i l c := fun i l c => by
    simp only [ballWeights]; split_ifs <;> positivity
  refine le_trans ?_ (single_le_sum (fun i _ => mul_nonneg (sq_nonneg _)
    (sum_nonneg fun c _ => mul_nonneg (hw0 _ _ _) (hw0 _ _ _))) (mem_univ j))
  have hoverlap : (1 : ℝ) / 2048 ≤
      ∑ c, (ballWeights L T J).w j l c * (ballWeights L T J).w j l' c := by
    have hb : (0 : ℝ) < ballCard (2 * n) := by unfold ballCard; positivity
    calc (1 : ℝ) / 2048 ≤ ((n + 1) ^ 3 : ℕ) * (ballCard (2 * n) : ℝ)⁻¹ := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ (by norm_num) hb]
          unfold ballCard
          have h1 : (2 * n + 1) ^ 3 ≤ (2 * (n + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          have h2 : 1 * (256 * (2 * n + 1) ^ 3) ≤ (n + 1) ^ 3 * 2048 := by
            rw [mul_pow] at h1; omega
          exact_mod_cast h2
      _ ≤ (#{c : Fin T × Slot L | Nr₂ n (placeOf l) (placeOf c)} : ℝ) * (ballCard (2 * n) : ℝ)⁻¹
        := by
          gcongr
          exact_mod_cast le_card_ball l (by omega) (by omega)
      _ = ∑ c : Fin T × Slot L with Nr₂ n (placeOf l) (placeOf c),
            (ballWeights L T J).w j l c * (ballWeights L T J).w j l' c := by
          rw [← nsmul_eq_mul, ← sum_const]
          refine sum_congr rfl fun c hc => ?_
          have h1 := (mem_filter.1 hc).2
          have h2 : Nr₂ (causeRange (i + 1)) (placeOf l) (placeOf c) := h1.mono (by omega)
          have h3 : Nr₂ (causeRange (i + 1)) (placeOf l') (placeOf c) :=
            (hd.symm.trans h1).mono (by omega)
          simp only [ballWeights, j, h2, h3, ite_true]
          rw [hρ, ← mul_inv, Real.mul_self_sqrt hb.le]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun c _ _ =>
          mul_nonneg (hw0 _ _ _) (hw0 _ _ _)
  have hscale : (1024 * ((d : ℝ) + 1)) ^ (-(2 * δ)) ≤ (((128 : ℝ) ^ (-δ)) ^ (i + 1)) ^ 2 := by
    have h1 : ((128 : ℝ) ^ (i + 1)) ≤ 1024 * ((d : ℝ) + 1) := by exact_mod_cast hi2
    calc _ ≤ ((128 : ℝ) ^ (i + 1)) ^ (-(2 * δ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
      _ = _ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← pow_mul, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]
          congr 1; push_cast; ring
  calc _ = lam ^ 2 * (1024 * ((d : ℝ) + 1)) ^ (-(2 * δ)) * (1 / 2048) := by ring
    _ ≤ lam ^ 2 * (((128 : ℝ) ^ (-δ)) ^ (i + 1)) ^ 2 *
          ∑ c, (ballWeights L T J).w j l c * (ballWeights L T J).w j l' c := by gcongr
    _ = _ := by rw [mul_pow]

end LocalDecoder.Sweep.Circuit
