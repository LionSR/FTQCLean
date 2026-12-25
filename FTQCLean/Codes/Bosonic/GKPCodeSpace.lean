/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.PSeries

/-!
# The code space of a GKP code of one mode

The GKP code with `n` levels in one oscillator has the stabilizer generators `e^(2πi q/α)` and
`e^(-i n p α)`, the translation by `n α` (Gottesman, Kitaev and Preskill,
arXiv:quant-ph/0008040v3, §IV, eq. (21)). Its ideal states are not wave functions. The source
describes them formally by the superpositions `|j̄⟩ = ∑ₛ |q = α (j + n s)⟩` (eq. (27)).

Here a code state is a tempered distribution fixed by both generators. The code space has the
Dirac combs `|0̄⟩, …, |n-1⟩` as a basis, so its dimension is `n`. The logical operators `X̄` and
`Z̄` of eq. (22) act on this basis as the source states.

The proof does not use Fourier series. Let `T` be a code state and `φ` a smooth function with
compact support that vanishes at all points `m α`. Then `φ = (e^(2πi q/α) - 1) h` for a smooth
function `h` with compact support, and so `T φ = 0`. Hence `T φ` depends only on the values
`φ(m α)`. By the translation invariance, `n` numbers determine `T`.

A translation or a multiplication acts on a distribution through the test function: `A T` takes
`φ` to `T (Aᵗ φ)` with the transpose `Aᵗ`. The transpose of the translation by `c` is the
translation by `-c`, and a multiplication is its own transpose. For the definition of the code
space the sign of `n α` does not matter.

## Main definitions

* `GKP.codeSpace`: the code space.
* `GKP.codeWord`: the ideal code word `|j̄⟩`.
* `GKP.codeBasis`: the basis of code words.

## Main statements

* `GKP.finrank_codeSpace`: the code space has dimension `n`.
* `GKP.codeWord_logicalX`, `GKP.codeWord_logicalZ`: the action of the logical operators.

Only codes of one mode with a rectangular lattice are treated.
-/

open Complex SchwartzMap
open scoped ContDiff

namespace GKP

/-- **Hadamard's lemma** in one variable: a smooth function that vanishes at `x₀` is `x - x₀` times
a smooth function. -/
theorem exists_contDiff_eq_sub_smul {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) {x₀ : ℝ} (h0 : f x₀ = 0) :
    ∃ g : ℝ → ℂ, ContDiff ℝ ∞ g ∧ (∀ x, f x = ((x - x₀ : ℝ) : ℂ) * g x) ∧ g x₀ = deriv f x₀ := by
  have hd : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  refine ⟨fun x => ∫ t in (0 : ℝ)..1, deriv f (x₀ + t * (x - x₀)), ?_, fun x => ?_, by simp⟩
  · refine ContDiff.parametric_intervalIntegral (n := ⊤)
      (f := fun p : ℝ × ℝ => deriv f (x₀ + p.2 * (p.1 - x₀))) (hd.comp ?_)
    fun_prop
  · have h1 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t => f (x₀ + t * (x - x₀)))
        (((x - x₀ : ℝ) : ℂ) * deriv f (x₀ + t * (x - x₀))) t := by
      intro t _
      have h2 : HasDerivAt f (deriv f (x₀ + t * (x - x₀))) (x₀ + t * (x - x₀)) :=
        ((contDiff_infty_iff_deriv.1 hf).1 _).hasDerivAt
      have h3 : HasDerivAt (fun t : ℝ => x₀ + t * (x - x₀)) (x - x₀) t := by
        simpa using ((hasDerivAt_id t).mul_const (x - x₀)).const_add x₀
      have h4 := h2.scomp t h3
      rw [Complex.real_smul] at h4
      exact h4
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (Continuous.intervalIntegrable
      (continuous_const.mul (hd.continuous.comp (by fun_prop))) _ _)
    rw [intervalIntegral.integral_const_mul] at h2
    rw [h2]
    simp [h0]

/-- The character `x ↦ e^(2πi c x)`. -/
noncomputable def wave (c x : ℝ) : ℂ := exp (2 * Real.pi * c * x * I)

theorem contDiff_wave (c : ℝ) : ContDiff ℝ ∞ (wave c) := by
  unfold wave
  have : ContDiff ℝ ∞ fun x : ℝ => (x : ℂ) := Complex.ofRealCLM.contDiff
  fun_prop

theorem wave_eq_one_iff (c x : ℝ) : wave c x = 1 ↔ ∃ k : ℤ, c * x = k := by
  rw [wave, Complex.exp_eq_one_iff]
  refine exists_congr fun k => ?_
  rw [show (2 * Real.pi * c * x * I : ℂ) = (c * x : ℂ) * (2 * Real.pi * I) by ring,
    mul_left_inj' Complex.two_pi_I_ne_zero]
  exact_mod_cast Iff.rfl

theorem deriv_wave (c x : ℝ) : deriv (wave c) x = 2 * Real.pi * c * I * wave c x := by
  have h1 : HasDerivAt (fun x : ℝ => (2 * Real.pi * c * I : ℂ) * (x : ℂ))
      ((2 * Real.pi * c * I : ℂ) * 1) x := (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul _
  have h2 := h1.cexp
  have h3 : wave c = fun x : ℝ => exp ((2 * Real.pi * c * I : ℂ) * (x : ℂ)) := by
    funext x; rw [wave]; congr 1; ring
  rw [h3, h2.deriv]
  ring

/-- A smooth function that vanishes where `e^(2πi c x) = 1` is divisible by `e^(2πi c x) - 1`. -/
theorem exists_eq_wave_sub_one_mul {c : ℝ} (hc : c ≠ 0) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (h0 : ∀ x, wave c x = 1 → f x = 0) :
    ∃ h : ℝ → ℂ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ ∀ x, f x = (wave c x - 1) * h x := by
  classical
  set E : ℝ → ℂ := fun x => wave c x - 1 with hE
  have hEs : ContDiff ℝ ∞ E := (contDiff_wave c).sub contDiff_const
  have hEd : ∀ x, deriv E x = 2 * Real.pi * c * I * wave c x := fun x => by
    rw [hE, deriv_sub_const, deriv_wave]
  let h : ℝ → ℂ := fun x => if E x = 0 then deriv f x / deriv E x else f x / E x
  refine ⟨h, contDiff_iff_contDiffAt.2 fun x₀ => ?_, ?_, fun x => ?_⟩
  · by_cases hx : E x₀ = 0
    · obtain ⟨g, hg, hfg, hg0⟩ := exists_contDiff_eq_sub_smul hf (h0 x₀ (sub_eq_zero.1 hx))
      obtain ⟨k, hk, hEk, hk0⟩ := exists_contDiff_eq_sub_smul hEs hx
      have hk1 : k x₀ ≠ 0 := by
        rw [hk0, hEd, sub_eq_zero.1 hx, mul_one]
        have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
        have : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
        simp [*]
      refine (hg.contDiffAt.mul (hk.contDiffAt.inv hk1)).congr_of_eventuallyEq ?_
      filter_upwards [hk.continuous.continuousAt.eventually_ne hk1] with x hkx
      by_cases hxx : x = x₀
      · subst hxx
        change (if E x = 0 then _ else _) = g x * (k x)⁻¹
        rw [ite_eq_left hx, hg0, hk0, div_eq_mul_inv]
      · have hne : ((x - x₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sub_ne_zero.2 hxx)
        have hEx : E x ≠ 0 := by rw [hEk]; exact mul_ne_zero hne hkx
        change (if E x = 0 then _ else _) = g x * (k x)⁻¹
        rw [ite_eq_right hEx, hfg, hEk, mul_div_mul_left _ _ hne, div_eq_mul_inv]
    · refine (hf.contDiffAt.mul (hEs.contDiffAt.inv hx)).congr_of_eventuallyEq ?_
      filter_upwards [hEs.continuous.continuousAt.eventually_ne hx] with x hx'
      exact (ite_eq_right hx').trans (div_eq_mul_inv _ _)
  · refine HasCompactSupport.intro hfc fun x hx => ?_
    have h1 : f x = 0 := image_eq_zero_of_notMem_tsupport hx
    have h2 : deriv f x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_deriv_subset (𝕜 := ℝ) h)
    change (if E x = 0 then _ else _) = _
    rw [h1, h2, zero_div, zero_div, ite_self]
  · change f x = E x * (if E x = 0 then _ else _)
    split_ifs with hx
    · rw [hx, zero_mul, h0 x (sub_eq_zero.1 hx)]
    · rw [mul_div_cancel₀ _ hx]

theorem hasTemperateGrowth_wave (c : ℝ) : (wave c).HasTemperateGrowth := by
  have h : wave c = (fun x : ℝ => exp (x * I)) ∘
      ((2 * Real.pi * c) • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) := by
    funext x
    simp [wave]
  rw [h]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp (ContinuousLinearMap.hasTemperateGrowth _)

theorem wave_add (c x y : ℝ) : wave c (x + y) = wave c x * wave c y := by
  rw [wave, wave, wave, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-! ### The code space -/

/-- The code space of the GKP code with `n` levels in one mode (arXiv:quant-ph/0008040v3, eq. (21)):
the tempered distributions fixed by the two stabilizer generators, the translation by `n α` and the
multiplication by `e^(2πi q/α)`. -/
noncomputable def codeSpace (α : ℝ) (n : ℕ) : Submodule ℂ 𝓢'(ℝ, ℂ) where
  carrier := {T | (∀ φ : 𝓢(ℝ, ℂ), T (φ.compSubConstCLM ℂ (n * α)) = T φ) ∧
    ∀ φ : 𝓢(ℝ, ℂ), T (smulLeftCLM ℂ (wave α⁻¹) φ) = T φ}
  add_mem' := by
    rintro T U ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨fun φ => congrArg₂ (· + ·) (h1 φ) (h3 φ), fun φ => congrArg₂ (· + ·) (h2 φ) (h4 φ)⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  smul_mem' c T := by
    rintro ⟨h1, h2⟩
    exact ⟨fun φ => congrArg (c • ·) (h1 φ), fun φ => congrArg (c • ·) (h2 φ)⟩

variable {α : ℝ} {n : ℕ}

theorem mem_codeSpace {T : 𝓢'(ℝ, ℂ)} : T ∈ codeSpace α n ↔
    (∀ φ : 𝓢(ℝ, ℂ), T (φ.compSubConstCLM ℂ (n * α)) = T φ) ∧
      ∀ φ : 𝓢(ℝ, ℂ), T (smulLeftCLM ℂ (wave α⁻¹) φ) = T φ := Iff.rfl

theorem wave_inv_eq_one_iff (hα : α ≠ 0) {x : ℝ} : wave α⁻¹ x = 1 ↔ ∃ m : ℤ, x = m * α := by
  rw [wave_eq_one_iff]
  refine exists_congr fun k => ?_
  rw [inv_mul_eq_div, div_eq_iff hα]

/-- A code state vanishes on the compactly supported functions that vanish at all points `m α`. -/
theorem apply_eq_zero_of_grid (hα : α ≠ 0) {T : 𝓢'(ℝ, ℂ)} (hT : T ∈ codeSpace α n)
    {φ : 𝓢(ℝ, ℂ)} (hφ : HasCompactSupport φ) (h0 : ∀ m : ℤ, φ (m * α) = 0) : T φ = 0 := by
  obtain ⟨h, hs, hhc, hφh⟩ := exists_eq_wave_sub_one_mul (inv_ne_zero hα) (φ.smooth ⊤) hφ
    fun x hx => by
      obtain ⟨m, rfl⟩ := (wave_inv_eq_one_iff hα).1 hx
      exact h0 m
  have h1 : φ = smulLeftCLM ℂ (wave α⁻¹) (hhc.toSchwartzMap hs) - hhc.toSchwartzMap hs := by
    ext x
    rw [sub_apply, smulLeftCLM_apply_apply (hasTemperateGrowth_wave _), hφh, sub_mul, one_mul]
    rfl
  rw [h1, map_sub, (mem_codeSpace.1 hT).2, sub_self]

/-- A smooth function with compact support that is one at `0` and vanishes at the other points
`m α`. -/
theorem exists_bump (hα : α ≠ 0) : ∃ b : 𝓢(ℝ, ℂ), HasCompactSupport b ∧
    ∀ m : ℤ, b (m * α) = if m = 0 then 1 else 0 := by
  have hr : 0 < |α| := abs_pos.2 hα
  let f : ContDiffBump (0 : ℝ) := ⟨|α| / 2, |α|, half_pos hr, half_lt_self hr⟩
  have hs : ContDiff ℝ ∞ fun x => ((f x : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp f.contDiff
  have hc : HasCompactSupport fun x => ((f x : ℝ) : ℂ) :=
    f.hasCompactSupport.comp_left Complex.ofReal_zero
  refine ⟨hc.toSchwartzMap hs, hc, fun m => ?_⟩
  change ((f (m * α) : ℝ) : ℂ) = _
  split_ifs with hm
  · rw [hm, Int.cast_zero, zero_mul,
      f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le), Complex.ofReal_one]
  · rw [f.zero_of_le_dist, Complex.ofReal_zero]
    rw [dist_zero_right, Real.norm_eq_abs, abs_mul]
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    exact le_mul_of_one_le_left hr.le h1

/-- A function with compact support vanishes at all but finitely many points `m α`. -/
theorem finite_grid (hα : α ≠ 0) {f : ℝ → ℂ} (hf : HasCompactSupport f) :
    {m : ℤ | f (m * α) ≠ 0}.Finite := by
  obtain ⟨R, hR⟩ := hf.isCompact.isBounded.exists_norm_le
  refine (Set.finite_Icc (-⌈R / |α|⌉) ⌈R / |α|⌉).subset fun m hm => ?_
  have h1 := hR _ (subset_tsupport f hm)
  rw [Real.norm_eq_abs, abs_mul, ← le_div_iff₀ (abs_pos.2 hα)] at h1
  have h2 : |m| ≤ ⌈R / |α|⌉ := by exact_mod_cast h1.trans (Int.le_ceil _)
  exact abs_le.1 h2

/-- **A code state is determined by `n` values**: if it vanishes on the bumps at the points `r α`,
`0 ≤ r < n`, it is zero. -/
theorem eq_zero_of_apply_bump (hα : α ≠ 0) (hn : n ≠ 0) {T : 𝓢'(ℝ, ℂ)} (hT : T ∈ codeSpace α n)
    {b : 𝓢(ℝ, ℂ)} (hbc : HasCompactSupport b) (hb : ∀ m : ℤ, b (m * α) = if m = 0 then 1 else 0)
    (h : ∀ r : Fin n, T (b.compSubConstCLM ℂ ((r : ℕ) * α)) = 0) : T = 0 := by
  -- the bumps at all points, by translation
  have h1 : ∀ r : ℤ, T (b.compSubConstCLM ℂ ((r + n : ℤ) * α)) =
      T (b.compSubConstCLM ℂ (r * α)) := by
    intro r
    rw [← (mem_codeSpace.1 hT).1 (b.compSubConstCLM ℂ (r * α)), compSubConstCLM_comp]
    congr 3
    push_cast
    ring
  have hstep : ∀ r k : ℤ, T (b.compSubConstCLM ℂ ((r + n * k : ℤ) * α)) =
      T (b.compSubConstCLM ℂ (r * α)) := by
    intro r k
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [← ih, ← h1 (r + n * k), mul_add, mul_one, add_assoc]
    | pred k ih =>
      rw [← ih, ← h1 (r + n * (-k - 1)), mul_sub, mul_one, add_assoc, sub_add_cancel]
  have hall : ∀ m : ℤ, T (b.compSubConstCLM ℂ (m * α)) = 0 := by
    intro m
    have hn0 : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have h2 := Int.emod_nonneg m hn0.ne'
    have h3 := Int.emod_lt_of_pos m hn0
    have h4 := h ⟨(m % n).toNat, by omega⟩
    have h5 : (((m % n).toNat : ℕ) : ℝ) = ((m % n : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg h2
    rw [← Int.emod_add_mul_ediv m n, hstep, ← h5]
    exact h4
  -- compactly supported functions
  have hcs : ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ → T φ = 0 := by
    intro φ hφ
    have hfin := finite_grid hα hφ
    set F := hfin.toFinset
    set S := ∑ m ∈ F, φ (m * α) • b.compSubConstCLM ℂ (m * α) with hS
    have hSx : ∀ x, S x = ∑ m ∈ F, φ (m * α) * b (x - m * α) := by
      intro x
      rw [hS, sum_apply]
      rfl
    have hSc : HasCompactSupport S := by
      have h2 : (S : ℝ → ℂ) = ∑ m ∈ F, fun x => φ (m * α) * b (x - m * α) := by
        funext x
        rw [hSx, Finset.sum_apply]
      rw [h2]
      refine HasCompactSupport.finset_sum fun m _ => HasCompactSupport.mul_left ?_
      exact hbc.comp_homeomorph (Homeomorph.subRight (m * α))
    have h2 : T (φ - S) = 0 := by
      refine apply_eq_zero_of_grid hα hT (hφ.sub hSc) fun j => ?_
      have h3 : ∀ m : ℤ, φ (m * α) * b (j * α - m * α) = if j = m then φ (m * α) else 0 := by
        intro m
        rw [← sub_mul, ← Int.cast_sub, hb]
        simp only [sub_eq_zero, mul_ite, mul_one, mul_zero]
      rw [sub_apply, hSx]
      simp only [h3, Finset.sum_ite_eq]
      split_ifs with hj
      · exact sub_self _
      · rw [sub_zero]
        by_contra h3
        exact hj (hfin.mem_toFinset.2 h3)
    rw [map_sub, hS, map_sum, sub_eq_zero] at h2
    rw [h2]
    exact Finset.sum_eq_zero fun m _ => by rw [map_smul, hall, smul_zero]
  -- all functions, by density
  refine DFunLike.ext _ _ fun φ => ?_
  have hcl : IsClosed {φ : 𝓢(ℝ, ℂ) | T φ = 0} := isClosed_singleton.preimage T.continuous
  exact hcl.closure_subset_iff.2 (fun φ hφ => hcs φ hφ) (dense_hasCompactSupport φ)

/-! ### The ideal code words -/

/-- The bound `(1 + |x|)² |φ(x)| ≤ C`, with a continuous seminorm. -/
theorem norm_apply_le (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    ‖φ x‖ ≤ 4 * (Finset.Iic (2, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) φ * (1 / (1 + |x|) ^ 2) := by
  have h := one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (2, 0)) le_rfl le_rfl φ x
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  rw [mul_one_div, le_div_iff₀ (by positivity), mul_comm]
  refine h.trans (le_of_eq ?_)
  norm_num
  rfl

theorem summable_grid {p : ℝ} (hp : p ≠ 0) (a : ℝ) :
    Summable fun k : ℤ => 1 / (1 + |a + k * p|) ^ 2 := by
  have hp0 : 0 < |p| := abs_pos.2 hp
  set K : ℝ := 1 + (1 + |a|) / |p| with hK
  have hK0 : 0 < K := by positivity
  have h1 := (Real.summable_one_div_int_add_rpow (1 / 2) 2).2 one_lt_two
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (h1.mul_left (K ^ 2))
  have h2 : |(k : ℝ)| * |p| ≤ |a + k * p| + |a| := by
    rw [← abs_mul]
    calc |(k : ℝ) * p| = |(a + k * p) - a| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  have h3 : |(k : ℝ) + 1 / 2| ≤ K * (1 + |a + k * p|) := by
    have h4 : |(k : ℝ)| ≤ (|a + k * p| + |a|) / |p| := (le_div_iff₀ hp0).2 h2
    have h5 : (|a + k * p| + |a|) / |p| ≤ (1 + |a|) / |p| * (1 + |a + k * p|) := by
      rw [div_mul_eq_mul_div]
      gcongr
      nlinarith [abs_nonneg (a + k * p), abs_nonneg a,
        mul_nonneg (abs_nonneg a) (abs_nonneg (a + k * p))]
    have h6 : |(k : ℝ) + 1 / 2| ≤ |(k : ℝ)| + |1 / 2| := abs_add_le _ _
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h6
    rw [hK, add_mul, one_mul]
    linarith [abs_nonneg (a + k * p)]
  have h7 : 0 < |(k : ℝ) + 1 / 2| := by
    refine abs_pos.2 fun h => ?_
    have h8 : (2 * k + 1 : ℤ) = 0 := by
      have : (2 * k + 1 : ℝ) = 0 := by linarith
      exact_mod_cast this
    omega
  rw [Real.rpow_two, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    ← mul_pow]
  exact pow_le_pow_left₀ h7.le h3 2

theorem summable_comb {p : ℝ} (hp : p ≠ 0) (a : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    Summable fun k : ℤ => φ (a + k * p) :=
  Summable.of_norm_bounded ((summable_grid hp a).mul_left _) fun _ => norm_apply_le φ _

/-- The Dirac comb `∑ₖ δ(q - a - k p)`. -/
noncomputable def comb (a p : ℝ) (hp : p ≠ 0) : 𝓢'(ℝ, ℂ) :=
  (mkCLMtoNormedSpace (σ := RingHom.id ℂ) (fun φ : 𝓢(ℝ, ℂ) => ∑' k : ℤ, φ (a + k * p))
    (fun φ ψ => (summable_comb hp a φ).tsum_add (summable_comb hp a ψ))
    (fun c φ => tsum_mul_left)
    ⟨Finset.Iic (2, 0), 4 * ∑' k : ℤ, 1 / (1 + |a + k * p|) ^ 2, by positivity, fun φ => by
      refine (tsum_of_norm_bounded ((summable_grid hp a).mul_left _).hasSum
        fun _ => norm_apply_le φ _).trans (le_of_eq ?_)
      rw [tsum_mul_left]
      ring⟩).toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(ℝ, ℂ) ℂ

theorem comb_apply {a p : ℝ} (hp : p ≠ 0) (φ : 𝓢(ℝ, ℂ)) :
    comb a p hp φ = ∑' k : ℤ, φ (a + k * p) := rfl

theorem comb_add_period {a p : ℝ} (hp : p ≠ 0) : comb (a + p) p hp = comb a p hp := by
  refine DFunLike.ext _ _ fun φ => ?_
  rw [comb_apply, comb_apply, ← (Equiv.addRight (1 : ℤ)).tsum_eq fun k : ℤ => φ (a + k * p)]
  refine tsum_congr fun k => congrArg φ ?_
  rw [Equiv.coe_addRight]
  push_cast
  ring

theorem comb_compSubConst {a p : ℝ} (hp : p ≠ 0) (c : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    comb a p hp (φ.compSubConstCLM ℂ c) = comb (a - c) p hp φ :=
  tsum_congr fun k => congrArg φ (by ring)

theorem comb_smul_wave {a p c : ℝ} (hp : p ≠ 0) (hc : wave c p = 1) (φ : 𝓢(ℝ, ℂ)) :
    comb a p hp (smulLeftCLM ℂ (wave c) φ) = wave c a * comb a p hp φ := by
  rw [comb_apply, comb_apply, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have h : wave c (k * p) = 1 := by
    obtain ⟨m, hm⟩ := (wave_eq_one_iff c p).1 hc
    exact (wave_eq_one_iff c _).2 ⟨k * m, by push_cast; rw [← hm]; ring⟩
  rw [smulLeftCLM_apply_apply (hasTemperateGrowth_wave c), wave_add, h, mul_one, smul_eq_mul]

variable (hα : α ≠ 0) (hn : n ≠ 0)

include hα hn in
theorem period_ne_zero : (n : ℝ) * α ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 hn) hα

/-- The ideal code word `|j̄⟩ = ∑ₛ |q = α (j + n s)⟩` (arXiv:quant-ph/0008040v3, §IV). -/
noncomputable def codeWord (j : ℤ) : 𝓢'(ℝ, ℂ) := comb (j * α) (n * α) (period_ne_zero hα hn)

theorem codeWord_mem (j : ℤ) : codeWord hα hn j ∈ codeSpace α n := by
  refine mem_codeSpace.2 ⟨fun φ => ?_, fun φ => ?_⟩
  · rw [codeWord, comb_compSubConst, ← comb_add_period, sub_add_cancel]
  · rw [codeWord, comb_smul_wave _ ((wave_inv_eq_one_iff hα).2 ⟨n, by rw [Int.cast_natCast]⟩),
      (wave_inv_eq_one_iff hα).2 ⟨j, rfl⟩, one_mul]

/-- The code words depend on `j` modulo `n` only. -/
theorem codeWord_add_levels (j : ℤ) : codeWord hα hn (j + n) = codeWord hα hn j := by
  rw [codeWord, codeWord, ← comb_add_period (a := j * α)]
  congr 1
  push_cast
  ring

/-- **The logical operator `X̄`**, the translation by `α`, takes `|j̄⟩` to the code word of `j + 1`
(eq. (22)). The translation of a distribution by `α` is the translation of test functions
by `-α`. -/
theorem codeWord_logicalX (j : ℤ) (φ : 𝓢(ℝ, ℂ)) :
    codeWord hα hn j (φ.compSubConstCLM ℂ (-α)) = codeWord hα hn (j + 1) φ := by
  rw [codeWord, codeWord, comb_compSubConst]
  congr 2
  push_cast
  ring

/-- **The logical operator `Z̄`**, the multiplication by `e^(2πi q/(n α))`, multiplies `|j̄⟩` by
`e^(2πi j/n)` (eq. (22)). -/
theorem codeWord_logicalZ (j : ℤ) (φ : 𝓢(ℝ, ℂ)) :
    codeWord hα hn j (smulLeftCLM ℂ (wave (n * α)⁻¹) φ) =
      wave (n : ℝ)⁻¹ j * codeWord hα hn j φ := by
  have h : wave (n * α)⁻¹ (j * α) = wave (n : ℝ)⁻¹ j := by
    rw [wave, wave]
    congr 1
    have : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα
    push_cast
    field_simp
  rw [codeWord, comb_smul_wave _ ((wave_inv_eq_one_iff (period_ne_zero hα hn)).2 ⟨1, by simp⟩), h]

theorem codeWord_bump {b : 𝓢(ℝ, ℂ)} (hb : ∀ m : ℤ, b (m * α) = if m = 0 then 1 else 0)
    (j r : Fin n) :
    codeWord hα hn (j : ℕ) (b.compSubConstCLM ℂ ((r : ℕ) * α)) = if j = r then 1 else 0 := by
  have h1 : ∀ k : ℤ, b.compSubConstCLM ℂ ((r : ℕ) * α) (((j : ℕ) : ℤ) * α + k * (n * α)) =
      if ((j : ℕ) : ℤ) + k * n - (r : ℕ) = 0 then 1 else 0 := by
    intro k
    rw [compSubConstCLM_apply, ← hb]
    congr 1
    push_cast
    ring
  rw [codeWord, comb_apply, tsum_eq_single 0]
  · rw [h1]
    refine if_congr ?_ rfl rfl
    rw [Fin.ext_iff]
    omega
  · intro k hk
    rw [h1, ite_eq_right]
    intro h2
    have h3 : k * n = (r : ℕ) - ((j : ℕ) : ℤ) := by linarith
    have h4 : |k * n| < n := by rw [h3, abs_lt]; constructor <;> omega
    rw [abs_mul, Nat.abs_cast] at h4
    nlinarith [Int.one_le_abs hk]

theorem sum_codeWord_bump {b : 𝓢(ℝ, ℂ)} (hb : ∀ m : ℤ, b (m * α) = if m = 0 then 1 else 0)
    (g : Fin n → ℂ) (r : Fin n) :
    (∑ j, g j • codeWord hα hn (j : ℕ)) (b.compSubConstCLM ℂ ((r : ℕ) * α)) = g r := by
  have h1 : (∑ j, g j • codeWord hα hn (j : ℕ)) (b.compSubConstCLM ℂ ((r : ℕ) * α)) =
      ∑ j, g j * codeWord hα hn (j : ℕ) (b.compSubConstCLM ℂ ((r : ℕ) * α)) := by
    rw [sum_apply]
    rfl
  rw [h1]
  simp [codeWord_bump hα hn hb]

/-- **The code space has dimension `n`**: every code state is a unique linear combination of the
ideal code words `|0̄⟩, …, |n-1⟩`. -/
noncomputable def codeBasis : Module.Basis (Fin n) ℂ (codeSpace α n) :=
  Module.Basis.mk (v := fun j : Fin n => ⟨codeWord hα hn (j : ℕ), codeWord_mem hα hn _⟩)
    (by
      obtain ⟨b, -, hb⟩ := exists_bump hα
      refine Fintype.linearIndependent_iff.2 fun g hg r => ?_
      have h1 := sum_codeWord_bump hα hn hb g r
      have h2 := congrArg (codeSpace α n).subtype hg
      rw [map_sum, map_zero] at h2
      simp only [map_smul, Submodule.subtype_apply] at h2
      rw [← h1, h2]
      rfl)
    (by
      obtain ⟨b, hbc, hb⟩ := exists_bump hα
      rintro T -
      set g : Fin n → ℂ := fun r => (T : 𝓢'(ℝ, ℂ)) (b.compSubConstCLM ℂ ((r : ℕ) * α)) with hg
      set U := ∑ j, g j • codeWord hα hn (j : ℕ) with hU
      have hUm : U ∈ codeSpace α n := Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (codeWord_mem hα hn _)
      have h1 : (T : 𝓢'(ℝ, ℂ)) - U = 0 := by
        refine eq_zero_of_apply_bump hα hn (Submodule.sub_mem _ T.property hUm) hbc hb fun r => ?_
        have h2 := sum_codeWord_bump hα hn hb g r
        rw [← hU] at h2
        exact sub_eq_zero.2 h2.symm
      have h3 : T = ∑ j, g j •
          (⟨codeWord hα hn (j : ℕ), codeWord_mem hα hn _⟩ : codeSpace α n) := by
        refine Subtype.ext ((sub_eq_zero.1 h1).trans ?_)
        rw [hU, ← Submodule.subtype_apply, map_sum]
        rfl
      rw [h3]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

theorem coe_codeBasis (j : Fin n) :
    (codeBasis hα hn j : 𝓢'(ℝ, ℂ)) = codeWord hα hn (j : ℕ) := by
  rw [codeBasis, Module.Basis.mk_apply]

include hα hn in
theorem finrank_codeSpace : Module.finrank ℂ (codeSpace α n) = n := by
  rw [Module.finrank_eq_card_basis (codeBasis hα hn), Fintype.card_fin]

end GKP
