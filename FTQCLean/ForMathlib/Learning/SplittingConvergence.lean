/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.FejerConvergence
import FTQCLean.ForMathlib.Learning.DouglasRachford
import FTQCLean.ForMathlib.Learning.AlternatingProjections
import FTQCLean.ForMathlib.Learning.Extragradient

/-!
# Convergence of splitting methods in finite dimension

Combining the Fejér estimates of the individual methods with `Fejer.tendsto_of_fejer`:

* `Splitting.fne_tendsto`: iterates of a firmly nonexpansive map with a fixed point converge
  to a fixed point. In particular (`Splitting.prox_point_tendsto`) the **proximal point method**
  converges to a zero of the monotone operator.
* `Splitting.dr_tendsto` (**Lions–Mercier**): the Douglas–Rachford iterates `z_k` converge to a
  fixed point `z*`, and the shadow sequence `J_B z_k` converges to `J_B z*`, a zero of `A + B`.
* `Splitting.altProj_tendsto`: alternating projections between two sets with a common point
  converge to a point of `A ∩ B`.
* `Splitting.eg_tendsto`: for a monotone `L`-Lipschitz operator and step `η` with `ηL < 1`, the
  extragradient iterates converge to a solution of the variational inequality.

All statements are in a finite-dimensional (more generally, proper) real inner product space.

## References

* P.-L. Lions, B. Mercier, *Splitting algorithms for the sum of two nonlinear operators*,
  SIAM J. Numer. Anal. 16 (1979).
* H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, Springer (2011), Theorems 5.15, 23.41 and 26.11.
-/

open Filter Topology Finset

namespace Splitting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

omit [InnerProductSpace ℝ E] [ProperSpace E] in
theorem continuous_of_nonexpansive {T : E → E} (hT : ∀ x y, ‖T x - T y‖ ≤ ‖x - y‖) :
    Continuous T :=
  LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun x y => by
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]; exact hT x y)

omit [InnerProductSpace ℝ E] [ProperSpace E] in
theorem tendsto_zero_of_summable_sq {r : ℕ → E} (h : Summable fun k => ‖r k‖ ^ 2) :
    Tendsto r atTop (𝓝 0) := by
  have h1 : Tendsto (fun k => ‖r k‖ ^ 2) atTop (𝓝 0) := h.tendsto_atTop_zero
  have h2 : Tendsto (fun k => ‖r k‖) atTop (𝓝 0) := by
    simpa [Real.sqrt_sq (norm_nonneg _)] using h1.sqrt
  exact tendsto_zero_iff_norm_tendsto_zero.2 h2

/-- **Iterates of a firmly nonexpansive map converge to a fixed point.** -/
theorem fne_tendsto {T : E → E} (hT : FNE.Firmly T) {p : E} (hp : T p = p) (x₀ : E) :
    ∃ y, T y = y ∧ Tendsto (FNE.iter T x₀) atTop (𝓝 y) := by
  set x := FNE.iter T x₀
  have hres : Tendsto (fun k => x k - T (x k)) atTop (𝓝 0) :=
    tendsto_zero_of_summable_sq (summable_of_sum_range_le (fun k => sq_nonneg _)
      fun K => FNE.sum_residual_le hT hp x₀ K)
  have hTc := continuous_of_nonexpansive (FNE.nonexpansive hT)
  obtain ⟨y, hy, hlim⟩ := Fejer.tendsto_of_fejer (C := {q | T q = q}) (x := x) hp
    (fun q hq k => by
      have h := FNE.fejer hT hq (x k)
      have hle : ‖x (k + 1) - q‖ ^ 2 ≤ ‖x k - q‖ ^ 2 := by
        change ‖T (x k) - q‖ ^ 2 ≤ _
        nlinarith [sq_nonneg ‖x k - T (x k)‖]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hle)
    (fun y φ hφ hlim => by
      have h1 := hres.comp hφ.tendsto_atTop
      have h2 : Tendsto (fun k => x (φ k) - T (x (φ k))) atTop (𝓝 (y - T y)) :=
        hlim.sub ((hTc.tendsto y).comp hlim)
      exact (sub_eq_zero.1 (tendsto_nhds_unique h2 h1)).symm)
  exact ⟨y, hy, hlim⟩

/-- **The proximal point method converges to a zero.** -/
theorem prox_point_tendsto {A : E → Set E} {γ : ℝ} {J : E → E} (hA : MonoOp.Monotone A)
    (hγ : 0 < γ) (hJ : MonoOp.IsResolvent A γ J) {p : E} (hp : (0 : E) ∈ A p) (x₀ : E) :
    ∃ y, (0 : E) ∈ A y ∧ Tendsto (FNE.iter J x₀) atTop (𝓝 y) := by
  obtain ⟨y, hy, hlim⟩ := fne_tendsto (MonoOp.resolvent_firmly hA hγ.le hJ)
    ((MonoOp.fixed_iff_zero hA hγ hJ p).2 hp) x₀
  exact ⟨y, (MonoOp.fixed_iff_zero hA hγ hJ y).1 hy, hlim⟩

/-- **Lions–Mercier: Douglas–Rachford converges, and its shadow sequence solves `A + B`.** -/
theorem dr_tendsto {A B : E → Set E} {γ : ℝ} {JA JB : E → E} (hA : MonoOp.Monotone A)
    (hB : MonoOp.Monotone B) (hγ : 0 < γ) (hJA : MonoOp.IsResolvent A γ JA)
    (hJB : MonoOp.IsResolvent B γ JB) {x a : E} (ha : a ∈ A x) (hb : -a ∈ B x) (z₀ : E) :
    ∃ z, DR.T JA JB z = z ∧ Tendsto (FNE.iter (DR.T JA JB) z₀) atTop (𝓝 z) ∧
      Tendsto (fun k => JB (FNE.iter (DR.T JA JB) z₀ k)) atTop (𝓝 (JB z)) ∧
      ∃ a' ∈ A (JB z), -a' ∈ B (JB z) := by
  obtain ⟨z, hz, hlim⟩ := fne_tendsto (DR.firmly hA hB hγ.le hJA hJB)
    (DR.fixed_of_zero hA hB hγ hJA hJB ha hb).1 z₀
  have hJBc := continuous_of_nonexpansive
    (FNE.nonexpansive (MonoOp.resolvent_firmly hB hγ.le hJB))
  exact ⟨z, hz, hlim, (hJBc.tendsto z).comp hlim, DR.zero_of_fixed hγ hJA hJB hz⟩

/-- **Alternating projections converge to a point of `A ∩ B`.** -/
theorem altProj_tendsto {A B : Set E} {PA PB : E → E} (hA : ∀ x, Proj.IsProj A x (PA x))
    (hB : ∀ x, Proj.IsProj B x (PB x)) {p : E} (hpA : p ∈ A) (hpB : p ∈ B) (x₀ : E) :
    ∃ y ∈ A ∩ B, Tendsto (AltProj.iter PA PB x₀) atTop (𝓝 y) := by
  set x := AltProj.iter PA PB x₀
  have hsum := AltProj.sum_steps_le hA hB hpA hpB x₀
  have hs1 : Summable fun k => ‖x k - PA (x k)‖ ^ 2 :=
    summable_of_sum_range_le (fun k => sq_nonneg _) fun K =>
      (sum_le_sum fun k _ => le_add_of_nonneg_right (sq_nonneg _)).trans (hsum K)
  have hres := tendsto_zero_of_summable_sq hs1
  have hPAc := continuous_of_nonexpansive (FNE.nonexpansive (Proj.firmly hA))
  have hPBc := continuous_of_nonexpansive (FNE.nonexpansive (Proj.firmly hB))
  obtain ⟨y, hy, hlim⟩ := Fejer.tendsto_of_fejer (C := A ∩ B) (x := x) ⟨hpA, hpB⟩
    (fun q hq k => AltProj.dist_anti hA hB hq.1 hq.2 x₀ k)
    (fun y φ hφ hlim => by
      have h1 := hres.comp hφ.tendsto_atTop
      have h2 : Tendsto (fun k => x (φ k) - PA (x (φ k))) atTop (𝓝 (y - PA y)) :=
        hlim.sub ((hPAc.tendsto y).comp hlim)
      have hyA : PA y = y := (sub_eq_zero.1 (tendsto_nhds_unique h2 h1)).symm
      -- `y` is also the limit of `x (φ k + 1) = PB (PA (x (φ k)))`
      have h3 : Tendsto (fun k => x (φ k + 1)) atTop (𝓝 (PB (PA y))) :=
        (hPBc.tendsto _).comp ((hPAc.tendsto y).comp hlim)
      have h4 : Tendsto (fun k => x (φ k + 1) - x (φ k)) atTop (𝓝 0) := by
        have e : (fun k => x (φ k + 1) - x (φ k)) =
            fun k => (x (φ k + 1) - PA (x (φ k))) + (PA (x (φ k)) - x (φ k)) := by
          funext k; abel
        rw [e, show (0 : E) = 0 + 0 by simp]
        refine Tendsto.add ?_ ?_
        · have hs2 : Summable fun k => ‖PA (x k) - x (k + 1)‖ ^ 2 :=
            summable_of_sum_range_le (fun k => sq_nonneg _) fun K =>
              (sum_le_sum fun k _ => le_add_of_nonneg_left (sq_nonneg _)).trans (hsum K)
          have := (tendsto_zero_of_summable_sq hs2).neg
          simp only [neg_sub, neg_zero] at this
          exact this.comp hφ.tendsto_atTop
        · simpa only [Function.comp_def, neg_sub, neg_zero] using h1.neg
      have h5 : Tendsto (fun k => x (φ k + 1)) atTop (𝓝 y) := by
        simpa only [Function.comp_def, sub_add_cancel, zero_add] using h4.add hlim
      have hyB : PB y = y := by
        have := tendsto_nhds_unique h3 h5
        rwa [hyA] at this
      exact ⟨hyA ▸ (hA y).1, hyB ▸ (hB y).1⟩)
  exact ⟨y, hy, hlim⟩

/-- **The extragradient method converges.** -/
theorem eg_tendsto {C : Set E} {P F : E → E} (hP : ∀ x, Proj.IsProj C x (P x))
    (hmono : ∀ x y, 0 ≤ inner ℝ (F x - F y) (x - y)) {L η : ℝ} (hη : 0 < η)
    (hL : 0 ≤ L) (hηL : η * L < 1) (hLip : ∀ x y, ‖F x - F y‖ ≤ L * ‖x - y‖) {xs : E}
    (hs : EG.Solves C F xs) (x₀ : E) :
    ∃ y, EG.Solves C F y ∧ Tendsto (EG.iter P F η x₀) atTop (𝓝 y) := by
  set x := EG.iter P F η x₀
  have hc : 0 < 1 - η ^ 2 * L ^ 2 := by nlinarith [mul_nonneg hη.le hL]
  have hres : Tendsto (fun k => x k - EG.look P F η x₀ k) atTop (𝓝 0) :=
    tendsto_zero_of_summable_sq (summable_of_sum_range_le (c := ‖x₀ - xs‖ ^ 2 /
      (1 - η ^ 2 * L ^ 2)) (fun k => sq_nonneg _) fun K => by
        rw [le_div_iff₀ hc, mul_comm]
        exact EG.sum_residual_le hP hmono hη.le hLip hs x₀ K)
  have hPc := continuous_of_nonexpansive (FNE.nonexpansive (Proj.firmly hP))
  have hFc : Continuous F :=
    LipschitzWith.continuous (K := Real.toNNReal L) (LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL]; exact hLip x y)
  obtain ⟨y, hy, hlim⟩ := Fejer.tendsto_of_fejer (C := {q | EG.Solves C F q}) (x := x) hs
    (fun q hq k => by
      have h := EG.step hP hmono hη.le hLip hq (x k)
      have hle : ‖x (k + 1) - q‖ ^ 2 ≤ ‖x k - q‖ ^ 2 := by
        change ‖P (x k - η • F (P (x k - η • F (x k)))) - q‖ ^ 2 ≤ _
        nlinarith [mul_nonneg hc.le (sq_nonneg ‖x k - P (x k - η • F (x k))‖)]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hle)
    (fun y φ hφ hlim => by
      have h1 := hres.comp hφ.tendsto_atTop
      have h2 : Tendsto (fun k => x (φ k) - EG.look P F η x₀ (φ k)) atTop
          (𝓝 (y - P (y - η • F y))) :=
        hlim.sub ((hPc.tendsto _).comp (hlim.sub (((hFc.tendsto y).comp hlim).const_smul η)))
      have := tendsto_nhds_unique h2 h1
      exact EG.solves_of_fixed hP hη (sub_eq_zero.1 this).symm)
  exact ⟨y, hy, hlim⟩

end Splitting
