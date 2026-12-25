/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Tangent vectors of compact groups of unitaries

Let `E` be a finite-dimensional real C⋆-algebra, such as a product of matrix algebras with the
`ℓ²` operator norm. This file proves the part of Cartan's closed-subgroup theorem that
Eastin–Knill and universality arguments use.

1. If `u_k` are unitaries, `ε_k → 0⁺` and `(u_k - 1) / ε_k → B`, then `B` is skew-adjoint and
   `u_k ^ ⌊t / ε_k⌋ → exp(tB)` for `t ≥ 0`: the unitaries `u_k` and `exp(ε_k B)` differ by
   `o(ε_k)`, and `‖U ^ m - V ^ m‖ ≤ m ‖U - V‖` for unitaries. Hence `exp(tB)` lies in every closed
   star-stable submonoid that contains the `u_k` (`UnitaryTangent.exp_smul_mem_of_tangent`).
2. Let a compact group `G` act by unitaries of `E`. If a closed subgroup `N` contains every
   one-parameter subgroup of `G`, then `G ⧸ N` is finite
   (`UnitaryTangent.finite_quotient_of_exp_mem`). Otherwise `N` is not open, and there are
   `v_k ∉ N` with `v_k → 1`. Let `n_k` be a point of `N` nearest to `v_k` and `w_k = v_k n_k⁻¹`;
   then `ε_k = ‖w_k - 1‖` is the distance from `w_k` to `N`, and a subsequence of
   `(w_k - 1) / ε_k` converges to a unit vector `B`. By step 1, `exp(ε_k B)` lies in `N`, but its
   distance to `w_k` is `o(ε_k)`.

Source: E. Cartan's closed-subgroup theorem; see B. Hall, *Lie Groups, Lie Algebras, and
Representations*, Theorem 3.20.
-/

open Filter Topology

namespace UnitaryTangent

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]

/-- The difference quotient at `0` of a curve through `1`, along a sequence `ε_k → 0⁺`. -/
theorem tendsto_sub_one_of_hasDerivAt {f : ℝ → E} {B : E} (hf : HasDerivAt f B 0) (h1 : f 0 = 1)
    {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k ↦ (ε k)⁻¹ • (f (ε k) - 1)) atTop (𝓝 B) := by
  have h := hasDerivAt_iff_tendsto_slope_zero.mp hf
  simp only [zero_add, h1] at h
  exact h.comp (tendsto_nhdsWithin_iff.mpr ⟨hε0, Eventually.of_forall fun k ↦ (hε k).ne'⟩)

theorem hasDerivAt_exp_smul_zero [CompleteSpace E] (B : E) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • B)) B 0 := by
  simpa [NormedSpace.exp_zero] using hasDerivAt_exp_smul_const (𝕂 := ℝ) B 0

variable [StarRing E] [CStarRing E]

omit [NormedAlgebra ℝ E] in
theorem norm_pow_sub_pow_le {U V : E} (hU : U ∈ unitary E) (hV : V ∈ unitary E) (m : ℕ) :
    ‖U ^ m - V ^ m‖ ≤ m * ‖U - V‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : U ^ (m + 1) - V ^ (m + 1) = U ^ m * (U - V) + (U ^ m - V ^ m) * V := by
      simp only [pow_succ, mul_sub, sub_mul]; abel
    rw [h]
    refine (norm_add_le _ _).trans ?_
    rw [CStarRing.norm_mem_unitary_mul _ (pow_mem hU m), CStarRing.norm_mul_mem_unitary _ hV]
    push_cast
    linarith

variable [StarModule ℝ E]

/-- A tangent vector at `1` of a sequence of unitaries is skew-adjoint: the difference quotient of
`star u_k` is `-star u_k` times that of `u_k`. -/
theorem star_eq_neg_of_tangent {u : ℕ → E} (hu : ∀ k, u k ∈ unitary E) {ε : ℕ → ℝ}
    (hε : ∀ k, 0 < ε k) (hε0 : Tendsto ε atTop (𝓝 0)) {B : E}
    (hB : Tendsto (fun k ↦ (ε k)⁻¹ • (u k - 1)) atTop (𝓝 B)) : star B = -B := by
  have hu1 : Tendsto u atTop (𝓝 1) := by
    have h := (hε0.smul hB).add_const 1
    simpa [smul_inv_smul₀ (hε _).ne'] using h
  have h : Tendsto (fun k ↦ -(star (u k) * ((ε k)⁻¹ • (u k - 1)))) atTop (𝓝 (-B)) := by
    simpa using (hu1.star.mul hB).neg
  refine tendsto_nhds_unique hB.star (h.congr fun k ↦ ?_)
  rw [star_smul, star_trivial (ε k)⁻¹, star_sub, star_one, mul_smul_comm, mul_sub,
    Unitary.star_mul_self_of_mem (hu k), mul_one, ← smul_neg, neg_sub]

theorem exp_smul_mem_unitary [CompleteSpace E] {B : E} (hB : star B = -B) (t : ℝ) :
    NormedSpace.exp (t • B) ∈ unitary E := by
  let _ : NormedAlgebra ℚ E := NormedAlgebra.restrictScalars ℚ ℝ E
  exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    (skewAdjoint.mem_iff.mpr (by rw [star_smul, star_trivial, hB, smul_neg]))

/-- **Tangent vectors exponentiate into closed submonoids of unitaries**: if `u_k ∈ S`,
`ε_k → 0⁺` and `(u_k - 1) / ε_k → B`, then `exp(tB) ∈ S` for every real `t`. -/
theorem exp_smul_mem_of_tangent [CompleteSpace E] {S : Submonoid E} (hS : IsClosed (S : Set E))
    (hSu : S ≤ unitary E) (hstar : ∀ a ∈ S, star a ∈ S) {u : ℕ → E} (hu : ∀ k, u k ∈ S)
    {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) (hε0 : Tendsto ε atTop (𝓝 0)) {B : E}
    (hB : Tendsto (fun k ↦ (ε k)⁻¹ • (u k - 1)) atTop (𝓝 B)) (t : ℝ) :
    NormedSpace.exp (t • B) ∈ S := by
  let _ : NormedAlgebra ℚ E := NormedAlgebra.restrictScalars ℚ ℝ E
  have hskew := star_eq_neg_of_tangent (fun k ↦ hSu (hu k)) hε hε0 hB
  wlog ht : 0 ≤ t generalizing t
  · have h := hstar _ (this (-t) (by linarith))
    rwa [NormedSpace.star_exp, star_smul, star_trivial, hskew, smul_neg, neg_smul, neg_neg] at h
  let Y : ℕ → E := fun k ↦ NormedSpace.exp (ε k • B)
  have hm : ∀ k, (⌊t / ε k⌋₊ : ℝ) ≤ t / ε k := fun k ↦ Nat.floor_le (div_nonneg ht (hε k).le)
  have hmε : Tendsto (fun k ↦ (⌊t / ε k⌋₊ : ℝ) * ε k) atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun k ↦ t - ε k)
      (by simpa using hε0.const_sub t) tendsto_const_nhds (fun k ↦ ?_) fun k ↦ ?_
    · have h := mul_lt_mul_of_pos_right (Nat.sub_one_lt_floor (t / ε k)) (hε k)
      rw [sub_mul, div_mul_cancel₀ _ (hε k).ne', one_mul] at h
      exact h.le
    · exact (le_div_iff₀ (hε k)).mp (hm k)
  have hY : Tendsto (fun k ↦ Y k ^ ⌊t / ε k⌋₊) atTop (𝓝 (NormedSpace.exp (t • B))) := by
    refine ((NormedSpace.exp_continuous.tendsto _).comp (hmε.smul_const B)).congr fun k ↦ ?_
    simp only [Function.comp_apply, Y]
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hq : Tendsto (fun k ↦ (ε k)⁻¹ • (u k - Y k)) atTop (𝓝 0) := by
    have h := hB.sub (tendsto_sub_one_of_hasDerivAt (hasDerivAt_exp_smul_zero B)
      (by simp [NormedSpace.exp_zero]) hε hε0)
    rw [sub_self] at h
    exact h.congr fun k ↦ by rw [← smul_sub, sub_sub_sub_cancel_right]
  have hd : Tendsto (fun k ↦ u k ^ ⌊t / ε k⌋₊ - Y k ^ ⌊t / ε k⌋₊) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ ?_) (by simpa using hq.norm.const_mul t)
    calc _ ≤ ⌊t / ε k⌋₊ * ‖u k - Y k‖ :=
          norm_pow_sub_pow_le (hSu (hu k)) (exp_smul_mem_unitary hskew _) _
      _ ≤ t / ε k * ‖u k - Y k‖ := by gcongr; exact hm k
      _ = t * ‖(ε k)⁻¹ • (u k - Y k)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hε k).le), div_eq_mul_inv, mul_assoc]
  exact hS.mem_of_tendsto (by simpa using hd.add hY) (Eventually.of_forall fun k ↦ pow_mem (hu k) _)

/-- **A compact group of unitaries is finite modulo a closed subgroup that contains its
one-parameter subgroups.** -/
theorem finite_quotient_of_exp_mem [ProperSpace E] {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [FirstCountableTopology G] {ρ : G →* E}
    (hρ : Continuous ρ) (hu : ∀ g, ρ g ∈ unitary E) {N : Subgroup G} (hN : IsClosed (N : Set G))
    (hexp : ∀ (B : E) (γ : ℝ → G), star B = -B → (∀ t, ρ (γ t) = NormedSpace.exp (t • B)) →
      ∀ t, γ t ∈ N) : Finite (G ⧸ N) := by
  have hinv : ∀ g, ρ g⁻¹ = star (ρ g) := fun g ↦
    left_inv_eq_right_inv (by rw [← map_mul, inv_mul_cancel, map_one])
      (Unitary.mul_star_self_of_mem (hu g))
  suffices h : (N : Set G) ∈ 𝓝 1 from N.quotient_finite_of_isOpen (N.isOpen_of_mem_nhds h)
  by_contra hnot
  obtain ⟨v, hv, hvN⟩ := exists_seq_forall_of_frequently
    (not_eventually.mp hnot : ∃ᶠ g in 𝓝 1, g ∉ N)
  have hmin : ∀ k, ∃ n ∈ (N : Set G), IsMinOn (fun g ↦ ‖ρ (v k) - ρ g‖) N n := fun k ↦
    hN.isCompact.exists_isMinOn ⟨1, one_mem N⟩ (by fun_prop)
  choose n hnN hn using hmin
  -- `w k` is at distance `ε k` from `N`, and `ε k → 0`.
  let w : ℕ → G := fun k ↦ v k * (n k)⁻¹
  let ε : ℕ → ℝ := fun k ↦ ‖ρ (w k) - 1‖
  have hdist : ∀ k g, ‖ρ (w k) - ρ g‖ = ‖ρ (v k) - ρ (g * n k)‖ := fun k g ↦ by
    rw [← CStarRing.norm_mul_mem_unitary _ (hu (n k)), sub_mul, ← map_mul, ← map_mul,
      inv_mul_cancel_right]
  have hεle : ∀ k, ∀ g ∈ N, ε k ≤ ‖ρ (w k) - ρ g‖ := fun k g hg ↦ by
    have h := hn k (mul_mem hg (hnN k))
    simp only [ε, ← map_one ρ, hdist, one_mul]
    exact h
  have hε : ∀ k, 0 < ε k := fun k ↦ norm_pos_iff.mpr fun h ↦ hvN k <| by
    have hw : w k ∈ N := hexp 0 (fun _ ↦ w k) (by simp)
      (fun t ↦ by rw [smul_zero, NormedSpace.exp_zero, sub_eq_zero.mp h]) 0
    simpa [w] using mul_mem hw (hnN k)
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ (hε k).le) (fun k ↦ ?_)
      (g := fun k ↦ ‖ρ (v k) - 1‖) (by simpa using (((hρ.tendsto 1).comp hv).sub_const 1).norm)
    have h := hn k (one_mem N)
    simp only [ε, ← map_one ρ, hdist, one_mul]
    exact h
  -- A unit tangent vector `B` exponentiates into `N`, too close to `w k`.
  obtain ⟨B, -, ψ, hψ, hB⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq
    (x := fun k ↦ (ε k)⁻¹ • (ρ (w k) - 1)) fun k ↦ by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hε k).ne']
  have hεψ := hε0.comp hψ.tendsto_atTop
  have hmem : ∀ t : ℝ, ∃ g, ρ g = NormedSpace.exp (t • B) := fun t ↦
    exp_smul_mem_of_tangent (S := MonoidHom.mrange ρ) (isCompact_range hρ).isClosed
      (by rintro _ ⟨g, rfl⟩; exact hu g) (by rintro _ ⟨g, rfl⟩; exact ⟨g⁻¹, hinv g⟩)
      (fun k ↦ ⟨w (ψ k), rfl⟩) (fun k ↦ hε (ψ k)) hεψ hB t
  choose γ hγ using hmem
  have hγN := hexp B γ (star_eq_neg_of_tangent (fun k ↦ hu (w (ψ k))) (fun k ↦ hε (ψ k)) hεψ hB) hγ
  have hlim := (hB.sub (tendsto_sub_one_of_hasDerivAt (hasDerivAt_exp_smul_zero B)
    (by simp [NormedSpace.exp_zero]) (fun k ↦ hε (ψ k)) hεψ)).norm
  rw [sub_self, norm_zero] at hlim
  refine not_lt.mpr (ge_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)) zero_lt_one
  have h := hεle (ψ k) _ (hγN (ε (ψ k)))
  simp only [Function.comp_apply]
  rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, norm_inv, norm_norm,
    ← hγ, le_inv_mul_iff₀ (hε _), mul_one]
  exact h

end UnitaryTangent
