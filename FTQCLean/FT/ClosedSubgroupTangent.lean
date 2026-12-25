/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.EastinKnill
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# One-parameter subgroups of closed subgroups of `U(d)`

This file proves the part of Cartan's closed-subgroup theorem needed for universality arguments
(Gottesman, Theorem 6.9): a subgroup `K` of the unitary group `U(d)` that contains the global
phases and has infinitely many elements modulo phases has a nonzero traceless skew-Hermitian
tangent direction, and the set of all directions `X` with `exp(tX)` in the closure of `K` for
every `t` is a real vector space, stable under conjugation by the closure of `K`.

1. **Tangent vectors give one-parameter subgroups** (`exists_mem_exp_of_tangent`). If `u_k ∈ K`,
   `ε_k → 0⁺` and `(u_k - 1) / ε_k → B`, then `exp(tB) = lim u_k ^ ⌊t / ε_k⌋` lies in `K` when
   `K` is closed. The estimate `‖a^m - b^m‖ ≤ m ‖a - b‖` for contractions in the `ℓ²` operator
   norm, as in `FTQCLean.FT.EastinKnill`, compares the powers with `exp(ε_k B) ^ m`.

2. **The Lie algebra** (`lieAlgebra`). The set of skew-Hermitian `X` with `exp(tX)` in the
   closure of `K` for all real `t` is a real subspace of the matrices: closure under sums is the
   Lie–Trotter product formula, obtained from step 1 applied to `exp(εX) exp(εY)`, whose
   difference quotient tends to `X + Y`. It is stable under conjugation by the closure of `K`
   (`conj_mem_lieAlgebra`).

3. **Infinitely many elements modulo phases** (`exists_mem_lieAlgebra_of_not_finiteModPhases`).
   If `K` contains all phases and is not a finite union of phase classes, a sequence of pairwise
   inequivalent elements has a convergent subsequence; quotients of consecutive terms tend to `1`
   and are not scalar. Multiplying by the phase that makes the trace real and positive and
   normalising, a further subsequence of `(w_k - 1) / ‖w_k - 1‖` converges to a unit
   skew-Hermitian matrix `X` with real, hence zero, trace, and `X ∈ lieAlgebra K` by step 1.

4. **Elements of infinite order** (`not_finiteModPhases_of_pow`): a subgroup containing a unitary
   none of whose positive powers is scalar has infinitely many elements modulo phases;
   conversely `U(d)` itself is not finite modulo phases when `d ≥ 2`
   (`not_finiteModPhases_univ`), and finiteness modulo phases passes to the closure
   (`FiniteModPhases.closure`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 6.5 (Theorem 6.9, whose proof the book defers); the closed-subgroup argument is
E. Cartan's theorem (see e.g. B. Hall, *Lie Groups, Lie Algebras, and Representations*,
Theorem 3.20 and Section 2.4 for the Lie product formula).

## Main definitions

* `ClosedSubgroupTangent.FiniteModPhases S`: `S` is covered by finitely many phase classes
  `{c • h}`.
* `ClosedSubgroupTangent.lieAlgebra K`: the real Lie algebra of the closure of `K`.

## Main statements

* `ClosedSubgroupTangent.exists_mem_exp_of_tangent`: tangent vectors exponentiate into closed
  subgroups.
* `ClosedSubgroupTangent.conj_mem_lieAlgebra`: conjugation invariance.
* `ClosedSubgroupTangent.exists_mem_lieAlgebra_of_not_finiteModPhases`: a subgroup with
  infinitely many phase classes has a nonzero traceless element in its Lie algebra.
* `ClosedSubgroupTangent.not_finiteModPhases_of_pow`,
  `ClosedSubgroupTangent.not_finiteModPhases_univ`, `ClosedSubgroupTangent.FiniteModPhases.closure`.
-/

open Filter Matrix Topology
open scoped Matrix

namespace ClosedSubgroupTangent

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem conjTranspose_mul_self' {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    Uᴴ * U = 1 :=
  Unitary.star_mul_self_of_mem hU

theorem mul_conjTranspose_self' {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    U * Uᴴ = 1 :=
  Unitary.mul_star_self_of_mem hU

/-- The inverse in the unitary group is the conjugate transpose. -/
theorem coe_inv' (g : Matrix.unitaryGroup n ℂ) :
    ((g⁻¹ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) = (g : Matrix n n ℂ)ᴴ :=
  rfl

/-! ### Analytic helpers in the `ℓ²` operator norm -/

section L2Helpers

open scoped Matrix.Norms.L2Operator

noncomputable local instance {n : Type*} [Fintype n] [DecidableEq n] :
    NormedSpace ℝ (Matrix n n ℂ) :=
  NormedSpace.restrictScalars ℝ ℂ (Matrix n n ℂ)

noncomputable local instance {n : Type*} [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) :=
  NormedAlgebra.restrictScalars ℝ ℂ (Matrix n n ℂ)

noncomputable local instance {n : Type*} [Fintype n] [DecidableEq n] :
    NormedAlgebra ℚ (Matrix n n ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Matrix n n ℂ)

/-- The `ℓ²` operator norm of a unitary matrix is at most `1`. -/
private theorem l2_norm_le_one {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    ‖U‖ ≤ 1 := by
  have hsq : ‖U‖ * ‖U‖ = ‖(1 : Matrix n n ℂ)‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self U, conjTranspose_mul_self' hU]
  have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    have hdiag : (1 : Matrix n n ℂ) = Matrix.diagonal (fun _ : n ↦ (1 : ℂ)) := rfl
    rw [hdiag, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
  nlinarith [norm_nonneg U]

/-- `‖X ^ m - Y ^ m‖ ≤ m ‖X - Y‖` for contractions `X`, `Y` of a normed ring. -/
private theorem norm_pow_sub_pow_le' {R : Type*} [NormedRing R] {X Y : R}
    (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) (m : ℕ) :
    ‖X ^ m - Y ^ m‖ ≤ (m : ℝ) * ‖X - Y‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have hXk : ‖X ^ (k + 1)‖ ≤ 1 :=
        (norm_pow_le' X (Nat.succ_pos k)).trans (pow_le_one₀ (norm_nonneg X) hX)
      have hsplit : X ^ (k + 2) - Y ^ (k + 2) =
          X ^ (k + 1) * (X - Y) + (X ^ (k + 1) - Y ^ (k + 1)) * Y := by
        simp only [pow_succ, mul_sub, sub_mul]
        abel
      rw [hsplit]
      calc ‖X ^ (k + 1) * (X - Y) + (X ^ (k + 1) - Y ^ (k + 1)) * Y‖
          ≤ ‖X ^ (k + 1)‖ * ‖X - Y‖ + ‖X ^ (k + 1) - Y ^ (k + 1)‖ * ‖Y‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ 1 * ‖X - Y‖ + ((k + 1 : ℕ) : ℝ) * ‖X - Y‖ * 1 := by gcongr
        _ = ((k + 2 : ℕ) : ℝ) * ‖X - Y‖ := by push_cast; ring

/-- The difference quotient of `s ↦ exp(s B)` at `0`, along a sequence `ε_k → 0⁺`. -/
private theorem tendsto_exp_smul_sub_one_div' (B : Matrix n n ℂ) {ε : ℕ → ℝ}
    (hε : ∀ k, 0 < ε k) (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k ↦ (ε k)⁻¹ • (NormedSpace.exp (ε k • B) - 1)) atTop (𝓝 B) := by
  have _ : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.completeSpace ℂ (Matrix n n ℂ)
  have hderiv : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • B)) B 0 := by
    simpa [NormedSpace.exp_zero] using hasDerivAt_exp_smul_const (𝕂 := ℝ) B 0
  have hslope : Tendsto (fun s : ℝ ↦ s⁻¹ • (NormedSpace.exp (s • B) - 1)) (𝓝[≠] 0) (𝓝 B) := by
    have h := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
    simpa [zero_add, zero_smul, NormedSpace.exp_zero] using h
  have hε' : Tendsto ε atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε0
      (Eventually.of_forall fun k ↦ (hε k).ne')
  exact hslope.comp hε'

/-- `exp(ε_k B) → 1` as `ε_k → 0`. -/
private theorem tendsto_exp_smul_one (B : Matrix n n ℂ) {ε : ℕ → ℝ}
    (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k ↦ NormedSpace.exp (ε k • B)) atTop (𝓝 1) := by
  have _ : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.completeSpace ℂ (Matrix n n ℂ)
  simpa [zero_smul, NormedSpace.exp_zero] using (hε0.smul_const B).exp

/-- The Lie–Trotter difference quotient: `(exp(εX) exp(εY) - 1) / ε → X + Y`. -/
private theorem tendsto_exp_mul_exp_sub_one_div (X Y : Matrix n n ℂ) {ε : ℕ → ℝ}
    (hε : ∀ k, 0 < ε k) (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k ↦ (ε k)⁻¹ •
      (NormedSpace.exp (ε k • X) * NormedSpace.exp (ε k • Y) - 1)) atTop (𝓝 (X + Y)) := by
  have hrew : ∀ k, (ε k)⁻¹ • (NormedSpace.exp (ε k • X) * NormedSpace.exp (ε k • Y) - 1) =
      ((ε k)⁻¹ • (NormedSpace.exp (ε k • X) - 1)) * NormedSpace.exp (ε k • Y) +
        (ε k)⁻¹ • (NormedSpace.exp (ε k • Y) - 1) := fun k ↦ by
    rw [smul_mul_assoc, ← smul_add, sub_mul, one_mul, sub_add_sub_cancel]
  simp_rw [hrew]
  have h := ((tendsto_exp_smul_sub_one_div' X hε hε0).mul (tendsto_exp_smul_one Y hε0)).add
    (tendsto_exp_smul_sub_one_div' Y hε hε0)
  rwa [mul_one] at h

/-- Powers of near-identity unitaries converge to the exponential: if `u_k = 1 + ε_k B_k` are
unitary, `ε_k → 0⁺`, `B_k → B` and `B` is skew-Hermitian, then `u_k ^ ⌊t / ε_k⌋ → exp(tB)` for
`t ≥ 0`. -/
private theorem tendsto_pow_floor_exp' {u Bseq : ℕ → Matrix n n ℂ} {B : Matrix n n ℂ}
    {ε : ℕ → ℝ} {t : ℝ} (hu : ∀ k, u k ∈ Matrix.unitaryGroup n ℂ)
    (hε : ∀ k, 0 < ε k) (hε0 : Tendsto ε atTop (𝓝 0))
    (hu_eq : ∀ k, u k = 1 + ε k • Bseq k)
    (hB : Tendsto Bseq atTop (𝓝 B)) (hBs : Bᴴ = -B) (ht : 0 ≤ t) :
    Tendsto (fun k ↦ (u k) ^ ⌊t / ε k⌋₊) atTop (𝓝 (NormedSpace.exp (t • B))) := by
  have _ : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.completeSpace ℂ (Matrix n n ℂ)
  let m : ℕ → ℕ := fun k ↦ ⌊t / ε k⌋₊
  let Y : ℕ → Matrix n n ℂ := fun k ↦ NormedSpace.exp (ε k • B)
  have hY_pow : ∀ k, Y k ^ m k = NormedSpace.exp (((m k : ℝ) * ε k) • B) := fun k ↦ by
    dsimp only [Y]
    rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hmε : Tendsto (fun k ↦ (m k : ℝ) * ε k) atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun k ↦ t - ε k) (h := fun _ ↦ t)
      ?_ tendsto_const_nhds (fun k ↦ ?_) (fun k ↦ ?_)
    · simpa using tendsto_const_nhds.sub hε0
    · have hlt : t / ε k - 1 < (m k : ℝ) := Nat.sub_one_lt_floor (t / ε k)
      have hmul : (t / ε k - 1) * ε k < (m k : ℝ) * ε k := mul_lt_mul_of_pos_right hlt (hε k)
      have hsimp : (t / ε k - 1) * ε k = t - ε k := by
        rw [sub_mul, div_mul_cancel₀ _ (hε k).ne', one_mul]
      linarith
    · have hle : (m k : ℝ) ≤ t / ε k := Nat.floor_le (div_nonneg ht (hε k).le)
      have hmul : (m k : ℝ) * ε k ≤ (t / ε k) * ε k := mul_le_mul_of_nonneg_right hle (hε k).le
      rwa [div_mul_cancel₀ _ (hε k).ne'] at hmul
  have hY_tend : Tendsto (fun k ↦ Y k ^ m k) atTop (𝓝 (NormedSpace.exp (t • B))) := by
    simp_rw [hY_pow]
    exact (hmε.smul_const B).exp
  have hdiff : Tendsto (fun k ↦ (u k) ^ m k - Y k ^ m k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hq : Tendsto (fun k ↦ (ε k)⁻¹ • (u k - Y k)) atTop (𝓝 0) := by
      have hrew : (fun k ↦ (ε k)⁻¹ • (u k - Y k)) =
          fun k ↦ Bseq k - (ε k)⁻¹ • (NormedSpace.exp (ε k • B) - 1) := by
        funext k
        dsimp only [Y]
        rw [hu_eq k]
        have h1 : (1 + ε k • Bseq k) - NormedSpace.exp (ε k • B) =
            ε k • Bseq k - (NormedSpace.exp (ε k • B) - 1) := by abel
        rw [h1, smul_sub, inv_smul_smul₀ (hε k).ne']
      rw [hrew]
      simpa using hB.sub (tendsto_exp_smul_sub_one_div' B hε hε0)
    have hbound : Tendsto (fun k ↦ t * ‖(ε k)⁻¹ • (u k - Y k)‖) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hq.norm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
      (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
    have hYu : Y k ∈ Matrix.unitaryGroup n ℂ := EastinKnill.exp_smul_mem_unitaryGroup hBs (ε k)
    have h1 : ‖(u k) ^ m k - Y k ^ m k‖ ≤ (m k : ℝ) * ‖u k - Y k‖ :=
      norm_pow_sub_pow_le' (l2_norm_le_one (hu k)) (l2_norm_le_one hYu) (m k)
    have h2 : (m k : ℝ) ≤ t / ε k := Nat.floor_le (div_nonneg ht (hε k).le)
    have h3 : (t / ε k) * ‖u k - Y k‖ = t * ‖(ε k)⁻¹ • (u k - Y k)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hε k).le), div_eq_mul_inv, mul_assoc]
    calc ‖(u k) ^ m k - Y k ^ m k‖ ≤ (m k : ℝ) * ‖u k - Y k‖ := h1
      _ ≤ (t / ε k) * ‖u k - Y k‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = t * ‖(ε k)⁻¹ • (u k - Y k)‖ := h3
  have hsum := hY_tend.add hdiff
  simpa only [add_sub_cancel, add_zero] using hsum

end L2Helpers

/-! ### Tangent vectors and the Lie algebra -/

/-- **Tangent vectors exponentiate into closed subgroups.** If `K ≤ U(d)` is closed, `u_k ∈ K`,
`ε_k → 0⁺` and `(u_k - 1) / ε_k → B` with `B` skew-Hermitian, then `exp(tB) ∈ K` for every
real `t`. -/
theorem exists_mem_exp_of_tangent {K : Subgroup (Matrix.unitaryGroup n ℂ)}
    (hK : IsClosed (K : Set (Matrix.unitaryGroup n ℂ))) {u : ℕ → Matrix.unitaryGroup n ℂ}
    (hu : ∀ k, u k ∈ K) {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) (hε0 : Tendsto ε atTop (𝓝 0))
    {B : Matrix n n ℂ}
    (hB : Tendsto (fun k ↦ (ε k)⁻¹ • ((u k : Matrix n n ℂ) - 1)) atTop (𝓝 B))
    (hBs : Bᴴ = -B) (t : ℝ) :
    ∃ g ∈ K, (g : Matrix n n ℂ) = NormedSpace.exp (t • B) := by
  have hpos : ∀ s : ℝ, 0 ≤ s → ∃ g ∈ K, (g : Matrix n n ℂ) = NormedSpace.exp (s • B) := by
    intro s hs
    refine ⟨⟨NormedSpace.exp (s • B), EastinKnill.exp_smul_mem_unitaryGroup hBs s⟩, ?_, rfl⟩
    refine hK.mem_of_tendsto (b := atTop) (f := fun k ↦ (u k) ^ ⌊s / ε k⌋₊) ?_
      (Eventually.of_forall fun k ↦ pow_mem (hu k) _)
    rw [tendsto_subtype_rng]
    have hpow : ∀ k, (((u k) ^ ⌊s / ε k⌋₊ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) =
        (u k : Matrix n n ℂ) ^ ⌊s / ε k⌋₊ := fun k ↦ by simp
    simp_rw [hpow]
    refine tendsto_pow_floor_exp' (Bseq := fun k ↦ (ε k)⁻¹ • ((u k : Matrix n n ℂ) - 1))
      (fun k ↦ (u k).property) hε hε0 (fun k ↦ ?_) hB hBs hs
    rw [smul_inv_smul₀ (hε k).ne', add_sub_cancel]
  rcases le_total 0 t with ht | ht
  · exact hpos t ht
  · obtain ⟨g, hg, hge⟩ := hpos (-t) (by linarith)
    refine ⟨g⁻¹, inv_mem hg, ?_⟩
    rw [coe_inv', hge, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, star_trivial, hBs,
      smul_neg, neg_smul, neg_neg]

/-- The real Lie algebra of the closure of a subgroup `K ≤ U(d)`: the skew-Hermitian matrices
`X` with `exp(tX)` in the closure of `K` for every real `t`. Closure under addition is the
Lie–Trotter product formula. -/
noncomputable def lieAlgebra (K : Subgroup (Matrix.unitaryGroup n ℂ)) :
    Submodule ℝ (Matrix n n ℂ) where
  carrier := {X | Xᴴ = -X ∧ ∀ t : ℝ, ∃ g ∈ K.topologicalClosure,
    (g : Matrix n n ℂ) = NormedSpace.exp (t • X)}
  zero_mem' := ⟨by simp, fun t ↦ ⟨1, one_mem _, by simp [NormedSpace.exp_zero]⟩⟩
  add_mem' := by
    rintro X Y ⟨hXs, hX⟩ ⟨hYs, hY⟩
    have hs : (X + Y)ᴴ = -(X + Y) := by rw [Matrix.conjTranspose_add, hXs, hYs, neg_add]
    refine ⟨hs, fun t ↦ ?_⟩
    choose gX hgX hgXe using hX
    choose gY hgY hgYe using hY
    set ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) with hεdef
    have hε : ∀ k, 0 < ε k := fun k ↦ by positivity
    have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    refine exists_mem_exp_of_tangent K.isClosed_topologicalClosure
      (u := fun k ↦ gX (ε k) * gY (ε k)) (fun k ↦ mul_mem (hgX _) (hgY _)) hε hε0 ?_
      hs t
    have hcoe : ∀ k, ((gX (ε k) * gY (ε k) : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) =
        NormedSpace.exp (ε k • X) * NormedSpace.exp (ε k • Y) := fun k ↦ by
      rw [Submonoid.coe_mul, hgXe, hgYe]
    simp_rw [hcoe]
    exact tendsto_exp_mul_exp_sub_one_div X Y hε hε0
  smul_mem' := by
    rintro c X ⟨hXs, hX⟩
    refine ⟨by rw [Matrix.conjTranspose_smul, star_trivial, hXs, smul_neg], fun t ↦ ?_⟩
    obtain ⟨g, hg, hge⟩ := hX (t * c)
    exact ⟨g, hg, by rw [hge, smul_smul]⟩

theorem mem_lieAlgebra_iff {K : Subgroup (Matrix.unitaryGroup n ℂ)} {X : Matrix n n ℂ} :
    X ∈ lieAlgebra K ↔ Xᴴ = -X ∧ ∀ t : ℝ, ∃ g ∈ K.topologicalClosure,
      (g : Matrix n n ℂ) = NormedSpace.exp (t • X) :=
  Iff.rfl

/-- A unitary matrix is a unit of the matrix ring. -/
theorem isUnit_coe (g : Matrix.unitaryGroup n ℂ) : IsUnit (g : Matrix n n ℂ) :=
  ⟨⟨g, (g : Matrix n n ℂ)ᴴ, mul_conjTranspose_self' g.property,
    conjTranspose_mul_self' g.property⟩, rfl⟩

/-- `exp(g X g†) = g exp(X) g†` for a unitary `g`. -/
theorem exp_conj_unitary (g : Matrix.unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    NormedSpace.exp ((g : Matrix n n ℂ) * X * (g : Matrix n n ℂ)ᴴ) =
      (g : Matrix n n ℂ) * NormedSpace.exp X * (g : Matrix n n ℂ)ᴴ := by
  have hinv : (g : Matrix n n ℂ)⁻¹ = (g : Matrix n n ℂ)ᴴ :=
    Matrix.inv_eq_left_inv (conjTranspose_mul_self' g.property)
  rw [← hinv]
  exact Matrix.exp_conj _ X (isUnit_coe g)

/-- **Conjugation invariance**: the Lie algebra of `K` is stable under conjugation by the
closure of `K`. -/
theorem conj_mem_lieAlgebra {K : Subgroup (Matrix.unitaryGroup n ℂ)}
    {g : Matrix.unitaryGroup n ℂ} (hg : g ∈ K.topologicalClosure) {X : Matrix n n ℂ}
    (hX : X ∈ lieAlgebra K) :
    (g : Matrix n n ℂ) * X * (g : Matrix n n ℂ)ᴴ ∈ lieAlgebra K := by
  obtain ⟨hXs, hX⟩ := hX
  refine ⟨?_, fun t ↦ ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hXs]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · obtain ⟨h, hh, hhe⟩ := hX t
    refine ⟨g * h * g⁻¹, mul_mem (mul_mem hg hh) (inv_mem hg), ?_⟩
    rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_inv', hhe, ← exp_conj_unitary, Matrix.mul_smul,
      Matrix.smul_mul]

/-! ### Finiteness modulo phases -/

/-- A set of unitaries is **finite modulo phases** if finitely many unitaries `h` cover it by
their phase classes `{c • h}`. A group is finite modulo phases exactly when its image in the
projective unitary group is finite. -/
def FiniteModPhases (S : Set (Matrix.unitaryGroup n ℂ)) : Prop :=
  ∃ F : Finset (Matrix.unitaryGroup n ℂ), ∀ g ∈ S, ∃ h ∈ F, ∃ c : ℂ,
    (g : Matrix n n ℂ) = c • (h : Matrix n n ℂ)

/-- The phase class of a unitary `h`, as a closed set: `W = c • h` exactly when `W h†` is a
scalar matrix. -/
theorem isClosed_phaseClass [Nonempty n] (h : Matrix.unitaryGroup n ℂ) :
    IsClosed {W : Matrix.unitaryGroup n ℂ |
      ∃ c : ℂ, (W : Matrix n n ℂ) = c • (h : Matrix n n ℂ)} := by
  obtain ⟨a⟩ := ‹Nonempty n›
  have hset : {W : Matrix.unitaryGroup n ℂ | ∃ c : ℂ,
      (W : Matrix n n ℂ) = c • (h : Matrix n n ℂ)} =
      ⋂ i, ⋂ j, {W : Matrix.unitaryGroup n ℂ |
        ((W : Matrix n n ℂ) * (h : Matrix n n ℂ)ᴴ) i j =
          if i = j then ((W : Matrix n n ℂ) * (h : Matrix n n ℂ)ᴴ) a a else 0} := by
    ext W
    simp only [Set.mem_iInter]
    constructor
    · rintro ⟨c, hc⟩ i j
      change _ = _
      rw [hc, Matrix.smul_mul, mul_conjTranspose_self' h.property]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro hW
      refine ⟨((W : Matrix n n ℂ) * (h : Matrix n n ℂ)ᴴ) a a, ?_⟩
      have hW' : ∀ i j, ((W : Matrix n n ℂ) * (h : Matrix n n ℂ)ᴴ) i j =
          if i = j then ((W : Matrix n n ℂ) * (h : Matrix n n ℂ)ᴴ) a a else 0 := hW
      generalize ((W : Matrix n n ℂ) * (h : Matrix n n ℂ)ᴴ) a a = m at hW' ⊢
      have hsc : (W : Matrix n n ℂ) * (h : Matrix n n ℂ)ᴴ = m • 1 := by
        ext i j
        rw [hW' i j, Matrix.smul_apply, Matrix.one_apply]
        split_ifs <;> simp
      calc (W : Matrix n n ℂ) = (W : Matrix n n ℂ) * ((h : Matrix n n ℂ)ᴴ * h) := by
            rw [conjTranspose_mul_self' h.property, Matrix.mul_one]
        _ = ((W : Matrix n n ℂ) * (h : Matrix n n ℂ)ᴴ) * h := (Matrix.mul_assoc _ _ _).symm
        _ = _ := by rw [hsc, Matrix.smul_mul, Matrix.one_mul]
  rw [hset]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq ?_ ?_
  · have hc : Continuous fun W : Matrix.unitaryGroup n ℂ ↦
        (W : Matrix n n ℂ) * (h : Matrix n n ℂ)ᴴ :=
      continuous_subtypeVal.matrix_mul continuous_const
    exact (continuous_apply j).comp ((continuous_apply i).comp hc)
  · split_ifs
    · have hc : Continuous fun W : Matrix.unitaryGroup n ℂ ↦
          (W : Matrix n n ℂ) * (h : Matrix n n ℂ)ᴴ :=
        continuous_subtypeVal.matrix_mul continuous_const
      exact (continuous_apply a).comp ((continuous_apply a).comp hc)
    · exact continuous_const

/-- Finiteness modulo phases passes to the closure. -/
theorem FiniteModPhases.closure [Nonempty n] {S : Set (Matrix.unitaryGroup n ℂ)}
    (hS : FiniteModPhases S) : FiniteModPhases (closure S) := by
  obtain ⟨F, hF⟩ := hS
  refine ⟨F, fun g hg ↦ ?_⟩
  have hclosed : IsClosed (⋃ h ∈ F, {W : Matrix.unitaryGroup n ℂ | ∃ c : ℂ,
      (W : Matrix n n ℂ) = c • (h : Matrix n n ℂ)}) :=
    F.finite_toSet.isClosed_biUnion fun h _ ↦ isClosed_phaseClass h
  have hsub : S ⊆ ⋃ h ∈ F, {W : Matrix.unitaryGroup n ℂ | ∃ c : ℂ,
      (W : Matrix n n ℂ) = c • (h : Matrix n n ℂ)} := fun W hW ↦ by
    obtain ⟨h, hh, c, hc⟩ := hF W hW
    exact Set.mem_biUnion hh ⟨c, hc⟩
  have hg' := closure_minimal hsub hclosed hg
  obtain ⟨h, hh, c, hc⟩ := Set.mem_iUnion₂.mp hg'
  exact ⟨h, hh, c, hc⟩

/-- A unitary `U` none of whose positive powers is a scalar matrix has infinitely many powers
modulo phases. -/
theorem not_finiteModPhases_of_pow [Nonempty n] {S : Set (Matrix.unitaryGroup n ℂ)}
    {U : Matrix.unitaryGroup n ℂ} (hU : ∀ k : ℕ, U ^ k ∈ S)
    (hpow : ∀ m : ℕ, 0 < m → ∀ c : ℂ, ((U ^ m : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) ≠ c • 1) :
    ¬ FiniteModPhases S := by
  rintro ⟨F, hF⟩
  choose f hfF c hc using fun k : ℕ ↦ hF (U ^ k) (hU k)
  let f' : ℕ → F := fun k ↦ ⟨f k, hfF k⟩
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite f'
  have hfeq : f a = f b := congrArg Subtype.val heq
  -- `c k ≠ 0` since `U ^ k` is invertible.
  have hc0 : ∀ k, c k ≠ 0 := fun k h0 ↦ by
    have h1 := hc k
    rw [h0, zero_smul] at h1
    have h2 := conjTranspose_mul_self' (U ^ k).property
    rw [h1, Matrix.conjTranspose_zero, Matrix.zero_mul] at h2
    exact zero_ne_one h2
  -- Both are phase multiples of the same unitary.
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm heq.symm hfeq.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
  have hsplit : U ^ b = U ^ (b - a) * U ^ a := by
    rw [← pow_add, Nat.sub_add_cancel hlt.le]
  apply hpow (b - a) (Nat.sub_pos_of_lt hlt) (c b / c a)
  have hb : ((U ^ b : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) =
      (c b / c a) • ((U ^ a : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) := by
    rw [hc b, hc a, ← hfeq, smul_smul, div_mul_cancel₀ _ (hc0 a)]
  have hsplit' : ((U ^ b : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) =
      ((U ^ (b - a) : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) *
        ((U ^ a : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) := by
    rw [hsplit, Submonoid.coe_mul]
  have hUa := mul_conjTranspose_self' (U ^ a).property
  calc ((U ^ (b - a) : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ)
      = ((U ^ (b - a) : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) *
          (((U ^ a : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) *
            ((U ^ a : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ)ᴴ) := by
        rw [hUa, Matrix.mul_one]
    _ = ((U ^ b : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) *
          ((U ^ a : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ)ᴴ := by
        rw [hsplit', Matrix.mul_assoc]
    _ = (c b / c a) • 1 := by rw [hb, Matrix.smul_mul, hUa]

/-- The diagonal unitary with phase `e^{iθ}` on the basis state `a` and `1` elsewhere. -/
noncomputable def phaseAt (a : n) (θ : ℝ) : Matrix n n ℂ :=
  Matrix.diagonal fun i ↦ if i = a then Complex.exp (θ * Complex.I) else 1

theorem phaseAt_mem_unitaryGroup (a : n) (θ : ℝ) :
    phaseAt a θ ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, phaseAt, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  rw [Pi.star_apply]
  by_cases h : i = a
  · simp only [h, ↓reduceIte]
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I]
    simp
  · simp [h]

/-- **`U(d)` is not finite modulo phases** for `d ≥ 2`: the phase gates `phaseAt a (1/(k+1))`
are pairwise inequivalent. -/
theorem not_finiteModPhases_univ {a b : n} (hab : a ≠ b) :
    ¬ FiniteModPhases (Set.univ : Set (Matrix.unitaryGroup n ℂ)) := by
  rintro ⟨F, hF⟩
  let D : ℕ → Matrix.unitaryGroup n ℂ := fun k ↦
    ⟨phaseAt a (1 / ((k : ℝ) + 1)), phaseAt_mem_unitaryGroup a _⟩
  choose f hfF c hc using fun k : ℕ ↦ hF (D k) (Set.mem_univ _)
  let f' : ℕ → F := fun k ↦ ⟨f k, hfF k⟩
  obtain ⟨k, l, hkl, heq⟩ := Finite.exists_ne_map_eq_of_infinite f'
  have hfeq : f k = f l := congrArg Subtype.val heq
  have hk := hc k
  have hl := hc l
  -- The entry at `b` gives `c k (f k) b b = 1 = c l (f l) b b`.
  have hb_k := congrFun (congrFun hk b) b
  have hb_l := congrFun (congrFun hl b) b
  have ha_k := congrFun (congrFun hk a) a
  have ha_l := congrFun (congrFun hl a) a
  simp only [D, phaseAt, Matrix.diagonal_apply_eq, hab.symm, ↓reduceIte,
    Matrix.smul_apply, smul_eq_mul] at hb_k hb_l ha_k ha_l
  rw [hfeq] at hb_k ha_k
  -- `c k = c l` from the `b` entries.
  have hfb : (f l : Matrix n n ℂ) b b ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hb_l; simp at hb_l
  have hckl : c k = c l := mul_right_cancel₀ hfb (hb_k.symm.trans hb_l)
  have hexp : Complex.exp (((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((1 / ((l : ℝ) + 1) : ℝ) : ℂ) * Complex.I) := by
    rw [ha_k, ha_l, hckl]
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him := congrArg Complex.im hm
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re,
    mul_zero, add_zero, mul_one, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
    Complex.mul_re, zero_mul, sub_zero, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_im]
    at him
  have hk1 : 0 < 1 / ((k : ℝ) + 1) := by positivity
  have hl1 : 0 < 1 / ((l : ℝ) + 1) := by positivity
  have hk2 : 1 / ((k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hl2 : 1 / ((l : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  have hm0 : m = 0 := by
    by_contra hm0
    have hpi := Real.two_le_pi
    rcases lt_or_gt_of_ne hm0 with hneg | hpos
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      nlinarith
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hpos
      nlinarith
  rw [hm0] at him
  simp only [Int.cast_zero, zero_mul, add_zero] at him
  have hkl' : (k : ℝ) = l := by
    have := him
    field_simp at this
    linarith
  exact hkl (by exact_mod_cast hkl')

/-! ### Infinitely many phase classes give a nonzero Lie algebra -/

open scoped Matrix.Norms.L2Operator in
/-- **A subgroup with infinitely many phase classes has a nonzero Lie algebra.** If `K ≤ U(d)`
contains all scalar unitaries and is not finite modulo phases, there is a nonzero traceless
skew-Hermitian `X` with `exp(tX)` in the closure of `K` for every real `t`. -/
theorem exists_mem_lieAlgebra_of_not_finiteModPhases [Nonempty n]
    {K : Subgroup (Matrix.unitaryGroup n ℂ)}
    (hphase : ∀ g : Matrix.unitaryGroup n ℂ, (∃ c : ℂ, (g : Matrix n n ℂ) = c • 1) → g ∈ K)
    (hK : ¬ FiniteModPhases (K : Set (Matrix.unitaryGroup n ℂ))) :
    ∃ X ∈ lieAlgebra K, X ≠ 0 ∧ X.trace = 0 := by
  let _ : NormedSpace ℝ (Matrix n n ℂ) := NormedSpace.restrictScalars ℝ ℂ (Matrix n n ℂ)
  have _ : ProperSpace (Matrix n n ℂ) := FiniteDimensional.proper ℝ (Matrix n n ℂ)
  -- Step 1: a sequence of pairwise inequivalent elements.
  have hseq : ∀ s : Finset (Matrix.unitaryGroup n ℂ), (∀ x ∈ s, x ∈ K) →
      ∃ y, y ∈ K ∧ ∀ x ∈ s, ¬ ∃ c : ℂ, (y : Matrix n n ℂ) = c • (x : Matrix n n ℂ) := by
    intro s _
    by_contra h
    push Not at h
    exact hK ⟨s, fun g hg ↦ h g hg⟩
  obtain ⟨g, hgK, hgr⟩ := exists_seq_of_forall_finset_exists (· ∈ K)
    (fun x y ↦ ¬ ∃ c : ℂ, (y : Matrix n n ℂ) = c • (x : Matrix n n ℂ)) hseq
  -- Step 2: a convergent subsequence, and quotients of consecutive terms.
  obtain ⟨M₀, hM₀, φ, hφ, hφt⟩ := (EastinKnill.isCompact_unitaryGroup n).tendsto_subseq
    (x := fun k ↦ (g k : Matrix n n ℂ)) (fun k ↦ (g k).property)
  let v : ℕ → Matrix.unitaryGroup n ℂ := fun k ↦ g (φ (k + 1)) * (g (φ k))⁻¹
  have hvK : ∀ k, v k ∈ K := fun k ↦ mul_mem (hgK _) (inv_mem (hgK _))
  have hvcoe : ∀ k, (v k : Matrix n n ℂ) = (g (φ (k + 1)) : Matrix n n ℂ) *
      (g (φ k) : Matrix n n ℂ)ᴴ := fun k ↦ by
    rw [Submonoid.coe_mul, coe_inv']
  have hv_tend : Tendsto (fun k ↦ (v k : Matrix n n ℂ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k ↦ (g (φ (k + 1)) : Matrix n n ℂ)) atTop (𝓝 M₀) :=
      hφt.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun k ↦ (g (φ k) : Matrix n n ℂ)ᴴ) atTop (𝓝 M₀ᴴ) :=
      (continuous_id.matrix_conjTranspose.tendsto _).comp hφt
    simp_rw [hvcoe]
    have h := h1.mul h2
    rwa [show M₀ * M₀ᴴ = 1 from mul_conjTranspose_self' hM₀] at h
  have hv_ns : ∀ k (c : ℂ), (v k : Matrix n n ℂ) ≠ c • 1 := by
    intro k c hc
    apply hgr (φ k) (φ (k + 1)) (hφ (Nat.lt_succ_self k))
    refine ⟨c, ?_⟩
    calc (g (φ (k + 1)) : Matrix n n ℂ)
        = (g (φ (k + 1)) : Matrix n n ℂ) * ((g (φ k) : Matrix n n ℂ)ᴴ * g (φ k)) := by
          rw [conjTranspose_mul_self' (g (φ k)).property, Matrix.mul_one]
      _ = (v k : Matrix n n ℂ) * g (φ k) := by rw [hvcoe, Matrix.mul_assoc]
      _ = c • (g (φ k) : Matrix n n ℂ) := by rw [hc, Matrix.smul_mul, Matrix.one_mul]
  -- Step 3: normalise the phase so that the trace is real.
  let τ : ℕ → ℂ := fun k ↦ (v k : Matrix n n ℂ).trace
  have hd : ((1 : Matrix n n ℂ).trace) = (Fintype.card n : ℂ) := by
    simp [Matrix.trace_one]
  have hdpos : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hτ : Tendsto τ atTop (𝓝 (Fintype.card n : ℂ)) := by
    rw [← hd]
    exact (continuous_id.matrix_trace.tendsto _).comp hv_tend
  have hd0 : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hstar : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  let c : ℕ → ℂ := fun k ↦ if τ k = 0 then 1 else star (τ k) / (‖τ k‖ : ℂ)
  have hc_norm : ∀ k, star (c k) * c k = 1 := by
    intro k
    by_cases h0 : τ k = 0
    · simp [c, h0]
    · simp only [c, h0, ↓reduceIte]
      have hn : (‖τ k‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
      have hsr : star (‖τ k‖ : ℂ) = (‖τ k‖ : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
      rw [star_div₀, star_star, hsr, div_mul_div_comm, mul_comm (τ k), hstar,
        Complex.ofReal_pow, ← sq, div_self (pow_ne_zero 2 hn)]
  have hc_re : ∀ k, (c k * τ k).im = 0 := by
    intro k
    by_cases h0 : τ k = 0
    · simp [c, h0]
    · simp only [c, h0, ↓reduceIte]
      rw [div_mul_eq_mul_div, hstar, ← Complex.ofReal_div, Complex.ofReal_im]
  have hc_tend : Tendsto c atTop (𝓝 1) := by
    have hne : ∀ᶠ k in atTop, τ k ≠ 0 := hτ.eventually_ne hd0
    have hnd : (‖(Fintype.card n : ℂ)‖ : ℂ) ≠ 0 := by
      rw [Complex.norm_natCast]; exact_mod_cast hdpos.ne'
    have hlim : Tendsto (fun k ↦ star (τ k) / (‖τ k‖ : ℂ)) atTop
        (𝓝 (star (Fintype.card n : ℂ) / (‖(Fintype.card n : ℂ)‖ : ℂ))) := by
      refine ((continuous_star.tendsto _).comp hτ).div ?_ hnd
      exact (Complex.continuous_ofReal.tendsto _).comp ((continuous_norm.tendsto _).comp hτ)
    have hval : star (Fintype.card n : ℂ) / (‖(Fintype.card n : ℂ)‖ : ℂ) = 1 := by
      rw [Complex.norm_natCast, star_natCast]
      exact div_self (by exact_mod_cast hdpos.ne')
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [hne] with k hk
    simp [c, hk]
  let pc : ℕ → Matrix.unitaryGroup n ℂ := fun k ↦ ⟨c k • 1, by
    rw [Matrix.mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, mul_one,
      mul_comm, hc_norm k, one_smul]⟩
  let w : ℕ → Matrix.unitaryGroup n ℂ := fun k ↦ pc k * v k
  have hwK : ∀ k, w k ∈ K := fun k ↦ mul_mem (hphase _ ⟨c k, rfl⟩) (hvK k)
  have hwcoe : ∀ k, (w k : Matrix n n ℂ) = c k • (v k : Matrix n n ℂ) := fun k ↦ by
    simp [w, pc]
  have hw_tend : Tendsto (fun k ↦ (w k : Matrix n n ℂ)) atTop (𝓝 1) := by
    simp_rw [hwcoe]
    simpa using hc_tend.smul hv_tend
  have hw_ne : ∀ k, (w k : Matrix n n ℂ) ≠ 1 := by
    intro k h1
    have hc0 : c k ≠ 0 := fun h0 ↦ by have := hc_norm k; rw [h0] at this; simp at this
    apply hv_ns k (c k)⁻¹
    rw [← h1, hwcoe, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have hw_tr : ∀ k, ((w k : Matrix n n ℂ).trace).im = 0 := fun k ↦ by
    rw [hwcoe, Matrix.trace_smul, smul_eq_mul]
    exact hc_re k
  -- Step 4: normalise and extract a unit tangent direction.
  let ε : ℕ → ℝ := fun k ↦ ‖(w k : Matrix n n ℂ) - 1‖
  have hε : ∀ k, 0 < ε k := fun k ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (hw_ne k))
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    have := (hw_tend.sub (tendsto_const_nhds (x := (1 : Matrix n n ℂ)))).norm
    simpa [ε] using this
  obtain ⟨A, hAdef⟩ : ∃ A : ℕ → Matrix n n ℂ,
      A = fun k ↦ (ε k)⁻¹ • ((w k : Matrix n n ℂ) - 1) := ⟨_, rfl⟩
  have hA_sphere : ∀ k, A k ∈ Metric.sphere (0 : Matrix n n ℂ) 1 := fun k ↦ by
    rw [Metric.mem_sphere, dist_zero_right, hAdef]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hε k).le), inv_mul_cancel₀ (hε k).ne']
  obtain ⟨X, hX_sphere, ψ, hψ, hψt⟩ :=
    (isCompact_sphere (0 : Matrix n n ℂ) 1).tendsto_subseq hA_sphere
  have hX0 : X ≠ 0 := by
    intro h0
    rw [h0, Metric.mem_sphere, dist_self] at hX_sphere
    exact zero_ne_one hX_sphere
  have hεψ : Tendsto (fun k ↦ ε (ψ k)) atTop (𝓝 0) := hε0.comp hψ.tendsto_atTop
  have hw_eq : ∀ k, (w k : Matrix n n ℂ) = 1 + ε k • A k := fun k ↦ by
    rw [hAdef]
    dsimp only
    rw [smul_inv_smul₀ (hε k).ne', add_sub_cancel]
  -- Step 5: `X` is skew-Hermitian.
  have hXs : Xᴴ = -X := by
    have hA_ct : Tendsto (fun k ↦ (A (ψ k))ᴴ) atTop (𝓝 Xᴴ) :=
      (continuous_id.matrix_conjTranspose.tendsto _).comp hψt
    have hzero : ∀ k, (A k)ᴴ + A k + ε k • ((A k)ᴴ * A k) = 0 := fun k ↦ by
      have hu1 : (w k : Matrix n n ℂ)ᴴ * (w k : Matrix n n ℂ) = 1 :=
        conjTranspose_mul_self' (w k).property
      rw [hw_eq k, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
        Matrix.conjTranspose_smul, star_trivial, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_smul, smul_smul] at hu1
      have hsub : ε k • ((A k)ᴴ + A k + ε k • ((A k)ᴴ * A k)) = 0 := by
        rw [smul_add, smul_add, smul_smul]
        have hrearr : 1 + ε k • A k + (ε k • (A k)ᴴ + (ε k * ε k) • ((A k)ᴴ * A k)) - 1 =
            ε k • (A k)ᴴ + ε k • A k + (ε k * ε k) • ((A k)ᴴ * A k) := by abel
        rw [← hrearr, hu1, sub_self]
      exact (smul_eq_zero.mp hsub).resolve_left (hε k).ne'
    have hlim : Tendsto (fun k ↦ (A (ψ k))ᴴ + A (ψ k) + ε (ψ k) • ((A (ψ k))ᴴ * A (ψ k)))
        atTop (𝓝 (Xᴴ + X + (0 : ℝ) • (Xᴴ * X))) :=
      (hA_ct.add hψt).add (hεψ.smul (hA_ct.mul hψt))
    have hconst : Tendsto (fun k ↦ (A (ψ k))ᴴ + A (ψ k) + ε (ψ k) • ((A (ψ k))ᴴ * A (ψ k)))
        atTop (𝓝 0) := by
      simp_rw [hzero]
      exact tendsto_const_nhds
    have hsum : Xᴴ + X = 0 := by
      have h0 := tendsto_nhds_unique hconst hlim
      simpa using h0.symm
    exact eq_neg_of_add_eq_zero_left hsum
  -- Step 6: `X` is traceless.
  have hXtr : X.trace = 0 := by
    have htr_tend : Tendsto (fun k ↦ ((A (ψ k)).trace).im) atTop (𝓝 (X.trace.im)) :=
      (Complex.continuous_im.tendsto _).comp ((continuous_id.matrix_trace.tendsto _).comp hψt)
    have htr0 : ∀ k, ((A k).trace).im = 0 := fun k ↦ by
      rw [hAdef]
      dsimp only
      rw [Matrix.trace_smul, Matrix.trace_sub, Complex.real_smul, Complex.mul_im,
        Complex.sub_im, hw_tr k, hd]
      simp
    have him : X.trace.im = 0 := by
      simp_rw [htr0] at htr_tend
      exact tendsto_nhds_unique tendsto_const_nhds htr_tend |>.symm
    have hre : X.trace.re = 0 := by
      have h1 : Xᴴ.trace = star X.trace := Matrix.trace_conjTranspose X
      rw [hXs, Matrix.trace_neg] at h1
      have h2 := congrArg Complex.re h1
      simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at h2
      linarith
    exact Complex.ext hre him
  -- Step 7: `X` lies in the Lie algebra.
  refine ⟨X, ⟨hXs, fun t ↦ ?_⟩, hX0, hXtr⟩
  exact exists_mem_exp_of_tangent K.isClosed_topologicalClosure
    (u := fun k ↦ w (ψ k)) (fun k ↦ K.le_topologicalClosure (hwK _))
    (fun k ↦ hε (ψ k)) hεψ (by rw [hAdef] at hψt; exact hψt) hXs t

end ClosedSubgroupTangent
