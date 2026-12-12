/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.SpectralGapMixing
import FTQCLean.ForMathlib.LinearAlgebra.RegularTraceBound
import FTQCLean.ForMathlib.LinearAlgebra.DiameterEigenvalues

/-!
# Chung's spectral diameter bound

Let `G` be `d`-regular on `n` vertices, with adjacency eigenvalues `d = λ₀ ≥ λ₁ ≥ ⋯` and
`|λⱼ| ≤ β` for all `j ≥ 1`, where `β < d`.

* `walks_lower_bound`: the number of walks of length `k` between any two vertices satisfies
  `n · #walks ≥ dᵏ - (n - 1) βᵏ`. Write `e_v = 𝟙/n + w_v` with `w_v ⊥ 𝟙`, `‖w_v‖² = 1 - 1/n`;
  then `(Aᵏ)_{uv} = dᵏ/n + ⟨w_u, Aᵏ w_v⟩` and `|⟨w_u, Aᵏ w_v⟩| ≤ βᵏ (1 - 1/n)`.
* `dist_le` (**Chung 1989**): if `(n - 1) βᵏ < dᵏ` then every two vertices are joined by a walk
  of length exactly `k`; in particular `G` is connected with diameter at most `k`. So
  `diam G ≤ ⌈log(n - 1) / log(d/β)⌉`; expanders have logarithmic diameter.

## References

* F. R. K. Chung, *Diameters and eigenvalues*, J. AMS 2 (1989).
-/

open RCLike Module Finset

namespace ChungDiameter

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {n : ℕ} (hn : finrank ℝ (EuclideanSpace ℝ V) = n)
  (hG : (G.adjMatrix ℝ).toEuclideanLin.IsSymmetric) {d : ℕ}

set_option quotPrecheck false in
local notation "T" => (G.adjMatrix ℝ).toEuclideanLin

set_option quotPrecheck false in
local notation "𝟙" => SpectralRadiusDegrees.one (V := V)

/-- The component of `e_v` orthogonal to `𝟙`. -/
noncomputable def w (v : V) : EuclideanSpace ℝ V :=
  EuclideanSpace.single v 1 - ((Fintype.card V : ℝ)⁻¹) • 𝟙

omit [DecidableEq V] in
lemma inner_one_one : inner ℝ (𝟙) 𝟙 = Fintype.card V := by
  rw [real_inner_self_eq_norm_sq, SpectralRadiusDegrees.norm_sq_one]

lemma inner_one_single (v : V) : inner ℝ (𝟙) (EuclideanSpace.single v 1) = 1 := by
  rw [EuclideanSpace.inner_single_right]; simp [SpectralRadiusDegrees.one]

lemma inner_one_w [Nonempty V] (v : V) : inner ℝ (𝟙) (w v) = 0 := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [w, inner_sub_right, inner_smul_right, inner_one_single, inner_one_one]
  field_simp; ring

lemma norm_sq_w [Nonempty V] (v : V) : ‖w v‖ ^ 2 = 1 - (Fintype.card V : ℝ)⁻¹ := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← real_inner_self_eq_norm_sq, w, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, real_inner_comm 𝟙,
    inner_one_single, inner_one_one, EuclideanSpace.inner_single_left]
  have hs : (EuclideanSpace.single v (1 : ℝ)) v = 1 := by simp
  simp only [conj_trivial, hs, one_mul]
  field_simp; ring

lemma single_eq (v : V) :
    EuclideanSpace.single v 1 = ((Fintype.card V : ℝ)⁻¹) • 𝟙 + w v := by
  rw [w]; abel

lemma T_one (hreg : G.IsRegularOfDegree d) : T 𝟙 = ((d : ℝ) : ℝ) • 𝟙 := by
  ext v
  rw [SpectralRadiusDegrees.adj_one, hreg.degree_eq]
  simp [SpectralRadiusDegrees.one]

lemma pow_T_one (hreg : G.IsRegularOfDegree d) (k : ℕ) : (T ^ k) 𝟙 = ((d : ℝ) ^ k) • 𝟙 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, T_one G hreg, smul_smul, pow_succ]

include hG in
lemma inner_one_pow_w [Nonempty V] (hreg : G.IsRegularOfDegree d) (k : ℕ) (v : V) :
    inner ℝ (𝟙) ((T ^ k) (w v)) = 0 := by
  induction k with
  | zero => simpa using inner_one_w v
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact SpectralGapMixing.inner_apply_eq_zero hG (μ := d) (by
      rw [T_one G hreg]; simp) ih

include hG in
/-- **Spectral lower bound on walk counts**: `n (Aᵏ)_{uv} ≥ dᵏ - (n - 1) βᵏ`. -/
theorem walks_lower_bound (hreg : G.IsRegularOfDegree d) (hpos : 0 < n) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβd : β < d) (hβ : ∀ j : Fin n, j ≠ ⟨0, hpos⟩ → |hG.eigenvalues hn j| ≤ β) (k : ℕ)
    (u v : V) :
    (d : ℝ) ^ k - ((n : ℝ) - 1) * β ^ k ≤ n * (G.adjMatrix ℝ ^ k) u v := by
  have hcard : Fintype.card V = n := RegularTraceBound.card_eq hn
  have : Nonempty V := Fintype.card_pos_iff.1 (hcard ▸ hpos)
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hNpos : (0 : ℝ) < n := by exact_mod_cast hpos
  -- decompose `(Aᵏ)_{uv} = ⟨e_u, Tᵏ e_v⟩`
  have he : (G.adjMatrix ℝ ^ k) u v = inner ℝ (EuclideanSpace.single u 1)
      ((T ^ k) (EuclideanSpace.single v 1)) := by
    rw [EuclideanSpace.inner_single_left, DiameterEigenvalues.pow_apply_single]; simp
  have hdecomp : inner ℝ (EuclideanSpace.single u 1) ((T ^ k) (EuclideanSpace.single v 1)) =
      (d : ℝ) ^ k / n + inner ℝ (w u) ((T ^ k) (w v)) := by
    have h1 : inner ℝ (w u) 𝟙 = 0 := by rw [real_inner_comm, inner_one_w]
    rw [single_eq u, single_eq v, map_add, map_smul, pow_T_one G hreg]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, inner_one_one,
      inner_one_pow_w G hG hreg, h1, conj_trivial, hcard]
    field_simp
    ring
  -- the orthogonal part contracts by `βᵏ`
  have hsimple : ∀ j : Fin n, j ≠ ⟨0, hpos⟩ → hG.eigenvalues hn j ≠ (d : ℝ) := fun j hj h => by
    have := hβ j hj; rw [h, abs_of_nonneg (Nat.cast_nonneg _)] at this; linarith
  have hone0 : (𝟙) ≠ 0 := fun h => by
    have := congrArg (fun x : EuclideanSpace ℝ V => x (Classical.arbitrary V)) h
    simp [SpectralRadiusDegrees.one] at this
  have hTk := SpectralGapMixing.norm_pow_apply_le_of_orthogonal hn hG hone0 (μ := d)
    (by rw [T_one G hreg]; simp) hsimple hβ0 hβ k (inner_one_w v)
  have hcs := abs_real_inner_le_norm (w u) ((T ^ k) (w v))
  have hwu := norm_sq_w u
  have hwv := norm_sq_w v
  rw [hcard] at hwu hwv
  have hprod : ‖w u‖ * ‖w v‖ ≤ 1 - (n : ℝ)⁻¹ := by
    nlinarith [sq_nonneg (‖w u‖ - ‖w v‖)]
  have hb : |inner ℝ (w u) ((T ^ k) (w v))| ≤ β ^ k * (1 - (n : ℝ)⁻¹) := by
    calc _ ≤ ‖w u‖ * ‖(T ^ k) (w v)‖ := hcs
      _ ≤ ‖w u‖ * (β ^ k * ‖w v‖) := mul_le_mul_of_nonneg_left hTk (norm_nonneg _)
      _ = β ^ k * (‖w u‖ * ‖w v‖) := by ring
      _ ≤ β ^ k * (1 - (n : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hprod (pow_nonneg hβ0 k)
  rw [he, hdecomp]
  set X := inner ℝ (w u) ((T ^ k) (w v))
  have hX := (abs_le.1 hb).1
  have e : (n : ℝ) * (β ^ k * (1 - (n : ℝ)⁻¹)) = ((n : ℝ) - 1) * β ^ k := by
    field_simp
  have e2 : (n : ℝ) * ((d : ℝ) ^ k / n + X) = (d : ℝ) ^ k + n * X := by
    field_simp
  have h3 : -((n : ℝ) * (β ^ k * (1 - (n : ℝ)⁻¹))) ≤ n * X := by
    have := mul_le_mul_of_nonneg_left hX hNpos.le
    linarith
  rw [e2]
  linarith

include hG in
/-- **Chung's diameter bound**: if `(n - 1) βᵏ < dᵏ`, any two vertices are joined by a walk of
length `k`, so `dist(u, v) ≤ k`. -/
theorem dist_le (hreg : G.IsRegularOfDegree d) (hpos : 0 < n) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβd : β < d) (hβ : ∀ j : Fin n, j ≠ ⟨0, hpos⟩ → |hG.eigenvalues hn j| ≤ β) {k : ℕ}
    (hk : ((n : ℝ) - 1) * β ^ k < (d : ℝ) ^ k) (u v : V) :
    G.Reachable u v ∧ G.dist u v ≤ k := by
  have h := walks_lower_bound G hn hG hreg hpos hβ0 hβd hβ k u v
  have hpos' : 0 < (G.adjMatrix ℝ ^ k) u v := by
    have hNpos : (0 : ℝ) < n := by exact_mod_cast hpos
    by_contra hle
    push Not at hle
    nlinarith
  rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk] at hpos'
  obtain ⟨⟨p, hp⟩⟩ := Fintype.card_pos_iff.1 (by exact_mod_cast hpos')
  simp only [Set.mem_ofPred_eq] at hp
  exact ⟨p.reachable, hp ▸ G.dist_le p⟩

end ChungDiameter
