/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.QuantumTannerStall

/-!
# The stalled decoder with noise

Theorem 12 of Leverrier–Zémor, with noise: the decoder is stalled on `W + N`, where `W` has a
line decomposition of small norm and `N` is arbitrary. Then the minimum norm of a decomposition
of `W` is `O(|N|)`. With `N = 0` this recovers `QuantumTanner.Decomp.eq_zero_of_stalled`. This is
the step behind single-shot decoding: noisy syndromes produce a noisy mismatch, and the decoder
stops with a residual mismatch whose line part is controlled by the noise.

The proof follows `QuantumTanner.Decomp.eq_zero_of_stalled`. Each local inequality gains a noise
term, and two new kinds of exceptional vertices appear, counted by the noise:

* **noisy vertices**, whose view of `N` has weight at least `w`: at most `|N| / w` per type;
* **noisy columns and rows**, meeting `N` in at least `κ` places: at most `|N| / κ` per type.

## Main results

* `QuantumTanner.Decomp.stall_own_noisy`: Lemma 14 with noise.
* `QuantumTanner.Decomp.lt_card_rowNbr_noisy`, `QuantumTanner.Decomp.lt_card_colNbr_noisy`.
* `QuantumTanner.Decomp.norm_le_of_stalled_noisy`: the noisy Theorem 12.
* `QuantumTanner.Decomp.norm_le_of_stalled_noisy_large_degree`: for large degree the residual
  norm is at most `(96 / (ε ρ α) + 128 / (ε δ)) |N|`.
-/

open Finset LinearCode

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}
variable {CA : LinearCode F2 A} {CB : LinearCode F2 B}

/-! ### More overlaps -/

section Generic

variable {ι : Type*} [Fintype ι]

theorem ov_add_le_right (x y z : ι → F2) : SingleShot.ov x (y + z) ≤
    SingleShot.ov x y + SingleShot.ov x z := by
  classical
  unfold SingleShot.ov
  refine (Finset.card_le_card fun p hp => ?_).trans (Finset.card_union_le _ _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    Pi.add_apply] at hp ⊢
  by_contra h
  push Not at h
  have hy := h.1 hp.1
  have hz := h.2 hp.1
  exact hp.2 (by rw [hy, hz, add_zero])

theorem ov_le_right (x y : ι → F2) : SingleShot.ov x y ≤ hammingNorm y := by
  rw [ov_comm]; exact ov_le_left y x

/-- `|x| ≤ ov(x + r + o + n, x) + ov(x, r) + ov(x, o) + ov(x, n)`. -/
theorem ov_add4_ge (x r o n : ι → F2) :
    hammingNorm x ≤ SingleShot.ov (x + r + o + n) x + SingleShot.ov x r + SingleShot.ov x o +
    SingleShot.ov x n := by
  have h1 := ov_add3_ge x r (o + n)
  have h2 := ov_add_le_right x o n
  rw [← add_assoc] at h1
  omega

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

omit [DecidableEq ι₁] in
/-- A column meets `n` only inside the column `b` of `n`. -/
theorem ov_colPart_le_colPart (c n : ι₁ × ι₂ → F2) (b : ι₂) :
    SingleShot.ov (colPart c b) n ≤ hammingNorm (colPart n b) := by
  unfold SingleShot.ov hammingNorm
  refine Finset.card_le_card fun p hp => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  have := (colPart_ne hp.1).1
  simpa [colPart, this] using hp.2

omit [DecidableEq ι₂] in
/-- A row meets `n` only inside the row `a` of `n`. -/
theorem ov_rowPart_le_rowPart (r n : ι₁ × ι₂ → F2) (a : ι₁) :
    SingleShot.ov (rowPart r a) n ≤ hammingNorm (rowPart n a) := by
  unfold SingleShot.ov hammingNorm
  refine Finset.card_le_card fun p hp => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  have := (rowPart_ne hp.1).1
  simpa [rowPart, this] using hp.2

omit [DecidableEq ι₁] in
/-- The columns of an array partition its support. -/
theorem sum_hammingNorm_colPart (y : ι₁ × ι₂ → F2) :
    ∑ b, hammingNorm (colPart y b) = hammingNorm y := by
  unfold hammingNorm
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, colPart]
  by_cases h : p.2 = b <;> simp [h]

omit [DecidableEq ι₂] in
/-- The rows of an array partition its support. -/
theorem sum_hammingNorm_rowPart (y : ι₁ × ι₂ → F2) :
    ∑ a, hammingNorm (rowPart y a) = hammingNorm y := by
  unfold hammingNorm
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowPart]
  by_cases h : p.1 = a <;> simp [h]

end Generic

/-! ### Counting the noise -/

/-- The vertices of type `σ` whose view of `N` has weight at least `w`. -/
noncomputable def noisyV (N : Sq A B → F2) (w : ℝ) (σ : Bool × Bool) : Finset G :=
  {h | w ≤ (hammingNorm (vw σ h N) : ℝ)}

omit [DecidableEq G] in
theorem card_noisyV_le (N : Sq A B → F2) {w : ℝ} (σ : Bool × Bool) :
    w * #(noisyV N w σ) ≤ hammingNorm N := by
  classical
  calc w * #(noisyV N w σ) = ∑ h ∈ noisyV N w σ, w := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ h ∈ noisyV N w σ, (hammingNorm (vw σ h N) : ℝ) :=
        Finset.sum_le_sum fun h hh => (Finset.mem_filter.1 hh).2
    _ ≤ ∑ h, (hammingNorm (vw σ h N) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => Nat.cast_nonneg _)
    _ = hammingNorm N := by
        rw [← Nat.cast_sum]
        exact_mod_cast sum_univ_hammingNorm_view (isChart_chart σ) N

/-- The noisy columns at the vertices of type `σ`: pairs `(h, b)` whose column `b` of the view of
`N` has weight at least `κ`. -/
noncomputable def noisyCol (N : Sq A B → F2) (κ : ℝ) (σ : Bool × Bool) : Finset (G × B) :=
  {e | κ ≤ (hammingNorm (colPart (vw σ e.1 N) e.2) : ℝ)}

/-- The noisy rows at the vertices of type `σ`. -/
noncomputable def noisyRow (N : Sq A B → F2) (κ : ℝ) (σ : Bool × Bool) : Finset (G × A) :=
  {e | κ ≤ (hammingNorm (rowPart (vw σ e.1 N) e.2) : ℝ)}

theorem card_noisyCol_le (N : Sq A B → F2) {κ : ℝ} (σ : Bool × Bool) :
    κ * #(noisyCol N κ σ) ≤ hammingNorm N := by
  calc κ * #(noisyCol N κ σ) = ∑ e ∈ noisyCol N κ σ, κ := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ e ∈ noisyCol N κ σ, (hammingNorm (colPart (vw σ e.1 N) e.2) : ℝ) :=
        Finset.sum_le_sum fun e he => (Finset.mem_filter.1 he).2
    _ ≤ ∑ e : G × B, (hammingNorm (colPart (vw σ e.1 N) e.2) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => Nat.cast_nonneg _)
    _ = hammingNorm N := by
        rw [Fintype.sum_prod_type]
        simp only [← Nat.cast_sum, sum_hammingNorm_colPart]
        exact_mod_cast sum_univ_hammingNorm_view (isChart_chart σ) N

theorem card_noisyRow_le (N : Sq A B → F2) {κ : ℝ} (σ : Bool × Bool) :
    κ * #(noisyRow N κ σ) ≤ hammingNorm N := by
  calc κ * #(noisyRow N κ σ) = ∑ e ∈ noisyRow N κ σ, κ := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ e ∈ noisyRow N κ σ, (hammingNorm (rowPart (vw σ e.1 N) e.2) : ℝ) :=
        Finset.sum_le_sum fun e he => (Finset.mem_filter.1 he).2
    _ ≤ ∑ e : G × A, (hammingNorm (rowPart (vw σ e.1 N) e.2) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => Nat.cast_nonneg _)
    _ = hammingNorm N := by
        rw [Fintype.sum_prod_type]
        simp only [← Nat.cast_sum, sum_hammingNorm_rowPart]
        exact_mod_cast sum_univ_hammingNorm_view (isChart_chart σ) N

namespace Decomp

variable {W N : Sq A B → F2} (D : Decomp CA CB W) {ε ρ α : ℝ} {Δ : ℕ}

/-! ### Local inequalities with noise -/

/-- **Lemma 14 with noise**: `ε |y_v| < 2 ov(y_v, o_v) + 2 ov(y_v, n_v)` at an active vertex. -/
theorem stall_own_noisy (hs : Stalled CA CB (W + N) ε) {τ : Bool × Bool} {h : G}
    (h0 : D.own τ h ≠ 0) :
    ε * hammingNorm (D.own τ h) <
      2 * SingleShot.ov (D.own τ h) (D.oth τ h) + 2 * SingleShot.ov (D.own τ h) (vw τ h N) := by
  have h1 := hs.ov_lt τ h (D.own_mem τ h) h0
  rw [vw_add, D.vw_eq τ h] at h1
  have h3 := ov_add3_ge (D.own τ h) (D.oth τ h) (vw τ h N)
  have h1' : 2 * (SingleShot.ov (D.own τ h + D.oth τ h + vw τ h N) (D.own τ h) : ℝ) <
      (2 - ε) * hammingNorm (D.own τ h) := h1
  have h3' : (hammingNorm (D.own τ h) : ℝ) ≤ SingleShot.ov (D.own τ h + D.oth τ h + vw τ h N)
    (D.own τ h) +
      SingleShot.ov (D.own τ h) (D.oth τ h) + SingleShot.ov (D.own τ h)
      (vw τ h N) := by exact_mod_cast h3
  linarith

/-- A vertex that is neither heavy nor noisy carries fewer than `α Δ` lines; here
`w = ε ρ α Δ² / 4`. -/
theorem lnorm_lt_of_light_noisy (hD : D.IsMin) (hs : Stalled CA CB (W + N) ε) (hε : 0 < ε)
    (hρ : 0 < ρ) (hα : 0 < α) (hpe : IsProductExpanding CA CB ρ) (hA : A.card = Δ)
    (hB : B.card = Δ) (hΔ : 0 < Δ) {σ : Bool × Bool} {h : G}
    (hh : h ∉ D.heavy (ε * ρ * α * Δ ^ 2 / 4) σ)
    (hn : h ∉ noisyV N (ε * ρ * α * Δ ^ 2 / 4) σ) :
    (D.lnorm σ h : ℝ) < α * Δ := by
  by_cases h0 : D.own σ h = 0
  · rw [D.lnorm_eq_zero_of_own hD h0, Nat.cast_zero]
    positivity
  have hh' : (SingleShot.ov (D.own σ h) (D.oth σ h) : ℝ) < ε * ρ * α * Δ ^ 2 / 4 := by
    simpa [heavy] using hh
  have hn' : (hammingNorm (vw σ h N) : ℝ) < ε * ρ * α * Δ ^ 2 / 4 := by
    simpa [noisyV] using hn
  have hov : (SingleShot.ov (D.own σ h) (vw σ h N) : ℝ) ≤ hammingNorm (vw σ h N) := by
    exact_mod_cast ov_le_right _ _
  have h1 := D.stall_own_noisy hs h0
  have h2 := D.mul_lnorm_le hD hρ.le hpe hA hB σ h
  have h3 : (hammingNorm (D.own σ h) : ℝ) < ρ * α * Δ ^ 2 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left hc hε.le]
  have hρΔ : 0 < ρ * Δ := by positivity
  by_contra hc
  push Not at hc
  nlinarith [mul_le_mul_of_nonneg_left hc hρΔ.le]

/-- **Lemma 14 for a column, with noise.** -/
theorem lt_card_rowNbr_noisy (hs : Stalled CA CB (W + N) ε) (hε : 0 ≤ ε) {d : ℕ}
    (hdA : ∀ x ∈ CA, x ≠ 0 → d ≤ hammingNorm x) {τ : Bool × Bool} {v : G}
    (hv : (D.lnorm τ v : ℝ) < α * Δ) {b : B} (hb : b ∈ colSupp (D.cl τ v)) :
    ε * d / 2 - α * Δ - hammingNorm (colPart (vw τ v N) b) <
      #{a : A | rowNbr (flip2 τ) (colNbr τ v b) a ∈ D.act (diag τ)} := by
  set x := colPart (D.cl τ v) b
  have hxm : x ∈ productCode CA ⊤ := colPart_mem (D.cl_mem τ v) b
  have hx0 : x ≠ 0 := fun h0 => (Finset.mem_filter.1 hb).2 (by
    funext a
    have := congrFun h0 (a, b)
    simpa [x, colPart, col] using this)
  have h1 := hs.ov_lt τ v (Submodule.mem_sup_left hxm) hx0
  rw [vw_add, D.vw_eq] at h1
  have hc : SingleShot.ov (D.own τ v + D.oth τ v + vw τ v N) x =
    SingleShot.ov (x + D.rl τ v + D.oth τ v + vw τ v N) x :=
    ov_congr_left fun p hp => by
      simp only [own, Pi.add_apply, (colPart_ne hp).2, x]
  rw [hc] at h1
  have h3 := ov_add4_ge x (D.rl τ v) (D.oth τ v) (vw τ v N)
  have h4 : SingleShot.ov x (D.rl τ v) ≤ D.lnorm τ v :=
    (ov_colPart_le _ _ b).trans (Nat.le_add_left _ _)
  have h5 : SingleShot.ov x (D.oth τ v) ≤
      #{a : A | rowNbr (flip2 τ) (colNbr τ v b) a ∈ D.act (diag τ)} := by
    unfold SingleShot.ov
    refine Finset.card_le_card_of_injOn (fun p => p.1) (fun p hp => ?_)
      (fun p hp p' hp' h => ?_)
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hp ⊢
      obtain ⟨hpb, -⟩ := colPart_ne hp.1
      have := hp.2
      rcases p with ⟨a, b'⟩
      simp only at hpb ⊢
      subst hpb
      rw [D.oth_eq_own_corner] at this
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h0 => this (by simp [h0])⟩
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hp hp'
      exact Prod.ext h ((colPart_ne hp.1).1.trans (colPart_ne hp'.1).1.symm)
  have h5n := ov_colPart_le_colPart (D.cl τ v) (vw τ v N) b
  have h6 : d ≤ hammingNorm x := by
    have hcol : col (D.cl τ v) b ∈ CA := (D.cl_mem τ v).2 b
    have hne : col (D.cl τ v) b ≠ 0 := (Finset.mem_filter.1 hb).2
    exact (hdA _ hcol hne).trans (hammingNorm_col_le_colPart _ _)
  have h1' : 2 * (SingleShot.ov (x + D.rl τ v + D.oth τ v + vw τ v N) x : ℝ) <
    (2 - ε) * hammingNorm x := h1
  have h3' : (hammingNorm x : ℝ) ≤ SingleShot.ov (x + D.rl τ v + D.oth τ v + vw τ v N) x +
    SingleShot.ov x (D.rl τ v) +
      SingleShot.ov x (D.oth τ v) + SingleShot.ov x (vw τ v N) := by exact_mod_cast h3
  have h4' : (SingleShot.ov x (D.rl τ v) : ℝ) ≤ D.lnorm τ v := by exact_mod_cast h4
  have h5' : (SingleShot.ov x (D.oth τ v) : ℝ) ≤
      #{a : A | rowNbr (flip2 τ) (colNbr τ v b) a ∈ D.act (diag τ)} := by exact_mod_cast h5
  have h5n' : (SingleShot.ov x (vw τ v N) : ℝ) ≤ hammingNorm (colPart (vw τ v N) b) := by
    exact_mod_cast h5n
  have h6' : ε * d ≤ ε * hammingNorm x := mul_le_mul_of_nonneg_left (by exact_mod_cast h6) hε
  linarith

/-- **Lemma 14 for a row, with noise.** -/
theorem lt_card_colNbr_noisy (hs : Stalled CA CB (W + N) ε) (hε : 0 ≤ ε) {d : ℕ}
    (hdB : ∀ x ∈ CB, x ≠ 0 → d ≤ hammingNorm x) {τ : Bool × Bool} {v : G}
    (hv : (D.lnorm τ v : ℝ) < α * Δ) {a : A} (ha : a ∈ rowSupp (D.rl τ v)) :
    ε * d / 2 - α * Δ - hammingNorm (rowPart (vw τ v N) a) <
      #{b : B | colNbr (flip1 τ) (rowNbr τ v a) b ∈ D.act (diag τ)} := by
  set x := rowPart (D.rl τ v) a
  have hxm : x ∈ productCode ⊤ CB := rowPart_mem (D.rl_mem τ v) a
  have hx0 : x ≠ 0 := fun h0 => (Finset.mem_filter.1 ha).2 (by
    funext b
    have := congrFun h0 (a, b)
    simpa [x, rowPart, row] using this)
  have h1 := hs.ov_lt τ v (Submodule.mem_sup_right hxm) hx0
  rw [vw_add, D.vw_eq] at h1
  have hc : SingleShot.ov (D.own τ v + D.oth τ v + vw τ v N) x =
    SingleShot.ov (x + D.cl τ v + D.oth τ v + vw τ v N) x :=
    ov_congr_left fun p hp => by
      simp only [own, Pi.add_apply, (rowPart_ne hp).2, x]
      abel
  rw [hc] at h1
  have h3 := ov_add4_ge x (D.cl τ v) (D.oth τ v) (vw τ v N)
  have h4 : SingleShot.ov x (D.cl τ v) ≤ D.lnorm τ v :=
    (ov_rowPart_le _ _ a).trans (Nat.le_add_right _ _)
  have h5 : SingleShot.ov x (D.oth τ v) ≤
      #{b : B | colNbr (flip1 τ) (rowNbr τ v a) b ∈ D.act (diag τ)} := by
    unfold SingleShot.ov
    refine Finset.card_le_card_of_injOn (fun p => p.2) (fun p hp => ?_)
      (fun p hp p' hp' h => ?_)
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hp ⊢
      obtain ⟨hpa, -⟩ := rowPart_ne hp.1
      have := hp.2
      rcases p with ⟨a', b⟩
      simp only at hpa ⊢
      subst hpa
      rw [D.oth_eq_own_corner'] at this
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h0 => this (by simp [h0])⟩
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hp hp'
      exact Prod.ext ((rowPart_ne hp.1).1.trans (rowPart_ne hp'.1).1.symm) h
  have h5n := ov_rowPart_le_rowPart (D.rl τ v) (vw τ v N) a
  have h6 : d ≤ hammingNorm x := by
    have hrow : row (D.rl τ v) a ∈ CB := (D.rl_mem τ v).1 a
    have hne : row (D.rl τ v) a ≠ 0 := (Finset.mem_filter.1 ha).2
    exact (hdB _ hrow hne).trans (hammingNorm_row_le_rowPart _ _)
  have h1' : 2 * (SingleShot.ov (x + D.cl τ v + D.oth τ v + vw τ v N) x : ℝ) <
    (2 - ε) * hammingNorm x := h1
  have h3' : (hammingNorm x : ℝ) ≤ SingleShot.ov (x + D.cl τ v + D.oth τ v + vw τ v N) x +
    SingleShot.ov x (D.cl τ v) +
      SingleShot.ov x (D.oth τ v) + SingleShot.ov x (vw τ v N) := by exact_mod_cast h3
  have h4' : (SingleShot.ov x (D.cl τ v) : ℝ) ≤ D.lnorm τ v := by exact_mod_cast h4
  have h5' : (SingleShot.ov x (D.oth τ v) : ℝ) ≤
      #{b : B | colNbr (flip1 τ) (rowNbr τ v a) b ∈ D.act (diag τ)} := by exact_mod_cast h5
  have h5n' : (SingleShot.ov x (vw τ v N) : ℝ) ≤ hammingNorm (rowPart (vw τ v N) a) := by
    exact_mod_cast h5n
  have h6' : ε * d ≤ ε * hammingNorm x := mul_le_mul_of_nonneg_left (by exact_mod_cast h6) hε
  linarith

/-! ### Counting with noise -/

/-- **Light vertices with a column, with noise.** Here `E σ` is any set of exceptional vertices of
type `σ` outside of which vertices carry fewer than `α Δ` lines. A column of a light vertex either
is noisy or is a column of a vertex of `T`. -/
theorem card_lightCol_le_noisy (E : Bool × Bool → Finset G)
    (hlight : ∀ σ h, h ∉ E σ → (D.lnorm σ h : ℝ) < α * Δ)
    (hs : Stalled CA CB (W + N) ε) (hε : 0 ≤ ε) {d : ℕ}
    (hdA : ∀ x ∈ CA, x ≠ 0 → d ≤ hammingNorm x) (hB : B.card = Δ) (hα : 0 ≤ α)
    (τ : Bool × Bool) {κ m : ℝ} (hm : m ≤ ε * d / 2 - α * Δ - κ) :
    (#({v | v ∉ E τ ∧ D.cl τ v ≠ 0} : Finset G) : ℝ) ≤ #(noisyCol N κ τ) +
      α * Δ * #({u | m < #{a : A | rowNbr (flip2 τ) u a ∈ D.act (diag τ)}} : Finset G) +
        Δ * #(E (flip2 τ)) := by
  set L : Finset G := {v | v ∉ E τ ∧ D.cl τ v ≠ 0}
  set T : Finset G := {u | m < #{a : A | rowNbr (flip2 τ) u a ∈ D.act (diag τ)}}
  set H := E (flip2 τ)
  set P : Finset (G × B) := {e | e.1 ∈ L ∧ e.2 ∈ colSupp (D.cl τ e.1)}
  -- light vertices with their columns
  have h1 : #L ≤ #P := by
    rw [card_filter_prod L (fun v b => b ∈ colSupp (D.cl τ v)), Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun v hv => ?_
    have hne := (Finset.mem_filter.1 hv).2.2
    by_contra h0
    push Not at h0
    apply hne
    funext p
    refine eq_zero_of_not_mem_colSupp (fun hb => ?_) p.1
    have : 0 < #{b : B | b ∈ colSupp (D.cl τ v)} :=
      Finset.card_pos.2 ⟨p.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩⟩
    omega
  -- split off the noisy columns
  have hsplit := Finset.card_filter_add_card_filter_not (s := P)
    (fun e => e ∈ noisyCol N κ τ)
  have h2a : #(P.filter (fun e => e ∈ noisyCol N κ τ)) ≤ #(noisyCol N κ τ) :=
    Finset.card_le_card fun e he => (Finset.mem_filter.1 he).2
  -- move each quiet column to its column neighbour
  have h2 : #(P.filter (fun e => e ∉ noisyCol N κ τ)) ≤
      #{e : G × B | e.1 ∈ T ∧ e.2 ∈ colSupp (D.cl (flip2 τ) e.1)} := by
    refine Finset.card_le_card_of_injOn (fun e => (colNbr τ e.1 e.2, e.2)) (fun e he => ?_)
      (fun e he e' he' h => ?_)
    · have he' := Finset.mem_filter.1 (Finset.mem_coe.1 he)
      have hP := (Finset.mem_filter.1 he'.1).2
      simp only [Finset.coe_filter, Finset.mem_univ, true_and]
      have hvL := Finset.mem_filter.1 hP.1
      have hq : ¬ κ ≤ (hammingNorm (colPart (vw τ e.1 N) e.2) : ℝ) := by
        simpa [noisyCol] using he'.2
      push Not at hq
      refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have := D.lt_card_rowNbr_noisy hs hε hdA (hlight τ e.1 hvL.2.1) hP.2
        linarith
      · have hb := hP.2
        simp only [colSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        rwa [← D.col_cl]
    · simp only [Prod.mk.injEq] at h
      have hb : e.2 = e'.2 := h.2
      have hv : e.1 = e'.1 := by
        have := congrArg (fun g => colNbr (flip2 τ) g e.2) h.1
        simp only [colNbr_colNbr] at this
        rw [this, hb, colNbr_colNbr]
      exact Prod.ext hv hb
  -- columns at the vertices of `T`
  have h3 : (#{e : G × B | e.1 ∈ T ∧ e.2 ∈ colSupp (D.cl (flip2 τ) e.1)} : ℝ) ≤
      α * Δ * #T + Δ * #H := by
    rw [card_filter_prod T (fun u b => b ∈ colSupp (D.cl (flip2 τ) u))]
    push_cast
    have hle : ∀ u ∈ T, (#{b : B | b ∈ colSupp (D.cl (flip2 τ) u)} : ℝ) ≤
        α * Δ + Δ * (if u ∈ H then 1 else 0) := by
      intro u _
      have hc : #{b : B | b ∈ colSupp (D.cl (flip2 τ) u)} ≤ #(colSupp (D.cl (flip2 τ) u)) :=
        Finset.card_le_card fun b hb => (Finset.mem_filter.1 hb).2
      by_cases hu : u ∈ H
      · have : #{b : B | b ∈ colSupp (D.cl (flip2 τ) u)} ≤ Δ := by
          calc _ ≤ Fintype.card B := Finset.card_le_univ _
            _ = Δ := by rw [Fintype.card_coe, hB]
        have hαΔ : 0 ≤ α * Δ := by positivity
        simp only [hu, ↓reduceIte, mul_one]
        have : (#{b : B | b ∈ colSupp (D.cl (flip2 τ) u)} : ℝ) ≤ Δ := by exact_mod_cast this
        linarith
      · have hl := hlight (flip2 τ) u hu
        have hc' : (#{b : B | b ∈ colSupp (D.cl (flip2 τ) u)} : ℝ) ≤ D.lnorm (flip2 τ) u := by
          exact_mod_cast hc.trans (Nat.le_add_right _ _)
        simp only [hu, ↓reduceIte, mul_zero, add_zero]
        linarith
    calc _ ≤ ∑ u ∈ T, (α * Δ + Δ * (if u ∈ H then 1 else 0) : ℝ) := Finset.sum_le_sum hle
      _ = α * Δ * #T + Δ * #(T.filter (· ∈ H)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
            Finset.card_filter (fun u => u ∈ H) T]
          push_cast; ring
      _ ≤ α * Δ * #T + Δ * #H := by
          gcongr
          exact fun u hu => (Finset.mem_filter.1 hu).2
  have h12 : (#L : ℝ) ≤ #(noisyCol N κ τ) +
      #{e : G × B | e.1 ∈ T ∧ e.2 ∈ colSupp (D.cl (flip2 τ) e.1)} := by
    have : #L ≤ #(noisyCol N κ τ) +
        #{e : G × B | e.1 ∈ T ∧ e.2 ∈ colSupp (D.cl (flip2 τ) e.1)} := by omega
    exact_mod_cast this
  linarith

/-- **Light vertices with a row, with noise.** -/
theorem card_lightRow_le_noisy (E : Bool × Bool → Finset G)
    (hlight : ∀ σ h, h ∉ E σ → (D.lnorm σ h : ℝ) < α * Δ)
    (hs : Stalled CA CB (W + N) ε) (hε : 0 ≤ ε) {d : ℕ}
    (hdB : ∀ x ∈ CB, x ≠ 0 → d ≤ hammingNorm x) (hA : A.card = Δ) (hα : 0 ≤ α)
    (τ : Bool × Bool) {κ m : ℝ} (hm : m ≤ ε * d / 2 - α * Δ - κ) :
    (#({v | v ∉ E τ ∧ D.rl τ v ≠ 0} : Finset G) : ℝ) ≤ #(noisyRow N κ τ) +
      α * Δ * #({u | m < #{b : B | colNbr (flip1 τ) u b ∈ D.act (diag τ)}} : Finset G) +
        Δ * #(E (flip1 τ)) := by
  set L : Finset G := {v | v ∉ E τ ∧ D.rl τ v ≠ 0}
  set T : Finset G := {u | m < #{b : B | colNbr (flip1 τ) u b ∈ D.act (diag τ)}}
  set H := E (flip1 τ)
  set P : Finset (G × A) := {e | e.1 ∈ L ∧ e.2 ∈ rowSupp (D.rl τ e.1)}
  have h1 : #L ≤ #P := by
    rw [card_filter_prod L (fun v b => b ∈ rowSupp (D.rl τ v)), Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun v hv => ?_
    have hne := (Finset.mem_filter.1 hv).2.2
    by_contra h0
    push Not at h0
    apply hne
    funext p
    refine eq_zero_of_not_mem_rowSupp (fun hb => ?_) p.2
    have : 0 < #{b : A | b ∈ rowSupp (D.rl τ v)} :=
      Finset.card_pos.2 ⟨p.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩⟩
    omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := P)
    (fun e => e ∈ noisyRow N κ τ)
  have h2a : #(P.filter (fun e => e ∈ noisyRow N κ τ)) ≤ #(noisyRow N κ τ) :=
    Finset.card_le_card fun e he => (Finset.mem_filter.1 he).2
  have h2 : #(P.filter (fun e => e ∉ noisyRow N κ τ)) ≤
      #{e : G × A | e.1 ∈ T ∧ e.2 ∈ rowSupp (D.rl (flip1 τ) e.1)} := by
    refine Finset.card_le_card_of_injOn (fun e => (rowNbr τ e.1 e.2, e.2)) (fun e he => ?_)
      (fun e he e' he' h => ?_)
    · have he' := Finset.mem_filter.1 (Finset.mem_coe.1 he)
      have hP := (Finset.mem_filter.1 he'.1).2
      simp only [Finset.coe_filter, Finset.mem_univ, true_and]
      have hvL := Finset.mem_filter.1 hP.1
      have hq : ¬ κ ≤ (hammingNorm (rowPart (vw τ e.1 N) e.2) : ℝ) := by
        simpa [noisyRow] using he'.2
      push Not at hq
      refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have := D.lt_card_colNbr_noisy hs hε hdB (hlight τ e.1 hvL.2.1) hP.2
        linarith
      · have hb := hP.2
        simp only [rowSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        rwa [← D.row_rl]
    · simp only [Prod.mk.injEq] at h
      have hb : e.2 = e'.2 := h.2
      have hv : e.1 = e'.1 := by
        have := congrArg (fun g => rowNbr (flip1 τ) g e.2) h.1
        simp only [rowNbr_rowNbr] at this
        rw [this, hb, rowNbr_rowNbr]
      exact Prod.ext hv hb
  have h3 : (#{e : G × A | e.1 ∈ T ∧ e.2 ∈ rowSupp (D.rl (flip1 τ) e.1)} : ℝ) ≤
      α * Δ * #T + Δ * #H := by
    rw [card_filter_prod T (fun u b => b ∈ rowSupp (D.rl (flip1 τ) u))]
    push_cast
    have hle : ∀ u ∈ T, (#{b : A | b ∈ rowSupp (D.rl (flip1 τ) u)} : ℝ) ≤
        α * Δ + Δ * (if u ∈ H then 1 else 0) := by
      intro u _
      have hc : #{b : A | b ∈ rowSupp (D.rl (flip1 τ) u)} ≤ #(rowSupp (D.rl (flip1 τ) u)) :=
        Finset.card_le_card fun b hb => (Finset.mem_filter.1 hb).2
      by_cases hu : u ∈ H
      · have : #{b : A | b ∈ rowSupp (D.rl (flip1 τ) u)} ≤ Δ := by
          calc _ ≤ Fintype.card A := Finset.card_le_univ _
            _ = Δ := by rw [Fintype.card_coe, hA]
        have hαΔ : 0 ≤ α * Δ := by positivity
        simp only [hu, ↓reduceIte, mul_one]
        have : (#{b : A | b ∈ rowSupp (D.rl (flip1 τ) u)} : ℝ) ≤ Δ := by exact_mod_cast this
        linarith
      · have hl := hlight (flip1 τ) u hu
        have hc' : (#{b : A | b ∈ rowSupp (D.rl (flip1 τ) u)} : ℝ) ≤ D.lnorm (flip1 τ) u := by
          exact_mod_cast hc.trans (Nat.le_add_left _ _)
        simp only [hu, ↓reduceIte, mul_zero, add_zero]
        linarith
    calc _ ≤ ∑ u ∈ T, (α * Δ + Δ * (if u ∈ H then 1 else 0) : ℝ) := Finset.sum_le_sum hle
      _ = α * Δ * #T + Δ * #(T.filter (· ∈ H)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
            Finset.card_filter (fun u => u ∈ H) T]
          push_cast; ring
      _ ≤ α * Δ * #T + Δ * #H := by
          gcongr
          exact fun u hu => (Finset.mem_filter.1 hu).2
  have h12 : (#L : ℝ) ≤ #(noisyRow N κ τ) +
      #{e : G × A | e.1 ∈ T ∧ e.2 ∈ rowSupp (D.rl (flip1 τ) e.1)} := by
    have : #L ≤ #(noisyRow N κ τ) +
        #{e : G × A | e.1 ∈ T ∧ e.2 ∈ rowSupp (D.rl (flip1 τ) e.1)} := by omega
    exact_mod_cast this
  linarith

/-! ### The noisy Theorem 12 -/

omit [DecidableEq G] in
/-- A minimum-norm decomposition has at most `2 Δ` lines at each active vertex of types `00` and
`11`, and none elsewhere. -/
theorem norm_le_card_act (hD : D.IsMin) (hA : A.card = Δ) (hB : B.card = Δ) :
    D.norm ≤ 2 * Δ * (#(D.act (false, false)) + #(D.act (true, true))) := by
  have hl : ∀ τ, ∑ h, D.lnorm τ h ≤ 2 * Δ * #(D.act τ) := fun τ => by
    calc ∑ h, D.lnorm τ h = ∑ h ∈ D.act τ, D.lnorm τ h :=
          (Finset.sum_subset (Finset.subset_univ _) fun h _ hh =>
            D.lnorm_eq_zero_of_own hD (by simpa [act] using hh)).symm
      _ ≤ ∑ _h ∈ D.act τ, 2 * Δ := Finset.sum_le_sum fun h _ => by
          have hc : #(colSupp (D.cl τ h)) ≤ Δ := by
            calc _ ≤ Fintype.card B := Finset.card_le_univ _
              _ = Δ := by rw [Fintype.card_coe, hB]
          have hr : #(rowSupp (D.rl τ h)) ≤ Δ := by
            calc _ ≤ Fintype.card A := Finset.card_le_univ _
              _ = Δ := by rw [Fintype.card_coe, hA]
          simp only [lnorm]
          omega
      _ = 2 * Δ * #(D.act τ) := by rw [Finset.sum_const, smul_eq_mul]; ring
  have h0 := hl (false, false)
  have h1 := hl (true, true)
  rw [D.sum_lnorm] at h0 h1
  simp only [norm]
  dsimp only at h0 h1
  nlinarith

variable {lamA lamB : ℝ}

/-- **Leverrier–Zémor, Theorem 12, with noise.** If the decoder is stalled on `W + N` and `W` has a
minimum-norm decomposition of small norm, then each active set is bounded by a multiple of `|N|`.
Here `w = ε ρ α Δ² / 4` bounds the heavy and the noisy vertices, `κ` the noisy columns and rows,
and `m ≤ ε d / 2 - α Δ - κ`. With `N = 0` and `K < w² m²` this gives `W = 0`. -/
theorem mul_card_act_le_of_stalled_noisy (hD : D.IsMin) (hs : Stalled CA CB (W + N) ε)
    (hε : 0 < ε) (hρ : 0 < ρ) (hα : 0 < α) (hpe : IsProductExpanding CA CB ρ) (hA : A.card = Δ)
    (hB : B.card = Δ) (hΔ : 0 < Δ) {d : ℕ} (hdA : ∀ x ∈ CA, x ≠ 0 → d ≤ hammingNorm x)
    (hdB : ∀ x ∈ CB, x ≠ 0 → d ≤ hammingNorm x) (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB)
    (hspA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hspB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    {κ m : ℝ} (hκ : 0 < κ) (hm0 : 0 ≤ m) (hm : m ≤ ε * d / 2 - α * Δ - κ)
    (hNw : 2 * (Δ ^ 2 / Fintype.card G) * D.norm ≤ ε * ρ * α * Δ ^ 2 / 4)
    (hNm : 2 * (Δ / Fintype.card G) * D.norm ≤ m) (σ : Bool × Bool) :
    ((ε * ρ * α * Δ ^ 2 / 4) ^ 2 * m ^ 2 - (4 * (lamA * lamB) ^ 2 * (1 + 2 * Δ) * m ^ 2 +
        4 * α * Δ * (lamA ^ 2 + lamB ^ 2) * (ε * ρ * α * Δ ^ 2 / 4) ^ 2)) * #(D.act σ) ≤
      ((1 + 2 * Δ) * (ε * ρ * α * Δ ^ 2 / 4) * m ^ 2 +
        2 * (ε * ρ * α * Δ ^ 2 / 4) ^ 2 * m ^ 2 / κ) * hammingNorm N := by
  set w := ε * ρ * α * Δ ^ 2 / 4 with hwdef
  have hw : 0 < w := by positivity
  obtain ⟨τ, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun σ => #(D.act σ))
    Finset.univ_nonempty
  set M := #(D.act τ)
  have hact : ∀ σ, (#(D.act σ) : ℝ) ≤ M := fun σ => by exact_mod_cast hmax σ (Finset.mem_univ _)
  have hactN : ∀ σ, (#(D.act σ) : ℝ) ≤ D.norm := fun σ => by exact_mod_cast D.card_act_le σ
  have hG : (0 : ℝ) ≤ Fintype.card G := Nat.cast_nonneg _
  set n := (hammingNorm N : ℝ)
  -- exceptional vertices
  set E : Bool × Bool → Finset G := fun σ => D.heavy w σ ∪ noisyV N w σ
  have hH : ∀ σ, w ^ 2 * #(D.heavy w σ) ≤ 4 * (lamA * lamB) ^ 2 * M := fun σ => by
    refine (D.card_heavy_le hlamA hlamB hspA hspB hw.le σ ?_).trans
      (mul_le_mul_of_nonneg_left (hact _) (by positivity))
    rw [hA, hB]
    calc 2 * ((Δ : ℝ) * Δ / Fintype.card G) * #(D.act (diag σ))
        ≤ 2 * ((Δ : ℝ) * Δ / Fintype.card G) * D.norm :=
          mul_le_mul_of_nonneg_left (hactN _) (by positivity)
      _ = 2 * (Δ ^ 2 / Fintype.card G) * D.norm := by ring
      _ ≤ w := hNw
  have hV : ∀ σ, w * #(noisyV N w σ) ≤ n := fun σ => card_noisyV_le N σ
  have hE : ∀ σ, (#(E σ) : ℝ) ≤ #(D.heavy w σ) + #(noisyV N w σ) := fun σ => by
    exact_mod_cast Finset.card_union_le _ _
  -- the sets `T`
  have hTc := card_rowT_le hlamA hspA (flip2 τ) (D.act (diag τ)) hm0 (by
    rw [hA]
    exact (mul_le_mul_of_nonneg_left (hactN _) (by positivity)).trans hNm)
  have hTr := card_colT_le hlamB hspB (flip1 τ) (D.act (diag τ)) hm0 (by
    rw [hB]
    exact (mul_le_mul_of_nonneg_left (hactN _) (by positivity)).trans hNm)
  -- light vertices
  have hlight : ∀ σ h, h ∉ E σ → (D.lnorm σ h : ℝ) < α * Δ := fun σ h hh => by
    simp only [E, Finset.mem_union, not_or] at hh
    exact D.lnorm_lt_of_light_noisy hD hs hε hρ hα hpe hA hB hΔ hh.1 hh.2
  have hLc := D.card_lightCol_le_noisy E hlight hs hε.le hdA hB hα.le τ hm
  have hLr := D.card_lightRow_le_noisy E hlight hs hε.le hdB hA hα.le τ hm
  have hNc : (#(noisyCol N κ τ) : ℝ) ≤ n / κ := by
    rw [le_div_iff₀ hκ, mul_comm]; exact card_noisyCol_le N τ
  have hNr : (#(noisyRow N κ τ) : ℝ) ≤ n / κ := by
    rw [le_div_iff₀ hκ, mul_comm]; exact card_noisyRow_le N τ
  -- every active vertex is exceptional or light with a column or a row
  have hcover : (M : ℝ) ≤ #(E τ) + #({v | v ∉ E τ ∧ D.cl τ v ≠ 0} : Finset G) +
      #({v | v ∉ E τ ∧ D.rl τ v ≠ 0} : Finset G) := by
    have hsub : D.act τ ⊆ E τ ∪ ({v | v ∉ E τ ∧ D.cl τ v ≠ 0} : Finset G) ∪
        ({v | v ∉ E τ ∧ D.rl τ v ≠ 0} : Finset G) := by
      intro v hv
      have hne := (Finset.mem_filter.1 hv).2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hh : v ∈ E τ
      · exact Or.inl (Or.inl hh)
      · by_cases hc : D.cl τ v = 0
        · refine Or.inr ⟨hh, fun hr => hne ?_⟩
          rw [own, hc, hr, add_zero]
        · exact Or.inl (Or.inr ⟨hh, hc⟩)
    have := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    exact_mod_cast this
  -- combine
  set Tc := (#({u | m < #{a : A | rowNbr (flip2 τ) u a ∈ D.act (diag τ)}} : Finset G) : ℝ)
  set Tr := (#({u | m < #{b : B | colNbr (flip1 τ) u b ∈ D.act (diag τ)}} : Finset G) : ℝ)
  have hTc' : m ^ 2 * Tc ≤ 4 * lamA ^ 2 * M := hTc.trans
    (mul_le_mul_of_nonneg_left (hact _) (by positivity))
  have hTr' : m ^ 2 * Tr ≤ 4 * lamB ^ 2 * M := hTr.trans
    (mul_le_mul_of_nonneg_left (hact _) (by positivity))
  have hw2 : 0 ≤ w ^ 2 := sq_nonneg w
  have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
  have hαΔ : 0 ≤ α * Δ := by positivity
  have hΔ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
  have key : w ^ 2 * m ^ 2 * M ≤ (4 * (lamA * lamB) ^ 2 * (1 + 2 * Δ) * m ^ 2 +
      4 * α * Δ * (lamA ^ 2 + lamB ^ 2) * w ^ 2) * M +
      ((1 + 2 * Δ) * w * m ^ 2 + 2 * w ^ 2 * m ^ 2 / κ) * n := by
    have e0 := mul_le_mul_of_nonneg_left hcover (mul_nonneg hw2 hm2)
    have e1 := mul_le_mul_of_nonneg_left hLc (mul_nonneg hw2 hm2)
    have e2 := mul_le_mul_of_nonneg_left hLr (mul_nonneg hw2 hm2)
    have k0 := mul_le_mul_of_nonneg_left (hE τ) (mul_nonneg hw2 hm2)
    have k1 := mul_le_mul_of_nonneg_left (hE (flip1 τ)) (mul_nonneg (mul_nonneg hΔ0 hw2) hm2)
    have k2 := mul_le_mul_of_nonneg_left (hE (flip2 τ)) (mul_nonneg (mul_nonneg hΔ0 hw2) hm2)
    have f0 := mul_le_mul_of_nonneg_left (hH τ) hm2
    have f1 := mul_le_mul_of_nonneg_left (hH (flip1 τ)) (mul_nonneg hΔ0 hm2)
    have f2 := mul_le_mul_of_nonneg_left (hH (flip2 τ)) (mul_nonneg hΔ0 hm2)
    have v0 := mul_le_mul_of_nonneg_left (hV τ) (mul_nonneg hw.le hm2)
    have v1 := mul_le_mul_of_nonneg_left (hV (flip1 τ)) (mul_nonneg (mul_nonneg hΔ0 hw.le) hm2)
    have v2 := mul_le_mul_of_nonneg_left (hV (flip2 τ)) (mul_nonneg (mul_nonneg hΔ0 hw.le) hm2)
    have c1 := mul_le_mul_of_nonneg_left hNc (mul_nonneg hw2 hm2)
    have c2 := mul_le_mul_of_nonneg_left hNr (mul_nonneg hw2 hm2)
    have g1 := mul_le_mul_of_nonneg_left hTc' (mul_nonneg hαΔ hw2)
    have g2 := mul_le_mul_of_nonneg_left hTr' (mul_nonneg hαΔ hw2)
    have hdiv : w ^ 2 * m ^ 2 * (n / κ) = w ^ 2 * m ^ 2 / κ * n := by ring
    linear_combination e0 + e1 + e2 + k0 + k1 + k2 + f0 + f1 + f2 + v0 + v1 + v2 + c1 + c2 +
      g1 + g2
  have hM : (w ^ 2 * m ^ 2 - (4 * (lamA * lamB) ^ 2 * (1 + 2 * Δ) * m ^ 2 +
      4 * α * Δ * (lamA ^ 2 + lamB ^ 2) * w ^ 2)) * M ≤
      ((1 + 2 * Δ) * w * m ^ 2 + 2 * w ^ 2 * m ^ 2 / κ) * n := by linarith
  by_cases hK : 0 ≤ w ^ 2 * m ^ 2 - (4 * (lamA * lamB) ^ 2 * (1 + 2 * Δ) * m ^ 2 +
      4 * α * Δ * (lamA ^ 2 + lamB ^ 2) * w ^ 2)
  · refine le_trans ?_ (hM.trans_eq (by ring))
    exact mul_le_mul_of_nonneg_left (hact σ) hK
  · push Not at hK
    have : (0 : ℝ) ≤ ((1 + 2 * Δ) * w * m ^ 2 + 2 * w ^ 2 * m ^ 2 / κ) * n := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) #(D.act σ)]

/-- **Leverrier–Zémor, Theorem 12, with noise, in norm form**: the minimum norm of a decomposition
of `W` is at most `4 Δ C |N| / (w² m² - K)`. -/
theorem norm_le_of_stalled_noisy (hD : D.IsMin) (hs : Stalled CA CB (W + N) ε)
    (hε : 0 < ε) (hρ : 0 < ρ) (hα : 0 < α) (hpe : IsProductExpanding CA CB ρ) (hA : A.card = Δ)
    (hB : B.card = Δ) (hΔ : 0 < Δ) {d : ℕ} (hdA : ∀ x ∈ CA, x ≠ 0 → d ≤ hammingNorm x)
    (hdB : ∀ x ∈ CB, x ≠ 0 → d ≤ hammingNorm x) (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB)
    (hspA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hspB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    {κ m : ℝ} (hκ : 0 < κ) (hm0 : 0 ≤ m) (hm : m ≤ ε * d / 2 - α * Δ - κ)
    (hNw : 2 * (Δ ^ 2 / Fintype.card G) * D.norm ≤ ε * ρ * α * Δ ^ 2 / 4)
    (hNm : 2 * (Δ / Fintype.card G) * D.norm ≤ m) :
    ((ε * ρ * α * Δ ^ 2 / 4) ^ 2 * m ^ 2 - (4 * (lamA * lamB) ^ 2 * (1 + 2 * Δ) * m ^ 2 +
        4 * α * Δ * (lamA ^ 2 + lamB ^ 2) * (ε * ρ * α * Δ ^ 2 / 4) ^ 2)) * D.norm ≤
      4 * Δ * (((1 + 2 * Δ) * (ε * ρ * α * Δ ^ 2 / 4) * m ^ 2 +
        2 * (ε * ρ * α * Δ ^ 2 / 4) ^ 2 * m ^ 2 / κ) * hammingNorm N) := by
  set K := (ε * ρ * α * Δ ^ 2 / 4) ^ 2 * m ^ 2 - (4 * (lamA * lamB) ^ 2 * (1 + 2 * Δ) * m ^ 2 +
        4 * α * Δ * (lamA ^ 2 + lamB ^ 2) * (ε * ρ * α * Δ ^ 2 / 4) ^ 2)
  set R := ((1 + 2 * Δ) * (ε * ρ * α * Δ ^ 2 / 4) * m ^ 2 +
        2 * (ε * ρ * α * Δ ^ 2 / 4) ^ 2 * m ^ 2 / κ) * hammingNorm N
  have h0 := D.mul_card_act_le_of_stalled_noisy hD hs hε hρ hα hpe hA hB hΔ hdA hdB hlamA hlamB
    hspA hspB hκ hm0 hm hNw hNm (false, false)
  have h1 := D.mul_card_act_le_of_stalled_noisy hD hs hε hρ hα hpe hA hB hΔ hdA hdB hlamA hlamB
    hspA hspB hκ hm0 hm hNw hNm (true, true)
  have hn : (D.norm : ℝ) ≤ 2 * Δ * (#(D.act (false, false)) + #(D.act (true, true))) := by
    exact_mod_cast D.norm_le_card_act hD hA hB
  have hR : 0 ≤ R := by positivity
  by_cases hK : 0 ≤ K
  · calc K * D.norm ≤ K * (2 * Δ * (#(D.act (false, false)) + #(D.act (true, true)))) :=
          mul_le_mul_of_nonneg_left hn hK
      _ = 2 * Δ * (K * #(D.act (false, false)) + K * #(D.act (true, true))) := by ring
      _ ≤ 2 * Δ * (R + R) := by gcongr
      _ = 4 * Δ * R := by ring
  · push Not at hK
    have : K * D.norm ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hK.le (Nat.cast_nonneg _)
    have : 0 ≤ 4 * Δ * R := by positivity
    linarith

end Decomp

/-! ### Explicit constants for large degree -/

/-- The mixing condition of the noisy Theorem 12 for large degree, with a factor-two gap. -/
theorem gap_of_large_degree {ε ρ α δ L lamA lamB : ℝ} {Δ : ℕ} (hε : 0 < ε) (hρ : 0 < ρ)
    (hα : 0 < α) (hδ : 0 < δ) (hΔ : 0 < Δ) (hL : 0 ≤ L) (hlA : lamA ^ 2 ≤ L * Δ)
    (hlB : lamB ^ 2 ≤ L * Δ) (hαL : 512 * L * α ≤ (ε * δ) ^ 2)
    (hbig : 768 * L ^ 2 ≤ (ε * ρ * α) ^ 2 * Δ) :
    4 * (lamA * lamB) ^ 2 * (1 + 2 * Δ) * (ε * δ * Δ / 4) ^ 2 +
        4 * α * Δ * (lamA ^ 2 + lamB ^ 2) * (ε * ρ * α * Δ ^ 2 / 4) ^ 2 ≤
      (ε * ρ * α * Δ ^ 2 / 4) ^ 2 * (ε * δ * Δ / 4) ^ 2 / 2 := by
  have hΔr : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  set W := (ε * ρ * α * Δ ^ 2 / 4) ^ 2 with hW
  set M := (ε * δ * Δ / 4) ^ 2 with hM
  have hMpos : 0 < M := by positivity
  have hWnn : 0 ≤ W := by positivity
  have hlam2 : (lamA * lamB) ^ 2 ≤ (L * Δ) ^ 2 := by
    rw [mul_pow, sq (L * Δ)]
    exact mul_le_mul hlA hlB (sq_nonneg _) (by positivity)
  have h1 : 4 * (lamA * lamB) ^ 2 * (1 + 2 * Δ) ≤ 12 * L ^ 2 * Δ ^ 3 := by
    have : (1 + 2 * (Δ : ℝ)) ≤ 3 * Δ := by linarith
    calc 4 * (lamA * lamB) ^ 2 * (1 + 2 * Δ) ≤ 4 * (L * Δ) ^ 2 * (3 * Δ) :=
          mul_le_mul (by linarith) this (by positivity) (by positivity)
      _ = 12 * L ^ 2 * Δ ^ 3 := by ring
  have h2 : 12 * L ^ 2 * Δ ^ 3 ≤ W / 4 := by
    have : 768 * L ^ 2 * Δ ^ 3 ≤ (ε * ρ * α) ^ 2 * Δ * Δ ^ 3 :=
      mul_le_mul_of_nonneg_right hbig (by positivity)
    rw [hW]
    nlinarith
  have h3 : 4 * α * Δ * (lamA ^ 2 + lamB ^ 2) ≤ M / 4 := by
    have : lamA ^ 2 + lamB ^ 2 ≤ 2 * L * Δ := by linarith
    calc 4 * α * Δ * (lamA ^ 2 + lamB ^ 2) ≤ 4 * α * Δ * (2 * L * Δ) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 8 * L * α * Δ ^ 2 := by ring
      _ ≤ (ε * δ) ^ 2 / 64 * Δ ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
      _ = M / 4 := by rw [hM]; ring
  calc 4 * (lamA * lamB) ^ 2 * (1 + 2 * Δ) * M + 4 * α * Δ * (lamA ^ 2 + lamB ^ 2) * W
      ≤ W / 4 * M + M / 4 * W :=
        add_le_add (mul_le_mul_of_nonneg_right (h1.trans h2) hMpos.le)
          (mul_le_mul_of_nonneg_right h3 hWnn)
    _ = W * M / 2 := by ring

namespace Decomp

variable {W N : Sq A B → F2} (D : Decomp CA CB W) {ε ρ α : ℝ} {Δ : ℕ}

/-- **Single-shot form of Theorem 12.** For large degree, if the decoder is stalled on `W + N` and
the minimum norm of a decomposition of `W` is below a constant fraction of `|G|`, then it is at
most `(96 / (ε ρ α) + 128 / (ε δ)) |N|`, independently of the degree. -/
theorem norm_le_of_stalled_noisy_large_degree {δ L lamA lamB : ℝ} (hD : D.IsMin)
    (hs : Stalled CA CB (W + N) ε) (hε : 0 < ε) (hρ : 0 < ρ) (hα : 0 < α) (hδ : 0 < δ)
    (hpe : IsProductExpanding CA CB ρ) (hA : A.card = Δ) (hB : B.card = Δ) (hΔ : 0 < Δ) {d : ℕ}
    (hδd : δ * Δ ≤ d) (hdA : ∀ x ∈ CA, x ≠ 0 → d ≤ hammingNorm x)
    (hdB : ∀ x ∈ CB, x ≠ 0 → d ≤ hammingNorm x) (hL : 0 ≤ L) (hlamA : 0 ≤ lamA)
    (hlamB : 0 ≤ lamB) (hlA : lamA ^ 2 ≤ L * Δ) (hlB : lamB ^ 2 ≤ L * Δ)
    (hspA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hspB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    (hαL : 512 * L * α ≤ (ε * δ) ^ 2) (hαδ : 8 * α ≤ ε * δ)
    (hbig : 768 * L ^ 2 ≤ (ε * ρ * α) ^ 2 * Δ)
    (hn1 : 8 * D.norm ≤ ε * ρ * α * Fintype.card G) (hn2 : 8 * D.norm ≤ ε * δ * Fintype.card G) :
    (D.norm : ℝ) ≤ (96 / (ε * ρ * α) + 128 / (ε * δ)) * hammingNorm N := by
  have hΔr : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hΔ0 : (0 : ℝ) < Δ := by linarith
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = ε * ρ * α * Δ ^ 2 / 4 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ε * δ * Δ / 4 := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = ε * δ * Δ / 8 := ⟨_, rfl⟩
  have hwp : 0 < w := by rw [hw]; positivity
  have hmp : 0 < m := by rw [hm]; positivity
  have hκp : 0 < κ := by rw [hκ]; positivity
  have hmd : m ≤ ε * d / 2 - α * Δ - κ := by
    have h1 : ε * (δ * Δ) ≤ ε * d := mul_le_mul_of_nonneg_left hδd hε.le
    have h2 : 8 * α * Δ ≤ ε * δ * Δ := mul_le_mul_of_nonneg_right hαδ hΔ0.le
    rw [hm, hκ]
    nlinarith
  have hNw : 2 * (Δ ^ 2 / Fintype.card G) * D.norm ≤ ε * ρ * α * Δ ^ 2 / 4 := by
    rw [show 2 * ((Δ : ℝ) ^ 2 / Fintype.card G) * D.norm =
      Δ ^ 2 * (8 * D.norm) / (4 * Fintype.card G) by ring, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hn1 (by positivity : (0 : ℝ) ≤ Δ ^ 2)]
  have hNm : 2 * (Δ / Fintype.card G) * D.norm ≤ m := by
    rw [hm, show 2 * ((Δ : ℝ) / Fintype.card G) * D.norm =
      Δ * (8 * D.norm) / (4 * Fintype.card G) by ring, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hn2 hΔ0.le]
  have hmain := D.norm_le_of_stalled_noisy hD hs hε hρ hα hpe hA hB hΔ hdA hdB hlamA hlamB hspA
    hspB hκp hmp.le hmd hNw hNm
  have hgap := gap_of_large_degree hε hρ hα hδ hΔ hL hlA hlB hαL hbig
  rw [← hw] at hmain hgap
  rw [← hm] at hgap
  set n := (hammingNorm N : ℝ)
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hX0 : (0 : ℝ) ≤ D.norm := Nat.cast_nonneg _
  have hP : 0 < w ^ 2 * m ^ 2 / 2 := by positivity
  -- the coefficient of `|N|`
  have r1 : w ^ 2 * m ^ 2 / 2 * (96 / (ε * ρ * α)) = 12 * Δ ^ 2 * (w * m ^ 2) := by
    rw [hw]; field_simp; ring
  have r2 : w ^ 2 * m ^ 2 / 2 * (128 / (ε * δ)) = 4 * Δ * (2 * w ^ 2 * m ^ 2 / κ) := by
    rw [hκ, hm]; field_simp; ring
  have r3 : 4 * (Δ : ℝ) * (1 + 2 * Δ) ≤ 12 * Δ ^ 2 := by nlinarith
  have hwm : 0 ≤ w * m ^ 2 * n := by positivity
  refine le_of_mul_le_mul_left ?_ hP
  calc w ^ 2 * m ^ 2 / 2 * D.norm
      ≤ (w ^ 2 * m ^ 2 - (4 * (lamA * lamB) ^ 2 * (1 + 2 * Δ) * m ^ 2 +
          4 * α * Δ * (lamA ^ 2 + lamB ^ 2) * w ^ 2)) * D.norm :=
        mul_le_mul_of_nonneg_right (by linarith) hX0
    _ ≤ 4 * Δ * (((1 + 2 * Δ) * w * m ^ 2 + 2 * w ^ 2 * m ^ 2 / κ) * n) := hmain
    _ = 4 * Δ * (1 + 2 * Δ) * (w * m ^ 2 * n) + 4 * Δ * (2 * w ^ 2 * m ^ 2 / κ) * n := by ring
    _ ≤ 12 * Δ ^ 2 * (w * m ^ 2 * n) + 4 * Δ * (2 * w ^ 2 * m ^ 2 / κ) * n := by gcongr
    _ = w ^ 2 * m ^ 2 / 2 * ((96 / (ε * ρ * α) + 128 / (ε * δ)) * n) := by
        linear_combination (-n) * r1 + (-n) * r2

end Decomp

end QuantumTanner
