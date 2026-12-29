/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.GaussianDeficit
import FTQCLean.Stabilizer.Hilbert.BarrierBounds
import FTQCLean.Stabilizer.Hilbert.SpreadEnergy

/-!
# Mean energy from a logical barrier

Sum the lower tails over all thresholds to lower bound the energy
by half the single-site barrier height minus a correction on the
scale of `δ * s * √N`, where `N` is the active input width.
A coherent input in a radius-`r` ball costs an additional shift of
order `δ * s * √(r*N)`. There is no condition on check weights.
-/

open Matrix Finset Real Pauli

namespace Pauli

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {G : κ → Pauli ι} {b D m : ℕ} {C u : ℝ}

/-- Integrate the tails from a bounded-spread preparation. The
prefactor `u` is absorbed by a shift of the threshold. -/
theorem energy_of_gaussian_tails (hH : ∀ i, (G i).IsHermitian)
    (hc : ∀ i j, Commute (G i) (G j)) (φ : EuclideanSpace ℂ (ι → F2)) (z : κ → F2)
    (hd : 0 < D) (hC : 0 < C) (hu : u ≤ exp ((m : ℝ) ^ 2 / C))
    (ht : ∀ a ℓ : ℕ, 4 * a + D * ℓ ≤ 2 * b →
      exp ((ℓ : ℝ) ^ 2 / C) * syndromeBallMass G φ z a ≤ u * ‖φ‖ ^ 2) :
    2 * (b : ℝ) * ‖φ‖ ^ 2 ≤
      4 * checkEnergy G φ z + D * (m + 1 + √(π * C) / 2) * ‖φ‖ ^ 2 := by
  have hh := mean_ge_of_gaussian_deficit (B := 2 * b) (m := m)
    (w := fun y => 4 * hammingDist z y) (syndromeMass_nonneg G φ) hd hC
  have he : ∑ y, syndromeMass G φ y * ((4 * hammingDist z y : ℕ) : ℝ) =
      4 * checkEnergy G φ z := by
    rw [checkEnergy, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    push_cast
    ring
  rw [he, sum_syndromeMass hH hc] at hh
  push_cast at hh
  apply hh
  intro j
  by_cases hj : D * (m + j) ≤ 2 * b
  · let a := (2 * b - D * (m + j)) / 4
    have hf : (univ.filter fun y => 4 * hammingDist z y + D * (m + j) ≤ 2 * b) =
        univ.filter fun y => hammingDist z y ≤ a := by
      ext y
      simp only [mem_filter, mem_univ, true_and]
      unfold a
      omega
    rw [hf]
    have ha : 4 * a + D * (m + j) ≤ 2 * b := by unfold a; omega
    have hm : 0 ≤ syndromeBallMass G φ z a := sum_nonneg fun _ _ => syndromeMass_nonneg _ _ _
    apply le_of_mul_le_mul_left _ (exp_pos ((m : ℝ) ^ 2 / C))
    rw [← mul_assoc, ← exp_add]
    refine (mul_le_mul_of_nonneg_right ?_ hm).trans ((ht a _ ha).trans
      (mul_le_mul_of_nonneg_right hu (sq_nonneg _)))
    rw [exp_le_exp, ← add_div, Nat.cast_add]
    exact div_le_div_of_nonneg_right (by linarith only [show 0 ≤ (m : ℝ) * j by positivity]) hC.le
  · have hf : (univ.filter fun y => 4 * hammingDist z y + D * (m + j) ≤ 2 * b) = ∅ := by
      ext y
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      omega
    rw [hf, sum_empty, mul_zero]
    exact sq_nonneg _

end Pauli

namespace StabCode

variable {ι κ η : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype η] [DecidableEq η] {S : StabCode ι} {G : κ → Pauli ι}
    {b δ s t r m : ℕ} {U : Matrix (ι ⊕ η → F2) (ι ⊕ η → F2) ℂ}

private theorem budget {a ℓ : ℕ} (h : 4 * a + δ * s * ℓ ≤ 2 * b) :
    2 * a + δ * (s * ℓ / 2) ≤ b := by
  have he : 2 * (δ * (s * ℓ / 2)) ≤ δ * s * ℓ := by
    rw [mul_left_comm, mul_assoc δ]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

omit [DecidableEq η] in
private theorem positive (η : Type*) [Fintype η] (hG : S.IsGeneratedBy G)
    (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ) (hk : 0 < S.barrierQubits G b)
    (hs : 0 < s) (ht : 0 < t) :
    0 < δ * s ∧ 0 < (QCode.activeWidth ι η t : ℝ) := by
  have h₁ := hG.barrierQubits_singleton hδ hk (r := 0) (by simp)
  have h₂ := QCode.card_le_activeWidth ι η ht
  have h₃ : 0 < δ := by
    by_contra! hn
    have := hG.barrierQubits_singleton hδ hk (r := Fintype.card ι) (by
      rw [Nat.eq_zero_of_le_zero hn, zero_mul]
      exact Nat.zero_le _)
    omega
  exact ⟨Nat.mul_pos h₃ hs, Nat.cast_pos.2 (by omega)⟩

/-- **Barrier mean-energy inequality.** One surviving logical pair
suffices to force a mean near half the barrier height, uniformly over
all sign choices. -/
theorem IsGeneratedBy.barrier_energy (hG : S.IsGeneratedBy G)
    (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ) (hk : 0 < S.barrierQubits G b)
    (h : QCode.Spread U s t) (hs : 0 < s) (ht : 0 < t) (x : ι ⊕ η → F2) (z : κ → F2) :
    let N := (QCode.activeWidth ι η t : ℝ)
    2 * (b : ℝ) ≤
      4 * checkEnergy (fun j => GenPauli.inl (G j)) (QCode.prepared U x) z +
        δ * (s : ℝ) * (1 + √(π * (8 * N)) / 2) := by
  intro N
  obtain ⟨hd, hn⟩ := positive η hG hδ hk hs ht
  have hB := hG.withWorkspace (η := η)
  have he := energy_of_gaussian_tails hB.isHermitian hB.commute (QCode.prepared U x) z
    (u := 1) (m := 0) (C := 8 * N) (b := b) hd (by unfold N; positivity) (by simp)
    (fun a ℓ ha => by
      rw [QCode.norm_prepared h.unitary, one_pow, one_mul]
      exact hG.barrier_mass hδ hk h hs ht (budget ha) x z)
  simpa only [QCode.norm_prepared h.unitary, one_pow, mul_one, Nat.cast_mul, Nat.cast_zero,
    zero_add] using he

/-- **Coherent input version.** The threshold shift can be any integer
`m` whose Gaussian factor pays for the input ball. -/
theorem IsGeneratedBy.barrier_ball_energy (hG : S.IsGeneratedBy G)
    (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ) (hk : 0 < S.barrierQubits G b)
    (h : QCode.Spread U s t) (hs : 0 < s) (ht : 0 < t) (x : ι ⊕ η → F2) (z : κ → F2)
    (ψ : EuclideanSpace ℂ (ι ⊕ η → F2)) (hψ : ∀ y, ψ y ≠ 0 → hammingDist x y ≤ r)
    (hm : 2 ^ (6 * r) ≤ exp ((m : ℝ) ^ 2 / (16 * (QCode.activeWidth ι η t : ℝ)))) :
    let N := (QCode.activeWidth ι η t : ℝ)
    2 * (b : ℝ) * ‖ψ‖ ^ 2 ≤
      4 * checkEnergy (fun j => GenPauli.inl (G j)) (toEuclideanLin U ψ) z +
        δ * (s : ℝ) * (m + 1 + √(π * (16 * N)) / 2) * ‖ψ‖ ^ 2 := by
  intro N
  obtain ⟨hd, hn⟩ := positive η hG hδ hk hs ht
  have hB := hG.withWorkspace (η := η)
  have hu : ‖toEuclideanLin U ψ‖ = ‖ψ‖ := Matrix.norm_eq_of_mulVec_eq h.unitary rfl
  have he := energy_of_gaussian_tails hB.isHermitian hB.commute (toEuclideanLin U ψ) z
    (b := b) hd (by positivity) hm (fun a ℓ ha => by
      rw [hu]
      exact hG.barrier_ball_mass hδ hk h hs ht (budget ha) x z ψ hψ)
  simpa only [hu, Nat.cast_mul] using he

end StabCode
