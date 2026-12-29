/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.BandEnergy
import FTQCLean.Stabilizer.Hilbert.BandPreparation
import FTQCLean.Stabilizer.Hilbert.BarrierBounds

/-!
# Width-independent barrier converse for sparse checks

One surviving logical pair through height `b` suffices. Write `s,t`
for forward and backward spread and `D = 1 + sδ(tw−1)`. For every
`L` such that `δ ⌊sL/2⌋ ≤ b`, the mean defect count is at least
`L/(352D)` and the lower tail has a linear exponent at fixed spread
and sparsity. These bounds apply to sublinear barriers without any
constraint on data width or discarded workspace.
-/

open Matrix Finset Real Pauli

namespace StabCode

variable {ι κ η : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype η] [DecidableEq η] {S : StabCode ι} {G : κ → Pauli ι}
    {a b δ w s t r ℓ L : ℕ} {U : Matrix (ι ⊕ η → F2) (ι ⊕ η → F2) ℂ}

private theorem budget_of_spare (hs : 0 < s) (hd : 0 < δ)
    (hL : δ * (s * L / 2) ≤ b) (ha : 4 * a + ℓ ≤ L) :
    2 * a + δ * (s * ℓ / 2) ≤ b := by
  have he := Nat.mul_le_mul_left s ha
  rw [Nat.mul_add] at he
  have h₁ := Nat.le_mul_of_pos_left (4 * a) hs
  have h₂ := Nat.mul_le_mul_left δ (show 2 * a + s * ℓ / 2 ≤ s * L / 2 by omega)
  rw [Nat.mul_add] at h₂
  have h₃ := Nat.le_mul_of_pos_left (2 * a) hd
  omega

/-- **Sparse checks, arbitrary barrier scale.** The linear exponent
pays for violations directly at the level of the entire window. -/
theorem IsGeneratedBy.sparse_barrier_energy (hG : S.IsGeneratedBy G)
    (hw : ∀ j, (G j).weight ≤ w) (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (hk : 0 < S.barrierQubits G b) (h : QCode.Spread U s t) (hs : 0 < s)
    (hL : δ * (s * L / 2) ≤ b) (x : ι ⊕ η → F2) (z : κ → F2) :
    let D := 1 + s * δ * (t * w - 1)
    let B := fun j => (GenPauli.inl (G j) : Pauli (ι ⊕ η))
    let φ := QCode.prepared U x
    (L : ℝ) ≤ 352 * D * checkEnergy B φ z ∧
      ∀ a ℓ : ℕ, 2 * a + δ * (s * ℓ / 2) ≤ b →
        exp ((ℓ : ℝ) / (160 * D)) * syndromeBallMass B φ z a ≤ 6 ^ a := by
  intro D B φ
  have ht (a ℓ : ℕ) (ha : 2 * a + δ * (s * ℓ / 2) ≤ b) :
      exp ((ℓ : ℝ) / (160 * D)) * syndromeBallMass B φ z a ≤ 6 ^ a :=
    hG.exp_mul_band_mass hw hδ h
      (hG.protects_energyWindow hδ (Subset.refl (energyWindow z a)) ha)
      (Nat.le_self_pow hk.ne' _) x z (fun _ hy => mem_energyWindow.1 hy)
  refine ⟨?_, ht⟩
  have hB := hG.withWorkspace (η := η)
  have hD : 1 ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by unfold D; omega)
  have hn : ‖φ‖ = 1 := QCode.norm_prepared h.unitary x
  have he := energy_of_band_tails hB.isHermitian hB.commute φ z (r := 0) (L := L)
    (by linarith : 160 ≤ 160 * (D : ℝ)) (fun a ℓ ha => by
      simpa only [hn, one_pow, mul_zero, pow_zero, mul_one] using
        ht a ℓ (budget_of_spare hs (hG.degree_pos_of_barrier hδ hk) hL ha))
  rw [hn, one_pow, mul_one, Nat.cast_zero, zero_mul, add_zero,
    show 11 / 5 * (160 * (D : ℝ)) = 352 * D by ring] at he
  exact he

/-- **Coherent input errors.** A radius-`r` ball on all input atoms
costs at most `r` additional units of mean energy in the inequality.
The vector need not be normalized. -/
theorem IsGeneratedBy.sparse_barrier_ball_energy (hG : S.IsGeneratedBy G)
    (hw : ∀ j, (G j).weight ≤ w) (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (hk : 0 < S.barrierQubits G b) (h : QCode.Spread U s t) (hs : 0 < s)
    (hL : δ * (s * L / 2) ≤ b) (x : ι ⊕ η → F2) (z : κ → F2)
    (ψ : EuclideanSpace ℂ (ι ⊕ η → F2)) (hψ : ∀ y, ψ y ≠ 0 → hammingDist x y ≤ r) :
    let D := 1 + s * δ * (t * w - 1)
    let B := fun j => (GenPauli.inl (G j) : Pauli (ι ⊕ η))
    let φ := toEuclideanLin U ψ
    (L : ℝ) * ‖ψ‖ ^ 2 ≤ 1408 * D * (checkEnergy B φ z + r * ‖ψ‖ ^ 2) ∧
      ∀ a ℓ : ℕ, 2 * a + δ * (s * ℓ / 2) ≤ b →
        exp ((ℓ : ℝ) / (640 * D)) * syndromeBallMass B φ z a ≤
          6 ^ a * 2 ^ (3 * r) * ‖ψ‖ ^ 2 := by
  intro D B φ
  have ht (a ℓ : ℕ) (ha : 2 * a + δ * (s * ℓ / 2) ≤ b) :
      exp ((ℓ : ℝ) / (640 * D)) * syndromeBallMass B φ z a ≤ 6 ^ a * 2 ^ (3 * r) * ‖ψ‖ ^ 2 :=
    hG.exp_mul_ball_band_mass hw hδ h
      (hG.protects_energyWindow hδ (Subset.refl (energyWindow z a)) ha)
      (Nat.le_self_pow hk.ne' _) x z (fun _ hy => mem_energyWindow.1 hy) ψ hψ
  refine ⟨?_, ht⟩
  have hB := hG.withWorkspace (η := η)
  have hD : 1 ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by unfold D; omega)
  have hn : ‖φ‖ = ‖ψ‖ := Matrix.norm_eq_of_mulVec_eq h.unitary rfl
  have he := energy_of_band_tails hB.isHermitian hB.commute φ z (r := r) (L := L)
    (by linarith : 160 ≤ 640 * (D : ℝ)) (fun a ℓ ha => by
      rw [hn]
      exact ht a ℓ (budget_of_spare hs (hG.degree_pos_of_barrier hδ hk) hL ha))
  rw [hn, show 11 / 5 * (640 * (D : ℝ)) = 1408 * D by ring] at he
  exact he

end StabCode
