/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.RydbergEnergy
import FTQCLean.Stabilizer.Hilbert.Preparation.SparseBarrier
import FTQCLean.Stabilizer.Hilbert.Preparation.BarrierDeficit

/-!
# Pulse depth for sparse checks with sublinear barriers

Write `b` for any height through which at least one logical pair
survives. For bounded degree and weight and a bounded expected number
of violated checks, at least `log₂(b+1) - O(1)` matching pulses
are required. This permits arbitrary discarded atoms. A separate
bound handles a bounded radius of coherent input errors.
-/

open Matrix Finset Pauli

namespace AtomArray

variable {ι η κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
    [Fintype κ] [DecidableEq κ] {S : StabCode ι} {G : κ → Pauli ι}
    {U : Matrix (ι ⊕ η → F2) (ι ⊕ η → F2) ℂ} {b δ w h r : ℕ}

private theorem height_bound {E C : ℝ} (hd : 0 < δ) (hc : 0 ≤ C) (he : 0 ≤ E)
    (hL : ∀ L : ℕ, δ * (2 ^ h * L / 2) ≤ b →
      (L : ℝ) ≤ C * (↑(1 + 2 ^ h * δ * (2 ^ h * w - 1)) : ℝ) * E) :
    2 * ((b : ℝ) + 1) ≤
      δ * (2 : ℝ) ^ h * (1 + C * (↑(max 1 (4 ^ h * w * δ)) : ℝ) * E) := by
  let s := 2 ^ h
  let L := (2 * (b / δ) + 1) / s
  have hs : 0 < s := by unfold s; positivity
  have h₁ : s * L ≤ 2 * (b / δ) + 1 := Nat.mul_div_le _ _
  have h₂ : δ * (s * L / 2) ≤ b :=
    (Nat.mul_le_mul_left δ (show s * L / 2 ≤ b / δ by omega)).trans (Nat.mul_div_le _ _)
  have h₃ : 2 * (b + 1) ≤ δ * 2 ^ h * (1 + L) := by
    calc
      _ ≤ 2 * (δ * (b / δ + 1)) := Nat.mul_le_mul_left 2 (Nat.lt_mul_div_succ b hd)
      _ = δ * (2 * (b / δ + 1)) := by ring
      _ ≤ δ * (s * (1 + L)) := by
        rw [add_comm 1 L]
        have ht : 2 * (b / δ) + 1 < s * (L + 1) := Nat.lt_mul_div_succ _ hs
        exact Nat.mul_le_mul_left δ (by omega)
      _ = _ := by rw [mul_assoc]
  refine (show 2 * ((b : ℝ) + 1) ≤ δ * (2 : ℝ) ^ h * (1 + L) by exact_mod_cast h₃).trans ?_
  have hw := pulse_neighborhood_le h w δ
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    ((hL L h₂).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hw) hc) he)) _) (by positivity)

/-- **No width dependence.** A positive barrier for just one pair
forces depth even when the original code has weight-one logicals. -/
theorem Preparation.depth_of_sparse_barrier (prep : Preparation h U)
    (hG : S.IsGeneratedBy G) (hw : ∀ j, (G j).weight ≤ w)
    (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (hk : 0 < S.barrierQubits G b) (x : ι ⊕ η → F2) (z : κ → F2) :
    let E := checkEnergy (fun j => GenPauli.inl (G j)) (QCode.prepared U x) z
    (b : ℝ) + 1 ≤ 2 * E + (2 : ℝ) ^ h * (δ / 2 + 2 * Real.sqrt (δ * w * E)) := by
  intro E
  have he := hG.barrier_le_energy_sqrt hw hδ hk prep.spread x z
  have hs : (((2 ^ h / 2 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ h / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast Nat.div_mul_le_self (2 ^ h) 2
  have hh : (↑(2 ^ h * δ) * ↑(2 ^ h * w) * E : ℝ) = ((2 : ℝ) ^ h) ^ 2 * (δ * w * E) := by
    push_cast
    ring
  refine le_trans he ?_
  rw [hh, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) δ)]

/-- **Coherent input errors.** The radius is charged alongside the
mean energy. The workspace size does not enter. -/
theorem Preparation.depth_of_sparse_barrier_ball (prep : Preparation h U)
    (hG : S.IsGeneratedBy G) (hw : ∀ j, (G j).weight ≤ w)
    (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (hk : 0 < S.barrierQubits G b) (x : ι ⊕ η → F2) (z : κ → F2)
    (ψ : EuclideanSpace ℂ (ι ⊕ η → F2)) (hψ : ∀ y, ψ y ≠ 0 → hammingDist x y ≤ r)
    (hn : ‖ψ‖ = 1) :
    let B := max 1 (4 ^ h * w * δ)
    let E := checkEnergy (fun j => GenPauli.inl (G j)) (toEuclideanLin U ψ) z
    2 * ((b : ℝ) + 1) ≤ δ * (2 : ℝ) ^ h * (1 + 1408 * B * (E + r)) := by
  apply height_bound (hG.degree_pos_of_barrier hδ hk) (by norm_num)
    (add_nonneg (checkEnergy_nonneg _ _ _) (Nat.cast_nonneg _))
  intro L hL
  simpa only [hn, one_pow, mul_one] using
    (hG.sparse_barrier_ball_energy hw hδ hk prep.spread (by positivity) hL x z ψ hψ).1

end AtomArray
