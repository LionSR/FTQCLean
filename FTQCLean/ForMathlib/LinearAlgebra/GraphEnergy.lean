/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.GraphSpectrumBounds

/-!
# Graph energy

The energy of a graph `G` with `n` vertices, `m` edges and adjacency eigenvalues `λⱼ` is
`ℰ(G) = ∑ⱼ |λⱼ|` (Gutman 1978).  Using `∑ λⱼ = 0` and `∑ λⱼ² = 2m`:

* `energy_sq_le` (**McClelland**): `ℰ(G)² ≤ 2 m n`;
* `four_mul_le_energy_sq`: `4 m ≤ ℰ(G)²`, i.e. `ℰ(G) ≥ 2 √m`;
* `two_mul_le_energy`: `ℰ(G) ≥ 2 λ_max`.

## References

* I. Gutman, *The energy of a graph*, Ber. Math.-Statist. Sekt. Forschungsz. Graz 103 (1978).
* B. J. McClelland, *Properties of the latent roots of a matrix*, J. Chem. Phys. 54 (1971).
-/

open RCLike Module Finset Matrix

namespace GraphEnergy

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {n : ℕ} (hn : finrank ℝ (EuclideanSpace ℝ V) = n)
  (hG : (G.adjMatrix ℝ).toEuclideanLin.IsSymmetric)

/-- The energy of a graph. -/
noncomputable def energy : ℝ := ∑ j, |hG.eigenvalues hn j|

/-- **McClelland's bound**: `ℰ(G)² ≤ 2 m n`. -/
theorem energy_sq_le : energy G hn hG ^ 2 ≤ 2 * #G.edgeFinset * n := by
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) fun j => |hG.eigenvalues hn j|
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    sq_abs] at hcs
  rw [GraphSpectrumBounds.sum_sq_eigenvalues G hn hG] at hcs
  rw [energy]
  linarith

/-- `4 m ≤ ℰ(G)²`. -/
theorem four_mul_le_energy_sq : 4 * #G.edgeFinset ≤ energy G hn hG ^ 2 := by
  set l := hG.eigenvalues hn
  have hS := GraphSpectrumBounds.sum_eigenvalues G hn hG
  have hQ := GraphSpectrumBounds.sum_sq_eigenvalues G hn hG
  have hdiag : ∑ i, 2 * l i ^ 2 ≤ ∑ i, ∑ j, (|l i| * |l j| + l i * l j) := by
    refine sum_le_sum fun i _ => ?_
    have h := single_le_sum (s := univ) (f := fun j => |l i| * |l j| + l i * l j)
      (fun j _ => by
        have := neg_abs_le (l i * l j)
        rw [abs_mul] at this
        linarith) (mem_univ i)
    have : |l i| * |l i| + l i * l i = 2 * l i ^ 2 := by
      rw [abs_mul_abs_self]; ring
    rw [← this]; exact h
  have hsplit : ∑ i, ∑ j, (|l i| * |l j| + l i * l j) =
      energy G hn hG ^ 2 + (∑ i, l i) ^ 2 := by
    simp only [sum_add_distrib, energy, sq, sum_mul_sum]; rfl
  rw [hsplit, hS, ← mul_sum, hQ] at hdiag
  linarith

/-- `ℰ(G) ≥ 2 λ_max`. -/
theorem two_mul_le_energy (hpos : 0 < n) : 2 * hG.eigenvalues hn ⟨0, hpos⟩ ≤ energy G hn hG := by
  set l := hG.eigenvalues hn
  set z : Fin n := ⟨0, hpos⟩
  have hS := GraphSpectrumBounds.sum_eigenvalues G hn hG
  rw [← add_sum_erase _ _ (mem_univ z)] at hS
  rw [energy, ← add_sum_erase _ _ (mem_univ z)]
  have h1 : |∑ j ∈ univ.erase z, l j| ≤ ∑ j ∈ univ.erase z, |l j| := abs_sum_le_sum_abs _ _
  have h2 : ∑ j ∈ univ.erase z, l j = -l z := by linarith
  rw [h2, abs_neg] at h1
  linarith [le_abs_self (l z)]

end GraphEnergy
