/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.BlockDeletion
import FTQCLean.Stabilizer.ErrorStructure.Erasure.CheckComponents

/-!
# A maximum of local defect densities

Take all connected qubit regions with at least `r + 1` sites.
Count incident defects per site and scale by `r + 1` so that each
defect contributes at most one. The empty maximum is zero.
-/

open Finset

namespace StabCode

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {G : κ → Pauli ι} {r : ℕ} {A : Finset κ} {a : ℝ}

open Classical in
private noncomputable def densityScale (G : κ → Pauli ι) (r : ℕ) (C : Finset ι) : ℝ :=
  if (checkInteraction G).IsConnectedFinset C ∧ r < #C then (r + 1 : ℝ) / #C else 0

/-- Maximum incident defect density times `r + 1`. -/
noncomputable def clusterScore (G : κ → Pauli ι) (r : ℕ) (A : Finset κ) : ℝ :=
  univ.sup' univ_nonempty fun C => densityScale G r C * #(A ∩ incidentChecks G C)

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private theorem densityScale_mem (G : κ → Pauli ι) (r : ℕ) (C : Finset ι) :
    densityScale G r C ∈ Set.Icc 0 1 := by
  unfold densityScale
  split_ifs with h
  · have h₁ : (r : ℝ) + 1 ≤ #C := by exact_mod_cast h.2
    have h₂ : 0 < (#C : ℝ) := lt_of_lt_of_le (by positivity) h₁
    exact ⟨by positivity, (div_le_one h₂).2 h₁⟩
  · simp

theorem clusterScore_isUnitXOS (G : κ → Pauli ι) (r : ℕ) : IsUnitXOS (clusterScore G r) := by
  intro A
  let f (B : Finset κ) (C : Finset ι) := densityScale G r C * #(B ∩ incidentChecks G C)
  obtain ⟨C, hc, he⟩ := exists_mem_eq_sup' univ_nonempty (f A)
  let u (j : κ) := if j ∈ incidentChecks G C then densityScale G r C else 0
  have hu (B : Finset κ) : ∑ j ∈ B, u j = f B C := by
    unfold u f
    rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, mul_comm]
  obtain ⟨h₁, h₂⟩ := densityScale_mem G r C
  exact ⟨u, fun j => by unfold u; split <;> simp [h₁],
    fun j => by unfold u; split <;> simp [h₂], (hu A).trans he.symm,
    fun B => (hu B).trans_le (le_sup' (f B) hc)⟩

/-- The score tests all large connected sets at a common density. -/
theorem clusterScore_le_iff (ha : 0 ≤ a) :
    clusterScore G r A ≤ a * (r + 1) ↔
      ∀ C, (checkInteraction G).IsConnectedFinset C → r < #C →
        (#(A ∩ incidentChecks G C) : ℝ) ≤ a * #C := by
  classical
  rw [clusterScore, sup'_le_iff]
  have he (C : Finset ι) (hc : (checkInteraction G).IsConnectedFinset C) (hr : r < #C) :
      densityScale G r C * #(A ∩ incidentChecks G C) ≤ a * (r + 1) ↔
        (#(A ∩ incidentChecks G C) : ℝ) ≤ a * #C := by
    have hp : 0 < (#C : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hr)
    rw [densityScale, ite_eq_left ⟨hc, hr⟩, div_mul_eq_mul_div, div_le_iff₀ hp,
      mul_comm a, mul_assoc]
    exact mul_le_mul_iff_right₀ (by positivity)
  constructor
  · exact fun h C hc hr => (he C hc hr).1 (h C (mem_univ _))
  intro h C _
  by_cases hh : (checkInteraction G).IsConnectedFinset C ∧ r < #C
  · exact (he C hh.1 hh.2).2 (h _ hh.1 hh.2)
  · rw [densityScale, ite_eq_right hh, zero_mul]
    positivity

theorem density_lt_of_clusterScore_lt {C : Finset ι} (hc : (checkInteraction G).IsConnectedFinset C)
    (hr : r < #C) (h : clusterScore G r A < a * (r + 1)) :
    (#(A ∩ incidentChecks G C) : ℝ) < a * #C := by
  have hh := (le_sup' (fun B => densityScale G r B * #(A ∩ incidentChecks G B))
    (mem_univ C)).trans_lt h
  have hp : 0 < (#C : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hr)
  rw [densityScale, ite_eq_left ⟨hc, hr⟩, div_mul_eq_mul_div, div_lt_iff₀ hp, mul_comm a,
    mul_assoc] at hh
  exact (mul_lt_mul_iff_right₀ (by positivity : 0 < (r : ℝ) + 1)).1 hh

end StabCode
