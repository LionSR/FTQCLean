/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.Diagonal
import FTQCLean.Stabilizer.CheckCost.LatinSquare.PayloadPremium

/-!
# One additional gate per physical qubit, exactly

At distance three, once there is enough room, the minimum gate
count in the direct readout model is affine in the physical length.
The offset from `n+2k` has order `√k`. At the optimum, even
unlimited controls do not help. Every optimal plan uses one
control per row and has no sign gates.
-/

open Finset StabCode StabCode.Work

namespace PauliReadout

variable {n k A G T : ℕ}

theorem Direct.work_bound (h : Direct n k A G T) : Work n k 3 G := by
  obtain ⟨S, M, hm, hd, hk, _, hg⟩ := no_deadline_iff.mp ⟨T, h⟩
  exact ⟨S, M, hm, hd, hk, hg⟩

/-- All budgets and deadlines are subject to the same correction. -/
theorem Direct.payload_bound (h : Direct n k A G T) : n + 2 * k + premium k ≤ G :=
  h.work_bound.lower

theorem direct_of_work (ha : n - k ≤ A) (h : Work n k 3 G) :
    Direct n k A G (n + (n - k) - 1) := by
  obtain ⟨S, M, hm, hd, hk, hg⟩ := h
  have hh := S.rank_add_numLogical
  rw [Fintype.card_fin] at hh
  exact (Direct.diagonal hm.isGeneratedBy hd hk).mono le_rfl (by omega) hg (by omega)

/-- Exact feasibility in terms of the universal premium, at
all sufficiently long lengths. -/
theorem payload_iff (hn : k + 2 * premium k ≤ n) (ha : n - k ≤ A) :
    (∃ T, Direct n k A G T) ↔ n + 2 * k + premium k ≤ G :=
  ⟨fun ⟨_, h⟩ => h.payload_bound, fun h => ⟨_, direct_of_work ha ((iff_of_length hn).mpr h)⟩⟩

/-- **Exact linear cost beyond the threshold.** The optimum
is attained by the diagonal basis sweep. -/
theorem leastGates_payload (hn : k + 2 * premium k ≤ n) (ha : n - k ≤ A) :
    leastGates n k A = n + 2 * k + premium k := by
  obtain ⟨T, h⟩ := (payload_iff hn ha).mpr le_rfl
  obtain ⟨⟨_, ht⟩, hg⟩ := leastGates_spec h
  exact hg.antisymm ht.payload_bound

/-- **Exactly one gate per additional site**, uniformly over
payloads, for all widths at least the respective redundancy. -/
theorem leastGates_extra {B : ℕ} (m : ℕ) (hn : k + 2 * premium k ≤ n)
    (ha : n - k ≤ A) (hb : n + m - k ≤ B) :
    leastGates (n + m) k B = leastGates n k A + m := by
  rw [leastGates_payload (hn.trans (Nat.le_add_right _ _)) hb, leastGates_payload hn ha]
  omega

/-- A finite two-sided estimate at smaller lengths than needed
for the exact affine law. -/
theorem leastGates_squares (hn : k + 3 * k.sqrt + 5 * (2 * k.sqrt).sqrt + 16 ≤ n)
    (ha : n - k ≤ A) :
    n + 2 * k + premium k ≤ leastGates n k A ∧
    leastGates n k A ≤ n + 2 * k + (9 * k.sqrt + 13 * (2 * k.sqrt).sqrt + 41) := by
  obtain ⟨⟨_, ht⟩, hg⟩ := leastGates_spec (direct_of_work ha ((Fits.two k).at_length (by omega)))
  exact ⟨ht.payload_bound, hg⟩

/-- A plan attaining the universal price spends all its gates
on the data. Every fixed site is touched exactly once. -/
theorem Plan.optimal_structure (P : Plan n) (hk : k ≤ P.S.numLogical)
    (hg : P.gates ≤ n + 2 * k + premium k) :
    P.work = n + 2 * k + premium k ∧ (∀ j, P.a j = 1) ∧ P.corrections = 0 ∧
    n ≤ k + 2 * premium k + #(singles P.M) ∧
    ∀ i, (∃ t, Symp.Checks.letter (i, t) ∈ P.S.hat) ↔ i ∈ singles P.M := by
  have hw : n + 2 * k + premium k ≤ P.work :=
    (Work.of_rows P.generates P.distance hk le_rfl).lower
  have ha : P.r ≤ P.controls := by
    have hh := sum_le_sum (s := univ) fun j _ => show 1 ≤ P.a j from P.positive j
    simpa only [Plan.controls, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      using hh
  have := P.gate_count
  have hl : P.work ≤ n + 2 * k + premium k := by omega
  refine ⟨by omega, ?_, by omega, stability P.generates P.distance hk hl⟩
  intro j
  by_contra! hi
  have hh := sum_lt_sum (s := univ) (fun i _ => show 1 ≤ P.a i from P.positive i)
    ⟨j, mem_univ _, lt_of_le_of_ne (P.positive j) (Ne.symm hi)⟩
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hh
  change P.r < P.controls at hh
  omega

end PauliReadout
