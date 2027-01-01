/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.AncillaCost
import FTQCLean.FT.Readout.Clocks.BatchClock
import FTQCLean.Stabilizer.CheckCost.LatinSquare.DeadlineBlocks
import FTQCLean.Stabilizer.CheckCost.Corners.PeakPremium

/-!
# Gate cost at a deadline, with room for sparse checks

The minimum excess above `n+2k` has order `√k + k/T` when
`T ≥ 18`, with explicit sufficient space of the same order
and at most one control per unit of redundancy. More controls
are allowed even in the lower bound. All three batches carry
their signs in the actual clock and need no CZ correction.
-/

open Finset StabCode
open StabCode.Work (premium premium_bounds)
open StabCode.Batched (space overhead)

namespace PauliReadout

variable {n k A G T e w R : ℕ}

/-- Minimum total two-qubit gates at deadline `T`. Use
`deadlineGates_spec` with a feasibility witness. -/
noncomputable def deadlineGates (n k A T : ℕ) := sInf {G | Direct n k A G T}

theorem deadlineGates_spec (h : Direct n k A G T) :
    Direct n k A (deadlineGates n k A T) T ∧ deadlineGates n k A T ≤ G :=
  ⟨Nat.sInf_mem (s := {g | Direct n k A g T}) ⟨_, h⟩, Nat.sInf_le h⟩

/-- **Gate-depth obstruction**, independent of the number of
controls, the number of fixed qubits or any assumed purity. -/
theorem Direct.deadline_charge (h : Direct n k A (n + 2 * k + e) T) :
    9 * k ≤ max 27 (T + 21) * e := by
  obtain ⟨P, hk, _, hg, ht⟩ := h
  have hh : ∑ j, (P.M j).weight ≤ Fintype.card (Fin n) + 2 * k + e := by
    rw [Fintype.card_fin]
    change P.work ≤ _
    unfold Plan.gates at hg
    omega
  apply P.generates.peak_premium P.distance hk hh
  intro i
  have hd : P.t ≤ T := (Nat.le_add_right P.t P.b).trans ht
  exact (P.data.capacities.2 i).trans hd

theorem Direct.fast_charge (h : Direct n k A (n + 2 * k + e) T) (he : 3 * e < k) :
    9 * k ≤ (T + 21) * e := by
  have hh := h.deadline_charge
  rw [← Nat.mul_max_mul_right] at hh
  omega

/-- Repeated independent Latin squares give the claimed costs
in an actual direct circuit, including the zero-correction proof. -/
theorem Direct.three_batches (h : Batched.Fits k w R e) (hw : 0 < w)
    (hn : k + R ≤ n) (ha : n - k ≤ A) : Direct n k A (n + 2 * k + e) (3 * w) :=
  of_batches (h.at_length hw hn) hw ha

/-- **Upper bound for every deadline from eighteen onward.** -/
theorem deadline_upper (hT : 18 ≤ T) (hn : k + space k T ≤ n) (ha : n - k ≤ A) :
    Direct n k A (n + 2 * k + overhead k T) T :=
  (Direct.three_batches (Batched.Fits.deadline k hT) (by omega) hn ha).mono
    le_rfl le_rfl le_rfl (by omega)

/-- At the square-root time scale the leading premium of eight
is already attainable with the same space as the static design. -/
theorem square_deadline (hn : k + (3 * k.sqrt + 5 * (2 * k.sqrt).sqrt + 14) ≤ n)
    (ha : n - k ≤ A) :
    Direct n k A (n + 2 * k + (8 * k.sqrt + 12 * (2 * k.sqrt).sqrt + 30))
      (3 * (k.sqrt + 4)) :=
  Direct.three_batches (Batched.Fits.trim_two k) (by omega) hn ha

/-- **Two-sided finite deadline law.** Bounds the excess of the
true minimum at the deadline. The last two inequalities isolate
the square-root term and the short-deadline term respectively. -/
theorem deadline_bounds (hT : 18 ≤ T) (hn : k + space k T ≤ n) (ha : n - k ≤ A) :
    ∃ e, deadlineGates n k A T = n + 2 * k + e ∧
      Direct n k A (n + 2 * k + e) T ∧ e ≤ overhead k T ∧ premium k ≤ e ∧
      225 * k ≤ 4 * e ^ 2 + 600 * e ∧ 9 * k ≤ max 27 (T + 21) * e := by
  obtain ⟨h, hh⟩ := deadlineGates_spec (deadline_upper hT hn ha)
  have hl := h.payload_bound
  let E := deadlineGates n k A T - (n + 2 * k)
  have he : deadlineGates n k A T = n + 2 * k + E := by unfold E; omega
  have hv : premium k ≤ E := by omega
  rw [he] at h
  exact ⟨E, he, h, by omega, hv, (premium_bounds k).1.trans
    (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hv 2))
      (Nat.mul_le_mul_left 600 hv)), h.deadline_charge⟩

/-- A version with only square roots and ratios. No relation
between the growth of `T` and `k` is required. -/
theorem deadline_order (hT : 34 ≤ T) (hn : k + space k T ≤ n) (ha : n - k ≤ A) :
    ∃ e, deadlineGates n k A T = n + 2 * k + e ∧
      3 * (k.sqrt + k / T) ≤ 4 * e ∧ e ≤ 20 * k.sqrt + 48 * (k / T) + 78 := by
  obtain ⟨e, he, _, hu, hl, _, ht⟩ := deadline_bounds (by omega : 18 ≤ T) hn ha
  have hs : k.sqrt ≤ e := by
    have hi := (Work.premium_lower k).trans (Nat.mul_le_mul hl (by omega : 2 * premium k + 1 ≤
      2 * e + 1))
    have hh : k ≤ e * e := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) e]
    exact (Nat.sqrt_le_sqrt hh).trans_eq (Nat.sqrt_eq e)
  have hd : 3 * (k / T) ≤ e := by
    have ha := ht.trans (Nat.mul_le_mul_right e (show max 27 (T + 21) ≤ 3 * T by omega))
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < T)
    linarith [Nat.mul_div_le k T]
  have hx : 24 * k / (T - 17) ≤ 48 * (k / T) + 48 := by
    have h₁ := Nat.div_mul_le_self (24 * k) (T - 17)
    have h₂ := Nat.mul_le_mul_left (24 * k / (T - 17)) (show T ≤ 2 * (T - 17) by omega)
    have h₃ := Nat.lt_mul_div_succ k (by omega : 0 < T)
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < T)
    linarith
  have hy : (2 * k.sqrt).sqrt < k.sqrt + 1 := Nat.sqrt_lt.mpr (by nlinarith)
  unfold overhead at hu
  exact ⟨e, he, by omega, by omega⟩

end PauliReadout
