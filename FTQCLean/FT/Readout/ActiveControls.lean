/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.DeadlineCost

/-!
# Active check rows and their copying cost

A large physical register may include many singly touched sites.
Only checks still active away from those sites help measure the
logical register. They require three interactions per logical
qubit to leading order, and the controls they use cost either
rank or copying gates. Adding this time constraint to the corner
bound raises the short-deadline coefficient from nine to twelve.
-/

open Finset StabCode

namespace PauliReadout

variable {n k A G T e : ℕ}

namespace Plan

variable (P : Plan n)

/-- Exact number of tree gates. -/
def copies := ∑ i, (P.a i - 1)

theorem controls_count : P.controls = P.r + P.copies := by
  have he (i : Fin P.r) : P.a i = 1 + (P.a i - 1) := by have := P.positive i; omega
  have hh := sum_congr (s₁ := univ) rfl (fun i _ => he i)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hh
  exact hh

theorem gates_count : P.gates = P.work + P.copies + P.corrections := by
  have := P.controls_count
  have := P.gate_count
  omega

/-- All copying gates can be charged to a selected sublist. The
root wires of the omitted rows cannot help this sublist. -/
theorem active_cut {q : ℕ} (b : Fin q ↪ Fin P.r) (ht : P.depth ≤ T) :
    ∑ i, (P.M (b i)).weight ≤ T * (q + P.copies) := by
  have ha : ∑ i, P.a (b i) ≤ q + P.copies := by
    have hh := sum_le_univ_sum_of_nonneg (s := univ.image b) (fun i => Nat.zero_le (P.a i - 1))
    rw [sum_image b.injective.injOn] at hh
    have he (i : Fin q) : P.a (b i) = 1 + (P.a (b i) - 1) := by have := P.positive (b i); omega
    have hx := sum_congr (s₁ := univ) rfl (fun i _ => he i)
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hx
    exact hx.le.trans (Nat.add_le_add_left hh _)
  have hd : P.t ≤ T := (Nat.le_add_right P.t P.b).trans ht
  refine le_trans ?_ (Nat.mul_le_mul hd ha)
  rw [mul_sum]
  exact sum_le_sum fun i _ => P.data.capacities.1 (b i)

/-- Three separate contributions to the gate premium. `H` is
the total excess above three on a selected sublist. `R` counts
rank away from fixed spectator sites. -/
theorem active_profile (hk : k ≤ P.S.numLogical) (ht : P.depth ≤ T) :
    ∃ H R, R ≤ n - k ∧ R + P.copies ≤ P.controls ∧
      n + 2 * k + H + R + P.copies ≤ P.gates ∧
      3 * k ≤ T * (R + P.copies) + 3 * R ∧ 9 * k ≤ (T + 21) * H + 27 * R := by
  have hd : P.t ≤ T := (Nat.le_add_right P.t P.b).trans ht
  obtain ⟨q, H, R, b, hq, hR, hw, ha, hh⟩ := P.generates.peak_profile P.distance hk
    (D := T) (fun i => (P.data.capacities.2 i).trans hd)
  have hr := P.S.rank_add_numLogical
  have hs := P.generates.rank_le_card
  rw [Fintype.card_fin] at hr hs hw
  change n + 2 * k + H + R ≤ P.work at hw
  refine ⟨H, R, by omega, by rw [controls_count]; omega, by rw [gates_count]; omega,
    ha.trans (Nat.add_le_add ?_ (Nat.mul_le_mul_left _ hq)), hh⟩
  exact (P.active_cut b ht).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right hq _))

end Plan

/-- **Universal deadline converse**, including tree gates.
At excess `e` every direct circuit requires `(T+30)e ≥ 12k`. -/
theorem Direct.copy_charge (h : Direct n k A (n + 2 * k + e) T) :
    12 * k ≤ (T + 30) * e := by
  obtain ⟨P, hk, _, hg, ht⟩ := h
  obtain ⟨H, R, _, _, hw, ha, hh⟩ := P.active_profile hk ht
  have he := Nat.mul_le_mul_left (T + 30) (show H + R + P.copies ≤ e by omega)
  linarith [Nat.zero_le P.copies]

/-- When redundancy is scarce, the deadline forces the use of
extra controls. The count holds even for redundant rows. -/
theorem Plan.copies_lower (P : Plan n) (hk : k ≤ P.S.numLogical) (ht : P.depth ≤ T) :
    3 * k ≤ (T + 3) * (n - k) + T * P.copies := by
  obtain ⟨_, R, hr, _, _, h, _⟩ := P.active_profile hk ht
  linarith [Nat.mul_le_mul_left T hr]

/-- A finite comparison for the actual optimum in the entire
range where the three-batch construction is certified. -/
theorem deadline_copy_bounds (hT : 18 ≤ T) (hn : k + Batched.space k T ≤ n) (ha : n - k ≤ A) :
    ∃ e, deadlineGates n k A T = n + 2 * k + e ∧
      12 * k ≤ (T + 30) * e ∧ e ≤ Batched.overhead k T := by
  obtain ⟨e, he, hd, hu, _⟩ := deadline_bounds hT hn ha
  exact ⟨e, he, hd.copy_charge, hu⟩

end PauliReadout
