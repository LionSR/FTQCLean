/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.PassiveStorage
import FTQCLean.FT.Reliability.Storage.UnitaryLifetime

/-!
# Width with and without intermediate unitary control

For one unknown faulty site at each of T successive times, unrestricted
unitary control needs (2+o(1))T qubits. With a single recovery at the
end and no intermediate operations, at least 6T−1 qubits are necessary.
Both statements use a common decoder for coherent fault histories.
-/

open Filter
open scoped Topology

noncomputable section

namespace Reliability.ExactMemory.LocalFaults

variable {n T t u : ℕ}

theorem Feasible.shorten (h : Feasible n T) (ht : t ≤ T) : Feasible n t := by
  obtain ⟨I, _, _, hi, hs⟩ := h
  refine ⟨I, inferInstance, inferInstance, hi, reliable_iff.mpr (protects_iff.mpr ?_)⟩
  have hh := protects_iff.mp hs.protects
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [List.replicate_add, List.map_append, stores_append] at hh
  exact stores_iff_evolve.mpr ⟨hh.fits, hh.fits.le_capacity⟩

/-- Least physical width for T rounds of exact storage of a qubit. -/
def minimumWidth (T : ℕ) : ℕ := sInf {n | Feasible n T}

theorem Feasible.minimumWidth_le (h : Feasible n T) : minimumWidth T ≤ n :=
  Nat.sInf_le h

theorem width_attained (T : ℕ) : Feasible (minimumWidth T) T := by
  refine Nat.sInf_mem (s := {n | Feasible n T}) ⟨activeSize 1 + T * 6, ?_⟩
  change Feasible (activeSize 1 + T * 6) T
  simpa only [Nat.mul_one] using
    (feasible_groups (n := activeSize 1 + T * 6) (p := T) (t := 1) (w := 1)
      Nat.one_pos (Nat.le_add_right _ _) (by simp; omega))

theorem width_lower (T : ℕ) : 2 * T < minimumWidth T :=
  (width_attained T).upper

/-- A finite estimate for width. The final block may be incomplete. -/
theorem width_upper (hu : 0 < u) (T : ℕ) :
    u * minimumWidth T ≤
      (2 * u + 4) * T + u * (activeSize (u ^ 2) + (u + 1) * (2 * u + 1)) := by
  let m := activeSize (u ^ 2)
  let d := (u + 1) * (2 * u + 1)
  let p := T / u ^ 2
  have hpt : T ≤ (p + 1) * u ^ 2 := by
    have hh := Nat.mod_add_div T (u ^ 2)
    have hl := Nat.mod_lt T (show 0 < u ^ 2 by positivity)
    rw [Nat.mul_comm] at hh
    rw [Nat.succ_mul]
    unfold p
    omega
  have hf : Feasible (m + (p + 1) * d) ((p + 1) * u ^ 2) := by
    refine feasible_groups hu (Nat.le_add_right m _) ?_
    change _ ≤ u * (m + (p + 1) * d - m)
    rw [Nat.add_sub_cancel_left]
    exact le_of_eq (by unfold d; ring)
  have hc : u * d ≤ (2 * u + 4) * u ^ 2 := by
    unfold d
    nlinarith
  calc
    _ ≤ u * (m + (p + 1) * d) := Nat.mul_le_mul_left _ (hf.shorten hpt).minimumWidth_le
    _ = p * (u * d) + u * (m + d) := by ring
    _ ≤ p * ((2 * u + 4) * u ^ 2) + u * (m + d) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left p hc) _
    _ = (2 * u + 4) * (p * u ^ 2) + u * (m + d) := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)) _

/-- Two physical qubits per time step are asymptotically necessary
and sufficient for one logical qubit. -/
theorem width_limit :
    Tendsto (fun T : ℕ ↦ (minimumWidth T : ℝ) / T) atTop (𝓝 2) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop 0] with T ht
    have hh : 2 * (T : ℝ) < minimumWidth T := by exact_mod_cast width_lower T
    exact ha.trans ((lt_div_iff₀ (by exact_mod_cast ht : (0 : ℝ) < T)).mpr hh)
  · intro a ha
    have hpos := sub_pos.mpr ha
    obtain ⟨u, hu⟩ := exists_nat_gt (5 / (a - 2))
    have hup : 0 < u := by exact_mod_cast (lt_trans (by positivity : (0 : ℝ) < _) hu)
    have hmul := (div_lt_iff₀ hpos).mp hu
    filter_upwards [eventually_ge_atTop (u * (activeSize (u ^ 2) +
      (u + 1) * (2 * u + 1))), eventually_gt_atTop 0] with T ht ht'
    have hle : (u : ℝ) * minimumWidth T ≤ (2 * (u : ℝ) + 4) * T + T := by
      exact_mod_cast (width_upper hup T).trans (Nat.add_le_add_left ht _)
    have htp : (0 : ℝ) < T := by exact_mod_cast ht'
    apply (div_lt_iff₀ htp).mpr
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg u : (0 : ℝ) ≤ u)
    nlinarith only [hle, mul_lt_mul_of_pos_right hmul htp]

/-- Every factor strictly below three is eventually a guaranteed
saving in width over every passive code for the same fault histories. -/
theorem width_saving {c : ℝ} (hc : c < 3) :
    ∀ᶠ T : ℕ in atTop, ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
      Passive F2 ι 1 (List.replicate T 1) → c * minimumWidth T < (Fintype.card ι : ℝ) := by
  have hlim : Tendsto (fun T : ℕ ↦ c * ((minimumWidth T : ℝ) / T) + 1 / T)
      atTop (𝓝 (c * 2 + 0)) :=
    (width_limit.const_mul c).add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [hlim.eventually (gt_mem_nhds (show c * 2 + 0 < 6 by linarith)),
    eventually_gt_atTop 0] with T ht hpos ι _ _ hp
  have hh : 6 * T ≤ Fintype.card ι + 1 := by simpa using hp.six_mul_le
  have he : 6 * (T : ℝ) ≤ (Fintype.card ι : ℝ) + 1 := by exact_mod_cast hh
  change c * ((minimumWidth T : ℝ) / T) + 1 / T < 6 at ht
  rw [← mul_div_assoc, ← add_div, div_lt_iff₀ (by exact_mod_cast hpos : (0 : ℝ) < T)] at ht
  linarith only [ht, he]

end Reliability.ExactMemory.LocalFaults

end
