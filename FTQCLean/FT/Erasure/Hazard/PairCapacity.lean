/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Hazard.Capacity
import FTQCLean.FT.Erasure.Hazard.PairGateLoss
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# A rate separation for overlapping pair faults

Take a ring of atoms. Each neighboring pair is lost with probability
1/8, independently per edge. Its quantum capacity is 17/32. At rate
1/2 unrestricted stabilizers have exponentially small achievable error,
while weight-six checks force exponentially small fidelity.
-/

open Finset Filter PatternLoss Real
open scoped Topology

namespace HazardLoss

/-- Equal incidence suffices, irrespective of the geometry of the
footprints, whenever the local product criterion holds. -/
theorem regular_capacity {β : ℕ → Type} [∀ n, Fintype (β n)] [∀ n, DecidableEq (β n)]
    (H : ∀ n, β n → Finset (Fin n)) {B d : ℕ} {p x : ℝ} (hB : 0 < B)
    (hs : ∀ᶠ n in atTop, (∀ j, (H n j).card ≤ B) ∧ ∀ i, (incident (H n) i).card = d + 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) (hp : 0 ≤ p) (h : p ≤ x * (1 - x) ^ (B * d)) :
    IsGreatest {R : ℝ | Achievable (fun n => lost (H n)) (fun _ => faultWeight (fun _ => p)) R}
      (2 * (1 - p) ^ (d + 1) - 1) := by
  have hp' : p ≤ 1 :=
    (h.trans (mul_le_of_le_one_right hx (pow_le_one₀ (by linarith) (sub_le_self _ hx)))).trans
      (by linarith)
  rw [show 2 * (1 - p) ^ (d + 1) - 1 = 1 - 2 * (1 - (1 - p) ^ (d + 1)) by ring]
  refine capacity_of_paired H (B := fun _ => B) (fun _ _ => hp) (fun _ _ => hp')
    (hs.mono fun _ hs' => ⟨hB, hs'.1⟩) (tendsto_const_div_atTop_nhds_zero_nat _) ?_ ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hs, eventually_gt_atTop 0] with n hn hn'
    simp_rw [fun i => rate_uniform (H n) p (hn.2 i)]
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin,
      mul_div_cancel_left₀ _ (by positivity)]
  exact hs.mono fun n hn =>
    (Admissible.of_degree (H n) (d := d) hn.1 (fun i => (hn.2 i).le) hx hx'
      (fun _ => hp) (fun _ => h)).paired

/-- A direct bound at half rate on any two-incidence array with
footprints of size at most two. -/
theorem error_le_pair_half {ι β : Type} [Fintype ι] [DecidableEq ι]
    [Fintype β] [DecidableEq β] (H : β → Finset ι) (hB : ∀ j, (H j).card ≤ 2)
    (hd : ∀ i, (incident H i).card = 2) {k : ℕ} (hk : 2 * k ≤ Fintype.card ι) :
    ∃ (S : StabCode ι) (_ : S.numLogical = k) (U : Encoder S.codeSpace (Fin (2 ^ k)))
      (D : KrausFamily (ι → Option F2) (Fin (2 ^ k))),
      D.IsTP ∧ 1 - fidelity (lost H) (faultWeight (fun _ => 1 / 8))
        (KrausFamily.single U.toMatrix) D ≤ exp (-(Fintype.card ι : ℝ) / 4608) := by
  have hg : (Fintype.card ι : ℝ) / 32 ≤ Fintype.card ι - (k : ℝ) -
      2 * ∑ A, faultWeight (fun _ => 1 / 8) A * (lost H A).card := by
    rw [expected_card]
    simp_rw [fun i => rate_uniform H (1 / 8) (hd i)]
    rw [sum_const, nsmul_eq_mul, card_univ]
    have : 2 * (k : ℝ) ≤ Fintype.card ι := by exact_mod_cast hk
    linarith
  obtain ⟨S, hS, U, D, hD, he⟩ := (reads H (by decide) hB).exists_error_le_exp
    (fun _ => by norm_num) (fun _ => by norm_num) (show k ≤ Fintype.card ι by omega)
    (by positivity) hg
  refine ⟨S, hS, U, D, hD, he.trans_eq ?_⟩
  rw [sum_const, nsmul_eq_mul, card_univ]
  congr 1
  rcases (Fintype.card ι).eq_zero_or_pos with hz | hpos
  · simp [hz]
  push_cast
  field_simp
  ring

namespace Ring

/-- One pair per link, including the pair across the end of the line. -/
def pairs (n : ℕ) (j : Fin n) : Finset (Fin n) := {j, finRotate n j}

variable {n : ℕ}

private theorem moves (hn : 2 ≤ n) (j : Fin n) : j ≠ finRotate n j := by
  obtain _ | n := n
  · omega
  intro h
  have := congrArg Fin.val h
  rw [coe_finRotate] at this
  split at this
  · subst j
    simp only [Fin.val_last] at this
    omega
  omega

theorem pair_card (hn : 2 ≤ n) (j : Fin n) : (pairs n j).card = 2 := by
  rw [pairs, card_insert_of_notMem (by simpa using moves hn j), card_singleton]

theorem incident_card (hn : 2 ≤ n) (i : Fin n) : (incident (pairs n) i).card = 2 := by
  have he : incident (pairs n) i = {i, (finRotate n).symm i} := by
    ext j
    simp only [mem_incident, pairs, mem_insert, mem_singleton, Equiv.eq_symm_apply]
    exact or_congr eq_comm eq_comm
  have hne : i ≠ (finRotate n).symm i :=
    fun h => moves hn i (((finRotate n).eq_symm_apply.1 h).symm)
  rw [he, card_insert_of_notMem (by simpa using hne), card_singleton]

/-- The unrestricted coding rate on the ring. -/
theorem capacity :
    IsGreatest {R : ℝ | Achievable (fun n => lost (pairs n))
      (fun _ => faultWeight (fun _ => 1 / 8)) R} (17 / 32) := by
  have hs : ∀ᶠ n in atTop, (∀ j, (pairs n j).card ≤ 2) ∧
      ∀ i, (incident (pairs n) i).card = 1 + 1 :=
    (eventually_ge_atTop 2).mono fun _ hn => ⟨fun j => (pair_card hn j).le, incident_card hn⟩
  convert regular_capacity pairs (by decide) hs (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num) using 1
  norm_num

end Ring

end HazardLoss
