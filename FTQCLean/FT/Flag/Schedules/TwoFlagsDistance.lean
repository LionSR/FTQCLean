/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Flag.Schedules.ScheduleDistance
import FTQCLean.FT.Flag.Schedules.TwoFlags

/-!
# Two interleaved flags on a code of distance six

Measure every generator of a stabilizer code, of weight five or six, with the circuit with two
interleaved flags (`FTQCLean.FT.Flag.Schedules.TwoFlags`). If the code has distance at least six,
then two errors compatible with the same flag events and with the same syndrome differ by a
stabilizer, whatever the code: no table of flagged errors is needed. So the block-restart
protocol of `FTQCLean.FT.Flag.Correction.ShorEC` corrects two faults on every such code.

The reason is a bound on one circuit. Two fault configurations with the same flags add up to a
configuration with trivial flags, and a configuration of at most two, three or four faulty
locations with trivial flags leaves a data error of weight at most two, four or five up to the
measured Pauli (`TwoFlag.core_four`, checked by `decide`). The bound is superadditive in the number
of faults, so two errors with the same flag events differ by a stabilizer times an operator of
weight at most five (`flagErr_add_induction`).

## Main statements

* `PauliFrame.TwoFlag.core_four`: the finite core for at most four faults with trivial flags.
* `PauliFrame.FlagCircuit.twoFlagErrors_add`: two flagged errors with the same flags add up to an
  operator of weight at most `2`, `4` or `5` (for `2`, `3`, `4` faults) up to the measured Pauli.
* `PauliFrame.twoFlag_flagDistinguishable`: flag distinguishability for two faults on a code of
  distance at least six.
* `PauliFrame.twoFlag_flagShorEC_isFTEC`: flag fault-tolerant error correction for two faults on
  every code of distance at least six whose generators have weight five or six.

Source: C. Chamberland, M. E. Beverland, *Flag fault-tolerant error correction with arbitrary
distance codes*, Quantum 2, 53 (2018), arXiv:1708.02246, whose condition on the code is checked
here once for all codes of distance at least six.
-/

open Finset

namespace PauliFrame

namespace TwoFlag

/-- The weight bound for a configuration of `n` faulty locations with trivial flags. -/
def mergedBound : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | _ => 5

theorem mergedBound_eq (n : ℕ) : mergedBound n = if n ≤ 2 then n else if n = 3 then 4 else 5 := by
  rcases n with _ | _ | _ | _ | n <;> rfl

theorem mergedBound_mono : Monotone mergedBound := fun a b h => by
  rw [mergedBound_eq, mergedBound_eq]
  split_ifs <;> omega

/-- The combinatorial core for the faulty gates `S` with `#S = j`, `i` of them among the first
two gates. -/
def CoreFour (w j i : ℕ) : Prop :=
  ∀ S : Finset (Fin w), S.card = j → (S.filter fun k => k.val < 2).card = i →
    ∀ kx : Fin w → F2, (∀ k, kx k ≠ 0 → k ∈ S) →
    ∀ cA cF : Fin 4 → F2, S.card + FlagSchedule.nzc cA cF ≤ 4 →
    ∀ pF fF : Fin 2 → F2,
      S.card + FlagSchedule.nzc cA cF + hammingNorm pF + hammingNorm fF ≤ 4 →
    (twoFlagSched w).flagOf kx cA cF pF fF = 0 →
    ∃ a : F2, ((univ.filter fun k => (twoFlagSched w).hookPatOf kx cA k + a ≠ 0) ∪ S).card ≤
      mergedBound (S.card + FlagSchedule.nzc cA cF + hammingNorm pF + hammingNorm fF)

/- The kernel enumerates the fault configurations, in one decision for each number of gates, each
number of faulty gates and each number of them among the first two gates. -/

theorem coreFour_5_0_0 : CoreFour 5 0 0 := by
  unfold CoreFour
  decide +kernel

theorem coreFour_5_1_0 : CoreFour 5 1 0 := by
  unfold CoreFour
  decide +kernel

theorem coreFour_5_1_1 : CoreFour 5 1 1 := by
  unfold CoreFour
  decide +kernel

theorem coreFour_5_2_0 : CoreFour 5 2 0 := by
  unfold CoreFour
  decide +kernel

theorem coreFour_5_2_1 : CoreFour 5 2 1 := by
  unfold CoreFour
  decide +kernel

theorem coreFour_5_2_2 : CoreFour 5 2 2 := by
  unfold CoreFour
  decide +kernel

theorem coreFour_5_3_0 : CoreFour 5 3 0 := by
  unfold CoreFour
  decide +kernel

theorem coreFour_5_3_1 : CoreFour 5 3 1 := by
  unfold CoreFour
  decide +kernel

theorem coreFour_5_3_2 : CoreFour 5 3 2 := by
  unfold CoreFour
  decide +kernel

theorem coreFour_5_4_0 : CoreFour 5 4 0 := by
  unfold CoreFour
  decide +kernel

theorem coreFour_5_4_1 : CoreFour 5 4 1 := by
  unfold CoreFour
  decide +kernel

theorem coreFour_5_4_2 : CoreFour 5 4 2 := by
  unfold CoreFour
  decide +kernel

theorem coreFour_6_0_0 : CoreFour 6 0 0 := by
  unfold CoreFour
  decide +kernel

theorem coreFour_6_1_0 : CoreFour 6 1 0 := by
  unfold CoreFour
  decide +kernel

theorem coreFour_6_1_1 : CoreFour 6 1 1 := by
  unfold CoreFour
  decide +kernel

theorem coreFour_6_2_0 : CoreFour 6 2 0 := by
  unfold CoreFour
  decide +kernel

theorem coreFour_6_2_1 : CoreFour 6 2 1 := by
  unfold CoreFour
  decide +kernel

theorem coreFour_6_2_2 : CoreFour 6 2 2 := by
  unfold CoreFour
  decide +kernel

theorem coreFour_6_3_0 : CoreFour 6 3 0 := by
  unfold CoreFour
  decide +kernel

theorem coreFour_6_3_1 : CoreFour 6 3 1 := by
  unfold CoreFour
  decide +kernel

theorem coreFour_6_3_2 : CoreFour 6 3 2 := by
  unfold CoreFour
  decide +kernel

theorem coreFour_6_4_0 : CoreFour 6 4 0 := by
  unfold CoreFour
  decide +kernel

theorem coreFour_6_4_1 : CoreFour 6 4 1 := by
  unfold CoreFour
  decide +kernel

theorem coreFour_6_4_2 : CoreFour 6 4 2 := by
  unfold CoreFour
  decide +kernel

/-- **Combinatorial core** for at most four faults with trivial flags, on five or six gates: up
to the measured Pauli, the hook pattern and the faulty gates cover at most `mergedBound n`
positions, for `n` faulty locations. -/
theorem core_four {w : ℕ} (hw : w = 5 ∨ w = 6) : ∀ S : Finset (Fin w), S.card ≤ 4 →
    ∀ kx : Fin w → F2, (∀ k, kx k ≠ 0 → k ∈ S) →
    ∀ cA cF : Fin 4 → F2, S.card + FlagSchedule.nzc cA cF ≤ 4 →
    ∀ pF fF : Fin 2 → F2,
      S.card + FlagSchedule.nzc cA cF + hammingNorm pF + hammingNorm fF ≤ 4 →
    (twoFlagSched w).flagOf kx cA cF pF fF = 0 →
    ∃ a : F2, ((univ.filter fun k => (twoFlagSched w).hookPatOf kx cA k + a ≠ 0) ∪ S).card ≤
      mergedBound (S.card + FlagSchedule.nzc cA cF + hammingNorm pF + hammingNorm fF) := by
  intro S hS
  have hi : (S.filter fun k => k.val < 2).card ≤ 2 :=
    (card_le_card (filter_subset_filter _ (subset_univ S))).trans
      (by rcases hw with rfl | rfl <;> decide)
  have hij : (S.filter fun k => k.val < 2).card ≤ S.card := card_filter_le _ _
  have h : ∀ j ≤ 4, ∀ i ≤ j, i ≤ 2 → CoreFour w j i := by
    intro j hj i hij hi
    rcases hw with rfl | rfl <;> interval_cases j <;> interval_cases i <;>
      first
      | exact coreFour_5_0_0 | exact coreFour_5_1_0 | exact coreFour_5_1_1 | exact coreFour_5_2_0
      | exact coreFour_5_2_1 | exact coreFour_5_2_2 | exact coreFour_5_3_0 | exact coreFour_5_3_1
      | exact coreFour_5_3_2 | exact coreFour_5_4_0 | exact coreFour_5_4_1 | exact coreFour_5_4_2
      | exact coreFour_6_0_0 | exact coreFour_6_1_0 | exact coreFour_6_1_1 | exact coreFour_6_2_0
      | exact coreFour_6_2_1 | exact coreFour_6_2_2 | exact coreFour_6_3_0 | exact coreFour_6_3_1
      | exact coreFour_6_3_2 | exact coreFour_6_4_0 | exact coreFour_6_4_1 | exact coreFour_6_4_2
  exact h S.card hS _ hij hi S rfl rfl

end TwoFlag

namespace FlagCircuit

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ} (C : FlagCircuit ι w)

/-- **Two flagged errors with the same flags** add up, up to the measured Pauli, to an operator
of weight at most `TwoFlag.mergedBound` of the number of faults. -/
theorem twoFlagErrors_add (hw : w = 5 ∨ w = 6) {c : Fin 2 → F2} {v v' : ℕ} {h h' : Symp ι F2}
    (hh : h ∈ C.twoFlagErrors c v) (hh' : h' ∈ C.twoFlagErrors c v') (hv : v + v' ≤ 4) :
    ∃ a : F2, Symp.weight (h + h' + a • C.pauli) ≤ TwoFlag.mergedBound (v + v') :=
  C.schedErrors_add_of_bound _ TwoFlag.mergedBound_mono (fun S kx hkx cA cF pF fF hn hfl =>
    TwoFlag.core_four hw S (by omega) kx hkx cA cF (by omega) pF fF hn hfl) hh hh' hv

end FlagCircuit

section Distinguishable

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Submodule F2 (Symp ι F2)} {w : ℕ}

/-- **Flag distinguishability for two faults on a code of distance at least six**, when every
generator is measured with two interleaved flags on five or six gates. -/
theorem twoFlag_flagDistinguishable (hV : V ≤ Symp.dual V) (hd : DistGE V 6)
    (C : ℕ → FlagCircuit ι w) (hw : w = 5 ∨ w = 6) (hM : ∀ j, (C j).pauli ∈ V) :
    FlagDistinguishable V (fun j => (C j).twoFlagErrors) 2 := by
  intro L x y hx hy hxy
  obtain ⟨s, hs, h⟩ := flagErr_add_induction (B := 4)
    (P := fun b u => ∃ s ∈ V, Symp.weight (u + s) ≤ TwoFlag.mergedBound b)
    (fun b u hb hu => ⟨0, V.zero_mem, by
      rw [add_zero, TwoFlag.mergedBound_eq]
      split_ifs <;> omega⟩)
    (fun j c v v' h h' hv hh hh' => by
      obtain ⟨a, ha⟩ := (C j).twoFlagErrors_add hw hh hh' hv
      exact ⟨_, V.smul_mem a (hM j), ha⟩)
    (fun a b u v hab hu hv => by
      obtain ⟨s, hs, h⟩ := hu
      obtain ⟨s', hs', h'⟩ := hv
      refine ⟨s + s', V.add_mem hs hs', ?_⟩
      rw [add_add_add_comm]
      refine (Symp.weight_add_le _ _).trans ((Nat.add_le_add h h').trans ?_)
      simp only [TwoFlag.mergedBound_eq]
      split_ifs <;> omega) L 2 2 x y le_rfl hx hy
  replace h : Symp.weight (x + y + s) ≤ 5 := h
  have := V.sub_mem (hd _ (add_mem hxy (hV hs)) (by omega)) hs
  rwa [add_sub_cancel_right] at this

/-- **Flag fault-tolerant error correction for two faults on every code of distance at least
six** whose generators have weight five or six: each generator is measured with two interleaved
flags, in blocks of nine rounds and at most three blocks (ECRP and ECCP for two faults). -/
theorem twoFlag_flagShorEC_isFTEC (hV : V ≤ Symp.dual V) {m : ℕ} (C : ℕ → FlagCircuit ι w)
    (hw : w = 5 ∨ w = 6) (hM : ∀ j, (C j).pauli ∈ V)
    (hspan : Submodule.span F2 (Set.range fun j : Fin m => (C j).pauli) = V)
    (hd : DistGE V 6) :
    (flagShorEC (fun j => (C j).twoFlagGadget) m (fun j => (C j).pauli)
      (fun j => (C j).twoFlagErrors) 2 9 3).IsFTEC V 2 :=
  flagShorEC_isFTEC hV hspan (fun j _ => (C j).twoFlagGadget_isTFlag hw)
    (twoFlag_flagDistinguishable hV hd C hw hM) le_rfl le_rfl

end Distinguishable

end PauliFrame
