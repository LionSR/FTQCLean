/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FlagScheduleDistance

/-!
# Two interleaved flags on a code of distance six

Measure every generator of a stabilizer code, of weight five or six, with the circuit with two
interleaved flags (`FTQCLean.FT.FlagTwoFlags`). If the code has distance at least six, then
two errors compatible with the same flag events and with the same syndrome differ by a
stabilizer, whatever the code: no table of flagged errors is needed. So the block-restart
protocol of `FTQCLean.FT.FlagShorEC` corrects two faults on every such code.

The reason is a bound on one circuit. Two fault configurations with the same flags add up to a
configuration with trivial flags, and a configuration of at most two, three or four faulty
locations with trivial flags leaves a data error of weight at most two, four or five up to the
measured Pauli (`TwoFlag.core_four`, checked by `decide`). The two errors of every case of
`flagErr_two_cases` then differ by a stabilizer times an operator of weight at most five.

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

set_option maxHeartbeats 0 in
-- The kernel enumerates every fault configuration of at most four locations.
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
  rcases hw with rfl | rfl <;> decide +kernel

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

omit [DecidableEq ι] in
/-- An element of the normalizer that is a stabilizer away from an operator of weight at most
five lies in the stabilizer, on a code of distance at least six. -/
theorem mem_of_weight_add_le_five (hV : V ≤ Symp.dual V) (hd : DistGE V 6) {x s : Symp ι F2}
    (hx : x ∈ Symp.dual V) (hs : s ∈ V) (hw : Symp.weight (x + s) ≤ 5) : x ∈ V := by
  have h := V.sub_mem (hd (x + s) (Submodule.add_mem _ hx (hV hs)) (by omega)) hs
  rwa [add_sub_cancel_right] at h

/-- **Flag distinguishability for two faults on a code of distance at least six**, when every
generator is measured with two interleaved flags on five or six gates. -/
theorem twoFlag_flagDistinguishable (hV : V ≤ Symp.dual V) (hd : DistGE V 6)
    (C : ℕ → FlagCircuit ι w) (hw : w = 5 ∨ w = 6) (hM : ∀ j, (C j).pauli ∈ V) :
    FlagDistinguishable V (fun j => (C j).twoFlagErrors) 2 := by
  intro L x y hx hy hxy
  rcases flagErr_two_cases hx with ⟨rfl, hxw⟩ | ⟨p, rfl, hxp⟩ | ⟨p, q, rfl, hxpq⟩ <;>
    rcases flagErr_two_cases hy with ⟨hL, hyw⟩ | ⟨p', hL, hyp⟩ | ⟨p', q', hL, hypq⟩ <;>
    simp only [List.cons.injEq, List.cons_ne_nil, List.nil_eq, and_false, and_true,
      List.ne_cons_self] at hL
  · refine mem_of_weight_add_le_five hV hd hxy V.zero_mem ?_
    rw [add_zero]
    exact (Symp.weight_add_le x y).trans (by omega)
  · subst hL
    set P := (C p.1).pauli
    have hP : ∀ a : F2, a • P ∈ V := fun a => V.smul_mem a (hM p.1)
    rcases hxp with ⟨h, hh, u, hu, rfl⟩ | hx2 <;> rcases hyp with ⟨h', hh', u', hu', rfl⟩ | hy2
    · obtain ⟨a, ha⟩ := (C p.1).twoFlagErrors_add hw hh hh' (by norm_num)
      replace ha : Symp.weight (h + h' + a • P) ≤ 2 := ha
      refine mem_of_weight_add_le_five hV hd hxy (hP a) ?_
      rw [show h + u + (h' + u') + a • P = h + h' + a • P + (u + u') by abel]
      have := Symp.weight_add_le (h + h' + a • P) (u + u')
      have := Symp.weight_add_le u u'
      omega
    · obtain ⟨a, ha⟩ := (C p.1).twoFlagErrors_add hw hh hy2 (by norm_num)
      replace ha : Symp.weight (h + y + a • P) ≤ 4 := ha
      refine mem_of_weight_add_le_five hV hd hxy (hP a) ?_
      rw [show h + u + y + a • P = h + y + a • P + u by abel]
      have := Symp.weight_add_le (h + y + a • P) u
      omega
    · obtain ⟨a, ha⟩ := (C p.1).twoFlagErrors_add hw hx2 hh' (by norm_num)
      replace ha : Symp.weight (x + h' + a • P) ≤ 4 := ha
      refine mem_of_weight_add_le_five hV hd hxy (hP a) ?_
      rw [show x + (h' + u') + a • P = x + h' + a • P + u' by abel]
      have := Symp.weight_add_le (x + h' + a • P) u'
      omega
    · obtain ⟨a, ha⟩ := (C p.1).twoFlagErrors_add hw hx2 hy2 (by norm_num)
      exact mem_of_weight_add_le_five hV hd hxy (hP a) ha
  · obtain ⟨rfl, rfl⟩ := hL
    obtain ⟨h₁, hh₁, h₁', hh₁', rfl⟩ := hxpq
    obtain ⟨h₂, hh₂, h₂', hh₂', rfl⟩ := hypq
    obtain ⟨a, ha⟩ := (C p.1).twoFlagErrors_add hw hh₁ hh₂ (by norm_num)
    obtain ⟨b, hb⟩ := (C q.1).twoFlagErrors_add hw hh₁' hh₂' (by norm_num)
    replace ha : Symp.weight (h₁ + h₂ + a • (C p.1).pauli) ≤ 2 := ha
    replace hb : Symp.weight (h₁' + h₂' + b • (C q.1).pauli) ≤ 2 := hb
    refine mem_of_weight_add_le_five hV hd hxy
      (V.add_mem (V.smul_mem a (hM p.1)) (V.smul_mem b (hM q.1))) ?_
    rw [show h₁ + h₁' + (h₂ + h₂') + (a • (C p.1).pauli + b • (C q.1).pauli) =
      h₁ + h₂ + a • (C p.1).pauli + (h₁' + h₂' + b • (C q.1).pauli) by abel]
    exact (Symp.weight_add_le _ _).trans (by omega)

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
