/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Quantum.Equal
import FTQCLean.FT.AharonovBenOr.Computation.Response.QuantumRecursion

/-!
# Ordinary sparse recursion as a special case of the weighted chain
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {R : Reader G S m}

open PhysicalClock SignedClock RecordChronology

variable [DecidableEq J] [Fintype J]

def twoMarks (j : J) : Rule J m 1 := Rule.fromSlot j (fun f => decide (1 < tally f))

theorem twoMarks_gain :
    Gain (confine univ (twoMarks (m := m) (J := J))) univ univ := by
  refine gain_internal fun a => ?_
  rw [paid, mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases h : 1 < tally (slot a i)
  · simpa [twoMarks, Rule.fromSlot, flags, h] using (show 2 ≤ tally (slot a i) from h)
  simp [twoMarks, Rule.fromSlot, flags, h]

def Ordinary (t : Chain m 1 r (univ : Finset J)) :=
  ∀ F, bits (t.project F) = fun j => Labels.bad 1 (marks F j)

theorem ordinary (m r : ℕ) (J : Type) [DecidableEq J] [Fintype J] :
    ∃ t : Chain m 1 r (univ : Finset J), Ordinary t := by
  induction r generalizing J with
  | zero =>
    exact ⟨leaf _ _ _, fun F => leaf_flags _ F⟩
  | succ r ih =>
    obtain ⟨t, ht⟩ := ih (J × Fin m)
    refine ⟨join twoMarks_gain t, fun F => ?_⟩
    rw [join_flags, ht, regroup_marks]
    funext j
    rw [flags, confine_on (mem_univ j)]
    rfl

theorem Ordinary.sparse {t : Chain m 1 r (univ : Finset J)} (h : Ordinary t)
    {F : Finset (J × Address m r)} (he : t.project F = ∅) :
    ∀ j, Labels.Sparse 1 (marks F j) := by
  intro j
  have hh := congrFun (h F) j
  rw [he] at hh
  exact hh.symm.trans (by simp [bits])

omit [Fintype J] [DecidableEq J] in
theorem entire (m r : ℕ) (J : Type) :
    scope m r (fun _ : J => true) = fun _ => true := by
  induction r generalizing J with
  | zero => rfl
  | succ _ ih => exact ih (J × Fin m)

theorem Ordinary.trimmed [Nonempty Q] {t : Chain m 1 r (univ : Finset J)}
    (h : Ordinary t) (hc : Corrects c q v) (hq : 1 ≤ q) (hp : P.LocalRule (cut c 1) 1)
    (u : Net G J A B) : Trimmed c v P u (fun _ => true) t := by
  intro F M hm i j
  rw [entire] at hm
  have hh {I : Type} (a : I → Bool) : retain (fun _ => true) a = a := by
    funext i
    simp [retain]
  rw [hh] at hm
  rw [hh, h]
  exact hc.recursive hq hp (Classical.arbitrary Q) _ u _ M hm i j

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
