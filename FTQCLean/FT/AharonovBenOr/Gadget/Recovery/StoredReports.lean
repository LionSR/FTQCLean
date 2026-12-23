/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.StoredControl
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.RecoveryCosetReserve

/-!
# Stored control corruption in polynomial recovery

Changing one already independent raw copy before use is a lane fault;
it is charged to that copy's *consumer lane*, not to its raw-word
coordinate. This is a fixed-basis classical fault inserted before
feedback, not a relabeling of a quantum instrument after all uses.

The actual compiled recovery has private lanes. A single shared
broadcast guard is a distinct, unsafe implementation.
-/

namespace FTQCLean.AharonovBenOr.RecoveryStoredReports

open FeedbackGate

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "Raw" => I → W
local notation "Basis" => CoordinateRecovery.Basis I p

/-- State at the input of the existing terminal schedule after writing
one reject bit per lane. The data, reserve, and correction stay unchanged. -/
def withGuards (x : Basis) (g : I → Bool) : Basis
  | (i, .reject) => if g i then 1 else 0
  | (i, t) => x (i, t)

omit [Fintype I] in
/-- The actual terminal gate list uses only its own stored guard; it
does not read a shared global flag. Scratch must start clean. -/
theorem recoverySchedule_withGuards (order : List I) (hn : order.Nodup)
    (j : I) (hj : j ∈ order) (x : Basis) (g : I → Bool) (hw : x (j, .work) = 0) :
    schedulePerm (CoordinateRecovery.recoverySchedule order) (withGuards x g) (j, .data) =
      if g j then x (j, .replacement) else x (j, .data) + x (j, .correction) := by
  let y := withGuards x g
  rw [CoordinateRecovery.recoverySchedule_apply order hn j hj]
  change schedulePerm (CoordinateRecovery.laneSchedule j) y (j, .data) = _
  have hwork : y (j, .work) = 0 := hw
  cases h : g j with
  | false =>
    have hz : y (j, .reject) = 0 := by simp [y, withGuards, h]
    rw [CoordinateRecovery.laneSchedule_accept j y hz hwork]
    simp [y, withGuards]
  | true =>
    have ho : y (j, .reject) = 1 := by simp [y, withGuards, h]
    rw [CoordinateRecovery.laneSchedule_reject j y ho hwork]
    simp [y, withGuards]

/-- Every stored word can be arbitrary: the compiled result at lane
`j` depends on `raw j`, even when there is no common correct coset. -/
theorem compiled_lane_output (C : LinearCode (ZMod p) I) (q : ℕ) (order : List I)
    (hn : order.Nodup) (hall : ∀ i, i ∈ order) (x reserve : W) (raw : Raw) (j : I) :
    schedulePerm (PrivateReports.reportAndUse C q order)
      (PrivateReports.prepared ((x, reserve), raw))
      (PrivateReports.recoverySites (j, CoordinateRecovery.Port.data)) =
      if q < hammingNorm (correctionLeader C (raw j)) then reserve j
        else x j - correctionLeader C (raw j) j := by
  let input := RepeatedExtraction.wordBasis.symm (x, raw)
  let coord := RepeatedExtraction.coordinateInputs C q input reserve
  let g : I → Bool := fun i => decide (q < hammingNorm (correctionLeader C (raw i)))
  have ht := congrFun (PrivateReports.reportAndUse_terminal C q order hn hall input reserve)
    (j, CoordinateRecovery.Port.data)
  change schedulePerm (PrivateReports.reportAndUse C q order)
    (PrivateReports.prepared ((x, reserve), raw))
    (PrivateReports.recoverySites (j, CoordinateRecovery.Port.data)) =
      schedulePerm (CoordinateRecovery.recoverySchedule order) coord (j, .data) at ht
  rw [ht]
  have hc : withGuards coord g = coord := by
    funext ⟨i, t⟩
    cases t <;> try rfl
    by_cases h : q < hammingNorm (correctionLeader C (raw i)) <;>
      simp [withGuards, coord, RepeatedExtraction.coordinateInputs, g, input,
        RepeatedExtraction.wordBasis, h]
  rw [← hc]
  have hw : coord (j, .work) = 0 := rfl
  rw [recoverySchedule_withGuards order hn j (hall j) coord g hw]
  by_cases h : q < hammingNorm (correctionLeader C (raw j)) <;>
    simp [g, h, coord, RepeatedExtraction.coordinateInputs, input,
      RepeatedExtraction.wordBasis, sub_eq_add_neg]

/-- The same data and reserve with one overwritten stored raw word can
only change the consumed lane, even if the overwrite flips rejection. -/
theorem compiled_overwrite_eq_off_lane (C : LinearCode (ZMod p) I) (q : ℕ)
    (order : List I) (hn : order.Nodup) (hall : ∀ i, i ∈ order)
    (x reserve : W) (raw raw' : Raw) (bad : I) (hraw : ∀ j ≠ bad, raw' j = raw j) :
    ∀ j ≠ bad,
      schedulePerm (PrivateReports.reportAndUse C q order)
        (PrivateReports.prepared ((x, reserve), raw'))
        (PrivateReports.recoverySites (j, CoordinateRecovery.Port.data)) =
      schedulePerm (PrivateReports.reportAndUse C q order)
        (PrivateReports.prepared ((x, reserve), raw))
        (PrivateReports.recoverySites (j, CoordinateRecovery.Port.data)) := by
  intro j hj
  rw [compiled_lane_output C q order hn hall, compiled_lane_output C q order hn hall, hraw j hj]

/-- The corresponding statement for exactly one corrupted stored raw *dit*.
The two indices are deliberately distinct in this model. -/
theorem compiled_rawDit_eq_off_lane (C : LinearCode (ZMod p) I) (q : ℕ)
    (order : List I) (hn : order.Nodup) (hall : ∀ i, i ∈ order)
    (x reserve : W) (raw : Raw) (bad column : I) (a : ZMod p) :
    ∀ j ≠ bad,
      schedulePerm (PrivateReports.reportAndUse C q order)
        (PrivateReports.prepared ((x, reserve),
          Function.update raw bad (Function.update (raw bad) column a)))
        (PrivateReports.recoverySites (j, CoordinateRecovery.Port.data)) =
      schedulePerm (PrivateReports.reportAndUse C q order)
        (PrivateReports.prepared ((x, reserve), raw))
        (PrivateReports.recoverySites (j, CoordinateRecovery.Port.data)) := by
  apply compiled_overwrite_eq_off_lane C q order hn hall x reserve _ _ bad
  intro j hj
  exact Function.update_of_ne hj _ _

omit [DecidableEq I] in
/-- Voting takes place on decoded leaders, not on raw words (which may
differ by any codeword). Under two consistent surviving copies even an
arbitrary corrupted third copy cannot alter the chosen leader. -/
theorem vote_leader_of_two (C : LinearCode (ZMod p) I) (a b c e : W)
    (h : (a - e ∈ C ∧ b - e ∈ C) ∨ (a - e ∈ C ∧ c - e ∈ C) ∨
      (b - e ∈ C ∧ c - e ∈ C)) :
    FTQCLean.Classical.StoredControl.vote (correctionLeader C a) (correctionLeader C b)
      (correctionLeader C c) = correctionLeader C e := by
  apply FTQCLean.Classical.StoredControl.vote_of_two
  rcases h with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
  · exact Or.inl ⟨RecoveryCosetReserve.leader_eq_of_sub_mem C ha,
      RecoveryCosetReserve.leader_eq_of_sub_mem C hb⟩
  · exact Or.inr (Or.inl ⟨RecoveryCosetReserve.leader_eq_of_sub_mem C ha,
      RecoveryCosetReserve.leader_eq_of_sub_mem C hc⟩)
  · exact Or.inr (Or.inr ⟨RecoveryCosetReserve.leader_eq_of_sub_mem C hb,
      RecoveryCosetReserve.leader_eq_of_sub_mem C hc⟩)

omit [Fintype I] in
/-- A guard overwritten before it is broadcast is a common-mode
fault. At every lane whose data and reserve differ, this change
modifies the output, even with no quantum fault in the terminal gates. -/
theorem shared_guard_broadcast (order : List I) (hn : order.Nodup)
    (hall : ∀ i, i ∈ order) (x : Basis)
    (hw : ∀ j, x (j, .work) = 0) (hfix : ∀ j, x (j, .correction) = 0) :
    (fun j => schedulePerm (CoordinateRecovery.recoverySchedule order)
        (withGuards x (fun _ => false)) (j, .data)) = (fun j => x (j, .data)) ∧
    (fun j => schedulePerm (CoordinateRecovery.recoverySchedule order)
        (withGuards x (fun _ => true)) (j, .data)) = (fun j => x (j, .replacement)) := by
  constructor <;> funext j <;> rw [recoverySchedule_withGuards order hn j (hall j) x _ (hw j)]
  · simp [hfix]
  · rfl

omit [Fintype I] in
/-- Flipping one private stored guard is confined to its actual consumer,
not all lanes with the same original true outcome. -/
theorem storedGuard_eq_off_lane (order : List I) (hn : order.Nodup)
    (hall : ∀ i, i ∈ order) (x : Basis) (g : I → Bool)
    (hw : ∀ j, x (j, .work) = 0) (bad : I) (v : Bool) :
    ∀ j ≠ bad,
      schedulePerm (CoordinateRecovery.recoverySchedule order)
        (withGuards x (Function.update g bad v)) (j, .data) =
      schedulePerm (CoordinateRecovery.recoverySchedule order)
        (withGuards x g) (j, .data) := by
  intro j hj
  rw [recoverySchedule_withGuards order hn j (hall j) x _ (hw j),
    recoverySchedule_withGuards order hn j (hall j) x _ (hw j), Function.update_of_ne hj]

/-- Updating the stored raw word at one digit is exactly an update
of the named physical raw port immediately before the private use.
All other initialized ports, including scratch and guard, are unchanged. -/
theorem prepared_rawDit_update (x reserve : W) (raw : Raw) (bad column : I) (a : ZMod p) :
    PrivateReports.prepared ((x, reserve),
        Function.update raw bad (Function.update (raw bad) column a)) =
      Function.update (PrivateReports.prepared ((x, reserve), raw))
        (PrivateReports.rawSite bad column) a := by
  funext s
  by_cases hs : s = PrivateReports.rawSite (p := p) bad column
  · rw [hs, Function.update_self]
    change Function.update raw bad (Function.update (raw bad) column a) bad column = a
    simp
  · rw [Function.update_of_ne hs]
    rcases s with ⟨i, t | t⟩
    · cases t with
      | raw r =>
        cases r with
        | none => rfl
        | some j =>
          change Function.update raw bad (Function.update (raw bad) column a) i j = raw i j
          by_cases hi : i = bad
          · subst i
            have hj : j ≠ column := fun he => hs (by subst j; rfl)
            rw [Function.update_self, Function.update_of_ne hj]
          · rw [Function.update_of_ne hi]
      | data _ => rfl
      | product _ => rfl
      | factor => rfl
      | coefficient => rfl
    · rfl

/-- A false stored symbol at the physical raw address can only
change one lane's terminal data. No post-use record relabeling is used. -/
theorem compiled_physicalRawDit_eq_off_lane (C : LinearCode (ZMod p) I) (q : ℕ)
    (order : List I) (hn : order.Nodup) (hall : ∀ i, i ∈ order)
    (x reserve : W) (raw : Raw) (bad column : I) (a : ZMod p) :
    ∀ j ≠ bad,
      schedulePerm (PrivateReports.reportAndUse C q order)
        (Function.update (PrivateReports.prepared ((x, reserve), raw))
          (PrivateReports.rawSite bad column) a)
        (PrivateReports.recoverySites (j, CoordinateRecovery.Port.data)) =
      schedulePerm (PrivateReports.reportAndUse C q order)
        (PrivateReports.prepared ((x, reserve), raw))
        (PrivateReports.recoverySites (j, CoordinateRecovery.Port.data)) := by
  intro j hj
  rw [← prepared_rawDit_update]
  exact compiled_rawDit_eq_off_lane C q order hn hall x reserve raw bad column a j hj

end FTQCLean.AharonovBenOr.RecoveryStoredReports
