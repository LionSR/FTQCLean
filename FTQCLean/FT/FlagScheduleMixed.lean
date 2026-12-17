/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FlagScheduleDistance
import FTQCLean.FT.FlagColorCode

/-!
# Flag error correction up to half the distance with checks of several weights

`FTQCLean.FT.FlagScheduleDistance` measures every generator with the same flag schedule. Here
generator `j` has its own weight `w j` and its own schedule `σ j`, with `nf j` flags; the flag
values of all generators are extended by zeros to `ℕ → F2` (`extFlag`). If every schedule
satisfies the core for `w j - 1` faults, the block-restart protocol corrects `t` faults on every
code of distance at least `2 t + 1` (`mixed_flagShorEC_isFTEC`). Schedules with this core exist
for every weight up to seven: no flag on two gates, one flag on three and four gates, two flags on
five gates (`noFlagTwo`, `oneFlagThree`, `oneFlagFour`, `twoFlagFive`), three flags on six gates
(`threeFlagSix`) and four flags on seven gates (`fourFlagSeven`; the kernel checks its core in
32 blocks to bound memory).

## Main statements

* `PauliFrame.mixed_flagShorEC_isFTEC`: flag fault-tolerant error correction for `t` faults on
  every code of distance at least `2 t + 1`, with a schedule per generator.
* `PauliFrame.noFlagTwo_core`, `PauliFrame.oneFlagThree_core`, `PauliFrame.oneFlagFour_core`,
  `PauliFrame.twoFlagFive_core`, `PauliFrame.fourFlagSeven_core`: the cores of the schedules.

Source: C. Chamberland, M. E. Beverland, *Flag fault-tolerant error correction with arbitrary
distance codes*, Quantum 2, 53 (2018), arXiv:1708.02246.
-/

open Finset

namespace PauliFrame

/-- Flag values of `nf` flags, extended by zeros. -/
def extFlag {nf : ℕ} (c : Fin nf → F2) : ℕ → F2 := fun i => if h : i < nf then c ⟨i, h⟩ else 0

theorem extFlag_injective {nf : ℕ} : Function.Injective (extFlag (nf := nf)) := by
  intro c c' h
  funext i
  have := congrFun h i
  simpa [extFlag, i.isLt] using this

theorem extFlag_eq_zero {nf : ℕ} (c : Fin nf → F2) : extFlag c = 0 ↔ c = 0 := by
  have h0 : extFlag (0 : Fin nf → F2) = 0 := by
    funext i
    simp [extFlag]
  rw [← h0, extFlag_injective.eq_iff]

section Mixed

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Submodule F2 (Symp ι F2)}

/-- **Flag fault-tolerant error correction for `t` faults on every code of distance at least
`2 t + 1`, with a flag schedule per generator.** Generator `j` of weight `w j` is measured with a
schedule satisfying the core for `w j - 1` faults; blocks of `(t + 1)²` rounds and at most
`t + 1` blocks satisfy ECRP and ECCP for `t` faults. -/
theorem mixed_flagShorEC_isFTEC (hV : V ≤ Symp.dual V) {m t : ℕ} {w nf nc : ℕ → ℕ}
    (C : (j : ℕ) → FlagCircuit ι (w j)) (σ : (j : ℕ) → FlagSchedule (w j) (nf j) (nc j))
    (hσ : ∀ j, (σ j).Core (w j - 1)) (hM : ∀ j, (C j).pauli ∈ V)
    (hspan : Submodule.span F2 (Set.range fun j : Fin m => (C j).pauli) = V)
    (hd : DistGE V (2 * t + 1)) :
    (flagShorEC (fun j => ((C j).schedGadget (σ j)).mapFlag extFlag) m (fun j => (C j).pauli)
      (fun j c v => {h | ∃ c', extFlag c' = c ∧ h ∈ (C j).schedErrors (σ j) c' v}) t
      ((t + 1) * (t + 1)) (t + 1)).IsFTEC V t :=
  flagShorEC_isFTEC hV hspan
    (fun j _ => ((C j).schedGadget_isTFlag (σ j) ((hσ j).of_pred t)).mapFlag extFlag_eq_zero)
    (flagDistinguishable_of_pairBound hV hd fun j _ _ _ _ _ hh hh' => by
      obtain ⟨c₁, hc₁, hh₁⟩ := hh
      obtain ⟨c₂, hc₂, hh₂⟩ := hh'
      obtain rfl := extFlag_injective (hc₁.trans hc₂.symm)
      obtain ⟨a, ha⟩ := (C j).schedErrors_add (σ j) (hσ j) hh₁ hh₂
      exact ⟨a • (C j).pauli, V.smul_mem a (hM j), ha⟩) le_rfl le_rfl

end Mixed

/-! ### Checking the core in blocks -/

namespace FlagSchedule

variable {w nf nc : ℕ} (σ : FlagSchedule w nf nc)

/-- `coreN` restricted to the gate-fault masks in `L`. -/
def coreNOn (L : List ℕ) (t : ℕ) : Bool :=
  L.all fun tt =>
  (small nc t).all fun a => if popc w tt + popc nc a ≤ t then
    (let h := σ.hookN tt a
    let c := min (countN w tt h) (countN w tt (h ^^^ (2 ^ w - 1)))
    (subs nc a).all fun b =>
      (let m := popc nc a + popc nf (σ.flagN tt a b)
      decide (popc w tt + m ≤ t → c ≤ m)))
  else true

theorem coreN_eq (t : ℕ) : σ.coreN t = σ.coreNOn (small w t) t := rfl

/-- The check passes if it passes on every block of `k` consecutive gate-fault masks. -/
theorem coreN_of_blocks {t k n : ℕ} (hk : 2 ^ w ≤ k * n)
    (h : ∀ i < n, σ.coreNOn (List.range' (k * i) k) t = true) : σ.coreN t = true := by
  rw [coreN_eq]
  unfold coreNOn at h ⊢
  rw [List.all_eq_true]
  intro x hx
  have hx' : x < 2 ^ w := List.mem_range.1 (List.mem_filter.1 hx).1
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hk
  have hdm := Nat.div_add_mod x k
  have hmod := Nat.mod_lt x hk0
  have hi : x / k < n := (Nat.div_lt_iff_lt_mul hk0).2 (by rw [mul_comm]; omega)
  exact List.all_eq_true.1 (h (x / k) hi) x (List.mem_range'_1.2 ⟨by omega, by omega⟩)

end FlagSchedule

/-! ### Small schedules -/

/-- Two gates without flags. -/
def noFlagTwo : FlagSchedule 2 0 0 where
  slot := ![]
  fl := ![]
  openS := ![]
  closeS := ![]
  openC := ![]
  closeC := ![]

theorem noFlagTwo_core : noFlagTwo.Core 1 :=
  FlagSchedule.core_of_coreN (by decide +kernel)

/-- One flag on three gates, opened after gate `0` and closed after gate `1`. -/
def oneFlagThree : FlagSchedule 3 1 2 where
  slot := ![0, 1]
  fl := ![0, 0]
  openS := ![0]
  closeS := ![1]
  openC := ![0]
  closeC := ![1]

theorem oneFlagThree_core : oneFlagThree.Core 2 :=
  FlagSchedule.core_of_coreN (by decide +kernel)

/-- One flag on four gates, opened after gate `0` and closed after gate `2`. -/
def oneFlagFour : FlagSchedule 4 1 2 where
  slot := ![0, 2]
  fl := ![0, 0]
  openS := ![0]
  closeS := ![2]
  openC := ![0]
  closeC := ![1]

theorem oneFlagFour_core : oneFlagFour.Core 3 :=
  FlagSchedule.core_of_coreN (by decide +kernel)

/-- Two flags on five gates, both opened after gate `0`, closed after gates `2` and `3`. -/
def twoFlagFive : FlagSchedule 5 2 4 where
  slot := ![0, 0, 2, 3]
  fl := ![0, 1, 0, 1]
  openS := ![0, 0]
  closeS := ![2, 3]
  openC := ![0, 1]
  closeC := ![2, 3]

theorem twoFlagFive_core : twoFlagFive.Core 4 :=
  FlagSchedule.core_of_coreN (by decide +kernel)

/-- Four flags on seven gates: three opened after gate `0` and closed after gates `2`, `3` and
`5`, the fourth opened after gate `2` and closed after gate `5`. -/
def fourFlagSeven : FlagSchedule 7 4 8 where
  slot := ![0, 0, 0, 2, 2, 3, 5, 5]
  fl := ![0, 1, 2, 0, 3, 1, 3, 2]
  openS := ![0, 0, 0, 2]
  closeS := ![2, 3, 5, 5]
  openC := ![0, 1, 2, 4]
  closeC := ![3, 5, 7, 6]

theorem fourFlagSeven_coreNOn_0 :
    fourFlagSeven.coreNOn (List.range' (4 * 0) 4) 6 = true := by
  decide +kernel

theorem fourFlagSeven_coreNOn_1 :
    fourFlagSeven.coreNOn (List.range' (4 * 1) 4) 6 = true := by
  decide +kernel

theorem fourFlagSeven_coreNOn_2 :
    fourFlagSeven.coreNOn (List.range' (4 * 2) 4) 6 = true := by
  decide +kernel

theorem fourFlagSeven_coreNOn_3 :
    fourFlagSeven.coreNOn (List.range' (4 * 3) 4) 6 = true := by
  decide +kernel

theorem fourFlagSeven_coreNOn_4 :
    fourFlagSeven.coreNOn (List.range' (4 * 4) 4) 6 = true := by
  decide +kernel

theorem fourFlagSeven_coreNOn_5 :
    fourFlagSeven.coreNOn (List.range' (4 * 5) 4) 6 = true := by
  decide +kernel

theorem fourFlagSeven_coreNOn_6 :
    fourFlagSeven.coreNOn (List.range' (4 * 6) 4) 6 = true := by
  decide +kernel

theorem fourFlagSeven_coreNOn_7 :
    fourFlagSeven.coreNOn (List.range' (4 * 7) 4) 6 = true := by
  decide +kernel

theorem fourFlagSeven_coreNOn_8 :
    fourFlagSeven.coreNOn (List.range' (4 * 8) 4) 6 = true := by
  decide +kernel

theorem fourFlagSeven_coreNOn_9 :
    fourFlagSeven.coreNOn (List.range' (4 * 9) 4) 6 = true := by
  decide +kernel

theorem fourFlagSeven_coreNOn_10 :
    fourFlagSeven.coreNOn (List.range' (4 * 10) 4) 6 = true := by
  decide +kernel

theorem fourFlagSeven_coreNOn_11 :
    fourFlagSeven.coreNOn (List.range' (4 * 11) 4) 6 = true := by
  decide +kernel

theorem fourFlagSeven_coreNOn_12 :
    fourFlagSeven.coreNOn (List.range' (4 * 12) 4) 6 = true := by
  decide +kernel

theorem fourFlagSeven_coreNOn_13 :
    fourFlagSeven.coreNOn (List.range' (4 * 13) 4) 6 = true := by
  decide +kernel

theorem fourFlagSeven_coreNOn_14 :
    fourFlagSeven.coreNOn (List.range' (4 * 14) 4) 6 = true := by
  decide +kernel

theorem fourFlagSeven_coreNOn_15 :
    fourFlagSeven.coreNOn (List.range' (4 * 15) 4) 6 = true := by
  decide +kernel

theorem fourFlagSeven_coreNOn_16 :
    fourFlagSeven.coreNOn (List.range' (4 * 16) 4) 6 = true := by
  decide +kernel

theorem fourFlagSeven_coreNOn_17 :
    fourFlagSeven.coreNOn (List.range' (4 * 17) 4) 6 = true := by
  decide +kernel

theorem fourFlagSeven_coreNOn_18 :
    fourFlagSeven.coreNOn (List.range' (4 * 18) 4) 6 = true := by
  decide +kernel

theorem fourFlagSeven_coreNOn_19 :
    fourFlagSeven.coreNOn (List.range' (4 * 19) 4) 6 = true := by
  decide +kernel

theorem fourFlagSeven_coreNOn_20 :
    fourFlagSeven.coreNOn (List.range' (4 * 20) 4) 6 = true := by
  decide +kernel

theorem fourFlagSeven_coreNOn_21 :
    fourFlagSeven.coreNOn (List.range' (4 * 21) 4) 6 = true := by
  decide +kernel

theorem fourFlagSeven_coreNOn_22 :
    fourFlagSeven.coreNOn (List.range' (4 * 22) 4) 6 = true := by
  decide +kernel

theorem fourFlagSeven_coreNOn_23 :
    fourFlagSeven.coreNOn (List.range' (4 * 23) 4) 6 = true := by
  decide +kernel

theorem fourFlagSeven_coreNOn_24 :
    fourFlagSeven.coreNOn (List.range' (4 * 24) 4) 6 = true := by
  decide +kernel

theorem fourFlagSeven_coreNOn_25 :
    fourFlagSeven.coreNOn (List.range' (4 * 25) 4) 6 = true := by
  decide +kernel

theorem fourFlagSeven_coreNOn_26 :
    fourFlagSeven.coreNOn (List.range' (4 * 26) 4) 6 = true := by
  decide +kernel

theorem fourFlagSeven_coreNOn_27 :
    fourFlagSeven.coreNOn (List.range' (4 * 27) 4) 6 = true := by
  decide +kernel

theorem fourFlagSeven_coreNOn_28 :
    fourFlagSeven.coreNOn (List.range' (4 * 28) 4) 6 = true := by
  decide +kernel

theorem fourFlagSeven_coreNOn_29 :
    fourFlagSeven.coreNOn (List.range' (4 * 29) 4) 6 = true := by
  decide +kernel

theorem fourFlagSeven_coreNOn_30 :
    fourFlagSeven.coreNOn (List.range' (4 * 30) 4) 6 = true := by
  decide +kernel

theorem fourFlagSeven_coreNOn_31 :
    fourFlagSeven.coreNOn (List.range' (4 * 31) 4) 6 = true := by
  decide +kernel

theorem fourFlagSeven_core : fourFlagSeven.Core 6 :=
  FlagSchedule.core_of_coreN (FlagSchedule.coreN_of_blocks _ (k := 4) (n := 32) (by norm_num)
    fun i hi => by
    interval_cases i
    exacts [fourFlagSeven_coreNOn_0, fourFlagSeven_coreNOn_1, fourFlagSeven_coreNOn_2,
      fourFlagSeven_coreNOn_3, fourFlagSeven_coreNOn_4, fourFlagSeven_coreNOn_5,
      fourFlagSeven_coreNOn_6, fourFlagSeven_coreNOn_7, fourFlagSeven_coreNOn_8,
      fourFlagSeven_coreNOn_9, fourFlagSeven_coreNOn_10, fourFlagSeven_coreNOn_11,
      fourFlagSeven_coreNOn_12, fourFlagSeven_coreNOn_13, fourFlagSeven_coreNOn_14,
      fourFlagSeven_coreNOn_15, fourFlagSeven_coreNOn_16, fourFlagSeven_coreNOn_17,
      fourFlagSeven_coreNOn_18, fourFlagSeven_coreNOn_19, fourFlagSeven_coreNOn_20,
      fourFlagSeven_coreNOn_21, fourFlagSeven_coreNOn_22, fourFlagSeven_coreNOn_23,
      fourFlagSeven_coreNOn_24, fourFlagSeven_coreNOn_25, fourFlagSeven_coreNOn_26,
      fourFlagSeven_coreNOn_27, fourFlagSeven_coreNOn_28, fourFlagSeven_coreNOn_29,
      fourFlagSeven_coreNOn_30, fourFlagSeven_coreNOn_31])

end PauliFrame
