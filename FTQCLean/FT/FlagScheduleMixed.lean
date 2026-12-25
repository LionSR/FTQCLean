/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FlagScheduleDistance

/-!
# Flag error correction up to half the distance with checks of several weights

`FTQCLean.FT.FlagScheduleDistance` measures every generator with the same flag schedule. Here
generator `j` has its own weight `w j` and its own schedule `σ j`, with `nf j` flags; the flag
values of all generators are extended by zeros to `ℕ → F2` (`extFlag`). If every schedule
satisfies the core for `w j - 1` faults, the block-restart protocol corrects `t` faults on every
code of distance at least `2 t + 1` (`mixed_flagShorEC_isFTEC`). Schedules with this core exist
for every weight up to seven: no flag on two gates, one flag on three and four gates, two flags on
five gates (`noFlagTwo`, `oneFlagThree`, `oneFlagFour`, `twoFlagFive`), three flags on six gates
(`threeFlagSix`) and four flags on seven gates (`fourFlagSeven`).

For a CSS code fewer flags are enough (`css_flagShorEC_isFTEC`): the `X` and `Z` parts of an error
are corrected separately, and a part that lies on a check of weight `w` can be taken of weight at
most `w / 2`. So the core for `t` faults suffices for checks of weight at most `2 t + 3`.

## Main statements

* `PauliFrame.mixed_flagShorEC_isFTEC`: flag fault-tolerant error correction for `t` faults on
  every code of distance at least `2 t + 1`, with a schedule per generator.
* `PauliFrame.css_flagShorEC_isFTEC`: the same for CSS codes, from the core for `t` faults, when the
  checks have weight at most `2 t + 3`.
* `PauliFrame.noFlagTwo_core`, `PauliFrame.oneFlagThree_core`, `PauliFrame.oneFlagFour_core`,
  `PauliFrame.twoFlagFive_core`, `PauliFrame.fourFlagSeven_core`: the cores of the schedules.

Source: C. Chamberland, M. E. Beverland, *Flag fault-tolerant error correction with arbitrary
distance codes*, Quantum 2, 53 (2018), arXiv:1708.02246.
-/

open Finset

namespace PauliFrame

section Gadgets

variable {ι : Type*} [Fintype ι] {Ψ Λ Λ' : Type*} [Zero Λ] [Zero Λ']

/-- The gadget with its flag values mapped by `f`. -/
def FlagGadget.mapFlag (G : FlagGadget ι Ψ Λ) (f : Λ → Λ') : FlagGadget ι Ψ Λ' where
  out := G.out
  bit := G.bit
  flag ψ := f (G.flag ψ)
  faults := G.faults

/-- A `t`-flag gadget with its flag values mapped injectively, zero to zero. -/
theorem FlagGadget.IsTFlag.mapFlag {G : FlagGadget ι Ψ Λ} {M : Symp ι F2} {t : ℕ}
    {H : Λ → ℕ → Set (Symp ι F2)} (hG : G.IsTFlag M t H) {f : Λ → Λ'}
    (hf : ∀ c, f c = 0 ↔ c = 0) :
    (G.mapFlag f).IsTFlag M t (fun c' v => {h | ∃ c, f c = c' ∧ h ∈ H c v}) where
  zero e ψ h0 := by
    obtain ⟨h1, h2, h3⟩ := hG.zero e ψ h0
    exact ⟨h1, h2, (hf _).2 h3⟩
  unflagged e ψ ht hfl := hG.unflagged e ψ ht ((hf _).1 hfl)
  flagged e ψ ht hfl := by
    obtain ⟨a, h, hh, hout⟩ := hG.flagged e ψ ht fun h0 => hfl ((hf _).2 h0)
    exact ⟨a, h, ⟨_, rfl, hh⟩, hout⟩

end Gadgets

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
      obtain ⟨a, ha⟩ := (C j).schedErrors_add (σ j) ((hσ j).of_pred _) hh₁ hh₂
      exact ⟨a • (C j).pauli, V.smul_mem a (hM j), ha⟩) le_rfl le_rfl

/-- **Flag fault-tolerant error correction of CSS codes with few flags.** Every generator `j` is an
`X`-type or a `Z`-type check of weight `w j`, measured with a schedule satisfying the core for some
number `k ≥ t` of faults with `w j ≤ 2 k + 3`. If the `X`- and `Z`-distances are at least `2 t + 1`,
blocks of `(t + 1)²` rounds and at most `t + 1` blocks satisfy ECRP and ECCP for `t` faults. -/
theorem css_flagShorEC_isFTEC (K : CSSCode ι) {m t : ℕ} {w nf nc : ℕ → ℕ}
    (C : (j : ℕ) → FlagCircuit ι (w j)) (hC : ∀ j, (C j).ctrl = Symp.mk 1 0 ∨
      (C j).ctrl = Symp.mk 0 1) (σ : (j : ℕ) → FlagSchedule (w j) (nf j) (nc j))
    (hσ : ∀ j, ∃ k, t ≤ k ∧ w j ≤ 2 * k + 3 ∧ (σ j).Core k)
    (hM : ∀ j, (C j).pauli ∈ K.toStabCode.hat)
    (hspan : Submodule.span F2 (Set.range fun j : Fin m => (C j).pauli) = K.toStabCode.hat)
    (hx : K.XDistGE (2 * t + 1)) (hz : K.ZDistGE (2 * t + 1)) :
    (flagShorEC (fun j => ((C j).schedGadget (σ j)).mapFlag extFlag) m (fun j => (C j).pauli)
      (fun j c v => {h | ∃ c', extFlag c' = c ∧ h ∈ (C j).schedErrors (σ j) c' v}) t
      ((t + 1) * (t + 1)) (t + 1)).IsFTEC K.toStabCode.hat t := by
  have key : ∀ j c v v' h h', (∃ c', extFlag c' = c ∧ h ∈ (C j).schedErrors (σ j) c' v) →
      (∃ c', extFlag c' = c ∧ h' ∈ (C j).schedErrors (σ j) c' v') →
      (∃ s ∈ K.toStabCode.hat, hammingNorm (Symp.x (h + h' + s)) ≤ v + v') ∧
        ∃ s ∈ K.toStabCode.hat, hammingNorm (Symp.z (h + h' + s)) ≤ v + v' := by
    rintro j c v v' h h' ⟨c₁, hc₁, hh₁⟩ ⟨c₂, hc₂, hh₂⟩
    obtain rfl := extFlag_injective (hc₁.trans hc₂.symm)
    obtain ⟨k, -, hw, hk⟩ := hσ j
    obtain ⟨⟨a, ha⟩, b, hb⟩ := (C j).schedErrors_add_part (σ j) (hC j) hk (by omega) hh₁ hh₂
    exact ⟨⟨_, Submodule.smul_mem _ a (hM j), ha⟩, _, Submodule.smul_mem _ b (hM j), hb⟩
  refine flagShorEC_isFTEC K.toStabCode.hat_le_dual hspan (fun j _ => ?_)
    (flagDistinguishable_of_partBound K hx hz
      (fun j c v v' h h' hh hh' => (key j c v v' h h' hh hh').1)
      fun j c v v' h h' hh hh' => (key j c v v' h h' hh hh').2) le_rfl le_rfl
  obtain ⟨k, htk, -, hk⟩ := hσ j
  exact ((C j).schedGadget_isTFlag (σ j) (hk.mono htk)).mapFlag extFlag_eq_zero

end Mixed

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
  FlagSchedule.core_of_check (by decide +kernel)

/-- One flag on three gates, opened after gate `0` and closed after gate `1`. -/
def oneFlagThree : FlagSchedule 3 1 2 where
  slot := ![0, 1]
  fl := ![0, 0]
  openS := ![0]
  closeS := ![1]
  openC := ![0]
  closeC := ![1]

theorem oneFlagThree_core : oneFlagThree.Core 2 :=
  FlagSchedule.core_of_check (by decide +kernel)

/-- One flag on four gates, opened after gate `0` and closed after gate `2`. -/
def oneFlagFour : FlagSchedule 4 1 2 where
  slot := ![0, 2]
  fl := ![0, 0]
  openS := ![0]
  closeS := ![2]
  openC := ![0]
  closeC := ![1]

theorem oneFlagFour_core : oneFlagFour.Core 3 :=
  FlagSchedule.core_of_check (by decide +kernel)

/-- Two flags on five gates, both opened after gate `0`, closed after gates `2` and `3`. -/
def twoFlagFive : FlagSchedule 5 2 4 where
  slot := ![0, 0, 2, 3]
  fl := ![0, 1, 0, 1]
  openS := ![0, 0]
  closeS := ![2, 3]
  openC := ![0, 1]
  closeC := ![2, 3]

theorem twoFlagFive_core : twoFlagFive.Core 4 :=
  FlagSchedule.core_of_check (by decide +kernel)

/-- Four flags on seven gates: three opened after gate `0` and closed after gates `2`, `3` and
`5`, the fourth opened after gate `2` and closed after gate `5`. -/
def fourFlagSeven : FlagSchedule 7 4 8 where
  slot := ![0, 0, 0, 2, 2, 3, 5, 5]
  fl := ![0, 1, 2, 0, 3, 1, 3, 2]
  openS := ![0, 0, 0, 2]
  closeS := ![2, 3, 5, 5]
  openC := ![0, 1, 2, 4]
  closeC := ![3, 5, 7, 6]

/-- **Four flags on seven gates satisfy the core for six faults.** -/
theorem fourFlagSeven_core : fourFlagSeven.Core 6 :=
  FlagSchedule.core_of_check (by decide +kernel)

end PauliFrame
