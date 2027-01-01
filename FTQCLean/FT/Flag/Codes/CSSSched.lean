/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Flag.Schedules.ScheduleMixed
import FTQCLean.FT.Flag.Codes.TwoBlock
import FTQCLean.Stabilizer.ProductCodes.HGP
import FTQCLean.Codes.Quantum.Surface.SurfaceCodes

/-!
# Flag error correction of CSS codes with checks of weight at most seven

Every row of the check matrices `HX` and `HZ` of a CSS code is measured by a flag circuit on its
support, in any order, with a schedule for its weight (`PauliFrame.CSSFlag.sched`: no flag on at
most two gates, one flag on three and four gates, two flags on five gates, three flags on six
gates and four flags on seven gates). Every such schedule satisfies the core for one fault less
than its weight, so by `PauliFrame.mixed_flagShorEC_isFTEC` the block-restart protocol corrects
`t` faults whenever the `X`- and `Z`-distances are at least `2 t + 1`
(`PauliFrame.CSSFlag.flagShorEC_isFTEC`).

The same holds for hypergraph products whose checks have weight at most seven, with the
Tillich–Zémor bound in place of the distance. The checks of the surface and toric codes have
weight at most four, so both families correct up to half their distance with flag circuits, at
every size; so does the rotated surface code `[[(2m + 1)², 1, 2m + 1]]`, which corrects `m`
faults.

## Main statements

* `PauliFrame.CSSFlag.flagShorEC_isFTEC`: flag fault-tolerant error correction of CSS codes with
  check weights at most seven, up to half the distance.
* `PauliFrame.CSSFlag.hgp_flagShorEC_isFTEC`: hypergraph product codes with checks of weight at
  most seven, up to half the Tillich–Zémor distance bound.
* `PauliFrame.CSSFlag.surfaceCode_flagShorEC_isFTEC`: the surface code of distance `m + 1`
  corrects `t` faults for `2 t ≤ m`.
* `PauliFrame.CSSFlag.rotatedSurfaceCode_flagShorEC_isFTEC`: the rotated surface code of
  distance `2 m + 1` corrects `m` faults.
* `PauliFrame.CSSFlag.toricCode_flagShorEC_isFTEC`: the toric code of distance `L` corrects `t`
  faults for `2 t < L`.

Source: C. Chamberland, M. E. Beverland, *Flag fault-tolerant error correction with arbitrary
distance codes*, Quantum 2, 53 (2018), arXiv:1708.02246.
-/

open Finset
open scoped Matrix

namespace PauliFrame

namespace CSSFlag

/-- A flag schedule for every number of gates, with its numbers of flags and flag gates. -/
abbrev SchedFamily := (w : ℕ) → Σ nf nc : ℕ, FlagSchedule w nf nc

/-- The schedule without flags. -/
def noFlag (w : ℕ) : FlagSchedule w 0 0 where
  slot := ![]
  fl := ![]
  openS := ![]
  closeS := ![]
  openC := ![]
  closeC := ![]

/-- The schedule used for a check of weight `w` in codes of any distance. -/
def sched : SchedFamily
  | 2 => ⟨_, _, noFlagTwo⟩
  | 3 => ⟨_, _, oneFlagThree⟩
  | 4 => ⟨_, _, oneFlagFour⟩
  | 5 => ⟨_, _, twoFlagFive⟩
  | 6 => ⟨_, _, threeFlagSix⟩
  | 7 => ⟨_, _, fourFlagSeven⟩
  | w => ⟨_, _, noFlag w⟩

theorem sched_core {w : ℕ} (h7 : w ≤ 7) : (sched w).2.2.Core (w - 1) := by
  interval_cases w
  · exact FlagSchedule.core_of_check (σ := noFlag 0) (by decide +kernel)
  · exact FlagSchedule.core_of_check (σ := noFlag 1) (by decide +kernel)
  · exact noFlagTwo_core
  · exact oneFlagThree_core
  · exact oneFlagFour_core
  · exact twoFlagFive_core
  · exact threeFlagSix_core_five
  · exact fourFlagSeven_core

/-- The element numbered `j` modulo the cardinality. -/
noncomputable def elem {ρ : Type*} [Fintype ρ] [Nonempty ρ] (j : ℕ) : ρ :=
  (Fintype.equivFin ρ).symm ⟨j % Fintype.card ρ, Nat.mod_lt _ Fintype.card_pos⟩

theorem elem_index {ρ : Type*} [Fintype ρ] [Nonempty ρ] (r : ρ) :
    elem (Fintype.equivFin ρ r : ℕ) = r := by
  simp only [elem, Nat.mod_eq_of_lt (Fintype.equivFin ρ r).isLt, Fin.eta, Equiv.symm_apply_apply]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The qubits of the support of `u`, in the order `e`. -/
def pos {u : ι → F2} (e : Fin #(F2.support u) ≃ F2.support u) (k : Fin #(F2.support u)) : ι := e k

omit [DecidableEq ι] in
theorem pos_injective {u : ι → F2} (e : Fin #(F2.support u) ≃ F2.support u) : Function.Injective
  (pos e) :=
  Subtype.val_injective.comp e.injective

theorem ind_pos {u : ι → F2} (e : Fin #(F2.support u) ≃ F2.support u) :
    (fun i => if ∃ k, pos e k = i then (1 : F2) else 0) = u := by
  funext i
  have hiff : (∃ k, pos e k = i) ↔ u i ≠ 0 := by
    constructor
    · rintro ⟨k, rfl⟩
      exact (mem_filter.1 (e k).property).2
    · intro hi
      exact ⟨e.symm ⟨i, F2.mem_support.2 hi⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  obtain h | h := F2.eq_zero_or_eq_one (u i) <;> simp only [hiff, h] <;> simp

variable {ρX ρZ : Type*} [Fintype ρX] [Fintype ρZ] [Nonempty ρX] [Nonempty ρZ]
  (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2)

/-- The check of generator `j`: row `j` of `HX` for `j < |ρX|`, otherwise row `j - |ρX|` of
`HZ`. -/
noncomputable def row (j : ℕ) : ι → F2 :=
  if j < Fintype.card ρX then HX.row (elem j) else HZ.row (elem (j - Fintype.card ρX))

/-- The weight of generator `j`. -/
noncomputable def w (j : ℕ) : ℕ := (F2.support (row HX HZ j)).card

/-- An order of the gates in the circuit of every generator. -/
abbrev Order := (j : ℕ) → Fin (w HX HZ j) ≃ F2.support (row HX HZ j)

variable (S : SchedFamily) {HX HZ} (e : Order HX HZ)

/-- The circuit of generator `j`: the gates on the support of its check in the order `e`,
controlled `X` for `j < |ρX|` and controlled `Z` otherwise. -/
noncomputable def circ (j : ℕ) : FlagCircuit ι (w HX HZ j) :=
  ⟨pos (e j), pos_injective _,
    if j < Fintype.card ρX then Symp.mk 1 0 else Symp.mk 0 1⟩

/-- The flag gadget of generator `j` with the schedule of `S` for its weight, with flags extended by
zeros. -/
noncomputable def gadget (j : ℕ) :=
  ((circ e j).schedGadget (S (w HX HZ j)).2.2).mapFlag F2.ext0

/-- The flagged errors of generator `j`. -/
noncomputable def errors (j : ℕ) (c : ℕ → F2) (v : ℕ) : Set (Symp ι F2) :=
  {h | ∃ c', F2.ext0 c' = c ∧ h ∈ (circ e j).schedErrors (S (w HX HZ j)).2.2 c' v}

theorem circ_pauli (j : ℕ) : (circ e j).pauli =
    if j < Fintype.card ρX then Symp.mk (row HX HZ j) 0 else Symp.mk 0 (row HX HZ j) := by
  change push (pos (e j))
    (if j < Fintype.card ρX then Symp.mk 1 0 else Symp.mk 0 1) = _
  split_ifs
  · refine (TwoBlockFlag.push_mk_one_zero (pos_injective _)).trans ?_
    congr 1
    convert ind_pos (e j)
  · refine (TwoBlockFlag.push_mk_zero_one (pos_injective _)).trans ?_
    congr 1
    convert ind_pos (e j)

theorem circ_pauli_mem (h : HX * HZᵀ = 0) (j : ℕ) :
    (circ e j).pauli ∈ (CSSCode.ofCheck HX HZ h).toStabCode.hat := by
  rw [CSSCode.mem_hat_toStabCode, CSSCode.ofCheck_C_X, CSSCode.ofCheck_C_Z, circ_pauli]
  by_cases hj : j < Fintype.card ρX
  · simp only [hj, ↓reduceIte, row, Symp.x_mk, Symp.z_mk]
    exact ⟨LinearCode.row_mem_ofGenerator _ _, Submodule.zero_mem _⟩
  · simp only [hj, ↓reduceIte, row, Symp.x_mk, Symp.z_mk]
    exact ⟨Submodule.zero_mem _, LinearCode.row_mem_ofGenerator _ _⟩

/-- **The measured Paulis span the stabilizer space.** -/
theorem span_pauli (h : HX * HZᵀ = 0) :
    Submodule.span F2
        (Set.range fun j : Fin (Fintype.card ρX + Fintype.card ρZ) => (circ e j).pauli) =
      (CSSCode.ofCheck HX HZ h).toStabCode.hat := by
  refine span_eq_hat_ofCheck _ _ _ _ ?_ (fun r => ⟨⟨Fintype.equivFin ρX r, ?_⟩, ?_⟩)
    (fun r => ⟨⟨Fintype.equivFin ρZ r + Fintype.card ρX, ?_⟩, ?_⟩)
  · rintro _ ⟨j, rfl⟩
    exact circ_pauli_mem e h j
  · have := (Fintype.equivFin ρX r).isLt
    omega
  · simp only [circ_pauli, row, (Fintype.equivFin ρX r).isLt, ↓reduceIte, elem_index]
  · have := (Fintype.equivFin ρZ r).isLt
    omega
  · simp only [circ_pauli, row, show ¬((Fintype.equivFin ρZ r : ℕ) + Fintype.card ρX <
      Fintype.card ρX) by omega, ↓reduceIte, Nat.add_sub_cancel, elem_index]

omit [DecidableEq ι] in
theorem w_le (hX : HX.RowWeightLe 7) (hZ : HZ.RowWeightLe 7) (j : ℕ) : w HX HZ j ≤ 7 := by
  unfold w row
  split_ifs
  · exact hX _
  · exact hZ _

/-- **Flag fault-tolerant error correction of CSS codes, up to half the distance.** Every row of
`HX` and `HZ` of weight `w` is measured with the schedule of `S` for its weight, with the gates in
any order `e`. Suppose that these schedules satisfy the core for some number `k ≥ t` of faults with
`w ≤ 2 k + 3`, and that the `X`- and `Z`-distances are at least `2 t + 1`. Then blocks of `(t + 1)²`
rounds and at most `t + 1` blocks satisfy ECRP and ECCP for `t` faults. -/
theorem flagShorEC_isFTEC_of_core (h : HX * HZᵀ = 0) {t : ℕ}
    (hS : ∀ j, ∃ k, t ≤ k ∧ w HX HZ j ≤ 2 * k + 3 ∧ (S (w HX HZ j)).2.2.Core k)
    (hx : ((2 * t + 1 : ℕ) : ℕ∞) ≤ (CSSCode.ofCheck HX HZ h).xDistance)
    (hz : ((2 * t + 1 : ℕ) : ℕ∞) ≤ (CSSCode.ofCheck HX HZ h).zDistance) :
    (flagShorEC (gadget S e) (Fintype.card ρX + Fintype.card ρZ) (fun j => (circ e j).pauli)
      (errors S e) t ((t + 1) * (t + 1)) (t + 1)).IsFTEC
      (CSSCode.ofCheck HX HZ h).toStabCode.hat t :=
  css_flagShorEC_isFTEC (CSSCode.ofCheck HX HZ h) (circ e)
    (fun j => by unfold circ; split_ifs <;> simp) (fun j => (S (w HX HZ j)).2.2) hS
    (circ_pauli_mem e h) (span_pauli e h) (CSSCode.le_xDistance_iff.1 hx)
    (CSSCode.le_zDistance_iff.1 hz)

/-- **Flag fault-tolerant error correction of CSS codes with checks of weight at most seven, up to
half the distance**, for every `t`, with the schedules `sched`. -/
theorem flagShorEC_isFTEC (h : HX * HZᵀ = 0) (hX : HX.RowWeightLe 7) (hZ : HZ.RowWeightLe 7)
    {t : ℕ} (hx : ((2 * t + 1 : ℕ) : ℕ∞) ≤ (CSSCode.ofCheck HX HZ h).xDistance)
    (hz : ((2 * t + 1 : ℕ) : ℕ∞) ≤ (CSSCode.ofCheck HX HZ h).zDistance) :
    (flagShorEC (gadget sched e) (Fintype.card ρX + Fintype.card ρZ) (fun j => (circ e j).pauli)
      (errors sched e) t ((t + 1) * (t + 1)) (t + 1)).IsFTEC
      (CSSCode.ofCheck HX HZ h).toStabCode.hat t :=
  flagShorEC_isFTEC_of_core sched e h (fun j => ⟨t + w HX HZ j, by omega, by omega,
    (sched_core (w_le hX hZ j)).of_pred _⟩) hx hz

/-- **Flag fault-tolerant error correction with another schedule for one weight.** The checks of
weight `v ≤ 2 t + 3` are measured with a schedule `σ` satisfying the core for `t` faults, and the
other checks, of weight at most seven, with the schedules `sched`. -/
theorem flagShorEC_isFTEC_update (h : HX * HZᵀ = 0) {t v nf nc : ℕ} {σ : FlagSchedule v nf nc}
    (hσ : σ.Core t) (hv : v ≤ 2 * t + 3) (hX : ∀ r, hammingNorm (HX.row r) ≤ 7 ∨
      hammingNorm (HX.row r) = v) (hZ : ∀ r, hammingNorm (HZ.row r) ≤ 7 ∨
      hammingNorm (HZ.row r) = v)
    (hx : ((2 * t + 1 : ℕ) : ℕ∞) ≤ (CSSCode.ofCheck HX HZ h).xDistance)
    (hz : ((2 * t + 1 : ℕ) : ℕ∞) ≤ (CSSCode.ofCheck HX HZ h).zDistance) :
    (flagShorEC (gadget (Function.update sched v ⟨nf, nc, σ⟩) e)
      (Fintype.card ρX + Fintype.card ρZ) (fun j => (circ e j).pauli)
      (errors (Function.update sched v ⟨nf, nc, σ⟩) e) t ((t + 1) * (t + 1)) (t + 1)).IsFTEC
      (CSSCode.ofCheck HX HZ h).toStabCode.hat t := by
  refine flagShorEC_isFTEC_of_core _ e h (fun j => ?_) hx hz
  have hw : w HX HZ j ≤ 7 ∨ w HX HZ j = v := by
    unfold w row
    split_ifs
    exacts [hX _, hZ _]
  generalize w HX HZ j = u at hw
  by_cases hu : u = v
  · subst hu
    exact ⟨t, le_rfl, hv, by rw [Function.update_self]; exact hσ⟩
  · refine ⟨t + u, by omega, by omega, ?_⟩
    rw [Function.update_of_ne hu]
    exact (sched_core (hw.resolve_right hu)).of_pred _

/-- **Flag fault-tolerant error correction of hypergraph product codes.** If the row and column
weights of `H₁` and `H₂` keep the checks of `CSSCode.hgp H₁ H₂` at weight at most seven and the four
classical distances of `ker H₁`, `ker H₂`, `ker H₁ᵀ` and `ker H₂ᵀ` are at least `2 t + 1`, flag
circuits correct `t` faults. -/
theorem hgp_flagShorEC_isFTEC {r₁ n₁ r₂ n₂ : Type*} [Fintype r₁] [Fintype n₁] [Fintype r₂]
    [Fintype n₂] [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]
    [Nonempty (r₁ × n₂)] [Nonempty (n₁ × r₂)] {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {r₁w c₁w r₂w c₂w : ℕ} (hr₁ : H₁.RowWeightLe r₁w) (hc₁ : H₁.ColWeightLe c₁w)
    (hr₂ : H₂.RowWeightLe r₂w) (hc₂ : H₂.ColWeightLe c₂w) (hX : r₁w + c₂w ≤ 7)
    (hZ : r₂w + c₁w ≤ 7) {t : ℕ}
    (hd : ((2 * t + 1 : ℕ) : ℕ∞) ≤
      min (min (ClassicalCode.minDist (LinearCode.ofCheck H₁ : Set (n₁ → F2)))
          (ClassicalCode.minDist (LinearCode.ofCheck H₂ : Set (n₂ → F2))))
        (min (ClassicalCode.minDist (LinearCode.ofCheck H₁ᵀ : Set (r₁ → F2)))
          (ClassicalCode.minDist (LinearCode.ofCheck H₂ᵀ : Set (r₂ → F2)))))
    (e : Order (hgpHX H₁ H₂) (hgpHZ H₁ H₂)) :
    (flagShorEC (gadget sched e)
      (Fintype.card (r₁ × n₂) + Fintype.card (n₁ × r₂))
      (fun j => (circ e j).pauli)
      (errors sched e) t ((t + 1) * (t + 1)) (t + 1)).IsFTEC
      (CSSCode.hgp H₁ H₂).toStabCode.hat t :=
  flagShorEC_isFTEC e (hgpHX_mul_hgpHZ_transpose _ _)
    ((rowWeightLe_hgpHX hr₁ hc₂).mono hX) ((rowWeightLe_hgpHZ hc₁ hr₂).mono hZ)
    ((le_min (hd.trans ((min_le_left _ _).trans (min_le_right _ _)))
      (hd.trans ((min_le_right _ _).trans (min_le_left _ _)))).trans
      (CSSCode.min_minDist_le_xDistance_hgp H₁ H₂))
    ((le_min (hd.trans ((min_le_left _ _).trans (min_le_left _ _)))
      (hd.trans ((min_le_right _ _).trans (min_le_right _ _)))).trans
      (CSSCode.min_minDist_le_zDistance_hgp H₁ H₂))

/-- **The surface code of distance `m + 1` corrects `t` faults with flag circuits for
`2 t ≤ m`.** -/
theorem surfaceCode_flagShorEC_isFTEC (m : ℕ) [NeZero m] {t : ℕ} (ht : 2 * t ≤ m)
    (e : Order (hgpHX (openRepCheck m) (openRepCheck m))
      (hgpHZ (openRepCheck m) (openRepCheck m))) :
    (flagShorEC (gadget sched e)
      (2 * (m * (m + 1)))
      (fun j => (circ e j).pauli)
      (errors sched e) t ((t + 1) * (t + 1)) (t + 1)).IsFTEC
      (surfaceCode m).toStabCode.hat t := by
  have hm : 2 * (m * (m + 1)) =
      Fintype.card (Fin m × Fin (m + 1)) + Fintype.card (Fin (m + 1) × Fin m) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hm]
  refine flagShorEC_isFTEC e (hgpHX_mul_hgpHZ_transpose _ _)
    ((rowWeightLe_hgpHX_openRepCheck m).mono (by norm_num))
    ((rowWeightLe_hgpHZ_openRepCheck m).mono (by norm_num)) ?_ ?_
  · change _ ≤ (surfaceCode m).xDistance
    rw [xDistance_surfaceCode]
    exact Nat.cast_le.2 (by omega)
  · change _ ≤ (surfaceCode m).zDistance
    rw [zDistance_surfaceCode]
    exact Nat.cast_le.2 (by omega)

/-- **The rotated surface code of distance `2 m + 1` corrects `m` faults with flag circuits**: its
weight-four plaquettes are measured with one flag and its weight-two boundary checks without
flags, in blocks of `(m + 1)²` rounds and at most `m + 1` blocks. -/
theorem rotatedSurfaceCode_flagShorEC_isFTEC (m : ℕ) [NeZero m]
    (e : Order (rotHX m) (rotHZ m)) :
    (flagShorEC (gadget sched e) (2 * ((2 * m + 2) * m))
      (fun j => (circ e j).pauli) (errors sched e) m
      ((m + 1) * (m + 1)) (m + 1)).IsFTEC (rotatedSurfaceCode m).toStabCode.hat m := by
  have hm : 2 * ((2 * m + 2) * m) =
      Fintype.card (Fin (2 * m + 2) × Fin m) + Fintype.card (Fin (2 * m + 2) × Fin m) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hm]
  refine flagShorEC_isFTEC e (rotHX_mul_rotHZ_transpose m)
    ((rowWeightLe_rotHX m).mono (by norm_num)) ((rowWeightLe_rotHZ m).mono (by norm_num)) ?_ ?_
  · change _ ≤ (rotatedSurfaceCode m).xDistance
    rw [rotatedSurfaceCode_xDistance]
    norm_num
  · change _ ≤ (rotatedSurfaceCode m).zDistance
    rw [rotatedSurfaceCode_zDistance]
    norm_num

/-- **The toric code of distance `L` corrects `t` faults with flag circuits for `2 t < L`.** -/
theorem toricCode_flagShorEC_isFTEC (L : ℕ) (hL : 2 ≤ L) [NeZero L] {t : ℕ} (ht : 2 * t < L)
    (e : Order (hgpHX (ringRepCheck L hL) (ringRepCheck L hL))
      (hgpHZ (ringRepCheck L hL) (ringRepCheck L hL))) :
    (flagShorEC (gadget sched e)
      (2 * (L * L))
      (fun j => (circ e j).pauli)
      (errors sched e) t ((t + 1) * (t + 1)) (t + 1)).IsFTEC
      (toricCode L hL).toStabCode.hat t := by
  have hm : 2 * (L * L) = Fintype.card (Fin L × Fin L) + Fintype.card (Fin L × Fin L) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hm]
  refine flagShorEC_isFTEC e (hgpHX_mul_hgpHZ_transpose _ _)
    ((rowWeightLe_hgpHX_ringRepCheck L hL).mono (by norm_num))
    ((rowWeightLe_hgpHZ_ringRepCheck L hL).mono (by norm_num)) ?_ ?_
  · change _ ≤ (toricCode L hL).xDistance
    rw [xDistance_toricCode]
    exact Nat.cast_le.2 (by omega)
  · change _ ≤ (toricCode L hL).zDistance
    rw [zDistance_toricCode]
    exact Nat.cast_le.2 (by omega)

end CSSFlag

end PauliFrame
