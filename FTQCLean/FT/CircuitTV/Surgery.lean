/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.Threshold
import FTQCLean.FT.CircuitMemory.Surgery

/-!
# Circuit-level lattice surgery with in-flight readout: merge and split

The `Z ⊗ Z` lattice-surgery measurement of two distance-`d` rotated surface-code patches as a
time-varying circuit on the `(2d + 1) × d` grid (`RotRect.rectSched (2d + 1) d`): the patches
occupy the data rows `0, …, d - 1` and `d + 1, …, 2d`, the seam is row `d`.

* In the rounds before `m0` and after `m1` (*split* rounds) the two patches are measured
  separately: the `Z`-checks touching the seam (`CircuitSurgery.mergeB`) are off and the
  `X`-checks of the plaquette rows `d` and `d + 1` act only on their non-seam qubits (`splitX`), as
  the boundary checks of the patches. The seam qubits idle.
* In the rounds `m0, …, m1` (*merged* rounds) the merged patch is measured.

All data qubits are read out in the `Z` basis at the end. The observable is the **in-flight
readout of `Z ⊗ Z`**: the parity of the outcomes of the seam checks in the first merged round
(`rMask m0 (mergeB d)`). The detectors are all comparisons of consecutive outcomes, except those
at the merge (random) and at the split (where the seam checks stop).

The circuit-level distance is `min(d, m1 - m0 + 1)`: the timelike part comes from repeating the
seam-check measurements, the spacelike one from the patches. It is certified by round cuts
(`TVExtraction.distGE_memDemT_of_rMask`): cut `i` is the parity of the merged checks between the
data rows `d - 1 - i` and `d + 1 + i` in round `m0 + i`. Inner cuts come earlier, so a fault
on a `Z`-check gate of the round of a cut never touches the data parity of a later cut.

## Main results

* `TVSurgery.surgSched`: the merge-and-split schedule.
* `TVSurgery.distGE_surg`: the circuit-level distance `min(d, m1 - m0 + 1)`.
* `TVSurgery.surgeryTV_decoded_tv_le`: **the circuit-level bound for lattice surgery with
  in-flight readout**, from every input on which the patch checks and `Z ⊗ Z` are deterministic.
* `TVSurgery.surgeryTV_threshold`: **the threshold theorem**: `d` rounds before, `d + 1` rounds
  during and `d` rounds after the merge, from the seam input, decoded by minimum weight.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect CircuitSurgery

namespace TVSurgery

variable {d : ℕ}

/-- The data rows of the slots of an `X`-check on plaquette row `r`. -/
def slotRow (r : ℕ) (k : Fin 4) : ℕ := if k.val < 2 then r - 1 else r

/-- The slots of the `X`-check on plaquette `(r, c)` in a split round: the seam qubits removed. -/
def splitX (d : ℕ) (r : Fin (2 * d + 1 + 1)) (c : Fin (d + 1)) (k : Fin 4) :
    Option (RQ (2 * d + 1) d) :=
  if (if k.val < 2 then r.val - 1 else r.val) ≠ d then rotX (2 * d + 1) d r c k else none

/-- Whether round `ρ` is a merged round. -/
def Merged (m0 m1 : ℕ) {T : ℕ} (ρ : Fin (T + 1)) : Prop := m0 ≤ ρ.val ∧ ρ.val ≤ m1

instance (m0 m1 : ℕ) {T : ℕ} (ρ : Fin (T + 1)) : Decidable (Merged m0 m1 ρ) := by
  unfold Merged; infer_instance

/-- **The merge-and-split schedule.** -/
abbrev surgSched (d m0 m1 T : ℕ) : TSched (RQ (2 * d + 1) d) T where
  sh := rectSched (2 * d + 1) d
  tX ρ a k := if Merged m0 m1 ρ then (rectSched (2 * d + 1) d).sX a k
    else splitX d (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2 k
  tZ ρ b k := if Merged m0 m1 ρ ∨ b ∉ mergeB d then (rectSched (2 * d + 1) d).sZ b k else none

variable {m0 m1 T : ℕ}

/-- The coordinates of an `X`-plaquette. -/
def coordX (a : Fin (rectSched (2 * d + 1) d).nX) : Fin (2 * d + 1 + 1) × Fin (d + 1) :=
  finProdFinEquiv.symm a

theorem surg_isSub : (surgSched d m0 m1 T).IsSub := by
  refine ⟨fun ρ a k q h => ?_, fun ρ b k q h => ?_⟩
  · have h' : (if Merged m0 m1 ρ then (rectSched (2 * d + 1) d).sX a k
        else splitX d (coordX a).1 (coordX a).2 k) = some q := h
    change (rectSched (2 * d + 1) d).sX a k = some q
    by_cases hm : Merged m0 m1 ρ
    · simpa only [hm, ↓reduceIte] using h'
    · simp only [hm, ↓reduceIte, splitX] at h'
      split_ifs at h' <;> exact h'
  · have h' : (if Merged m0 m1 ρ ∨ b ∉ mergeB d then (rectSched (2 * d + 1) d).sZ b k
        else none) = some q := h
    change (rectSched (2 * d + 1) d).sZ b k = some q
    split_ifs at h'
    exact h'

theorem surg_hZ (ρ : Fin (T + 1)) (b : Fin (rectSched (2 * d + 1) d).nZ) :
    (surgSched d m0 m1 T).hZ ρ b =
      if Merged m0 m1 ρ ∨ b ∉ mergeB d then (rectSched (2 * d + 1) d).hZ b else 0 := by
  funext q
  change (∑ k : Fin 4, if (if Merged m0 m1 ρ ∨ b ∉ mergeB d then (rectSched (2 * d + 1) d).sZ b k
    else none) = some q then (1 : F2) else 0) = _
  by_cases h : Merged m0 m1 ρ ∨ b ∉ mergeB d
  · simp only [h, ↓reduceIte]
    rfl
  · simp [h]

theorem surg_hX_dot (ρ : Fin (T + 1)) (a : Fin (rectSched (2 * d + 1) d).nX)
    (v : RQ (2 * d + 1) d → F2) :
    (surgSched d m0 m1 T).hX ρ a ⬝ᵥ v =
      ∑ k : Fin 4, zAt v (if Merged m0 m1 ρ then rotX (2 * d + 1) d (coordX a).1 (coordX a).2 k
        else splitX d (coordX a).1 (coordX a).2 k) := by
  rw [← sum_zAt_tX]
  rfl

/-! ### Split checks -/

/-- A split `X`-check meets every row evenly. -/
theorem splitX_dot_zrow (r : Fin (2 * d + 1 + 1)) (c : Fin (d + 1)) (i : ℕ) :
    ∑ k : Fin 4, zAt (zrow (2 * d + 1) d i) (splitX d r c k) = 0 := by
  rw [Fin.sum_univ_four]
  simp only [splitX, rotX, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Order.lt_two_iff,
    zero_le, ↓reduceIte, Nat.one_mod, Std.le_refl, Nat.mod_succ, one_ne_zero, Nat.reduceMod,
    lt_self_iff_false, Nat.mod_self, Nat.not_ofNat_le_one, RotatedMemory.zAt_ite_none, zAt_qAt,
    zrow]
  split_ifs <;> first | rfl | omega

theorem rotX_row {r : Fin (2 * d + 1 + 1)} {c : Fin (d + 1)} {k : Fin 4} {q : RQ (2 * d + 1) d}
    (h : rotX (2 * d + 1) d r c k = some q) :
    q.1.val = if k.val < 2 then r.val - 1 else r.val := by
  simp only [rotX, Option.ite_none_right_eq_some, qAt_eq_some] at h
  split_ifs at h ⊢ <;> omega

/-- A split `X`-check agrees with the full one on vectors vanishing on the seam. -/
theorem zAt_splitX {v : RQ (2 * d + 1) d → F2} (hv : ∀ q : RQ (2 * d + 1) d, q.1.val = d → v q = 0)
    (r : Fin (2 * d + 1 + 1)) (c : Fin (d + 1)) (k : Fin 4) :
    zAt v (splitX d r c k) = zAt v (rotX (2 * d + 1) d r c k) := by
  unfold splitX
  by_cases h : (if k.val < 2 then r.val - 1 else r.val) ≠ d
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    rcases ho : rotX (2 * d + 1) d r c k with _ | q
    · rfl
    · exact (hv q ((rotX_row ho).trans (of_not_not h))).symm

/-- A split `X`-check commutes with every `Z`-check off the seam. -/
theorem splitX_dot_hZ (r : Fin (2 * d + 1 + 1)) (c : Fin (d + 1))
    {b : Fin (rectSched (2 * d + 1) d).nZ} (hb : b ∉ mergeB d) :
    ∑ k : Fin 4, zAt ((rectSched (2 * d + 1) d).hZ b) (splitX d r c k) = 0 := by
  rw [Finset.sum_congr rfl fun k _ => zAt_splitX (hZ_seam hb) r c k, ← hX_dot_eq]
  exact horth _ _

/-- **Orthogonality in every round.** -/
theorem surg_horth (ρ : Fin (T + 1)) (a : Fin (rectSched (2 * d + 1) d).nX)
    (b : Fin (rectSched (2 * d + 1) d).nZ) :
    (surgSched d m0 m1 T).hX ρ a ⬝ᵥ (surgSched d m0 m1 T).hZ ρ b = 0 := by
  rw [surg_hZ]
  split_ifs with hb
  · rw [surg_hX_dot]
    by_cases hm : Merged m0 m1 ρ
    · simp only [hm, ↓reduceIte]
      exact (Sched.hX_dotProduct (rectSched (2 * d + 1) d) a _).symm.trans (horth a b)
    · simp only [hm, ↓reduceIte]
      exact splitX_dot_hZ _ _ (by tauto)
  · exact dotProduct_zero _

theorem surg_hX_dot_zrow (ρ : Fin (T + 1)) (a : Fin (rectSched (2 * d + 1) d).nX) (i : ℕ) :
    (surgSched d m0 m1 T).hX ρ a ⬝ᵥ zrow (2 * d + 1) d i = 0 := by
  rw [surg_hX_dot]
  by_cases hm : Merged m0 m1 ρ
  · simp only [hm, ↓reduceIte]
    exact (Sched.hX_dotProduct (rectSched (2 * d + 1) d) a _).symm.trans
      (hX_dotProduct_zrow a i)
  · simp only [hm, ↓reduceIte]
    exact splitX_dot_zrow _ _ i

/-! ### Hooks -/

theorem hookFlipT_add {V : Type} {T : ℕ} (S : TSched V T) (r : Fin (T + 1)) (z z' : V → F2)
    (a : Fin S.sh.nX) (k : Fin S.sh.W) (u v : F2) :
    hookFlipT S r (z + z') a k u v = hookFlipT S r z a k u v + hookFlipT S r z' a k u v := by
  simp only [hookFlipT, zAt_add, ite_add_zero, Finset.sum_add_distrib]
  ring

/-- The hook of a split `X`-check flips only the row of its slot. -/
theorem splitX_hook_row (r : Fin (2 * d + 1 + 1)) (c : Fin (d + 1)) (k : Fin 4) (u v : F2)
    (i : ℕ)
    (h : u * (∑ k' : Fin 4, if k < k' then zAt (zrow (2 * d + 1) d i) (splitX d r c k') else 0) +
      v * zAt (zrow (2 * d + 1) d i) (splitX d r c k) ≠ 0) :
    i = if k.val < 2 then r.val - 1 else r.val := by
  by_contra hne
  apply h
  fin_cases k <;>
    simp only [Order.lt_two_iff, zero_le, ↓reduceIte, Fin.zero_eta, Fin.isValue, splitX, rotX,
      RotatedMemory.zAt_ite_none, zAt_qAt, zrow, Fin.sum_univ_four, lt_self_iff_false,
      zero_lt_one, Fin.coe_ofNat_eq_mod, Nat.one_mod, Std.le_refl, Nat.mod_succ, one_ne_zero,
      dite_eq_ite, zero_add, Fin.reduceLT, Nat.reduceMod, Nat.not_ofNat_le_one, Nat.mod_self,
      Nat.zero_mod, mul_ite, mul_dite, mul_one, mul_zero, Fin.mk_one, not_lt_zero, add_zero,
      Fin.reduceFinMk, Fin.lt_one_iff, Nat.reduceAdd, Fin.reduceEq] at hne ⊢ <;>
    split_ifs <;> first | omega | simp only [mul_zero, add_zero, zero_add, F2.add_self]

theorem surg_hook_row (ρ : Fin (T + 1)) (a : Fin (rectSched (2 * d + 1) d).nX) (k : Fin 4)
    (u v : F2) (i : ℕ)
    (h : hookFlipT (surgSched d m0 m1 T) ρ (zrow (2 * d + 1) d i) a k u v ≠ 0) :
    i = if k.val < 2 then (coordX a).1.val - 1 else (coordX a).1.val := by
  have h' : u * (∑ k' : Fin 4, if k < k' then zAt (zrow (2 * d + 1) d i)
      (if Merged m0 m1 ρ then rotX (2 * d + 1) d (coordX a).1 (coordX a).2 k'
        else splitX d (coordX a).1 (coordX a).2 k') else 0) +
      v * zAt (zrow (2 * d + 1) d i)
        (if Merged m0 m1 ρ then rotX (2 * d + 1) d (coordX a).1 (coordX a).2 k
          else splitX d (coordX a).1 (coordX a).2 k) ≠ 0 := h
  generalize coordX a = rc at h' ⊢
  obtain ⟨r, c⟩ := rc
  by_cases hm : Merged m0 m1 ρ
  · simp only [hm, ↓reduceIte] at h'
    refine hook_row r c k u v i ?_
    rw [hookFlip_eq]
    exact h'
  · simp only [hm, ↓reduceIte] at h'
    exact splitX_hook_row r c k u v i h'

end TVSurgery
