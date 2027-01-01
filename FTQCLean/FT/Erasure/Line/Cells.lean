/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Line.Buffered
import FTQCLean.FT.Noise.Models.IndependentBlocks
import FTQCLean.FT.Noise.TailBounds.BinomialExcess
import FTQCLean.Stabilizer.LDPC.Copies

/-!
# Common flags for a change of spatial resolution

Split an open line into N cells of ℓ sites each and a possible remainder.
Mark a coarse trigger when any fine trigger starts in its cell. A pulse
of width w ≤ (d−1)ℓ+1 can hit at most d cells. Declaring both ends
erased at each scale handles partial cells and missing trigger starts.
-/

open Finset IndependentBlocks PatternLoss

namespace HazardLoss.Line

/-- The fine line contains N complete cells. -/
structure Cells (n w N d ℓ : ℕ) : Prop where
  fit : N * ℓ ≤ n
  size : 0 < ℓ
  width : 0 < d
  span : w ≤ (d - 1) * ℓ + 1

namespace Cells

variable {n w N d ℓ : ℕ} (h : Cells n w N d ℓ)

include h in
private theorem starts_fit (k : Fin (N + 1 - d)) :
    k.val * ℓ + ℓ ≤ n + 1 - w := by
  have hd := h.width
  have hm := (Nat.mul_le_mul_right ℓ (show k.val + 1 + (d - 1) ≤ N by omega)).trans h.fit
  rw [Nat.add_mul, Nat.succ_mul] at hm
  have := h.span
  omega

/-- All fine starts of one coarse trigger. -/
def starts (k : Fin (N + 1 - d)) : Finset (Fin (n + 1 - w)) :=
  window (n + 1 - w) ℓ ⟨k.val * ℓ, by have := h.starts_fit k; omega⟩

@[simp] theorem mem_starts {k : Fin (N + 1 - d)} {z : Fin (n + 1 - w)} :
    z ∈ h.starts k ↔ k.val * ℓ ≤ z.val ∧ z.val < k.val * ℓ + ℓ := mem_window

@[simp] theorem card_starts (k : Fin (N + 1 - d)) : #(h.starts k) = ℓ := card_window _

theorem disjoint_starts : Pairwise fun i j => Disjoint (h.starts i) (h.starts j) := by
  have aux {i j : Fin (N + 1 - d)} (hij : i < j) : Disjoint (h.starts i) (h.starts j) := by
    have hm := Nat.mul_le_mul_right ℓ (Nat.succ_le_of_lt (Fin.lt_def.mp hij))
    rw [Nat.succ_mul] at hm
    exact disjoint_left.mpr fun _ hi hj =>
      ((h.mem_starts.mp hi).2.not_ge (hm.trans (h.mem_starts.mp hj).1))
  exact fun _ _ hij => (lt_or_gt_of_ne hij).elim aux (fun ht => (aux ht).symm)

/-- Place the row and column coordinates consecutively. -/
def site : Fin N × Fin ℓ ↪ Fin n :=
  finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb h.fit)

@[simp] theorem site_val (i : Fin N) (j : Fin ℓ) :
    (h.site (i, j)).val = i.val * ℓ + j.val := by
  change j.val + ℓ * i.val = _
  ac_rfl

/-- Every erased site belongs to an erased cell. All columns use the same
coarse flags, even when a pulse hits only part of each end cell. -/
theorem covers (A : Finset (Fin (n + 1 - w))) (i : Fin N) (j : Fin ℓ)
    (he : h.site (i, j) ∈ buffered n w A) : i ∈ buffered N d (active h.starts A) := by
  refine mem_union.mpr (or_iff_not_imp_right.mpr fun hn => ?_)
  obtain ⟨hi, hi'⟩ := mem_interior.mp (not_not.mp (mt mem_compl.mpr hn))
  have hd := h.width
  have hw := h.span
  have hl := h.size
  obtain hz | hz := mem_union.mp he
  · obtain ⟨z, hz, hwin⟩ := (mem_lost _).mp hz
    rw [mem_window, site_val] at hwin
    have hzi : z.val / ℓ < i.val + 1 := (Nat.div_lt_iff_lt_mul hl).mpr (by
      rw [Nat.succ_mul]
      omega)
    let k : Fin (N + 1 - d) := ⟨z.val / ℓ, by omega⟩
    have hk : k.val = z.val / ℓ := rfl
    have hz' : z ∈ h.starts k :=
      h.mem_starts.mpr ⟨Nat.div_mul_le_self _ _, Nat.lt_div_mul_add hl⟩
    refine (mem_lost _).mpr ⟨k, mem_active.mpr ⟨z, hz', hz⟩, mem_window.mpr ⟨by omega, ?_⟩⟩
    by_contra! hi''
    have hm := Nat.mul_le_mul_right ℓ
      (show k.val + 1 + (d - 1) ≤ i.val by omega)
    rw [Nat.add_mul, Nat.succ_mul] at hm
    have := (h.mem_starts.mp hz').2
    omega
  have hm := (Nat.mul_le_mul_right ℓ (Nat.succ_le_of_lt hi')).trans h.fit
  rw [Nat.succ_mul, Nat.add_mul] at hm
  have := Nat.mul_le_mul_right ℓ hi
  exact absurd (mem_interior.mpr (by rw [site_val]; omega)) (mem_compl.mp hz)

include h in
/-- **Common-flag lift.** A coarse code protecting against triggers of
probability u protects ℓ times as many logical qubits on the fine array
with the same failure bound. Spare sites need only single-qubit checks. -/
theorem lift {p u : ℝ} {W D : ℕ} {S : StabCode (Fin N)}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hu : 1 - (1 - p) ^ ℓ ≤ u) (hu' : u ≤ 1)
    (hs : S.HasBoundedChecks W W) (hd : S.DistGE D) :
    ∃ T : StabCode (Fin n), T.HasBoundedChecks (max W 1) (max W 1) ∧
      T.numLogical = ℓ * S.numLogical ∧ T.DistGE D ∧
      erasureFailure (buffered n w) T (faultWeight fun _ => p) ≤
        erasureFailure (buffered N d) S (faultWeight fun _ => u) := by
  classical
  obtain ⟨T, ht, hD, hk, hc⟩ := StabCode.Padding.exists_placement h.site
    (hs.copies (Fin ℓ)) (hd.copies (Fin ℓ))
  refine ⟨T, ht, by simpa only [StabCode.numLogical_copies, Fintype.card_fin] using hk, hD, ?_⟩
  refine le_trans (b := erasureFailure (fun A => buffered N d (active h.starts A))
    S (faultWeight fun _ => p)) ?_ ?_
  · refine sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ =>
      faultWeight_nonneg (fun _ => hp) (fun _ => hp') a)
    intro a ha
    refine mem_filter.mpr ⟨mem_univ _, fun hS => (mem_filter.mp ha).2 ?_⟩
    rw [← T.logicalCount_eq_zero_iff, hc, StabCode.logicalCount_eq_zero_iff]
    exact hS.copies fun i j he => h.covers a i j (mem_preimage.mp he)
  let f (A) : ℝ := if ¬ S.CorrectsErasure (buffered N d A) then 1 else 0
  have hm : Monotone f := by
    intro A B hab
    by_cases ha : S.CorrectsErasure (buffered N d A)
    · simp [f, ha]; split <;> norm_num
    have hb := mt (LocalCode.correctsErasure_of_subset (buffered_mono N d hab) (S := S)) ha
    simp [f, ha, hb]
  have hp₀ : 0 ≤ 1 - (1 - p) ^ ℓ :=
    sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp') (sub_le_self _ hp))
  have he := sum_active h.disjoint_starts (fun _ => p) f
  simp only [prod_const, card_starts] at he
  have hle := he.le.trans (sum_faultWeight_mono hm (fun _ => hp₀)
    (fun _ => hu) (fun _ => hu'))
  simpa only [erasureFailure, f, mul_ite, mul_one, mul_zero, ← sum_filter] using hle

end Cells

end HazardLoss.Line
