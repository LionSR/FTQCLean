/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Line.Positive
import FTQCLean.FT.Noise.Models.IndependentBlocks

/-!
# Interleaving repetition blocks on a line

Read every ℓ-th atom, starting at each of the ℓ possible offsets.
In any one column a w-site erasure process is dominated in the
interior by a d-site process at rate 1−(1−p)^ℓ whenever w ≤ dℓ.
Interleaving a repetition code over the columns multiplies its net
logical count by at least ℓ. The actual columns are correlated.

The number of discarded physical rows is bounded independently of
the array length. Empty coarse arrays are permitted.
-/

open Finset PatternLoss IndependentBlocks

namespace HazardLoss.Line

variable {n N w d m ℓ : ℕ} {κ : Type}

private theorem sep (r s : Fin ℓ) {i j : ℕ} (h : i < j) :
    i * ℓ + r.val < j * ℓ + s.val := by
  have h' := Nat.mul_le_mul_right ℓ (show i + 1 ≤ j from h)
  rw [Nat.add_mul, one_mul] at h'
  omega

variable (hn : 0 < N → (N + 2) * ℓ ≤ n)

/-- Column r, omitting two boundary rows. -/
def column (r : Fin ℓ) : Fin N ↪ Fin n where
  toFun i := ⟨(i.val + 1) * ℓ + r.val, by
    have h := hn (Nat.zero_lt_of_lt i.isLt)
    rw [Nat.add_mul, Nat.two_mul] at h
    have := Nat.mul_le_mul_right ℓ (show i.val + 1 ≤ N from i.isLt)
    omega⟩
  inj' := by
    intro i j he
    have h := congrArg Fin.val he
    dsimp only at h
    refine Fin.ext (le_antisymm (le_of_not_gt fun h' => ?_) (le_of_not_gt fun h' => ?_))
    · exact (sep r r (Nat.succ_lt_succ h')).ne h.symm
    · exact (sep r r (Nat.succ_lt_succ h')).ne h

private theorem column_val (r : Fin ℓ) (i : Fin N) :
    (column hn r i).val = (i.val + 1) * ℓ + r.val := rfl

private theorem column_eq {r s : Fin ℓ} {x y : Fin N}
    (he : column hn r x = column hn s y) : (x, r) = (y, s) := by
  have h := congrArg Fin.val he
  rw [column_val, column_val] at h
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · exact absurd h (sep r s (Nat.succ_lt_succ hxy)).ne
  · exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel h))
  exact absurd h.symm (sep s r (Nat.succ_lt_succ hxy)).ne

/-- Replicate a system of disjoint blocks on all ℓ columns. -/
def interleave (B : RepetitionBlocks κ (Fin N)) : RepetitionBlocks (κ × Fin ℓ) (Fin n) where
  block a := (B.block a.1).map (column hn a.2)
  nonempty a := map_nonempty.2 (B.nonempty _)
  disjoint := by
    rintro ⟨a, r⟩ ⟨b, s⟩ hab
    dsimp only
    refine disjoint_left.2 fun i ha hb => ?_
    obtain ⟨x, hx, rfl⟩ := mem_map.1 ha
    obtain ⟨y, hy, he⟩ := mem_map.1 hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (column_eq hn he)
    exact disjoint_left.1 (B.disjoint (fun h => hab (Prod.ext h rfl))) hx hy

variable (hw : 0 < w) (hd : w ≤ d * ℓ)

include hn hw hd in
private theorem starts_fit (r : Fin ℓ) (k : Fin (N + 1 - d)) :
    k.val * ℓ + r.val + 1 < n + 1 - w + 1 - ℓ := by
  have hd' : 0 < d := Nat.pos_of_mul_pos_right (lt_of_lt_of_le hw hd)
  have h := hn (by have := k.isLt; omega)
  rw [Nat.add_mul, Nat.two_mul] at h
  have hk := Nat.mul_le_mul_right ℓ (show k.val + d ≤ N by omega)
  rw [Nat.add_mul] at hk
  omega

private def cell (r : Fin ℓ) (k : Fin (N + 1 - d)) : Finset (Fin (n + 1 - w)) :=
  window (n + 1 - w) ℓ ⟨k.val * ℓ + r.val + 1, starts_fit hn hw hd r k⟩

private theorem mem_cell {r : Fin ℓ} {k : Fin (N + 1 - d)} {a : Fin (n + 1 - w)} :
    a ∈ cell hn hw hd r k ↔
      k.val * ℓ + r.val < a.val ∧ a.val ≤ k.val * ℓ + r.val + ℓ := by
  rw [cell, mem_window]
  dsimp only
  omega

private theorem cell_disjoint (r : Fin ℓ) :
    Pairwise fun i j => Disjoint (cell hn hw hd r i) (cell hn hw hd r j) := by
  intro i j hij
  refine disjoint_left.2 fun a ha hb => ?_
  rw [mem_cell] at ha hb
  rcases lt_or_gt_of_ne hij with h | h
  · have he := Nat.mul_le_mul_right ℓ (show i.val + 1 ≤ j.val from h)
    rw [Nat.add_mul, one_mul] at he
    omega
  have he := Nat.mul_le_mul_right ℓ (show j.val + 1 ≤ i.val from h)
  rw [Nat.add_mul, one_mul] at he
  omega

private theorem loss_column (r : Fin ℓ) (A : Finset (Fin (n + 1 - w)))
    {i : Fin N} (hi : d ≤ i.val + 1 ∧ i.val + d ≤ N)
    (hl : column hn r i ∈ lost (window n w) A) :
    i ∈ lost (window N d) (active (cell hn hw hd r) A) := by
  obtain ⟨a, ha, he⟩ := (mem_lost _).1 hl
  rw [mem_window, column_val] at he
  have hℓ : 0 < ℓ := Nat.zero_lt_of_lt r.isLt
  have hw' := hd.trans (Nat.mul_le_mul_right _ hi.1)
  let t := (a.val - r.val - 1) / ℓ
  have ht : t * ℓ ≤ a.val - r.val - 1 := Nat.div_mul_le_self _ _
  have ht' : a.val - r.val - 1 < (t + 1) * ℓ := (Nat.div_lt_iff_lt_mul hℓ).1 (Nat.lt_succ_self t)
  have hlo : t ≤ i.val := Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_right
    (show t * ℓ < (i.val + 1) * ℓ by omega))
  have hhi : i.val < t + d := by
    refine Nat.lt_of_mul_lt_mul_right (a := ℓ) ?_
    rw [Nat.add_mul]
    rw [Nat.add_mul, one_mul] at he ht'
    omega
  let k : Fin (N + 1 - d) := ⟨t, by omega⟩
  refine (mem_lost _).2 ⟨k, mem_active.2 ⟨a, ?_, ha⟩, mem_window.2 ⟨hlo, hhi⟩⟩
  rw [mem_cell]
  dsimp only [k]
  rw [Nat.add_mul, one_mul] at ht'
  omega

include hn hw hd in
private theorem column_expectation (r : Fin ℓ) (p : ℝ)
    (g : Finset (Fin (N + 1 - d)) → ℝ) :
    (∑ A, faultWeight (fun _ => p) A * g (active (cell hn hw hd r) A)) =
      ∑ S, faultWeight (fun _ => 1 - (1 - p) ^ ℓ) S * g S := by
  have hc (k) : (cell hn hw hd r k).card = ℓ := card_window _
  simpa only [prod_const, hc] using sum_active (cell_disjoint hn hw hd r) (fun _ => p) g

include hn hw hd in
/-- **Shifted column laws.** Each column has its own coarse flags.
Their marginals are identical. Joint independence is not required. -/
theorem column_laws (p : ℝ) :
    ∃ (e : Fin N × Fin ℓ ↪ Fin n)
      (B : Fin ℓ → Finset (Fin (n + 1 - w)) → Finset (Fin (N + 1 - d))),
      (∀ r A (i : Fin N), d ≤ i.val + 1 ∧ i.val + d ≤ N →
        e (i, r) ∈ lost (window n w) A → i ∈ lost (window N d) (B r A)) ∧
      ∀ r (g : Finset (Fin (N + 1 - d)) → ℝ),
        (∑ A, faultWeight (fun _ => p) A * g (B r A)) =
          ∑ S, faultWeight (fun _ => 1 - (1 - p) ^ ℓ) S * g S := by
  let e : Fin N × Fin ℓ ↪ Fin n := ⟨fun v => column hn v.2 v.1, fun _ _ h => column_eq hn h⟩
  exact ⟨e, fun r => active (cell hn hw hd r),
    fun r A _ => loss_column hn hw hd r A, fun r => column_expectation hn hw hd r p⟩

include hn hw hd in
private theorem column_probability (r : Fin ℓ) (p : ℝ)
    (P : Finset (Fin (N + 1 - d)) → Prop) [DecidablePred P] :
    (∑ A with P (active (cell hn hw hd r) A), faultWeight (fun _ => p) A) =
      ∑ S with P S, faultWeight (fun _ => 1 - (1 - p) ^ ℓ) S := by
  simpa only [mul_ite, mul_one, mul_zero, ← sum_filter] using
    column_expectation hn hw hd r p (fun S => if P S then 1 else 0)

variable {p R : ℝ}

include hw hd in
/-- Even though columns share triggers, their expected net logical
counts add. This comparison also works for unequal block lengths. -/
theorem netLogical_interleave [Fintype κ] (B : RepetitionBlocks κ (Fin N))
    (hb : ∀ a, ∀ i ∈ B.block a, d ≤ i.val + 1 ∧ i.val + d ≤ N)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ℓ * netLogical (lost (window N d)) B.code (faultWeight (fun _ => 1 - (1 - p) ^ ℓ)) ≤
      netLogical (lost (window n w)) (interleave hn B).code (faultWeight (fun _ => p)) := by
  rw [netLogical_repetition _ _ (sum_faultWeight _),
    netLogical_repetition _ _ (sum_faultWeight _), Fintype.sum_prod_type, mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [show ∀ x : ℝ, (ℓ : ℝ) * x = ∑ _ : Fin ℓ, x from fun _ => by
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]]
  refine sum_le_sum fun r _ => ?_
  have hA (A : Finset (Fin (n + 1 - w))) : 0 ≤ faultWeight (fun _ => p) A :=
    faultWeight_nonneg (fun _ => hp) (fun _ => hp') A
  refine sub_le_sub ?_ ?_
  · rw [← column_probability hn hw hd r p
      (fun S => Disjoint (B.block a) (lost (window N d) S))]
    refine sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun A _ h => ?_)
      fun A _ _ => hA A
    refine disjoint_left.2 fun i hi he => ?_
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hi
    exact disjoint_left.1 h hx (loss_column hn hw hd r A (hb a x hx) he)
  rw [← column_probability hn hw hd r p (fun S => B.block a ⊆ lost (window N d) S)]
  refine sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun A _ h => ?_)
    fun A _ _ => hA A
  exact fun i hi => loss_column hn hw hd r A (hb a i hi) (h (mem_map_of_mem _ hi))

/-- **Finite lifting of a coarse repetition rate.** Tile every column
by m-site repetition blocks. The unused region costs at most m+2d+1
rows, including the two physical boundary rows. -/
theorem interleaved_packing (n : ℕ) (hw : 0 < w) (hd : w ≤ d * ℓ) (hm : 0 < m)
    (hp : 0 ≤ p) (hp' : p < 1) (hr : 0 ≤ R)
    (hg : R * m ≤ repetitionGain d (1 - (1 - p) ^ ℓ) m) :
    ∃ S, R * n - R * (m + 2 * (d : ℝ) + 1) * ℓ ≤
      netLogical (lost (window n w)) S (faultWeight (fun _ => p)) := by
  let N := n / ℓ - 2
  have hℓ : 0 < ℓ := Nat.pos_of_mul_pos_left (lt_of_lt_of_le hw hd)
  have hd' : 0 < d := Nat.pos_of_mul_pos_right (lt_of_lt_of_le hw hd)
  have hn : 0 < N → (N + 2) * ℓ ≤ n := by
    intro h
    exact (Nat.le_div_iff_mul_le hℓ).1 (by unfold N at *; omega)
  let B := packed N d hm
  refine ⟨(interleave hn B).code, le_trans ?_
    (netLogical_interleave hn hw hd B (fun _ _ hi => packed_interior hd' hm hi) hp hp'.le)⟩
  have hq : 1 - (1 - p) ^ ℓ < 1 := sub_lt_self _ (pow_pos (sub_pos.2 hp') _)
  unfold B
  rw [netLogical_packed N hd' hm hq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tiling_le N _ hm hr hg) (Nat.cast_nonneg ℓ))
  have hlen : (n : ℝ) ≤ (N + (3 : ℝ)) * ℓ := by
    have h := (Nat.div_lt_iff_lt_mul hℓ).1 (show n / ℓ < N + 3 by unfold N; omega)
    exact_mod_cast h.le
  rw [Nat.cast_mul, Nat.cast_sub hd']
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hlen hr]

end HazardLoss.Line
