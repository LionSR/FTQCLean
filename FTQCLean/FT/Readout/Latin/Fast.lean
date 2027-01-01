/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Latin.Overlap
import FTQCLean.FT.Readout.Latin.Optimum

/-!
# Hardware under a hard deadline for sparse readout

A cut at fanout height `h` leaves `d` full rounds at the chosen deadline.
For `v` the power of two strictly below `d`, approximately
`a(v-1)/((d-1)v)` controls per site are necessary and sufficient,
where `a` is the data degree. The integer loss is controlled on both sides.
-/

open StabCode

namespace PauliReadout.Latin

variable {a v g b d u w h n r E T A : ℕ}

/-- Minimum batch width for the chosen cut, rounded up. -/
def batches (a v g : ℕ) := ((v - 1) * g) ⌈/⌉ (a - 1)

private theorem batch_bounds (hv : v < a) (hv' : a < 2 * v) (hg : 0 < g) :
    let m := batches a v g
    0 < m ∧ g - m ≤ m ∧ v * g ≤ a * m + (g - m) ∧ m + (g - m) = g ∧
    (a - 1) * m ≤ (v - 1) * g + (a - 1) := by
  let m := batches a v g
  have ha : 0 < a - 1 := by omega
  have h₁ : (v - 1) * g ≤ (a - 1) * m := (ceilDiv_le_iff_le_mul ha).mp le_rfl
  have h₂ : (a - 1) * m ≤ (v - 1) * g + (a - 1) := by
    rw [show m = _ from (Nat.ceilDiv_eq_add_pred_div _ _)]
    exact (Nat.mul_div_le _ _).trans (by omega)
  have h₃ := congrArg (· * g) (Nat.sub_add_cancel (by omega : 1 ≤ v))
  have h₄ := congrArg (· * m) (Nat.sub_add_cancel (by omega : 1 ≤ a))
  have hm : 0 < m := Nat.pos_of_mul_pos_left
    (lt_of_lt_of_le (Nat.mul_pos (by omega : 0 < v - 1) hg) h₁)
  have h₆ : g ≤ 2 * m := by
    apply Nat.le_of_mul_le_mul_left _ ha
    have ht := Nat.mul_le_mul_right g (show a - 1 ≤ 2 * (v - 1) by omega)
    linarith
  have hm' : m ≤ g := (ceilDiv_le_iff_le_mul ha).mpr (Nat.mul_le_mul_right _ (by omega))
  rw [add_mul, one_mul] at h₃ h₄
  refine ⟨hm, by change g - m ≤ m; omega, ?_, Nat.add_sub_of_le hm', h₂⟩
  change v * g ≤ a * m + (g - m)
  omega

private theorem batch_fits (hd : a ≤ d) (hv : v < d) (hv' : d < 2 * v) (hg : 0 < g)
    (ha : v < a → a * (a - 1) ≤ (a - v) * g) : a * batches d v g ≤ v * g := by
  by_cases he : a ≤ v
  · have hm : batches d v g ≤ g :=
      (ceilDiv_le_iff_le_mul (by omega : 0 < d - 1)).mpr (Nat.mul_le_mul_right _ (by omega))
    exact Nat.mul_le_mul he hm
  have hi : v < a := by omega
  have h₃ := congrArg (· * g) (Nat.sub_add_cancel (by omega : 1 ≤ v))
  have h₅ := congrArg (· * g) (Nat.sub_add_cancel hi.le)
  have hl' : (a - 1) * batches d v g ≤ (v - 1) * g + (a - 1) := by
    have hl : batches d v g ≤ batches a v g :=
      (ceilDiv_le_iff_le_mul (by omega : 0 < d - 1)).mpr
        (((ceilDiv_le_iff_le_mul (by omega : 0 < a - 1)).mp le_rfl).trans
          (Nat.mul_le_mul_right _ (by omega)))
    exact (Nat.mul_le_mul_left _ hl).trans
      (batch_bounds hi (by omega : a < 2 * v) hg).2.2.2.2
  apply Nat.le_of_mul_le_mul_left _ (show 0 < a - 1 by omega)
  linarith [ha hi, Nat.mul_le_mul_left a hl', congrArg (a * ·) h₃,
    congrArg (· * (v * g)) (Nat.sub_add_cancel (by omega : 1 ≤ a))]

/-- Width and cost on a finite deadline. The lower bounds apply
to arbitrary direct plans, including redundant generating sets. -/
structure Trade (n r a v d T A E w : ℕ) : Prop where
  fits : A ≤ n
  plan : Direct n (n - r) A (a * n + A - r) T
  cut : v * (r * 2 ^ (T - d)) = a * n
  budget : (d - 1) * v * A ≤ (v - 1) * a * n + (d - 1) * v * r * w
  lower : ∀ B G t, Direct n (n - r) B G t → t ≤ T →
    (v - 1) * a * n ≤ (d - 1) * v * B + v * E ∧
    (v - 1) * a * n + (d - 1) * v * (a * n) ≤
      (d - 1) * v * (G + r) + d * v * E

private theorem price {B G t : ℕ} (hx : Direct n (n - r) B G t)
    (ht : t ≤ h + d) (hd : 2 ≤ d) (hv : 0 < v)
    (hr : v * (r * 2 ^ h) = 3 * u * n) (he : allowance r u ≤ E) :
    (v - 1) * (3 * u) * n ≤ (d - 1) * v * B + v * E ∧
    (v - 1) * (3 * u) * n + (d - 1) * v * (3 * u * n) ≤
      (d - 1) * v * (G + r) + d * v * E := by
  obtain ⟨C, hb, h₁, h₂⟩ := hx.sparse_cut u h
  have h₃ := Nat.mul_le_mul_right C (show t - (h + 1) ≤ d - 1 by omega)
  have h₄ := congrArg (· * (3 * u * n)) (Nat.sub_add_cancel (by omega : 1 ≤ v))
  have h₅ : (v - 1) * (3 * u) * n ≤ (d - 1) * v * C + v * E := by
    linarith [Nat.mul_le_mul_left v h₁, Nat.mul_le_mul_left v h₃, Nat.mul_le_mul_left v he]
  refine ⟨h₅.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hb) _), ?_⟩
  have h₆ := Nat.mul_le_mul_left ((d - 1) * v) (h₂.trans (Nat.add_le_add_left he _))
  linarith [congrArg (· * (v * E)) (Nat.sub_add_cancel (by omega : 1 ≤ d))]

/-- **Non-dyadic deadlines.** The cost of rounding is at most
`2b` controls per row, including at a growing data degree. -/
theorem trade (hu : 2 ≤ u) (hb : 0 < b) (he : 2 ∣ b) (hd : 3 * u ≤ d)
    (hv : v < d) (hv' : d < 2 * v) (hg : 0 < g)
    (hr : v < 3 * u → 3 * u * (3 * u - 1) ≤ (3 * u - v) * g)
    (hw : 2 * b * (b * (v * g)) = b ^ (2 * u)) (hh : 0 < h) (hc : g * (2 * b) = 2 ^ h)
    (h₁ : allowance (3 * u * b) u ≤ E) :
    Trade (b ^ (2 * u)) (3 * u * b) (3 * u) v d (h + d)
      (3 * u * b * (batches d v g * (2 * b))) E (2 * b) := by
  obtain ⟨hm, hl, hn, hl', hq⟩ := batch_bounds hv hv' hg
  have hv₀ : 0 < v := by omega
  let m := batches d v g
  let n := b ^ (2 * u)
  let r := 3 * u * b
  let A := r * (m * (2 * b))
  have hx : Direct n (n - r) A (3 * u * n + A - r) (h + d) :=
    overlapped hu hb he hd hw hm hl hn hh (by rw [hl', hc])
  have hbase : v * (r * 2 ^ h) = 3 * u * n := by
    unfold n r
    rw [← hc, ← hw]
    ring
  refine ⟨?_, hx, by rwa [Nat.add_sub_cancel], ?_,
    fun _ _ _ hy ht => price hy ht (by omega) hv₀ hbase h₁⟩
  · change A ≤ n
    unfold A n r
    rw [← hw]
    linarith [Nat.mul_le_mul_right (b * (2 * b)) (batch_fits hd hv hv' hg hr)]
  rw [← hw]
  linarith [Nat.mul_le_mul_right (v * (3 * u * b) * (2 * b)) hq]

/-- A plan using at most one control per site and unbeatable at
*any* control budget. -/
structure Fast (n r a v T A E w : ℕ) : Prop extends Trade n r a v a T A E w where
  earliest : ∀ B G t, Relaxed n (n - r) B G t → T ≤ t
  optimum : ∀ B, A ≤ B → leastDepth n (n - r) B = T

/-- A fastest-readout certificate with explicit rounding cost. -/
theorem fast (hu : 2 ≤ u) (hb : 0 < b) (he : 2 ∣ b) (hv : v < 3 * u) (hv' : 3 * u < 2 * v)
    (hg : 0 < g) (hr : 3 * u * (3 * u - 1) ≤ (3 * u - v) * g)
    (hw : 2 * b * (b * (v * g)) = b ^ (2 * u)) (hh : 0 < h) (hc : g * (2 * b) = 2 ^ h)
    (h₁ : allowance (3 * u * b) u ≤ E) (h₂ : v * E < (2 * v - 3 * u) * b ^ (2 * u)) :
    Fast (b ^ (2 * u)) (3 * u * b) (3 * u) v (h + 3 * u)
      (3 * u * b * (batches (3 * u) v g * (2 * b))) E (2 * b) := by
  let n := b ^ (2 * u)
  let r := 3 * u * b
  have hv₀ : 0 < v := by omega
  have hx := trade hu hb he le_rfl hv hv' hg (fun _ => hr) hw hh hc h₁
  have hbase := hx.cut
  rw [Nat.add_sub_cancel] at hbase
  have hc' : allowance r u + r * 2 ^ h < 2 * n := by
    apply Nat.lt_of_mul_lt_mul_left (a := v)
    have h₃ := congrArg (· * n) (Nat.sub_add_cancel hv'.le)
    change allowance r u ≤ E at h₁
    change v * E < (2 * v - 3 * u) * n at h₂
    change v * (r * 2 ^ h) = 3 * u * n at hbase
    linarith [Nat.mul_le_mul_left v h₁]
  have hlower (B G t : ℕ) (ht : Relaxed n (n - r) B G t) : h + 3 * u ≤ t :=
    ht.deadline_of_cap (min_le_right _ _) (by omega) le_rfl hc'
  refine ⟨hx, hlower, fun _ hB => ?_⟩
  obtain ⟨⟨G, hG⟩, ht⟩ := leastDepth_spec (hx.plan.mono le_rfl hB le_rfl le_rfl)
  exact le_antisymm ht (hlower _ _ _ hG.relaxed)

end PauliReadout.Latin
