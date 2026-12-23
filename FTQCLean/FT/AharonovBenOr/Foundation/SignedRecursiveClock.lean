/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Foundation.SignedPhysicalReduction
import FTQCLean.FT.AharonovBenOr.Foundation.PhysicalAccuracy

/-!
# Recursive signed reduction for the actual forest of flags

The conclusion bounds the gauge of a sum of signed histories. It is
obtained by recursively pushing those same histories, rather than by
assuming a bound on coarse histories or a probability law for amplitudes.
At each level the restricted region contains just the children of the
requested parents. Overlap in the original physical clock is paid once.
-/

open Finset

namespace FTQCLean.AharonovBenOr.SignedClock

open RecordChronology PhysicalClock

noncomputable section

variable {A B C V : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [AddCommGroup V] {m r k : ℕ}

omit [DecidableEq A] [Fintype C] in
theorem push_comp (u : Finset A → Finset B) (v : Finset B → Finset C)
    (W : Finset A → V) : push v (push u W) = push (fun F => v (u F)) W :=
  funext fun S => push_sum u W (fun T => v T = S)

def row (F : Finset (B × Fin m)) (i : B) : Finset (Fin m) :=
  univ.filter fun j => (i, j) ∈ F

def promote (k : ℕ) (F : Finset (B × Fin m)) : Finset B :=
  univ.filter fun i => k < (row F i).card

theorem promote_region (T : Finset B) (F : Finset (B × Fin m)) :
    T ⊆ promote k F ↔ T ⊆ promote k (F ∩ (T ×ˢ univ)) := by
  have he (i : B) (hi : i ∈ T) : row (F ∩ (T ×ˢ univ)) i = row F i := by
    ext j
    simp [row, hi]
  constructor <;> intro h i hi <;> simpa only [promote, mem_filter, he i hi] using h hi

theorem promote_card (T : Finset B) (F : Finset (B × Fin m)) (h : T ⊆ promote k F) :
    (k + 1) * T.card ≤ F.card := by
  have hc (i : B) : (row F i).card = (F.filter fun x => x.1 = i).card := by
    let e : Fin m ↪ B × Fin m := ⟨Prod.mk i, fun _ _ he => congrArg Prod.snd he⟩
    have he (j : Fin m) : e j = (i, j) := rfl
    rw [← card_map e]
    congr 1
    ext ⟨a, j⟩
    by_cases ha : a = i
    · subst a
      simp [row, he]
    · simp [row, he, ha, Ne.symm ha]
  calc
    _ = ∑ _i ∈ T, (k + 1) := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ T, (F.filter fun x => x.1 = i).card :=
      sum_le_sum fun i hi => by rw [← hc]; exact (mem_filter.mp (h hi)).2
    _ ≤ F.card := by
      rw [sum_card_fiberwise_eq_card_filter F T Prod.fst]
      exact card_filter_le _ _

variable {g : Gauge V} {b q : ℝ}

/-- The one-level estimate applies simultaneously to every queried
set of parents, even when the underlying weights have arbitrary signs. -/
theorem Bounded.promote {W : Finset (B × Fin m) → V} (h : Bounded g W b q)
    (hb : 0 ≤ b) (hq : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    Bounded g (push (SignedClock.promote k) W) b (4 ^ m * q ^ (k + 1)) := by
  intro T
  rw [push_sum]
  apply (h.restricted hb hq hq1 (T ×ˢ univ) ((k + 1) * T.card)
    (fun F => T ⊆ SignedClock.promote k F) (promote_region T) (promote_card T)).trans
  rw [card_product, card_univ, Fintype.card_fin, Nat.mul_comm T.card m, pow_mul,
    pow_mul, mul_pow]

/-- Pull out one level of the physical address. -/
def regroup (B : Type) (m r : ℕ) :
    ((B × Fin m) × Address m r) → Option (B × Address m (r + 1)) :=
  fun x => some (x.1.1, (x.1.2, x.2))

theorem regroup_reuse (B : Type) [Fintype B] [DecidableEq B] (m r : ℕ) :
    ReuseLE (regroup B m r) 1 := by
  apply reuseLE_one
  rintro ⟨⟨b, i⟩, a⟩ ⟨⟨c, j⟩, d⟩ _ hu hv
  have h := Option.some.inj (hu.trans hv.symm)
  change (b, (i, a)) = (c, (j, d)) at h
  simp only [Prod.mk.injEq] at h ⊢
  exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

theorem classify_succ (F : Finset (B × Address m (r + 1))) :
    classify k F = promote k (classify k (pull (regroup B m r) F)) := by
  have hl (i : B) (j : Fin m) :
      Address.faultLabels (slot m r (i, j)) (pull (regroup B m r) F) =
        (Address.faultLabels (slot m (r + 1) i) F) j := by
    change Address.label (fun a => decide (slot m r (i, j) a ∈ pull (regroup B m r) F)) =
      Address.label (fun a => decide (slot m (r + 1) i (j, a) ∈ F))
    congr 1
    funext a
    change decide (((i, j), a) ∈ pull (regroup B m r) F) =
      decide (((i, (j, a)) : B × Address m (r + 1)) ∈ F)
    simp [mem_pull, regroup]
  ext i
  simp only [classify, promote, mem_filter, mem_univ, true_and, Labels.bad, decide_eq_true_eq,
    tally_eq_filter_card, row]
  simp only [hl]

def rate (m k : ℕ) (q : ℝ) (r : ℕ) : ℝ := (fun x : ℝ => 4 ^ m * x ^ (k + 1))^[r] q

theorem rate_eq (m k : ℕ) (q : ℝ) (r : ℕ) :
    rate m k q r = q * (4 ^ m * q ^ k) ^ (∑ j ∈ range r, (k + 1) ^ j) := by
  rw [rate, iterate_mul_pow]

theorem rate_bounds (hq : 0 ≤ q) (hq1 : q ≤ 1) (hc : 4 ^ m * q ^ k ≤ 1) (r : ℕ) :
    0 ≤ rate m k q r ∧ rate m k q r ≤ 1 := by
  rw [rate_eq]
  exact ⟨by positivity, (mul_le_of_le_one_right hq
    (pow_le_one₀ (by positivity) hc)).trans hq1⟩

theorem Bounded.classify {W : Finset (B × Address m r) → V} (h : Bounded g W b q)
    (hb : 0 ≤ b) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hc : 4 ^ m * q ^ k ≤ 1) :
    Bounded g (push (PhysicalClock.classify k) W) b (rate m k q r) := by
  induction r generalizing B with
  | zero =>
    let e : B → Option (B × Address m 0) := fun i => some (i, ())
    have hm : ReuseLE e 1 := reuseLE_one _ fun _ _ _ hi hj =>
      congrArg Prod.fst (Option.some.inj (hi.trans hj.symm))
    have he : PhysicalClock.classify (B := B) (m := m) (r := 0) k = PhysicalClock.pull e := by
      funext F
      ext i
      rw [PhysicalClock.classify, mem_filter, mem_pull]
      change (i ∈ univ ∧ decide (((i, ()) : B × Address m 0) ∈ F) = true) ↔
        ∃ a ∈ F, some (i, ()) = some a
      constructor
      · intro hi
        exact ⟨(i, ()), of_decide_eq_true hi.2, rfl⟩
      · rintro ⟨a, ha, he⟩
        have ha' : ((i, ()) : B × Address m 0) = a := Option.some.inj he
        subst a
        exact ⟨mem_univ _, decide_eq_true ha⟩
    rw [he, rate, Function.iterate_zero_apply]
    exact Bounded.pull e hm hb hq hq1 (by simpa only [pow_one] using h)
  | succ r ih =>
    have h' : Bounded g (push (PhysicalClock.pull (regroup B m r)) W) b q :=
      Bounded.pull _ (regroup_reuse B m r) hb hq hq1 (by simpa only [pow_one] using h)
    have hq' := rate_bounds hq hq1 hc r
    have hu := (ih h').promote hb hq'.1 hq'.2 k
    rw [push_comp, push_comp] at hu
    have he : PhysicalClock.classify (B := B) (m := m) (r := r + 1) k =
        fun F => SignedClock.promote k
          (PhysicalClock.classify k (PhysicalClock.pull (regroup B m r) F)) :=
      funext classify_succ
    rw [he, rate, Function.iterate_succ_apply']
    exact hu

theorem Bounded.coarse {W : Finset A → V} (wire : B × Address m r → Option A)
    {μ : ℕ} (hm : ReuseLE wire μ) (h : Bounded g W b (q ^ μ))
    (hb : 0 ≤ b) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hc : 4 ^ m * q ^ k ≤ 1) :
    Bounded g (push (PhysicalClock.coarse wire k) W) b (rate m k q r) := by
  have hh := (Bounded.pull wire hm hb hq hq1 h).classify hb hq hq1 hc
  rw [push_comp] at hh
  exact hh

/-- Bad-evolution bound with the actual number of top-level locations.
The factor for this number cannot be dropped. -/
theorem bad_le {W : Finset A → V} (wire : B × Address m r → Option A)
    {μ : ℕ} (hm : ReuseLE wire μ) (h : Bounded g W b (q ^ μ))
    (hb : 0 ≤ b) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hc : 4 ^ m * q ^ k ≤ 1) :
    g.size (∑ F with (PhysicalClock.coarse wire k F).Nonempty, W F) ≤
      ((1 + rate m k q r) ^ Fintype.card B - 1) * b := by
  rw [← push_sum _ _ Finset.Nonempty]
  exact (Bounded.coarse wire hm h hb hq hq1 hc).nonempty

end

end FTQCLean.AharonovBenOr.SignedClock
