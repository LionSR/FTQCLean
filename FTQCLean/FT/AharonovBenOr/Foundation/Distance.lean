/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Foundation.Sparse

/-!
# Sharp leaf cost for a bad rectangle

A non-sparse rectangle needs at least `(k + 1)^r` actual faulty leaves.
Distinct children have disjoint physical locations. The bound is exact for
the regular rectangle when `k < m`; this alone is not a probability bound.
-/

namespace FTQCLean.AharonovBenOr

/-- A finite sum presented in the same order as the Boolean tally. -/
def sumNat : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat (fun i : Fin n => f i.castSucc) + f (Fin.last n)

theorem tally_mul_le_sumNat {n a : Nat} (flags : Fin n → Bool) (w : Fin n → Nat)
    (h : ∀ i, flags i = true → a ≤ w i) : tally flags * a ≤ sumNat w := by
  induction n with
  | zero => simp [tally, sumNat]
  | succ n ih =>
      have hr := ih (fun i => flags i.castSucc) (fun i => w i.castSucc)
        (fun i hi => h i.castSucc hi)
      cases hl : flags (Fin.last n)
      · simp [tally, sumNat, hl]
        omega
      · simp [tally, sumNat, hl, Nat.add_mul]
        have hw := h (Fin.last n) hl
        omega

theorem sumNat_indicator {n a : Nat} (flags : Fin n → Bool) :
    sumNat (fun i => if flags i then a else 0) = tally flags * a := by
  induction n with
  | zero => simp [tally, sumNat]
  | succ n ih =>
      cases hl : flags (Fin.last n) <;> simp [sumNat, tally, ih, hl, Nat.add_mul]

theorem tally_prefix (n a : Nat) :
    tally (fun i : Fin n => decide (i.val < a)) = min n a := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
      simp only [tally, Fin.val_castSucc, Fin.val_last, ih, decide_eq_true_eq]
      split <;> omega

namespace Labels

private theorem sumNat_zero (n : Nat) : sumNat (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumNat, ih]

/-- The number of actual physical faults, charging each leaf once. -/
def weight {m : Nat} : {r : Nat} → Labels m r → Nat
  | 0, x => if (show Bool from x) then 1 else 0
  | _r + 1, x => sumNat (fun i => weight (x i))

@[simp] theorem weight_empty {m r : Nat} :
    weight (constant (m := m) false r) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
      change sumNat (fun _ : Fin m => weight (constant (m := m) false r)) = 0
      simpa only [ih] using sumNat_zero m

/-- Every bad rectangle has exponentially many faulty leaves in its
concatenation depth. The hypothesis is just Definition 18, not a noise law. -/
theorem pow_le_weight_of_bad {m r k : Nat} {x : Labels m r} (hx : bad k x = true) :
    (k + 1) ^ r ≤ weight x := by
  induction r with
  | zero =>
      change x = true at hx
      simp [weight, hx]
  | succ r ih =>
      change decide (k < tally (fun i => bad k (x i))) = true at hx
      have hk : k + 1 ≤ tally (fun i => bad k (x i)) := of_decide_eq_true hx
      calc
        (k + 1) ^ (r + 1) = (k + 1) * (k + 1) ^ r := Nat.pow_succ'
        _ ≤ tally (fun i => bad k (x i)) * (k + 1) ^ r := Nat.mul_le_mul_right _ hk
        _ ≤ weight x := tally_mul_le_sumNat _ _ (fun _ hi => ih hi)

/-- Fill exactly the first `k + 1` children recursively, making a bad
rectangle of minimum weight whenever the branching can accommodate them. -/
def extremizer {m : Nat} (k : Nat) : (r : Nat) → Labels m r
  | 0 => true
  | r + 1 => fun i =>
      if i.val < k + 1 then extremizer (m := m) k r else constant false r

theorem extremizer_bad {m k : Nat} (hkm : k < m) (r : Nat) :
    bad k (extremizer (m := m) k r) = true := by
  induction r with
  | zero => rfl
  | succ r ih =>
      change decide (k < tally (fun i : Fin m =>
        bad k (if i.val < k + 1 then extremizer (m := m) k r else constant false r))) = true
      have hflags : (fun i : Fin m =>
          bad k (if i.val < k + 1 then extremizer (m := m) k r else constant false r)) =
          fun i => decide (i.val < k + 1) := by
        funext i
        split <;> rename_i hi
        · simp [hi, ih]
        · simp [hi, show bad k (constant (m := m) false r) = false from sparse_empty]
      rw [hflags, tally_prefix, Nat.min_eq_right (by omega : k + 1 ≤ m)]
      exact decide_eq_true (by omega)

theorem weight_extremizer {m k : Nat} (hkm : k < m) (r : Nat) :
    weight (extremizer (m := m) k r) = (k + 1) ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
      change sumNat (fun i : Fin m => weight
        (if i.val < k + 1 then extremizer (m := m) k r else constant false r)) = _
      have hweights : (fun i : Fin m => weight
          (if i.val < k + 1 then extremizer (m := m) k r else constant false r)) =
          fun i => if decide (i.val < k + 1) then (k + 1) ^ r else 0 := by
        funext i
        split <;> rename_i hi <;> simp [hi, ih]
      rw [hweights, sumNat_indicator, tally_prefix,
        Nat.min_eq_right (by omega : k + 1 ≤ m), Nat.pow_succ']

/-- If the budget reaches the arity, every positive-height rectangle is
sparse, even though its leaves need not be clean. -/
theorem sparse_of_arity_le {m r k : Nat} (h : m ≤ k) (x : Labels m (r + 1)) :
    Sparse k x :=
  (sparse_succ x).2 (Nat.le_trans (tally_le_size _) h)

end Labels
end FTQCLean.AharonovBenOr
