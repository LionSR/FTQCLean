/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Foundation.Distance

/-!
# Constructive witness extraction for bad rectangles

A bad parent admits a witness comprising exactly `k+1` bad children,
and each selected child supplies its own witness recursively. This is the
combinatorial step behind the union-bound argument in §§7.7 and 10 of
Aharonov–Ben-Or (arXiv:quant-ph/9906129).
-/

namespace FTQCLean.AharonovBenOr

/-- Select the first `want` true flags without selecting a false flag. -/
def takeFlags (want : Nat) : {n : Nat} → (Fin n → Bool) → (Fin n → Bool)
  | 0, _ => Fin.elim0
  | n + 1, f => Fin.lastCases
      (f (Fin.last n) && decide (tally (fun i : Fin n => f i.castSucc) < want))
      (takeFlags want (fun i : Fin n => f i.castSucc))

theorem takeFlags_imp {n want : Nat} (f : Fin n → Bool) (i : Fin n)
    (hi : takeFlags want f i = true) : f i = true := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      refine Fin.lastCases ?_ (fun j => ?_) i hi
      · intro h
        simp only [takeFlags, Fin.lastCases_last, Bool.and_eq_true] at h
        exact h.1
      · intro h
        simp only [takeFlags, Fin.lastCases_castSucc] at h
        exact ih (fun i => f i.castSucc) j h

theorem tally_takeFlags (want : Nat) {n : Nat} (f : Fin n → Bool) :
    tally (takeFlags want f) = min want (tally f) := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
      simp only [tally, takeFlags, Fin.lastCases_castSucc, Fin.lastCases_last, ih]
      cases hlast : f (Fin.last n)
      · simp
      · simp only [Bool.true_and, decide_eq_true_eq, ↓reduceIte]
        split <;> omega

namespace Labels

/-- Leafwise containment of supports with the same shape. -/
def Contained {m : Nat} : {r : Nat} → Labels m r → Labels m r → Prop
  | 0, x, y => x = true → y = true
  | _r + 1, x, y => ∀ i, Contained (x i) (y i)

theorem contained_empty {m r : Nat} (x : Labels m r) :
    Contained (constant false r) x := by
  induction r with
  | zero => simp [Contained, constant]
  | succ r ih =>
      intro i
      exact ih (x i)

theorem Contained.refl {m r : Nat} (x : Labels m r) : Contained x x := by
  induction r with
  | zero => exact fun hx => hx
  | succ r ih => exact fun i => ih (x i)

theorem Contained.trans {m r : Nat} {x y z : Labels m r}
    (hxy : Contained x y) (hyz : Contained y z) : Contained x z := by
  induction r with
  | zero => exact fun hx => hyz (hxy hx)
  | succ r ih => exact fun i => ih (hxy i) (hyz i)

theorem Contained.bad_mono {m r k : Nat} {x y : Labels m r}
    (hxy : Contained x y) (hx : bad k x = true) : bad k y = true := by
  induction r with
  | zero => exact hxy hx
  | succ r ih =>
      have hc : tally (fun i => bad k (x i)) ≤ tally (fun i => bad k (y i)) :=
        tally_mono (fun i hi => ih (hxy i) hi)
      exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true hx) hc)

theorem Contained.weight_mono {m r : Nat} {x y : Labels m r} (h : Contained x y) :
    weight x ≤ weight y := by
  have sumNat_mono : ∀ {n : Nat} (f g : Fin n → Nat),
      (∀ i, f i ≤ g i) → sumNat f ≤ sumNat g := by
    intro n
    induction n with
    | zero => intro f g _; exact Nat.le_refl _
    | succ n ih =>
        intro f g h
        exact Nat.add_le_add (ih _ _ (fun i => h i.castSucc)) (h (Fin.last n))
  induction r with
  | zero =>
      change (if (show Bool from x) then 1 else 0) ≤
        (if (show Bool from y) then 1 else 0)
      cases hx : (show Bool from x)
      · simp
      · have hy := h hx
        change (show Bool from y) = true at hy
        simp [hy]
  | succ r ih =>
      exact sumNat_mono _ _ (fun i => ih (h i))

/-- The selected witness discards every unselected branch. The function
has a total definition; exact weight requires that the input be bad. -/
def witness {m : Nat} (k : Nat) : {r : Nat} → Labels m r → Labels m r
  | 0, x => x
  | r + 1, x => fun i =>
      if takeFlags (k + 1) (fun j => bad k (x j)) i then
        witness k (x i)
      else
        constant false r

theorem witness_contained {m r k : Nat} (x : Labels m r) :
    Contained (witness k x) x := by
  induction r with
  | zero => exact fun hx => hx
  | succ r ih =>
      intro i
      simp only [witness]
      split
      · exact ih (x i)
      · exact contained_empty (x i)

/-- Every bad rectangle contains an exactly minimum-weight bad support. -/
theorem witness_spec {m r k : Nat} {x : Labels m r} (hx : bad k x = true) :
    bad k (witness k x) = true ∧ weight (witness k x) = (k + 1) ^ r := by
  induction r with
  | zero =>
      change x = true at hx
      simp [witness, bad, weight, hx]
  | succ r ih =>
      let flags : Fin m → Bool := fun i => bad k (x i)
      let chosen := takeFlags (k + 1) flags
      have hk : k + 1 ≤ tally flags := of_decide_eq_true hx
      have hc : tally chosen = k + 1 := by
        simp [chosen, tally_takeFlags, Nat.min_eq_left hk]
      have hgood : ∀ i, chosen i = true →
          bad k (witness k (x i)) = true ∧ weight (witness k (x i)) = (k + 1) ^ r :=
        fun i hi => ih (takeFlags_imp flags i hi)
      have hflags : (fun i : Fin m => bad k (witness k x i)) = chosen := by
        funext i
        change bad k (if chosen i then witness k (x i) else constant false r) = chosen i
        cases hi : chosen i
        · simp [show bad k (constant (m := m) false r) = false from sparse_empty]
        · simp [(hgood i hi).1]
      have hweight : (fun i : Fin m => weight (witness k x i)) =
          fun i => if chosen i then (k + 1) ^ r else 0 := by
        funext i
        change weight (if chosen i then witness k (x i) else constant false r) = _
        cases hi : chosen i
        · simp
        · simp [(hgood i hi).2]
      constructor
      · change decide (k < tally (fun i : Fin m => bad k (witness k x i))) = true
        rw [hflags, hc]
        exact decide_eq_true (Nat.lt_succ_self _)
      · change sumNat (fun i : Fin m => weight (witness k x i)) = _
        rw [hweight, sumNat_indicator, hc, Nat.pow_succ']

end Labels
end FTQCLean.AharonovBenOr
