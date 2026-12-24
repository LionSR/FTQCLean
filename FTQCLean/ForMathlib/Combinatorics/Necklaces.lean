/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Counting necklaces with Burnside's lemma

A *coloring* of `n` beads arranged in a circle with colors `α` is a map `ZMod n → α`; the cyclic
group `ZMod n` acts by rotation, and a *necklace* is an orbit.

* `Necklaces.fixed_equiv`: colorings fixed by the rotation `k` are the colorings of the cosets
  of `⟨k⟩`;
* `Necklaces.card_fixed`: their number is `|α| ^ gcd(n, k)`;
* `Necklaces.card_necklaces_mul`: **necklace count** —
  `#necklaces · n = ∑_{k ∈ ℤ/n} |α| ^ gcd(n, k)`;
* `Necklaces.card_necklaces_prime`: for prime `p`, `#necklaces · p = a ^ p + (p - 1) a`;
* `Necklaces.fermat`: hence **Fermat's little theorem** `p ∣ a ^ p - a` (Golomb's necklace
  proof).
-/

open MulAction AddAction

namespace Necklaces

/-- Colorings of `n` cyclically arranged beads. -/
def Coloring (n : ℕ) (α : Type*) := ZMod n → α

variable {n : ℕ} {α : Type*}

instance : AddAction (ZMod n) (Coloring n α) where
  vadd k c := fun x => c (x + k)
  zero_vadd c := funext fun x => by simp only [HVAdd.hVAdd, add_zero]
  add_vadd j k c := funext fun x => by simp only [HVAdd.hVAdd, add_assoc]

theorem vadd_apply (k : ZMod n) (c : Coloring n α) (x : ZMod n) : (k +ᵥ c) x = c (x + k) := rfl

theorem fixed_zmultiples {k : ZMod n} {c : Coloring n α} (hc : k +ᵥ c = c) (x : ZMod n) :
    ∀ m : ℤ, c (x + m • k) = c x := by
  have h1 : ∀ y, c (y + k) = c y := fun y => congrFun hc y
  intro m
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih => rw [add_smul, one_smul, ← add_assoc, h1, ih]
  | pred m ih =>
    rw [sub_smul, one_smul, ← ih, ← h1 (x + (-(m : ℤ) • k - k))]
    congr 1; abel

/-- Fixed colorings of the rotation `k` ↔ colorings of the cosets of `⟨k⟩`. -/
def fixed_equiv (k : ZMod n) :
    fixedBy (Coloring n α) k ≃ (ZMod n ⧸ AddSubgroup.zmultiples k → α) where
  toFun c := Quotient.lift c.val fun x y hxy => by
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp hxy)
    have := fixed_zmultiples (show k +ᵥ c.val = c.val from c.property) x m
    rw [hm, add_neg_cancel_left] at this
    exact this.symm
  invFun f := ⟨show Coloring n α from fun x => f (QuotientAddGroup.mk x), by
    rw [AddAction.mem_fixedBy]
    funext x
    change f (QuotientAddGroup.mk (x + k)) = f (QuotientAddGroup.mk x)
    congr 1
    rw [QuotientAddGroup.eq, show -(x + k) + x = -k by abel]
    exact neg_mem (AddSubgroup.mem_zmultiples k)⟩
  left_inv c := rfl
  right_inv f := funext fun q => Quotient.inductionOn q fun _ => rfl

theorem card_quotient [NeZero n] (k : ZMod n) :
    Nat.card (ZMod n ⧸ AddSubgroup.zmultiples k) = n.gcd k.val := by
  have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (AddSubgroup.zmultiples k)
  rw [Nat.card_zmultiples, Nat.card_zmod] at h
  have ho : addOrderOf k = n / n.gcd k.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val k]
    exact ZMod.addOrderOf_coe _ (NeZero.ne n)
  rw [ho] at h
  have hd : n.gcd k.val ∣ n := Nat.gcd_dvd_left _ _
  have hpos : 0 < n / n.gcd k.val :=
    Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hd) (Nat.gcd_pos_of_pos_left _ (NeZero.pos n))
  have : n = n.gcd k.val * (n / n.gcd k.val) := (Nat.mul_div_cancel' hd).symm
  exact Nat.eq_of_mul_eq_mul_right hpos (h.symm.trans this)

/-- **Fixed colorings of a rotation**: `|α| ^ gcd(n, k)`. -/
theorem card_fixed [NeZero n] [Finite α] (k : ZMod n) :
    Nat.card (fixedBy (Coloring n α) k) = Nat.card α ^ n.gcd k.val := by
  rw [Nat.card_congr (fixed_equiv k), Nat.card_fun, card_quotient]

/-- **Counting necklaces**: `#necklaces · n = ∑_k |α| ^ gcd(n, k)`. -/
theorem card_necklaces_mul [NeZero n] [Fintype α] :
    Nat.card (orbitRel.Quotient (ZMod n) (Coloring n α)) * n =
      ∑ k : ZMod n, Fintype.card α ^ n.gcd k.val := by
  classical
  let _ : Fintype (Coloring n α) := inferInstanceAs (Fintype (ZMod n → α))
  have h := AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup (ZMod n) (Coloring n α)
  rw [ZMod.card, ← Nat.card_eq_fintype_card] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Nat.card_eq_fintype_card, card_fixed, Nat.card_eq_fintype_card]

/-- **Necklaces of prime length**: `#necklaces · p = a ^ p + (p - 1) a`. -/
theorem card_necklaces_prime {p : ℕ} [hp : Fact p.Prime] [Fintype α] :
    Nat.card (orbitRel.Quotient (ZMod p) (Coloring p α)) * p =
      Fintype.card α ^ p + (p - 1) * Fintype.card α := by
  rw [card_necklaces_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
  have h1 : ∀ k ∈ (Finset.univ : Finset (ZMod p)).erase 0,
      Fintype.card α ^ p.gcd k.val = Fintype.card α := fun k hk => by
    have hk0 : k ≠ 0 := Finset.ne_of_mem_erase hk
    have hlt : k.val < p := ZMod.val_lt k
    have : p.gcd k.val = 1 :=
      Nat.coprime_of_lt_prime ((ZMod.val_ne_zero k).mpr hk0) hlt hp.out
    rw [this, pow_one]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, ZMod.card, ZMod.val_zero, Nat.gcd_zero_right, smul_eq_mul]

/-- **Fermat's little theorem**, via necklaces. -/
theorem fermat (p a : ℕ) [Fact p.Prime] : (p : ℤ) ∣ (a : ℤ) ^ p - a := by
  have h := card_necklaces_prime (p := p) (α := Fin a)
  rw [Fintype.card_fin] at h
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  refine ⟨Nat.card (orbitRel.Quotient (ZMod p) (Coloring p (Fin a))) - a, ?_⟩
  have : ((Nat.card (orbitRel.Quotient (ZMod p) (Coloring p (Fin a))) * p : ℕ) : ℤ) =
      ((a ^ p + (p - 1) * a : ℕ) : ℤ) := by rw [h]
  push_cast [Nat.cast_sub hp1] at this
  linarith

end Necklaces
