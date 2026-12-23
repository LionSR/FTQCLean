/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# Sum-free subsets

A set `B` is **sum-free** if `x + y ∉ B` for all `x, y ∈ B`.

**Theorem** (`SumFree.exists_sumFree`, Erdős 1965). Every nonempty finite set `A` of nonzero
integers contains a sum-free subset `B` with `3 |B| > |A|`.

**Proof** (the probabilistic method). Take a prime `p = 3k + 2` exceeding every `|a|`
(Dirichlet). The middle third `M = {k+1, …, 2k+1}` of `ℤ/p` is sum-free and has `k + 1`
elements. For each `x ∈ ℤ/p` let `B_x = {a ∈ A : x a ∈ M}`, a sum-free subset of `A`. Since
`x ↦ x a` permutes `ℤ/p` for `a ≢ 0`, `∑ₓ |B_x| = (k + 1) |A|`, and since
`3 (k + 1) > p`, some `B_x` has `3 |B_x| > |A|`.

## References

* P. Erdős, *Extremal problems in number theory*, Proc. Sympos. Pure Math. 8 (1965).
* N. Alon and J. H. Spencer, *The Probabilistic Method*, §1.4.
-/

open Finset

namespace SumFree

/-- A set is **sum-free** if it contains no `x + y` with `x, y` in it. -/
def IsSumFree {G : Type*} [Add G] (B : Finset G) : Prop := ∀ x ∈ B, ∀ y ∈ B, x + y ∉ B

section Middle

variable {p : ℕ} [hp : Fact p.Prime] (k : ℕ)

/-- The middle third `{k+1, …, 2k+1}` of `ℤ/p`. -/
def middle : Finset (ZMod p) := (Icc (k + 1) (2 * k + 1)).image fun n : ℕ => (n : ZMod p)

variable {k}

theorem mem_middle (hpk : p = 3 * k + 2) {m : ZMod p} :
    m ∈ middle k ↔ k + 1 ≤ m.val ∧ m.val ≤ 2 * k + 1 := by
  constructor
  · intro hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    rw [mem_Icc] at hn
    rw [ZMod.val_cast_of_lt (by omega)]
    exact hn
  · intro hm
    exact mem_image.mpr ⟨m.val, mem_Icc.mpr hm, ZMod.natCast_zmod_val m⟩

theorem card_middle (hpk : p = 3 * k + 2) : #(middle (p := p) k) = k + 1 := by
  rw [middle, card_image_of_injOn, Nat.card_Icc]
  · omega
  · intro n hn n' hn' h
    simp only [coe_Icc, Set.mem_Icc] at hn hn'
    have := congrArg ZMod.val h
    simp only at this
    rwa [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at this

theorem zero_not_mem_middle (hpk : p = 3 * k + 2) : (0 : ZMod p) ∉ middle k := by
  rw [mem_middle hpk, ZMod.val_zero]; omega

theorem isSumFree_middle (hpk : p = 3 * k + 2) : IsSumFree (middle (p := p) k) := by
  intro x hx y hy hxy
  rw [mem_middle hpk] at hx hy hxy
  rw [ZMod.val_add] at hxy
  rcases Nat.lt_or_ge (x.val + y.val) p with h | h
  · rw [Nat.mod_eq_of_lt h] at hxy; omega
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at hxy; omega

end Middle

/-- **Erdős's sum-free subset theorem.** -/
theorem exists_sumFree (A : Finset ℤ) (hA : A.Nonempty) (h0 : (0 : ℤ) ∉ A) :
    ∃ B ⊆ A, IsSumFree B ∧ #A < 3 * #B := by
  -- a prime `p ≡ 2 mod 3` exceeding every `|a|`
  obtain ⟨p, hpN, hpp, hp3⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := 3) (a := 2)
    (by decide) (∑ a ∈ A, a.natAbs)
  have : Fact p.Prime := ⟨hpp⟩
  have hp3' : p % 3 = 2 := by
    have := (ZMod.natCast_eq_natCast_iff' p 2 3).mp (by simpa using hp3)
    simpa using this
  set k := p / 3
  have hpk : p = 3 * k + 2 := by omega
  have hA0 : ∀ a ∈ A, (a : ZMod p) ≠ 0 := by
    intro a ha h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd] at h
    have hpos : 0 < a.natAbs := Int.natAbs_pos.mpr fun h' => h0 (h' ▸ ha)
    have h1 := Nat.le_of_dvd hpos h
    have h2 : a.natAbs ≤ ∑ a ∈ A, a.natAbs := single_le_sum (fun _ _ => Nat.zero_le _) ha
    omega
  set M := middle (p := p) k
  set B : ZMod p → Finset ℤ := fun x => A.filter fun a => x * (a : ZMod p) ∈ M
  have hB : ∀ x, IsSumFree (B x) := by
    intro x a ha b hb hab
    simp only [B, mem_filter] at ha hb hab
    have := isSumFree_middle hpk _ ha.2 _ hb.2
    rw [Int.cast_add, mul_add] at hab
    exact this hab.2
  -- double counting
  have hcount : ∑ x, #(B x) = #A * (k + 1) := by
    simp only [B, card_filter]
    rw [sum_comm, ← card_middle (p := p) hpk, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun a ha => ?_
    rw [← card_filter]
    refine card_bij' (fun x _ => x * (a : ZMod p)) (fun m _ => m * (a : ZMod p)⁻¹) ?_ ?_ ?_ ?_
    · intro x hx; exact (mem_filter.mp hx).2
    · intro m hm; simpa [mul_assoc, inv_mul_cancel₀ (hA0 a ha)] using hm
    · intro x _; simp [mul_assoc, mul_inv_cancel₀ (hA0 a ha)]
    · intro m _; simp [mul_assoc, inv_mul_cancel₀ (hA0 a ha)]
  by_contra hcon
  push Not at hcon
  have hle : ∀ x, 3 * #(B x) ≤ #A := fun x => hcon (B x) (filter_subset _ _) (hB x)
  have hsum : 3 * ∑ x, #(B x) ≤ p * #A := by
    rw [mul_sum]
    calc ∑ x : ZMod p, 3 * #(B x) ≤ ∑ _x : ZMod p, #A := sum_le_sum fun x _ => hle x
      _ = p * #A := by rw [sum_const, card_univ, ZMod.card, smul_eq_mul]
  rw [hcount] at hsum
  have := hA.card_pos
  rw [hpk] at hsum
  nlinarith

end SumFree
