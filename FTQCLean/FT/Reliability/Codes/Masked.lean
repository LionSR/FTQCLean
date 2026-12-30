/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Phase gates on data with coherent binary masks

The signed evaluations and the remaining phase on the masks are
computed modulo eight. The formulas use arbitrary masks, including
ones that are linearly dependent. The remaining sign can be made
with borrowed bits of arbitrary values.

This module also treats the parity obstruction for masked evaluations
and recovery from a list of phase records with one uncertain entry.
The results concern these algebraic operations. A circuit simulation
would also require bounds on the propagation of physical faults.
-/

open Finset

namespace Reliability.Masked

variable {ι : Type*}

/-- Value of a bit in the phase exponent. -/
def bit (x : Bool) : ZMod 8 := if x then 1 else 0

/-- Translation of a binary string by another. -/
def shift (x a : ι → Bool) : ι → Bool := fun i ↦ x i ^^ a i

/-- The nonempty subsets of three directions with alternating signs. -/
def seven (f : (ι → Bool) → ZMod 8) (x a b c : ι → Bool) : ZMod 8 :=
  f (shift x a) + f (shift x b) + f (shift x c) -
    f (shift (shift x a) b) - f (shift (shift x a) c) - f (shift (shift x b) c) +
    f (shift (shift (shift x a) b) c)

theorem one_bit (x a b c : Bool) :
    bit x = 4 * bit a * bit b * bit c +
      (bit (x ^^ a) + bit (x ^^ b) + bit (x ^^ c) - bit (x ^^ a ^^ b) -
       bit (x ^^ a ^^ c) - bit (x ^^ b ^^ c) + bit (x ^^ a ^^ b ^^ c)) := by
  revert x a b c
  decide

/-- Simultaneous one-site phases. Each coefficient can be chosen independently. -/
theorem phase_layer (s : Finset ι) (w : ι → ZMod 8) (x a b c : ι → Bool) :
    (∑ i ∈ s, w i * bit (x i)) =
      (∑ i ∈ s, w i * (4 * bit (a i) * bit (b i) * bit (c i))) +
        seven (fun y ↦ ∑ i ∈ s, w i * bit (y i)) x a b c := by
  simp only [seven, shift, ← sum_add_distrib, ← sum_sub_distrib, ← mul_add, ← mul_sub]
  exact sum_congr rfl fun i _ ↦ congrArg (w i * ·) (one_bit (x i) (a i) (b i) (c i))

/-- The three evaluations of a controlled phase. -/
theorem controlled (x y a b c d : Bool) :
    4 * bit x * bit y =
      4 * (bit a * bit d + bit b * bit c) + 4 * bit (x ^^ a) * bit (y ^^ b) +
        4 * bit (x ^^ c) * bit (y ^^ d) - 4 * bit (x ^^ a ^^ c) * bit (y ^^ b ^^ d) := by
  revert x y a b c d
  decide

/-- Subtract the single-site Clifford phase on the displaced bit.
The remaining constant does not depend on the input. -/
theorem late_phase (x e : Bool) :
    bit (x ^^ e) - 2 * bit e * bit (x ^^ e) = bit x - bit e := by
  revert x e
  decide

/-- If the shift at the gate is e, the estimate is d and another
shift a occurs before the correcting Clifford, the ratio of phases
is a constant times one Pauli and one Clifford at a mistaken estimate. -/
theorem late_shift (x e d a : Bool) :
    bit (x ^^ e) - bit x - 2 * bit d * bit (x ^^ e ^^ a) =
      (bit e - 2 * bit d * bit (e ^^ a)) + 4 * bit d * bit a * bit x -
        2 * bit (e ^^ d) * bit x := by
  revert x e d a
  decide


/-- Controlled sign corrected on both partners, with shifts still in place. -/
theorem late_controlled (x y e f : Bool) :
    4 * bit (x ^^ e) * bit (y ^^ f) + 4 * bit e * bit (y ^^ f) +
      4 * bit f * bit (x ^^ e) = 4 * bit x * bit y + 4 * bit e * bit f := by
  revert x y e f
  decide

/-- The eight signs on occupied wires, grouped by distributivity. -/
theorem borrowed (x y z a b c : ZMod 2) :
    x*y*z + (x+a)*y*z + x*(y+b)*z + (x+a)*(y+b)*z +
    x*y*(z+c) + (x+a)*y*(z+c) + x*(y+b)*(z+c) + (x+a)*(y+b)*(z+c) = a*b*c := by
  calc
    _ = (x + (x+a)) * (y + (y+b)) * (z + (z+c)) := by ring
    _ = a*b*c := by
      have h : ∀ t u : ZMod 2, t + (t+u) = u := by decide
      rw [h, h, h]

section Parity

variable {V : Type*} [AddCommGroup V]

/-- Integer sign from a binary character. -/
def sign (x : ZMod 2) : ℤ := if x = 0 then 1 else -1

theorem sign_add (x y : ZMod 2) : sign (x + y) = sign x * sign y := by
  revert x y
  decide

/-- Character sums of the signed evaluation coefficients. -/
def total (s : Finset (V →+ ZMod 2)) (c : (V →+ ZMod 2) → ℤ) (x : V) : ℤ :=
  ∑ v ∈ s, c v * sign (v x)

/-- Vectors with odd coefficient in a given set. -/
def odds (s : Finset (V →+ ZMod 2)) (c : (V →+ ZMod 2) → ℤ) :=
  s.filter fun v ↦ ¬2 ∣ c v

theorem restrict_total (s : Finset (V →+ ZMod 2)) (c : (V →+ ZMod 2) → ℤ)
    (x y : V) (b : ZMod 2) :
    2 * total (s.filter fun v ↦ v y = b) c x =
      total s c x + sign b * total s c (x + y) := by
  simp only [total, sum_filter, mul_sum, ← sum_add_distrib, map_add, sign_add]
  refine sum_congr rfl fun v _ ↦ ?_
  have h : ∀ t u : ZMod 2, sign t * sign u = if u = t then 1 else -1 := by decide
  calc
    _ = c v * sign (v x) * (1 + sign b * sign (v y)) := by
      rw [h]
      split <;> ring
    _ = _ := by ring

/-- A nonempty set of odd coefficients whose character sums all
vanish modulo a power of two fills at least that many positions. -/
theorem parity_bound (d : ℕ) (s : Finset (V →+ ZMod 2))
    (c : (V →+ ZMod 2) → ℤ) (ht : ∀ x, (2 : ℤ) ^ d ∣ total s c x)
    (ho : (odds s c).Nonempty) : 2 ^ d ≤ #(odds s c) := by
  classical
  induction d generalizing s with
  | zero => rw [pow_zero]; exact card_pos.mpr ho
  | succ d ih =>
    obtain ⟨v,hv⟩ := ho
    obtain ⟨w, hw, hne⟩ : ∃ w ∈ odds s c, w ≠ v := by
      by_contra! h
      have hd : (2 : ℤ) ∣ ∑ w ∈ s.erase v, c w := by
        refine dvd_sum fun w hw ↦ ?_
        by_contra hc
        exact (mem_erase.mp hw).1 (h w (mem_filter.mpr ⟨(mem_erase.mp hw).2, hc⟩))
      have ht0 : (2 : ℤ) ∣ ∑ w ∈ s, c w := by
        have h0 := dvd_trans (dvd_pow_self (2 : ℤ) (Nat.succ_ne_zero d)) (ht 0)
        simpa [total, sign] using h0
      rw [← add_sum_erase _ _ (mem_filter.mp hv).1] at ht0
      exact (mem_filter.mp hv).2 ((dvd_add_left hd).mp ht0)
    obtain ⟨y,hy⟩ : ∃ y, w y ≠ v y := by
      by_contra! h
      exact hne (AddMonoidHom.ext h)
    let T (b : ZMod 2) := s.filter fun f ↦ f y = b
    have hl (f : V →+ ZMod 2) (hf : f ∈ odds s c) :
        2 ^ d ≤ #(odds (T (f y)) c) := by
      refine ih _ (fun x ↦ ?_) ⟨f, mem_filter.mpr ⟨mem_filter.mpr
        ⟨(mem_filter.mp hf).1, rfl⟩, (mem_filter.mp hf).2⟩⟩
      have h := dvd_add (ht x) (dvd_mul_of_dvd_right (ht (x + y)) (sign (f y)))
      rw [← restrict_total, pow_succ'] at h
      exact (mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp h
    have hdis : Disjoint (odds (T (w y)) c) (odds (T (v y)) c) := by
      refine disjoint_left.mpr fun f hf hg ↦ hy ?_
      exact (mem_filter.mp (mem_filter.mp hf).1).2.symm.trans
        (mem_filter.mp (mem_filter.mp hg).1).2
    have hs (b) : odds (T b) c ⊆ odds s c :=
      fun f hf ↦ mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hf).1).1, (mem_filter.mp hf).2⟩
    rw [pow_succ, Nat.mul_two]
    refine le_trans (Nat.add_le_add (hl _ hw) (hl _ hv)) ?_
    rw [← card_union_of_disjoint hdis]
    exact card_le_card (union_subset (hs _) (hs _))

/-- Include the target at the zero form, using coefficient minus one.
The ratio of the two bit phases gives the modular hypothesis. -/
theorem mask_count (d : ℕ) (s : Finset (V →+ ZMod 2))
    (c : (V →+ ZMod 2) → ℤ) (hz : 0 ∉ s)
    (ht : ∀ x, (2 : ℤ) ^ d ∣ total s c x - 1) :
    2 ^ d - 1 ≤ #(odds s c) := by
  classical
  let c' (v : V →+ ZMod 2) := if v = 0 then (-1 : ℤ) else c v
  have ht' (x : V) : (2 : ℤ) ^ d ∣ total (insert 0 s) c' x := by
    have hc : total s c' x = total s c x := by
      exact sum_congr rfl fun v hv ↦ by
        simp only [c', ite_eq_right (ne_of_mem_of_not_mem hv hz)]
    rw [total, sum_insert hz, ← total, hc, add_comm]
    simpa [sub_eq_add_neg, c', sign] using ht x
  have he : odds (insert 0 s) c' = insert 0 (odds s c) := by
    ext v
    by_cases h : v = 0
    · simp [odds, h, c']
    simp [odds, h, c']
  have h := parity_bound d _ _ ht' (he.symm ▸ insert_nonempty _ _)
  have hn : 0 ∉ odds s c := fun h ↦ hz (mem_filter.mp h).1
  rw [he, card_insert_of_notMem hn] at h
  omega

theorem seven_required (s : Finset (V →+ ZMod 2)) (c : (V →+ ZMod 2) → ℤ)
    (hz : 0 ∉ s) (ht : ∀ x, (8 : ℤ) ∣ total s c x - 1) :
    7 ≤ #(odds s c) :=
  mask_count 3 s c hz ht


end Parity


section Recovery

variable {α : Type*} [Zero α]

/-- At least two records have the indicated value. -/
def repeated (r : ι → α) (a : α) : Prop :=
  ∃ i j, i ≠ j ∧ r i = a ∧ r j = a

/-- Select any repeated nonzero entry, using zero if there is none. -/
def selected (r : ι → α) (v : α) : Prop :=
  (repeated r v ∧ v ≠ 0) ∨ (v = 0 ∧ ∀ z, repeated r z → z = 0)

omit [Zero α] in
theorem two_values (r : ι → α) (a b : α) (u : ι)
    (h : ∀ i, i ≠ u → r i = a ∨ r i = b) {v : α} (hv : repeated r v) :
    v = a ∨ v = b := by
  obtain ⟨i,j,hij,hi,hj⟩ := hv
  by_cases e : i = u
  · subst i
    exact hj ▸ h j (Ne.symm hij)
  exact hi ▸ h i e

/-- During one mask change all unchanged records are either zero or
the full syndrome. Two full records suffice even if many are zero. -/
theorem recover (r : ι → α) (a : α) (u : ι)
    (h : ∀ i, i ≠ u → r i = a ∨ r i = 0) (ha : repeated r a)
    {v : α} (hv : selected r v) : v = a := by
  rcases hv with ⟨hr, hn⟩ | ⟨hz, hall⟩
  · exact (two_values r a 0 u h hr).resolve_right hn
  exact hz.trans (hall a ha).symm

/-- During the removal of masks for a measurement, either phase
representative is correct on the measured eigenspace. Three regular
entries guarantee a repetition between the two allowed values. -/
theorem measured (r : ι → α) (a b : α) (u : ι)
    (h : ∀ i, i ≠ u → r i = a ∨ r i = b)
    (i j k : ι) (hi : i ≠ u) (hj : j ≠ u) (hk : k ≠ u)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {v : α} (hv : selected r v) : v = a ∨ v = b := by
  apply two_values r a b u h
  rcases hv with ⟨hr, _⟩ | ⟨hz, hall⟩
  · exact hr
  have hp : repeated r a ∨ repeated r b := by
    rcases h i hi with ha | hb <;> rcases h j hj with hc | hd
    · exact .inl ⟨i, j, hij, ha, hc⟩
    · rcases h k hk with he | hf
      · exact .inl ⟨i, k, hik, ha, he⟩
      exact .inr ⟨j, k, hjk, hd, hf⟩
    · rcases h k hk with he | hf
      · exact .inl ⟨j, k, hjk, hc, he⟩
      exact .inr ⟨i, k, hik, hb, hf⟩
    exact .inr ⟨i, j, hij, hb, hd⟩
  rcases hp with ha | hb
  · rwa [hz, ← hall a ha]
  rwa [hz, ← hall b hb]

end Recovery


end Reliability.Masked
