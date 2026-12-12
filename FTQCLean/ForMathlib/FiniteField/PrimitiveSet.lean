/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Primitive sets in `[1, N]`

A set of positive integers is *primitive* if no element divides another. Writing
`n = 2^{v₂(n)} · m` with `m` odd, two numbers with the same odd part `m` are comparable under
divisibility, so a primitive `A ⊆ [1, N]` has distinct odd parts and `#A ≤ ⌈N/2⌉`. The set
`(N/2, N]` attains this.

## Main results

* `PrimitiveSet.card_le`: a primitive `A ⊆ [1, N]` has `#A ≤ (N + 1)/2`.
* `PrimitiveSet.Ioc_primitive`, `PrimitiveSet.card_Ioc_half`: `(N/2, N]` is primitive of
  size `(N + 1)/2`.
* `PrimitiveSet.exists_dvd`: any `n + 1` numbers from `[1, 2n]` contain `a ≠ b` with `a ∣ b`.
* `PrimitiveSet.exists_coprime`: any `n + 1` numbers from `[1, 2n]` contain two coprime ones.
-/

open Finset

namespace PrimitiveSet

/-- The odd part `n / 2^{v₂(n)}`. -/
abbrev oddPart (n : ℕ) : ℕ := ordCompl[2] n

theorem oddPart_odd {n : ℕ} (hn : n ≠ 0) : oddPart n % 2 = 1 := by
  have h := Nat.coprime_ordCompl Nat.prime_two hn
  rcases Nat.even_or_odd (oddPart n) with ⟨r, hr⟩ | ⟨r, hr⟩
  · have : 2 ∣ oddPart n := ⟨r, by omega⟩
    have := Nat.Coprime.eq_one_of_dvd h this
    omega
  · omega

theorem dvd_or_dvd_of_oddPart_eq {a b : ℕ} (h : oddPart a = oddPart b) : a ∣ b ∨ b ∣ a := by
  have ha := Nat.ordProj_mul_ordCompl_eq_self a 2
  have hb := Nat.ordProj_mul_ordCompl_eq_self b 2
  unfold oddPart at h
  rcases le_total (a.factorization 2) (b.factorization 2) with hab | hab
  · left
    rw [← ha, ← hb, h]
    exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 hab) _
  · right
    rw [← ha, ← hb, h]
    exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 hab) _

/-- **Primitive sets in `[1, N]`**: if no element of `A ⊆ [1, N]` divides another, then
`#A ≤ ⌈N/2⌉`. -/
theorem card_le {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 N)
    (hprim : ∀ a ∈ A, ∀ b ∈ A, a ∣ b → a = b) : #A ≤ (N + 1) / 2 := by
  have hinj : Set.InjOn oddPart ↑A := by
    intro a ha b hb h
    rcases dvd_or_dvd_of_oddPart_eq h with h' | h'
    · exact hprim a ha b hb h'
    · exact (hprim b hb a ha h').symm
  have hmaps : Set.MapsTo oddPart ↑A ↑((range ((N + 1) / 2)).image fun k => 2 * k + 1) := by
    intro a ha
    have ha' := mem_Icc.1 (hA ha)
    have hodd : oddPart a % 2 = 1 := oddPart_odd (by omega)
    have hle : oddPart a ≤ a := Nat.ordCompl_le a 2
    simp only [coe_image, coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨oddPart a / 2, by omega, by omega⟩
  calc #A ≤ #((range ((N + 1) / 2)).image fun k => 2 * k + 1) :=
        card_le_card_of_injOn _ hmaps hinj
    _ ≤ #(range ((N + 1) / 2)) := card_image_le
    _ = (N + 1) / 2 := card_range _

/-- The bound is attained by `(N/2, N]`. -/
theorem Ioc_primitive (N : ℕ) : ∀ a ∈ Ioc (N / 2) N, ∀ b ∈ Ioc (N / 2) N, a ∣ b → a = b := by
  intro a ha b hb ⟨c, hc⟩
  simp only [mem_Ioc] at ha hb
  rcases c with _ | _ | c
  · omega
  · simpa using hc.symm
  · have : a * 2 ≤ a * (c + 1 + 1) := Nat.mul_le_mul_left a (by omega)
    omega

theorem card_Ioc_half (N : ℕ) : #(Ioc (N / 2) N) = (N + 1) / 2 := by
  rw [Nat.card_Ioc]
  omega

/-- **Erdős**: any `n + 1` numbers from `[1, 2n]` contain two distinct ones, one dividing
the other. -/
theorem exists_dvd {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 (2 * n)) (hcard : n + 1 ≤ #A) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a ∣ b := by
  by_contra h
  push Not at h
  have := card_le hA fun a ha b hb hab => by
    by_contra hne
    exact h a ha b hb hne hab
  omega

/-- Any `n + 1` numbers from `[1, 2n]` contain two consecutive, hence coprime, ones. -/
theorem exists_coprime {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 (2 * n)) (hcard : n + 1 ≤ #A) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ Nat.Coprime a b := by
  have hmaps : Set.MapsTo (fun a => (a + 1) / 2) ↑A ↑(Icc 1 n) := by
    intro a ha
    have := mem_Icc.1 (hA ha)
    simp only [coe_Icc, Set.mem_Icc]
    omega
  have hlt : #(Icc 1 n) < #A := by simp; omega
  obtain ⟨a, ha, b, hb, hne, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  refine ⟨a, ha, b, hb, hne, ?_⟩
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have : b = a + 1 := by omega
    rw [this]
    exact Nat.coprime_self_add_right.2 (Nat.coprime_one_right a)
  · have : a = b + 1 := by omega
    rw [this]
    exact (Nat.coprime_self_add_right.2 (Nat.coprime_one_right b)).symm

end PrimitiveSet
