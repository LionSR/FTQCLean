/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Max

/-!
# Shannon's perfect secrecy: the one-time pad and the key-length bound

A (deterministic) cipher is a map `enc : K → M → C`, used with a key distribution `p` on `K`.
It is *correct* if each `enc k` is injective, and *perfectly secret* if the distribution of
the ciphertext `enc k m` does not depend on the message `m`
(`PerfectSecrecy.IsPerfect`). Equivalently, the ciphertext is independent of any message
distribution.

* `PerfectSecrecy.otp_isPerfect`: the one-time pad `enc k m = m + k` over a finite additive
  group, with a uniform key, is perfectly secret.
* `PerfectSecrecy.card_le` (**Shannon 1949**): a correct, perfectly secret cipher needs at least
  as many keys of positive probability as messages, `|M| ≤ |{k : p k > 0}|`.
* `PerfectSecrecy.exists_key_prob_le`: hence some key of positive probability has probability
  at most `1/|M|`; for uniform keys this says `|K| ≥ |M|`.

## References

* C. E. Shannon, *Communication theory of secrecy systems*, Bell Syst. Tech. J. 28 (1949).
* J. Katz and Y. Lindell, *Introduction to Modern Cryptography* (3rd ed., 2020), Ch. 2.
-/

open Finset

namespace PerfectSecrecy

variable {K M C : Type*} [Fintype K] [DecidableEq C]

/-- The probability that encrypting `m` gives `c`. -/
def prob (enc : K → M → C) (p : K → ℝ) (m : M) (c : C) : ℝ :=
  ∑ k ∈ univ.filter (fun k => enc k m = c), p k

/-- Perfect secrecy: the ciphertext distribution does not depend on the message. -/
def IsPerfect (enc : K → M → C) (p : K → ℝ) : Prop :=
  ∀ m m' c, prob enc p m c = prob enc p m' c

/-- **The one-time pad is perfectly secret.** -/
theorem otp_isPerfect {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] :
    IsPerfect (fun k m : G => m + k) (fun _ => 1 / Fintype.card G) := by
  intro m m' c
  have h : ∀ m : G, (univ.filter fun k : G => m + k = c) = {c - m} := by
    intro m; ext k; simp [eq_sub_iff_add_eq, add_comm]
  simp [prob, h]

/-- **Shannon's key-length bound**: a correct, perfectly secret cipher has at least `|M|` keys of
positive probability. -/
theorem card_le [Fintype M] [Nonempty M] {enc : K → M → C} {p : K → ℝ}
    (hp0 : ∀ k, 0 ≤ p k) (hp : ∑ k, p k = 1) (hinj : ∀ k, Function.Injective (enc k))
    (hperf : IsPerfect enc p) :
    Fintype.card M ≤ #(univ.filter fun k => 0 < p k) := by
  classical
  obtain ⟨m₀⟩ := ‹Nonempty M›
  -- some key of positive probability exists; let `c₀` be its encryption of `m₀`
  obtain ⟨k₀, hk₀⟩ : ∃ k, 0 < p k := by
    by_contra h; push Not at h
    have : ∑ k, p k = 0 := sum_eq_zero fun k _ => le_antisymm (h k) (hp0 k)
    linarith
  set c₀ := enc k₀ m₀
  have hpos : ∀ m, 0 < prob enc p m c₀ := by
    intro m
    rw [hperf m m₀]
    exact lt_of_lt_of_le hk₀ (single_le_sum (fun k _ => hp0 k) (by simp [c₀]))
  -- for each message pick a positive-probability key sending it to `c₀`
  have hex : ∀ m, ∃ k, 0 < p k ∧ enc k m = c₀ := by
    intro m
    by_contra h; push Not at h
    have : prob enc p m c₀ = 0 := sum_eq_zero fun k hk => by
      have hk' := (mem_filter.mp hk).2
      exact le_antisymm (not_lt.mp fun hlt => (h k hlt) hk') (hp0 k)
    linarith [hpos m]
  choose κ hκpos hκ using hex
  have hκinj : Function.Injective κ := by
    intro m m' h
    apply hinj (κ m)
    rw [hκ m, h, hκ m']
  calc Fintype.card M = #(univ.image κ) := by
        rw [card_image_of_injective _ hκinj, card_univ]
    _ ≤ _ := card_le_card fun k hk => by
        obtain ⟨m, -, rfl⟩ := mem_image.mp hk
        simp [hκpos m]

/-- Some key of positive probability has probability at most `1/|M|`. -/
theorem exists_key_prob_le [Fintype M] [Nonempty M] {enc : K → M → C} {p : K → ℝ}
    (hp0 : ∀ k, 0 ≤ p k) (hp : ∑ k, p k = 1) (hinj : ∀ k, Function.Injective (enc k))
    (hperf : IsPerfect enc p) :
    ∃ k, 0 < p k ∧ p k ≤ 1 / Fintype.card M := by
  classical
  set T := univ.filter fun k => 0 < p k
  have hcard := card_le hp0 hp hinj hperf
  have hM : 0 < Fintype.card M := Fintype.card_pos
  have hT : T.Nonempty := card_pos.mp (lt_of_lt_of_le hM hcard)
  obtain ⟨k, hkT, hmin⟩ := exists_min_image T p hT
  refine ⟨k, (mem_filter.mp hkT).2, ?_⟩
  have hsumT : ∑ j ∈ T, p j = 1 := by
    rw [← hp, sum_filter_of_ne]
    intro j _ hj
    exact lt_of_le_of_ne (hp0 j) (Ne.symm hj)
  have h1 : (#T : ℝ) * p k ≤ 1 := by
    rw [← hsumT, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum hmin
  have h2 : (Fintype.card M : ℝ) ≤ #T := by exact_mod_cast hcard
  rw [le_div_iff₀ (by exact_mod_cast hM)]
  nlinarith [(mem_filter.mp hkT).2]

end PerfectSecrecy
