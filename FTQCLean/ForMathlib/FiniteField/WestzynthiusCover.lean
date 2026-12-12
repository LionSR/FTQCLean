/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Covering systems and long runs of composites

The combinatorial half of Westzynthius' theorem on large prime gaps:

* `Westzynthius.exists_greedy`: choosing one residue class modulo each `p ∈ Ps` greedily removes
  all but a `∏ (1 - 1/p)` fraction of any finite set (pigeonhole on the fibres of `t ↦ t % p`);
* `Westzynthius.exists_one_each`: if `#T ≤ #Ps`, every element of `T` can be covered by its own
  modulus;
* `Westzynthius.exists_shift`: a covering of `[1, Y]` by one class modulo each prime `p ≤ x`
  gives, by the Chinese remainder theorem, `m ∈ [x#, 2·x#)` with `m + 1, …, m + Y` composite;
* `Westzynthius.exists_gap`: such a run gives consecutive primes `p_k ≤ m < m + Y < p_{k+1}`.
-/

open Finset
open Nat (nth)

namespace Westzynthius

/-- **Greedy sieving**: one residue class `a p` per modulus `p ∈ Ps` removes all but a
`∏ (1 - 1/p)` fraction of any finite set `T`. -/
theorem exists_greedy (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, 0 < p) (T : Finset ℕ) :
    ∃ a : ℕ → ℕ, (#{t ∈ T | ∀ p ∈ Ps, t % p ≠ a p} : ℝ) ≤
      #T * ∏ p ∈ Ps, (1 - 1 / (p : ℝ)) := by
  classical
  induction Ps using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert p Ps hp ih =>
    obtain ⟨a, ha⟩ := ih fun q hq => hPs q (mem_insert_of_mem hq)
    set T' := {t ∈ T | ∀ q ∈ Ps, t % q ≠ a q} with hT'
    have hp0 : 0 < p := hPs p (mem_insert_self _ _)
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
    obtain ⟨r, hr⟩ : ∃ r, (#T' : ℝ) / p ≤ #{t ∈ T' | t % p = r} := by
      by_contra hcon
      push Not at hcon
      have hsum : ∑ r ∈ range p, (#{t ∈ T' | t % p = r} : ℝ) = #T' := by
        have := card_eq_sum_card_fiberwise (f := fun t => t % p) (t := range p) (s := T')
          (fun t _ => mem_range.2 (Nat.mod_lt _ hp0))
        exact_mod_cast this.symm
      have hlt : ∑ r ∈ range p, (#{t ∈ T' | t % p = r} : ℝ) <
          ∑ _r ∈ range p, (#T' : ℝ) / p :=
        sum_lt_sum_of_nonempty ⟨0, mem_range.2 hp0⟩ fun r _ => hcon r
      rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hpR.ne'] at hlt
      linarith
    refine ⟨Function.update a p r, ?_⟩
    have hsub : {t ∈ T | ∀ q ∈ insert p Ps, t % q ≠ Function.update a p r q} =
        T' \ {t ∈ T' | t % p = r} := by
      ext t
      simp only [mem_filter, mem_sdiff, mem_insert, hT']
      constructor
      · rintro ⟨htT, h⟩
        have h1 := h p (Or.inl rfl)
        rw [Function.update_self] at h1
        refine ⟨⟨htT, fun q hq => ?_⟩, fun h2 => h1 h2.2⟩
        have hqp : q ≠ p := fun e => hp (e ▸ hq)
        have := h q (Or.inr hq)
        rwa [Function.update_of_ne hqp] at this
      · rintro ⟨⟨htT, h⟩, h2⟩
        refine ⟨htT, fun q hq => ?_⟩
        rcases hq with rfl | hq
        · rw [Function.update_self]; exact fun e => h2 ⟨⟨htT, h⟩, e⟩
        · have hqp : q ≠ p := fun e => hp (e ▸ hq)
          rw [Function.update_of_ne hqp]; exact h q hq
    rw [hsub, card_sdiff_of_subset (filter_subset _ _), Nat.cast_sub (card_le_card
      (filter_subset _ _)), prod_insert hp]
    have h1 : (#T' : ℝ) - #{t ∈ T' | t % p = r} ≤ #T' * (1 - 1 / p) := by
      rw [mul_sub, mul_one, mul_one_div]; linarith
    have h2 : (0 : ℝ) ≤ 1 - 1 / p := by
      rw [sub_nonneg, div_le_one hpR]; exact_mod_cast hp0
    calc (#T' : ℝ) - #{t ∈ T' | t % p = r} ≤ #T' * (1 - 1 / p) := h1
      _ ≤ (#T * ∏ q ∈ Ps, (1 - 1 / (q : ℝ))) * (1 - 1 / p) :=
          mul_le_mul_of_nonneg_right ha h2
      _ = #T * ((1 - 1 / (p : ℝ)) * ∏ q ∈ Ps, (1 - 1 / (q : ℝ))) := by ring

/-- **One modulus per element**: if `#T ≤ #Ps`, each `t ∈ T` can be given its own modulus. -/
theorem exists_one_each (Ps T : Finset ℕ) (h : #T ≤ #Ps) :
    ∃ a : ℕ → ℕ, ∀ t ∈ T, ∃ p ∈ Ps, t % p = a p := by
  classical
  suffices H : ∀ T : Finset ℕ, #T ≤ #Ps → ∃ a : ℕ → ℕ, ∃ U ⊆ Ps, #U ≤ #T ∧
      ∀ t ∈ T, ∃ p ∈ U, t % p = a p by
    obtain ⟨a, U, hU, -, ha⟩ := H T h
    exact ⟨a, fun t ht => by obtain ⟨p, hp, e⟩ := ha t ht; exact ⟨p, hU hp, e⟩⟩
  intro T
  induction T using Finset.induction_on with
  | empty => intro _; exact ⟨fun _ => 0, ∅, empty_subset _, by simp, by simp⟩
  | insert t T₀ ht ih =>
    intro hc
    rw [card_insert_of_notMem ht] at hc
    obtain ⟨a, U, hU, hUc, ha⟩ := ih (by omega)
    obtain ⟨p, hpPs, hpU⟩ := exists_mem_notMem_of_card_lt_card (by omega : #U < #Ps)
    refine ⟨Function.update a p (t % p), insert p U, insert_subset hpPs hU, ?_, ?_⟩
    · rw [card_insert_of_notMem hpU, card_insert_of_notMem ht]; omega
    · intro t' ht'
      rcases mem_insert.1 ht' with rfl | ht'
      · exact ⟨p, mem_insert_self _ _, by rw [Function.update_self]⟩
      · obtain ⟨q, hq, e⟩ := ha t' ht'
        have hqp : q ≠ p := fun e' => hpU (e' ▸ hq)
        exact ⟨q, mem_insert_of_mem hq, by rw [Function.update_of_ne hqp]; exact e⟩

lemma primesLE_eq (x : ℕ) : Nat.primesLE x = {p ∈ range (x + 1) | p.Prime} := rfl

/-- **Chinese remainder step**: a covering of `[1, Y]` by one class modulo each prime `≤ x`
yields `m ∈ [x#, 2·x#)` such that `m + 1, …, m + Y` are all composite. -/
theorem exists_shift (x Y : ℕ) (a : ℕ → ℕ)
    (hcov : ∀ n ∈ Icc 1 Y, ∃ p ∈ Nat.primesLE x, n % p = a p % p) :
    ∃ m, primorial x ≤ m ∧ m < 2 * primorial x ∧ ∀ n ∈ Icc 1 Y, ¬(m + n).Prime := by
  have hs : ∀ p ∈ Nat.primesLE x, id p ≠ 0 := fun p hp => (Nat.mem_primesLE.1 hp).2.ne_zero
  have pp : Set.Pairwise (Nat.primesLE x : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (Nat.mem_primesLE.1 hp).2 (Nat.mem_primesLE.1 hq).2).2 hpq
  set k := Nat.chineseRemainderOfFinset (fun p => p - a p % p) id (Nat.primesLE x) hs pp
  have hk := k.2
  have hklt : (k : ℕ) < primorial x :=
    Nat.chineseRemainderOfFinset_lt_prod (fun p => p - a p % p) id hs pp
  refine ⟨k + primorial x, by omega, by omega, fun n hn => ?_⟩
  obtain ⟨p, hp, e⟩ := hcov n hn
  have hpp := (Nat.mem_primesLE.1 hp).2
  have hpdvd : p ∣ primorial x := dvd_prod_of_mem _ (by rw [← primesLE_eq]; exact hp)
  have h1 : (k : ℕ) ≡ p - a p % p [MOD p] := hk p hp
  have h2 : n ≡ a p % p [MOD p] := by
    unfold Nat.ModEq; rw [Nat.mod_mod]; exact e
  have h3 : primorial x ≡ 0 [MOD p] := (Nat.modEq_zero_iff_dvd).2 hpdvd
  have h4 : (k : ℕ) + primorial x + n ≡ p - a p % p + 0 + a p % p [MOD p] := (h1.add h3).add h2
  have hlt : a p % p < p := Nat.mod_lt _ hpp.pos
  rw [add_zero, Nat.sub_add_cancel hlt.le] at h4
  have hdvd : p ∣ (k : ℕ) + primorial x + n := (Nat.modEq_zero_iff_dvd).1
    (h4.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl))
  intro hprime
  have := (Nat.prime_dvd_prime_iff_eq hpp hprime).1 hdvd
  have hle : p ≤ primorial x := Nat.le_of_dvd (primorial_pos x) hpdvd
  have : 1 ≤ n := (mem_Icc.1 hn).1
  omega

/-- A run of composites `m + 1, …, m + Y` after `m ≥ 2` gives consecutive primes
`p_k ≤ m < m + Y < p_{k+1}`. -/
theorem exists_gap {m Y : ℕ} (hm : 2 ≤ m) (h : ∀ n ∈ Icc 1 Y, ¬(m + n).Prime) :
    ∃ k, nth Nat.Prime k ≤ m ∧ m + Y < nth Nat.Prime (k + 1) := by
  set q := Nat.findGreatest Nat.Prime m with hq
  have hqp : q.Prime := Nat.findGreatest_spec (P := Nat.Prime) hm Nat.prime_two
  have hqm : q ≤ m := Nat.findGreatest_le m
  refine ⟨Nat.count Nat.Prime q, by rw [Nat.nth_count hqp]; exact hqm, ?_⟩
  set r := nth Nat.Prime (Nat.count Nat.Prime q + 1)
  have hr : r.Prime := Nat.prime_nth_prime _
  have hqr : q < r := by
    have := Nat.nth_strictMono Nat.infinite_setOfPred_prime
      (Nat.lt_succ_self (Nat.count Nat.Prime q))
    rwa [Nat.nth_count hqp] at this
  by_contra hcon
  push Not at hcon
  by_cases hrm : r ≤ m
  · exact Nat.findGreatest_is_greatest (P := Nat.Prime) (by rw [← hq]; exact hqr) hrm hr
  · have : r - m ∈ Icc 1 Y := mem_Icc.2 ⟨by omega, by omega⟩
    exact h _ this (by rwa [Nat.add_sub_cancel' (by omega)])

end Westzynthius
