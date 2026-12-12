/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-!
# Menon's identity and Pillai's gcd-sum

* `gcd_eq_sum_totient`: `gcd(a, n) = ∑_{d ∣ gcd(a, n)} φ(d)`;
* `pillai`: **Pillai's arithmetical function**: `∑_{0 ≤ k < n} gcd(n, k) = ∑_{d ∣ n} d φ(n/d)`;
* `card_ker_unitsMap`: for `d ∣ n`, exactly `φ(n)/φ(d)` units mod `n` are `≡ 1 (mod d)`;
* `menon`: **Menon's identity** (1965): `∑_{a ∈ (ℤ/n)ˣ} gcd(a - 1, n) = φ(n) τ(n)`.

## References
* P. K. Menon, *On the sum ∑(a − 1, n) [(a, n) = 1]*, J. Indian Math. Soc. 29 (1965).
* S. S. Pillai, *On an arithmetic function*, J. Annamalai Univ. 2 (1933).
-/

open Finset

namespace Menon

theorem gcd_eq_sum_totient {a n : ℕ} (hn : n ≠ 0) :
    a.gcd n = ∑ d ∈ n.divisors.filter (· ∣ a), d.totient := by
  conv_lhs => rw [← Nat.sum_totient (a.gcd n)]
  refine sum_congr ?_ fun _ _ => rfl
  ext d
  simp only [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
  have : a.gcd n ≠ 0 := Nat.gcd_ne_zero_right hn
  tauto

/-- **Pillai's gcd-sum**: `∑_{0 ≤ k < n} gcd(n, k) = ∑_{d ∣ n} d φ(n/d)`. -/
theorem pillai (n : ℕ) : ∑ k ∈ range n, n.gcd k = ∑ d ∈ n.divisors, d * (n / d).totient := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  rw [← sum_fiberwise_of_maps_to (g := fun k => n.gcd k) (t := n.divisors)
    (fun k _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hn.ne'⟩)]
  refine sum_congr rfl fun d hd => ?_
  rw [Nat.totient_div_of_dvd (Nat.dvd_of_mem_divisors hd), sum_congr rfl
    (g := fun _ => d) (fun k hk => (mem_filter.mp hk).2), sum_const, smul_eq_mul, mul_comm]

variable {n : ℕ} [NeZero n]

/-- `u ≡ 1 (mod d)` read off from `((u : ZMod n) - 1).val`. -/
theorem dvd_val_sub_one_iff {d : ℕ} (hd : d ∣ n) (u : (ZMod n)ˣ) :
    d ∣ ((u : ZMod n) - 1).val ↔ ZMod.unitsMap hd u = 1 := by
  rw [Units.ext_iff, ZMod.unitsMap_val, Units.val_one, ← sub_eq_zero,
    ← ZMod.natCast_eq_zero_iff]
  have : ((((u : ZMod n) - 1).val : ℕ) : ZMod d) = ((((u : ZMod n) - 1) : ZMod n).cast) := by
    rw [ZMod.cast_eq_val]
  rw [this, ZMod.cast_sub hd, ZMod.cast_one hd]

/-- For `d ∣ n`, the units mod `n` that are `≡ 1 (mod d)` number `φ(n)/φ(d)`. -/
theorem card_ker_unitsMap {d : ℕ} (hd : d ∣ n) :
    #(univ.filter fun u : (ZMod n)ˣ => ZMod.unitsMap hd u = 1) * d.totient = n.totient := by
  have : NeZero d := ⟨fun h => NeZero.ne n (Nat.eq_zero_of_zero_dvd (h ▸ hd))⟩
  have h := Subgroup.card_ker_mul_card_of_surjective (ZMod.unitsMap_surjective (m := n) hd)
  rw [Nat.card_eq_fintype_card (α := (ZMod d)ˣ), ZMod.card_units_eq_totient,
    Nat.card_eq_fintype_card (α := (ZMod n)ˣ), ZMod.card_units_eq_totient] at h
  rw [← h]
  congr 1
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun u => by simp [MonoidHom.mem_ker])

/-- **Menon's identity**: `∑_{a ∈ (ℤ/n)ˣ} gcd(a - 1, n) = φ(n) τ(n)`. -/
theorem menon :
    ∑ u : (ZMod n)ˣ, (((u : ZMod n) - 1).val).gcd n = n.totient * #n.divisors := by
  have hn : n ≠ 0 := NeZero.ne n
  simp only [gcd_eq_sum_totient hn, sum_filter]
  rw [sum_comm]
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun d hd => ?_
  have hdn := Nat.dvd_of_mem_divisors hd
  rw [← sum_filter, sum_const, smul_eq_mul, ← card_ker_unitsMap hdn]
  congr 2
  ext u
  simp [dvd_val_sub_one_iff hdn]

end Menon
