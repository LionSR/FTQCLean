/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Cyclic.Steane

/-!
# Quantum Hamming codes

For every `m ≥ 3` the binary cyclic Hamming code of length `n = 2^m - 1` contains its dual, and
its CSS code is a `[[2^m - 1, 2^m - 1 - 2m, ≥ 3]]` qubit code
(`CyclicCode.QuantumHamming.exists_quantumHamming`); `m = 3` is the Steane code.

**Zeros.** For a primitive `n`-th root of unity `α ∈ 𝔽_{2^m}`
(`CyclicCode.QuantumHamming.exists_primitive`), the narrow-sense BCH generator of designed
distance `3` splits as `∏_{a < m} (X - α^{2^a})` (`CyclicCode.QuantumHamming.map_bchGen`), so the
Hamming code has dimension `n - m` and minimum weight at least `3`.

**No opposite zeros.** For `a, b < m` with `m ≥ 3`, `2^a + 2^b` is never a multiple of `2^m - 1`
(`CyclicCode.QuantumHamming.not_dvd_two_pow_add`): it is at most `2^m`, and `2^m - 1` is odd with
more than two binary digits.

## References

* A. M. Steane, *Simple quantum error-correcting codes*, Phys. Rev. A 54 (1996).
* D. Gottesman, *Class of quantum error-correcting codes saturating the quantum Hamming bound*,
  Phys. Rev. A 54 (1996).
-/

open Polynomial Finset Module

namespace CyclicCode.QuantumHamming

theorem two_pow_eq_two_mul {c : ℕ} (hc : 1 ≤ c) : 2 ^ c = 2 * 2 ^ (c - 1) := by
  rw [← pow_succ']
  congr 1
  omega

/-- For `a, b < m` with `m ≥ 3`, `2^m - 1` does not divide `2^a + 2^b`. -/
theorem not_dvd_two_pow_add {m a b : ℕ} (hm : 3 ≤ m) (ha : a < m) (hb : b < m) :
    ¬ (2 ^ m - 1) ∣ 2 ^ a + 2 ^ b := by
  rintro ⟨k, hk⟩
  have hA : 2 ^ a ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hB : 2 ^ b ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hM : 2 ^ m = 2 * 2 ^ (m - 1) := two_pow_eq_two_mul (by omega)
  have hM1 : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
    rw [two_pow_eq_two_mul (by omega : 1 ≤ m - 1), Nat.sub_sub]
  have h4 : 2 ≤ 2 ^ (m - 2) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (m - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hapos : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hbpos : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hk1 : k = 1 := by
    rcases k with _ | _ | k
    · omega
    · rfl
    · exfalso
      have : (2 ^ m - 1) * (k + 1 + 1) ≥ (2 ^ m - 1) * 2 := Nat.mul_le_mul_left _ (by omega)
      omega
  subst hk1
  rcases Nat.eq_zero_or_pos a with rfl | ha0 <;> rcases Nat.eq_zero_or_pos b with rfl | hb0
  · rw [pow_zero] at hk
    omega
  · rw [pow_zero, two_pow_eq_two_mul hb0] at hk
    rcases Nat.eq_zero_or_pos (b - 1) with hb1 | hb1
    · rw [hb1, pow_zero] at hk
      omega
    · rw [two_pow_eq_two_mul hb1] at hk
      omega
  · rw [pow_zero, two_pow_eq_two_mul ha0] at hk
    rcases Nat.eq_zero_or_pos (a - 1) with ha1 | ha1
    · rw [ha1, pow_zero] at hk
      omega
    · rw [two_pow_eq_two_mul ha1] at hk
      omega
  · rw [two_pow_eq_two_mul ha0, two_pow_eq_two_mul hb0] at hk
    omega

variable (m : ℕ)

/-- `𝔽_{2^m}` has a primitive `(2^m - 1)`-th root of unity. -/
theorem exists_primitive (hm : m ≠ 0) : ∃ α : GaloisField 2 m, IsPrimitiveRoot α (2 ^ m - 1) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField 2 m)ˣ)
  have h1 := orderOf_eq_card_of_forall_mem_zpowers hg
  have h2 : Nat.card (GaloisField 2 m)ˣ = 2 ^ m - 1 := by
    rw [Nat.card_units, GaloisField.card 2 m hm]
  refine ⟨g, ?_⟩
  have := IsPrimitiveRoot.orderOf (g : GaloisField 2 m)
  rwa [orderOf_units, h1, h2] at this

/-- The exponents `2^a`, `a < m`, of the zeros of the Hamming code. -/
def S : Finset ℕ := (range m).image (2 ^ ·)

theorem card_S : #(S m) = m := by
  rw [S, card_image_of_injective _ (Nat.pow_right_injective (le_refl 2)), card_range]

theorem lt_of_mem_S (hm : 2 ≤ m) {j : ℕ} (hj : j ∈ S m) : j < 2 ^ m - 1 := by
  simp only [S, mem_image, mem_range] at hj
  obtain ⟨a, ha, rfl⟩ := hj
  have h1 : 2 ^ a ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := two_pow_eq_two_mul (by omega)
  have h3 : 2 ^ (m - 1) ≥ 2 := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

variable {m} {α : GaloisField 2 m}

/-- The narrow-sense BCH generator of designed distance `3` splits as `∏_{a < m} (X - α^{2^a})`. -/
theorem map_bchGen (hm : 2 ≤ m) (hα : IsPrimitiveRoot α (2 ^ m - 1)) :
    (bchGen F2 α 1 3).map (algebraMap F2 (GaloisField 2 m)) = ∏ j ∈ S m, (X - C (α ^ j)) := by
  have hmon : (bchGen F2 α 1 3).Monic := bchGen_monic α 1 3
  have hdeg : (∏ j ∈ S m, (X - C (α ^ j))).natDegree = m := by
    rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _,
      Finset.sum_congr rfl fun j _ => natDegree_X_sub_C (α ^ j)]
    simp [card_S]
  refine (eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ fun j _ =>
    monic_X_sub_C _) (hmon.map _) ?_ ?_)
  · refine Finset.prod_dvd_of_coprime (fun i hi j hj hij => ?_) fun j hj => ?_
    · refine isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 fun h' => hij ?_).isUnit
      exact hα.pow_inj (lt_of_mem_S m hm hi) (lt_of_mem_S m hm hj) h'
    · rw [dvd_iff_isRoot, IsRoot, eval_map_algebraMap]
      have hmin : minpoly F2 α ∣ bchGen F2 α 1 3 := by
        have := aeval_bchGen (K := F2) α 1 3 (j := 0) (by norm_num)
        exact minpoly.dvd F2 _ (by simpa using this)
      obtain ⟨q, hq⟩ := hmin
      rw [hq, map_mul]
      simp only [S, mem_image, mem_range] at hj
      obtain ⟨a, -, rfl⟩ := hj
      have h1 := minpoly.aeval F2 (α ^ (2 ^ a * 1))
      rw [minpoly_two_pow_mul, pow_one, mul_one] at h1
      rw [h1, zero_mul]
  · rw [hdeg, natDegree_map]
    have := natDegree_bchGen_two_le (L := GaloisField 2 m) α 1
    rwa [one_mul, GaloisField.finrank 2 (by omega : m ≠ 0)] at this

/-- **Quantum Hamming codes.** For every `m ≥ 3` there is a qubit stabilizer code on
`n = 2^m - 1` qubits with `n - 2m` logical qubits and distance at least `3`. -/
theorem exists_quantumHamming (hm : 3 ≤ m) :
    ∃ (n : ℕ) (_ : NeZero n) (Q : QuditStabCode 2 (ZMod n)),
      n = 2 ^ m - 1 ∧ Q.numLogical = n - 2 * m ∧ 3 ≤ Q.distance := by
  have h8 : 8 ≤ 2 ^ m := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have : NeZero (2 ^ m - 1) := ⟨by omega⟩
  obtain ⟨α, hα⟩ := exists_primitive m (by omega)
  set g := bchGen F2 α 1 3
  obtain ⟨h, hgh⟩ := bchGen_dvd (K := F2) hα 1 3
  have hdual : (gen (2 ^ m - 1) g).dual ≤ gen (2 ^ m - 1) g := by
    refine dual_le_of_roots hα hgh.symm (bchGen_monic α 1 3) (S m)
      (fun j hj => lt_of_mem_S m (by omega) hj) (map_bchGen (by omega) hα) ?_
    intro i hi j hj
    simp only [S, mem_image, mem_range] at hi hj
    obtain ⟨a, ha, rfl⟩ := hi
    obtain ⟨b, hb, rfl⟩ := hj
    exact not_dvd_two_pow_add hm ha hb
  have hdegg : g.natDegree = m := by
    rw [← natDegree_map (algebraMap F2 (GaloisField 2 m)), map_bchGen (by omega) hα,
      natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _,
      Finset.sum_congr rfl fun j _ => natDegree_X_sub_C (α ^ j)]
    simp [card_S]
  have hdim : finrank F2 (gen (2 ^ m - 1) g) = 2 ^ m - 1 - m := by
    rw [finrank_gen (bchGen_monic α 1 3) (bchGen_dvd hα 1 3), hdegg]
  obtain ⟨hQ1, hQ2⟩ := quantum_params (p := 2) hdual (d := 3) (hamming_params hα).2
  refine ⟨2 ^ m - 1, inferInstance, _, rfl, ?_, hQ2⟩
  rw [hdim] at hQ1
  have hm2 : 2 * m ≤ 2 ^ m - 1 := by
    have : 2 * m + 1 ≤ 2 ^ m := by
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ k hk ih => rw [pow_succ]; omega
    omega
  omega

end CyclicCode.QuantumHamming
