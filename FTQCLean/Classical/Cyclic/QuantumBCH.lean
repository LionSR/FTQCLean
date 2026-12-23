/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Cyclic.QuantumHamming

/-!
# Quantum BCH codes

Let `n = 2^m - 1`, `h = ⌈m / 2⌉` and let `α` be a primitive element of `𝔽_{2^m}`. The binary
narrow-sense BCH code of designed distance `δ` has generator `g = lcm_{1 ≤ x < δ} m_{α^x}`. Its
zeros are the `α^r` with `r` in the union `S` of the cyclotomic cosets `{x 2^a}`, `1 ≤ x < δ`
(`QuantumBCH.map_bchGen`). We prove this by noting that `∏_{r ∈ S} (X - α^r)` is fixed by the
Frobenius, since `2 S = S`, so it has coefficients in `𝔽₂` and is divisible by `g`.

If `δ ≤ 2^h - 1`, no two elements of `S` sum to zero modulo `n` (`QuantumBCH.add_ne_zero`):
if `x 2^a + y 2^b ≡ 0` then after multiplying by a power of `2` we get `x 2^k + y ≡ 0` with
`k ≤ ⌊m / 2⌋`, but then `0 < x 2^k + y < 2^m - 1` (`QuantumBCH.add_lt`). Hence the BCH code
contains its dual (Steane; Aly, Klappenecker and Sarvepalli), and the CSS construction gives

`[[2^m - 1, ≥ 2^m - 1 - 2 m t, ≥ 2t + 1]]` for `2t + 1 ≤ 2^{⌈m/2⌉} - 1`

(`QuantumBCH.exists_quantumBCH`). For `m = 3` this is the Steane code; for `m = 7, t = 7` it is
a `[[127, ≥ 29, ≥ 15]]` code.

## References

* A. M. Steane, *Enlargement of Calderbank–Shor–Steane quantum codes*, IEEE Trans. Inf. Theory
  45 (1999).
* S. A. Aly, A. Klappenecker and P. K. Sarvepalli, *On quantum and classical BCH codes*, IEEE
  Trans. Inf. Theory 53 (2007), Theorem 2.
-/

open Polynomial Finset Module

namespace CyclicCode.QuantumBCH

/-! ### Arithmetic of cyclotomic cosets -/

/-- If `x, y ≤ 2^h - 2` with `h = ⌈m/2⌉` and `k ≤ ⌊m/2⌋`, then `x 2^k + y < 2^m - 1`. -/
theorem add_lt {m : ℕ} (hm : 2 ≤ m) {x y k : ℕ} (hx : x + 2 ≤ 2 ^ ((m + 1) / 2))
    (hy : y + 2 ≤ 2 ^ ((m + 1) / 2)) (hk : k + (m + 1) / 2 ≤ m) : x * 2 ^ k + y < 2 ^ m - 1 := by
  set h := (m + 1) / 2 with hh
  have hxk : x * 2 ^ k + 2 * 2 ^ k ≤ 2 ^ (h + k) := by
    rw [pow_add, ← add_mul]
    exact Nat.mul_le_mul_right _ hx
  have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hm1 : 2 ^ m = 2 * 2 ^ (m - 1) := QuantumHamming.two_pow_eq_two_mul (by omega)
  rcases Nat.lt_or_ge (h + k) m with hlt | hge
  · have h1 : 2 ^ (h + k) ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ h ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have he : h + k = m := by omega
    have h2 : 2 ^ h ≤ 2 * 2 ^ k := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [he] at hxk
    omega

variable {m : ℕ}

/-- `2^m = 1` modulo `2^m - 1`. -/
theorem two_pow_eq_one : (2 : ZMod (2 ^ m - 1)) ^ m = 1 := by
  have h : ((2 ^ m - 1 + 1 : ℕ) : ZMod (2 ^ m - 1)) = 1 := by
    rw [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  rw [Nat.sub_add_cancel Nat.one_le_two_pow] at h
  exact_mod_cast h

/-- If `x 2^k + y ≡ 0` modulo `2^m - 1` with `1 ≤ x, y ≤ 2^h - 2`, then `k > ⌊m/2⌋`. -/
theorem lt_of_eq_zero (hm : 2 ≤ m) {x y k : ℕ} (hx1 : 1 ≤ x) (hx : x + 2 ≤ 2 ^ ((m + 1) / 2))
    (hy : y + 2 ≤ 2 ^ ((m + 1) / 2)) (hxy : (x : ZMod (2 ^ m - 1)) * 2 ^ k + y = 0) :
    m < k + (m + 1) / 2 := by
  by_contra hk
  have hlt := add_lt hm hx hy (k := k) (by omega)
  have hpos : 0 < x * 2 ^ k + y := by
    have := Nat.one_le_two_pow (n := k)
    nlinarith
  have hdvd : 2 ^ m - 1 ∣ x * 2 ^ k + y := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact hxy
  exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)

/-- **No two exponents of a small BCH code sum to zero.** For `1 ≤ x, y ≤ 2^h - 2` with
`h = ⌈m/2⌉`, `x 2^a + y 2^b ≢ 0` modulo `2^m - 1`. -/
theorem add_ne_zero (hm : 2 ≤ m) {x y : ℕ} (hx1 : 1 ≤ x) (hx : x + 2 ≤ 2 ^ ((m + 1) / 2))
    (hy1 : 1 ≤ y) (hy : y + 2 ≤ 2 ^ ((m + 1) / 2)) (a b : ℕ) :
    (x : ZMod (2 ^ m - 1)) * 2 ^ a + y * 2 ^ b ≠ 0 := by
  intro hxy
  have h1 := two_pow_eq_one (m := m)
  have hmod : ∀ e : ℕ, (2 : ZMod (2 ^ m - 1)) ^ e = 2 ^ (e % m) := fun e => pow_eq_pow_mod e h1
  set b' := b % m
  have hb' : b' < m := Nat.mod_lt _ (by omega)
  set k := (a + (m - b')) % m
  have hk : k < m := Nat.mod_lt _ (by omega)
  -- multiply by `2^{m - b'}`
  have h2 : (x : ZMod (2 ^ m - 1)) * 2 ^ k + y = 0 := by
    have := congrArg (· * (2 : ZMod (2 ^ m - 1)) ^ (m - b')) hxy
    simp only [zero_mul, add_mul] at this
    rw [hmod b, mul_assoc, mul_assoc, ← pow_add, ← pow_add, Nat.add_sub_cancel' hb'.le, h1,
      mul_one, hmod (a + (m - b'))] at this
    exact this
  have hk' := lt_of_eq_zero hm hx1 hx hy h2
  -- multiply by `2^{m - k}`
  have h3 : (y : ZMod (2 ^ m - 1)) * 2 ^ (m - k) + x = 0 := by
    have := congrArg (· * (2 : ZMod (2 ^ m - 1)) ^ (m - k)) h2
    simp only [zero_mul, add_mul] at this
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hk.le, h1, mul_one] at this
    rw [add_comm]
    exact this
  have := lt_of_eq_zero hm hy1 hy hx h3
  omega

/-! ### The zeros of the BCH generator -/

variable (m) in
/-- The union of the cyclotomic cosets `{x 2^a : a < m}`, `1 ≤ x < δ`, modulo `2^m - 1`. -/
noncomputable def S (δ : ℕ) : Finset (ZMod (2 ^ m - 1)) :=
  ((Icc 1 (δ - 1)) ×ˢ range m).image fun e => (e.1 : ZMod (2 ^ m - 1)) * 2 ^ e.2

theorem two_mul_mem_S (hm : 1 ≤ m) {δ : ℕ} {r : ZMod (2 ^ m - 1)} (hr : r ∈ S m δ) :
    2 * r ∈ S m δ := by
  simp only [S, mem_image, mem_product, mem_Icc, mem_range, Prod.exists] at hr ⊢
  obtain ⟨x, a, ⟨hx, ha⟩, rfl⟩ := hr
  rcases Nat.lt_or_ge (a + 1) m with h | h
  · exact ⟨x, a + 1, ⟨hx, h⟩, by ring⟩
  · refine ⟨x, 0, ⟨hx, by omega⟩, ?_⟩
    have ha' : a + 1 = m := by omega
    rw [pow_zero, mul_one, mul_left_comm, ← pow_succ', ha', two_pow_eq_one, mul_one]

theorem image_two_mul_S (hm : 1 ≤ m) (δ : ℕ) : (S m δ).image (2 * ·) = S m δ := by
  have hinj : Set.InjOn (fun r : ZMod (2 ^ m - 1) => 2 * r) (S m δ) := by
    intro r _ s _ h
    have h' := congrArg (fun z => (2 : ZMod (2 ^ m - 1)) ^ (m - 1) * z) h
    simp only [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hm, two_pow_eq_one, one_mul] at h'
    exact h'
  refine eq_of_subset_of_card_le (fun r hr => ?_) (card_image_of_injOn hinj).ge
  obtain ⟨s, hs, rfl⟩ := mem_image.1 hr
  exact two_mul_mem_S hm hs

instance [hm : NeZero m] : NeZero (2 ^ m - 1) := by
  refine ⟨?_⟩
  have : 2 ≤ 2 ^ m :=
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_iff_ne_zero.2 hm.out)
  omega

variable {α : GaloisField 2 m}

variable (m) in
/-- The polynomial `∏_{r ∈ S} (X - α^r)`. -/
noncomputable def P (α : GaloisField 2 m) (δ : ℕ) : (GaloisField 2 m)[X] :=
  ∏ r ∈ S m δ, (X - C (α ^ r.val))

theorem P_monic (δ : ℕ) : (P m α δ).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem eval_P {δ : ℕ} {r : ZMod (2 ^ m - 1)} (hr : r ∈ S m δ) :
    (P m α δ).eval (α ^ r.val) = 0 := by
  rw [P, eval_prod]
  exact prod_eq_zero hr (by simp)

/-- The Frobenius fixes `∏_{r ∈ S} (X - α^r)`. -/
theorem map_frobenius_P (hm : 1 ≤ m) (hα : α ^ (2 ^ m - 1) = 1) (δ : ℕ) :
    (P m α δ).map (frobenius (GaloisField 2 m) 2) = P m α δ := by
  have : NeZero m := ⟨by omega⟩
  rw [P, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C, frobenius_def]
  have hsq : ∀ r : ZMod (2 ^ m - 1), (α ^ r.val) ^ 2 = α ^ (2 * r).val := by
    intro r
    rw [← pow_mul]
    exact CyclicCode.pow_eq_pow_of_cast_eq hα (by simp [mul_comm])
  simp only [hsq]
  have hinj : Set.InjOn (fun r : ZMod (2 ^ m - 1) => 2 * r) (S m δ) := by
    intro r _ s _ h
    have h' := congrArg (fun z => (2 : ZMod (2 ^ m - 1)) ^ (m - 1) * z) h
    simp only [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hm, two_pow_eq_one, one_mul] at h'
    exact h'
  rw [← prod_image (f := fun r : ZMod (2 ^ m - 1) => X - C (α ^ r.val)) hinj,
    image_two_mul_S hm]

/-- `∏_{r ∈ S} (X - α^r)` has coefficients in `𝔽₂`. -/
theorem exists_lift (hm : 1 ≤ m) (hα : α ^ (2 ^ m - 1) = 1) (δ : ℕ) :
    ∃ G : F2[X], G.map (algebraMap F2 (GaloisField 2 m)) = P m α δ := by
  refine (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun n => ?_)
  set x := (P m α δ).coeff n
  have hx : x ^ 2 = x := by
    have := congrArg (fun p => AddMonoidAlgebra.coeff p n) (map_frobenius_P hm hα δ)
    simpa [coeff_map, frobenius_def] using this
  have hx' : x * (x - 1) = 0 := by rw [mul_sub, mul_one, ← pow_two, hx, sub_self]
  rcases mul_eq_zero.1 hx' with h | h
  · exact ⟨0, by rw [map_zero, h]⟩
  · exact ⟨1, by rw [map_one, sub_eq_zero.1 h]⟩

/-- **The zeros of the BCH generator.** Over `𝔽_{2^m}`,
`lcm_{1 ≤ x < δ} m_{α^x} = ∏_{r ∈ S} (X - α^r)`. -/
theorem map_bchGen (hm : 1 ≤ m) (hα : IsPrimitiveRoot α (2 ^ m - 1)) (δ : ℕ) :
    (bchGen F2 α 1 δ).map (algebraMap F2 (GaloisField 2 m)) = P m α δ := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨G, hG⟩ := exists_lift hm hα.pow_eq_one δ
  have hmon := bchGen_monic (K := F2) α 1 δ
  -- every `α^r`, `r ∈ S`, is a zero of the BCH generator
  have hroot : ∀ r ∈ S m δ, aeval (α ^ r.val) (bchGen F2 α 1 δ) = 0 := by
    intro r hr
    simp only [S, mem_image, mem_product, mem_Icc, mem_range, Prod.exists] at hr
    obtain ⟨x, a, ⟨⟨hx1, hx⟩, -⟩, rfl⟩ := hr
    have hcast : α ^ ((x : ZMod (2 ^ m - 1)) * 2 ^ a).val = α ^ (2 ^ a * x) :=
      CyclicCode.pow_eq_pow_of_cast_eq hα.pow_eq_one (by simp [mul_comm])
    rw [hcast]
    have hmin : minpoly F2 (α ^ x) ∣ bchGen F2 α 1 δ := by
      have := aeval_bchGen (K := F2) α 1 δ (j := x - 1) (by omega)
      rw [show 1 + (x - 1) = x by omega] at this
      exact minpoly.dvd F2 _ this
    obtain ⟨q, hq⟩ := hmin
    rw [hq, map_mul, ← minpoly_two_pow_mul α a x, minpoly.aeval, zero_mul]
  have hdvd1 : P m α δ ∣ (bchGen F2 α 1 δ).map (algebraMap F2 (GaloisField 2 m)) := by
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij => ?_) fun r hr => ?_
    · refine isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 fun h' => hij ?_).isUnit
      exact ZMod.val_injective _ (hα.pow_inj (ZMod.val_lt i) (ZMod.val_lt j) h')
    · rw [dvd_iff_isRoot, IsRoot, eval_map_algebraMap]
      exact hroot r hr
  have hdvd2 : bchGen F2 α 1 δ ∣ G := by
    refine bchGen_dvd_of fun j hj => minpoly.dvd F2 _ ?_
    have hr : ((1 + j : ℕ) : ZMod (2 ^ m - 1)) * 2 ^ 0 ∈ S m δ :=
      mem_image.2 ⟨(1 + j, 0), mem_product.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩,
        mem_range.2 (by omega)⟩, rfl⟩
    have hcast : α ^ (((1 + j : ℕ) : ZMod (2 ^ m - 1)) * 2 ^ 0).val = α ^ (1 + j) :=
      CyclicCode.pow_eq_pow_of_cast_eq hα.pow_eq_one (by simp)
    rw [aeval_def, ← eval_map, hG, ← hcast]
    exact eval_P hr
  have hdvd3 := (map_dvd_map (algebraMap F2 (GaloisField 2 m))
    (algebraMap F2 (GaloisField 2 m)).injective hmon).2 hdvd2
  rw [hG] at hdvd3
  exact eq_of_monic_of_dvd_of_natDegree_le (P_monic δ) (hmon.map _) hdvd1
    (natDegree_le_of_dvd hdvd3 (P_monic δ).ne_zero)

/-! ### Quantum BCH codes -/

/-- **Dual-containing BCH codes.** If `δ ≤ 2^{⌈m/2⌉} - 1`, the binary narrow-sense primitive BCH
code of designed distance `δ` contains its dual. -/
theorem dual_le [NeZero m] (hm : 2 ≤ m) (hα : IsPrimitiveRoot α (2 ^ m - 1)) {δ : ℕ}
    (hδ : δ + 1 ≤ 2 ^ ((m + 1) / 2)) :
    (gen (2 ^ m - 1) (bchGen F2 α 1 δ)).dual ≤ gen (2 ^ m - 1) (bchGen F2 α 1 δ) := by
  obtain ⟨h, hh⟩ := bchGen_dvd (K := F2) hα 1 δ
  refine dual_le_of_roots hα hh.symm (bchGen_monic α 1 δ) ((S m δ).image ZMod.val)
    (fun j hj => ?_) ?_ ?_
  · obtain ⟨r, -, rfl⟩ := mem_image.1 hj
    exact ZMod.val_lt r
  · rw [map_bchGen (by omega) hα, P, prod_image fun a _ b _ h => ZMod.val_injective _ h]
  · intro i hi j hj hdvd
    obtain ⟨r, hr, rfl⟩ := mem_image.1 hi
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hj
    simp only [S, mem_image, mem_product, mem_Icc, mem_range, Prod.exists] at hr hs
    obtain ⟨x, a, ⟨⟨hx1, hx⟩, -⟩, rfl⟩ := hr
    obtain ⟨y, b, ⟨⟨hy1, hy⟩, -⟩, rfl⟩ := hs
    refine add_ne_zero hm hx1 (by omega) hy1 (by omega) a b ?_
    have := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
    simpa using this

open QuditStabCode in
/-- **Quantum BCH codes.** For `m ≥ 2` and `2t + 1 ≤ 2^{⌈m/2⌉} - 1` there is a qubit
stabilizer code on `n = 2^m - 1` qubits with at least `n - 2mt` logical qubits and distance at
least `2t + 1`. -/
theorem exists_quantumBCH (hm : 2 ≤ m) {t : ℕ} (ht : 2 * t + 2 ≤ 2 ^ ((m + 1) / 2)) :
    ∃ (n : ℕ) (_ : NeZero n) (Q : QuditStabCode 2 (ZMod n)),
      n = 2 ^ m - 1 ∧ n - 2 * (t * m) ≤ Q.numLogical ∧ 2 * t + 1 ≤ Q.distance := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨α, hα⟩ := QuantumHamming.exists_primitive m (by omega)
  have hdual := dual_le hm hα (δ := 2 * t + 1) (by omega)
  obtain ⟨hk, hd⟩ := binaryBCH_params hα t
  obtain ⟨hQ1, hQ2⟩ := quantum_params (p := 2) hdual (d := 2 * t + 1) hd
  refine ⟨2 ^ m - 1, inferInstance, _, rfl, ?_, hQ2⟩
  rw [GaloisField.finrank 2 (by omega : m ≠ 0)] at hk
  generalize finrank F2 (gen (2 ^ m - 1) (bchGen F2 α 1 (2 * t + 1))) = K at hk hQ1
  omega

end CyclicCode.QuantumBCH
