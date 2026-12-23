/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Cyclic.QuantumBCH

/-!
# Qudit BCH codes

The `q`-ary version of `FTQCLean.Classical.Cyclic.QuantumBCH`, for a prime `q`. Let
`n = q^m - 1`, `h = ⌈m / 2⌉` and let `α` be a primitive element of `𝔽_{q^m}`. The zeros of the
narrow-sense BCH generator `lcm_{1 ≤ x < δ} m_{α^x}` over `𝔽_q` are the `α^r` with `r` in the
union `S` of the cyclotomic cosets `{x q^a}` (`QuditBCH.map_bchGen`): the polynomial
`∏_{r ∈ S} (X - α^r)` is fixed by the Frobenius `x ↦ x^q`, whose fixed points are exactly `𝔽_q`
(`QuditBCH.exists_algebraMap_eq_of_pow_eq`).

If `δ - 1 + q ≤ q^h`, no two elements of `S` sum to zero modulo `n` (`QuditBCH.add_ne_zero`),
since `x q^k + y < q^m - 1` for `x, y ≤ q^h - q` and `k ≤ ⌊m / 2⌋` (`QuditBCH.add_lt`). The BCH
code then contains its dual and the qudit CSS construction gives

`[[q^m - 1, ≥ q^m - 1 - 2 m (δ - 1), ≥ δ]]_q`

(`QuditBCH.exists_quditBCH`).

## References

* S. A. Aly, A. Klappenecker and P. K. Sarvepalli, *On quantum and classical BCH codes*, IEEE
  Trans. Inf. Theory 53 (2007), Theorem 2.
-/

open Polynomial Finset Module

namespace CyclicCode.QuditBCH

/-! ### Arithmetic of `q`-cyclotomic cosets -/

/-- If `x, y ≤ q^h - q` with `h = ⌈m/2⌉` and `k ≤ ⌊m/2⌋`, then `x q^k + y < q^m - 1`. -/
theorem add_lt {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) {x y k : ℕ} (hx : x + q ≤ q ^ ((m + 1) / 2))
    (hy : y + q ≤ q ^ ((m + 1) / 2)) (hk : k + (m + 1) / 2 ≤ m) : x * q ^ k + y < q ^ m - 1 := by
  set h := (m + 1) / 2 with hh
  have hxk : x * q ^ k + q * q ^ k ≤ q ^ (h + k) := by
    rw [pow_add, ← add_mul]
    exact Nat.mul_le_mul_right _ hx
  have hk1 : 1 ≤ q ^ k := Nat.one_le_pow _ _ (by omega)
  have hqk : q ≤ q * q ^ k := Nat.le_mul_of_pos_right _ hk1
  rcases Nat.lt_or_ge (h + k) m with hlt | hge
  · have h1 : q ^ (h + k) ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : q ^ h ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hm1 : q ^ m = q * q ^ (m - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have h3 : 2 * q ^ (m - 1) ≤ q * q ^ (m - 1) := Nat.mul_le_mul_right _ hq
    omega
  · have he : h + k = m := by omega
    have h2 : q ^ h ≤ q * q ^ k := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by omega) (by omega)
    rw [he] at hxk
    omega

variable {q : ℕ} [Fact q.Prime] {m : ℕ}

theorem two_le : 2 ≤ q := (Fact.out : q.Prime).two_le

/-- `q^m = 1` modulo `q^m - 1`. -/
theorem q_pow_eq_one : (q : ZMod (q ^ m - 1)) ^ m = 1 := by
  have h1 : 1 ≤ q ^ m := Nat.one_le_pow _ _ (by have := two_le (q := q); omega)
  have h : ((q ^ m - 1 + 1 : ℕ) : ZMod (q ^ m - 1)) = 1 := by
    rw [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  rw [Nat.sub_add_cancel h1] at h
  exact_mod_cast h

/-- If `x q^k + y ≡ 0` modulo `q^m - 1` with `1 ≤ x` and `x, y ≤ q^h - q`, then `k > ⌊m/2⌋`. -/
theorem lt_of_eq_zero (hm : 2 ≤ m) {x y k : ℕ} (hx1 : 1 ≤ x) (hx : x + q ≤ q ^ ((m + 1) / 2))
    (hy : y + q ≤ q ^ ((m + 1) / 2))
    (hxy : (x : ZMod (q ^ m - 1)) * (q : ZMod (q ^ m - 1)) ^ k + (y : ZMod (q ^ m - 1)) = 0) :
    m < k + (m + 1) / 2 := by
  by_contra hk
  have hq := two_le (q := q)
  have hlt := add_lt hq hm hx hy (k := k) (by omega)
  have hpos : 0 < x * q ^ k + y := by
    have := Nat.one_le_pow k q (by omega)
    nlinarith
  have hdvd : q ^ m - 1 ∣ x * q ^ k + y := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact hxy
  exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)

/-- For `1 ≤ x, y ≤ q^h - q` with `h = ⌈m/2⌉`, `x q^a + y q^b ≢ 0` modulo `q^m - 1`. -/
theorem add_ne_zero (hm : 2 ≤ m) {x y : ℕ} (hx1 : 1 ≤ x) (hx : x + q ≤ q ^ ((m + 1) / 2))
    (hy1 : 1 ≤ y) (hy : y + q ≤ q ^ ((m + 1) / 2)) (a b : ℕ) :
    (x : ZMod (q ^ m - 1)) * (q : ZMod (q ^ m - 1)) ^ a +
      (y : ZMod (q ^ m - 1)) * (q : ZMod (q ^ m - 1)) ^ b ≠ 0 := by
  intro hxy
  have h1 := q_pow_eq_one (q := q) (m := m)
  have hmod : ∀ e : ℕ, (q : ZMod (q ^ m - 1)) ^ e = (q : ZMod (q ^ m - 1)) ^ (e % m) :=
    fun e => pow_eq_pow_mod e h1
  set b' := b % m
  have hb' : b' < m := Nat.mod_lt _ (by omega)
  set k := (a + (m - b')) % m
  have hk : k < m := Nat.mod_lt _ (by omega)
  have h2 : (x : ZMod (q ^ m - 1)) * (q : ZMod (q ^ m - 1)) ^ k + (y : ZMod (q ^ m - 1)) = 0 := by
    have := congrArg (· * (q : ZMod (q ^ m - 1)) ^ (m - b')) hxy
    simp only [zero_mul, add_mul] at this
    rw [hmod b, mul_assoc, mul_assoc, ← pow_add, ← pow_add, Nat.add_sub_cancel' hb'.le, h1,
      mul_one, hmod (a + (m - b'))] at this
    exact this
  have hk' := lt_of_eq_zero hm hx1 hx hy h2
  have h3 : (y : ZMod (q ^ m - 1)) * (q : ZMod (q ^ m - 1)) ^ (m - k) +
      (x : ZMod (q ^ m - 1)) = 0 := by
    have := congrArg (· * (q : ZMod (q ^ m - 1)) ^ (m - k)) h2
    simp only [zero_mul, add_mul] at this
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hk.le, h1, mul_one] at this
    rw [add_comm]
    exact this
  have := lt_of_eq_zero hm hy1 hy hx h3
  omega

/-! ### Frobenius fixed points -/

/-- The fixed points of `x ↦ x^q` in a field containing `𝔽_q` are the elements of `𝔽_q`. -/
theorem exists_algebraMap_eq_of_pow_eq {L : Type*} [Field L] [Algebra (ZMod q) L] {x : L}
    (hx : x ^ q = x) : ∃ a : ZMod q, algebraMap (ZMod q) L a = x := by
  classical
  by_contra hne
  push Not at hne
  have hq := two_le (q := q)
  set s : Finset L := insert x (univ.image (algebraMap (ZMod q) L))
  have hinj := (algebraMap (ZMod q) L).injective
  have hcard : #s = q + 1 := by
    rw [card_insert_of_notMem (by simpa using fun a => hne a), card_image_of_injective _ hinj,
      card_univ, ZMod.card]
  have hroot : ∀ y ∈ s, (X ^ q - X : L[X]).eval y = 0 := by
    intro y hy
    rcases mem_insert.1 hy with rfl | hy
    · simp [hx]
    · obtain ⟨a, -, rfl⟩ := mem_image.1 hy
      simp [← map_pow, ZMod.pow_card]
  have h0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ s hroot (by
    rw [Polynomial.natDegree_X_pow_sub_X (by omega), hcard]
    omega)
  exact Polynomial.X_pow_sub_X_ne_zero (by omega) h0

/-! ### The zeros of the BCH generator -/

variable (q m) in
/-- The union of the cyclotomic cosets `{x q^a : a < m}`, `1 ≤ x < δ`, modulo `q^m - 1`. -/
noncomputable def S (δ : ℕ) : Finset (ZMod (q ^ m - 1)) :=
  ((Icc 1 (δ - 1)) ×ˢ range m).image fun e =>
    (e.1 : ZMod (q ^ m - 1)) * (q : ZMod (q ^ m - 1)) ^ e.2

theorem q_mul_mem_S (hm : 1 ≤ m) {δ : ℕ} {r : ZMod (q ^ m - 1)} (hr : r ∈ S q m δ) :
    (q : ZMod (q ^ m - 1)) * r ∈ S q m δ := by
  simp only [S, mem_image, mem_product, mem_Icc, mem_range, Prod.exists] at hr ⊢
  obtain ⟨x, a, ⟨hx, ha⟩, rfl⟩ := hr
  rcases Nat.lt_or_ge (a + 1) m with h | h
  · exact ⟨x, a + 1, ⟨hx, h⟩, by ring⟩
  · refine ⟨x, 0, ⟨hx, by omega⟩, ?_⟩
    have ha' : a + 1 = m := by omega
    rw [pow_zero, mul_one, mul_left_comm, ← pow_succ', ha', q_pow_eq_one, mul_one]

theorem injOn_q_mul (hm : 1 ≤ m) (δ : ℕ) :
    Set.InjOn (fun r : ZMod (q ^ m - 1) => (q : ZMod (q ^ m - 1)) * r) (S q m δ) := by
  intro r _ s _ h
  have h' := congrArg (fun z => (q : ZMod (q ^ m - 1)) ^ (m - 1) * z) h
  simp only [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hm, q_pow_eq_one, one_mul] at h'
  exact h'

theorem image_q_mul_S (hm : 1 ≤ m) (δ : ℕ) :
    (S q m δ).image ((q : ZMod (q ^ m - 1)) * ·) = S q m δ := by
  refine eq_of_subset_of_card_le (fun r hr => ?_) (card_image_of_injOn (injOn_q_mul hm δ)).ge
  obtain ⟨s, hs, rfl⟩ := mem_image.1 hr
  exact q_mul_mem_S hm hs

instance [NeZero m] : NeZero (q ^ m - 1) := by
  refine ⟨?_⟩
  have hq := two_le (q := q)
  have : q ≤ q ^ m := by
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ m := Nat.pow_le_pow_right (by omega) (Nat.one_le_iff_ne_zero.2 (NeZero.ne m))
  omega

variable {α : GaloisField q m}

variable (q m) in
/-- The polynomial `∏_{r ∈ S} (X - α^r)`. -/
noncomputable def P (α : GaloisField q m) (δ : ℕ) : (GaloisField q m)[X] :=
  ∏ r ∈ S q m δ, (X - C (α ^ r.val))

theorem P_monic (δ : ℕ) : (P q m α δ).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem eval_P {δ : ℕ} {r : ZMod (q ^ m - 1)} (hr : r ∈ S q m δ) :
    (P q m α δ).eval (α ^ r.val) = 0 := by
  rw [P, eval_prod]
  exact prod_eq_zero hr (by simp)

/-- The Frobenius `x ↦ x^q` fixes `∏_{r ∈ S} (X - α^r)`. -/
theorem map_frobenius_P (hm : 1 ≤ m) (hα : α ^ (q ^ m - 1) = 1) (δ : ℕ) :
    (P q m α δ).map (frobenius (GaloisField q m) q) = P q m α δ := by
  have : NeZero m := ⟨by omega⟩
  rw [P, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C, frobenius_def]
  have hpow : ∀ r : ZMod (q ^ m - 1), (α ^ r.val) ^ q = α ^ ((q : ZMod (q ^ m - 1)) * r).val := by
    intro r
    rw [← pow_mul]
    exact CyclicCode.pow_eq_pow_of_cast_eq hα (by simp [mul_comm])
  simp only [hpow]
  rw [← prod_image (f := fun r : ZMod (q ^ m - 1) => X - C (α ^ r.val)) (injOn_q_mul hm δ),
    image_q_mul_S hm]

/-- `∏_{r ∈ S} (X - α^r)` has coefficients in `𝔽_q`. -/
theorem exists_lift (hm : 1 ≤ m) (hα : α ^ (q ^ m - 1) = 1) (δ : ℕ) :
    ∃ G : (ZMod q)[X], G.map (algebraMap (ZMod q) (GaloisField q m)) = P q m α δ := by
  refine (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun n => ?_)
  have hx : ((P q m α δ).coeff n) ^ q = (P q m α δ).coeff n := by
    have := congrArg (fun p => AddMonoidAlgebra.coeff p n) (map_frobenius_P hm hα δ)
    simpa [coeff_map, frobenius_def] using this
  exact exists_algebraMap_eq_of_pow_eq hx

/-- `m_{α^{q^a e}} = m_{α^e}`. -/
theorem minpoly_pow_mul (β : GaloisField q m) (a e : ℕ) :
    minpoly (ZMod q) (β ^ (q ^ a * e)) = minpoly (ZMod q) (β ^ e) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h := minpoly_pow_card (K := ZMod q) (β ^ (q ^ a * e))
    rw [ZMod.card, ← pow_mul, ih] at h
    rw [← h]
    congr 2
    ring

/-- **The zeros of the BCH generator.** Over `𝔽_{q^m}`,
`lcm_{1 ≤ x < δ} m_{α^x} = ∏_{r ∈ S} (X - α^r)`. -/
theorem map_bchGen (hm : 1 ≤ m) (hα : IsPrimitiveRoot α (q ^ m - 1)) (δ : ℕ) :
    (bchGen (ZMod q) α 1 δ).map (algebraMap (ZMod q) (GaloisField q m)) = P q m α δ := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨G, hG⟩ := exists_lift hm hα.pow_eq_one δ
  have hmon := bchGen_monic (K := ZMod q) α 1 δ
  have hroot : ∀ r ∈ S q m δ, aeval (α ^ r.val) (bchGen (ZMod q) α 1 δ) = 0 := by
    intro r hr
    simp only [S, mem_image, mem_product, mem_Icc, mem_range, Prod.exists] at hr
    obtain ⟨x, a, ⟨⟨hx1, hx⟩, -⟩, rfl⟩ := hr
    have hcast : α ^ ((x : ZMod (q ^ m - 1)) * (q : ZMod (q ^ m - 1)) ^ a).val = α ^ (q ^ a * x) :=
      CyclicCode.pow_eq_pow_of_cast_eq hα.pow_eq_one (by simp [mul_comm])
    rw [hcast]
    have hmin : minpoly (ZMod q) (α ^ x) ∣ bchGen (ZMod q) α 1 δ := by
      have := aeval_bchGen (K := ZMod q) α 1 δ (j := x - 1) (by omega)
      rw [show 1 + (x - 1) = x by omega] at this
      exact minpoly.dvd (ZMod q) _ this
    obtain ⟨r, hr⟩ := hmin
    rw [hr, map_mul, ← minpoly_pow_mul α a x, minpoly.aeval, zero_mul]
  have hdvd1 : P q m α δ ∣ (bchGen (ZMod q) α 1 δ).map (algebraMap (ZMod q) (GaloisField q m)) := by
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij => ?_) fun r hr => ?_
    · refine isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 fun h' => hij ?_).isUnit
      exact ZMod.val_injective _ (hα.pow_inj (ZMod.val_lt i) (ZMod.val_lt j) h')
    · rw [dvd_iff_isRoot, IsRoot, eval_map_algebraMap]
      exact hroot r hr
  have hdvd2 : bchGen (ZMod q) α 1 δ ∣ G := by
    refine bchGen_dvd_of fun j hj => minpoly.dvd (ZMod q) _ ?_
    have hr : ((1 + j : ℕ) : ZMod (q ^ m - 1)) * (q : ZMod (q ^ m - 1)) ^ 0 ∈ S q m δ :=
      mem_image.2 ⟨(1 + j, 0), mem_product.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩,
        mem_range.2 (by omega)⟩, rfl⟩
    have hcast :
        α ^ (((1 + j : ℕ) : ZMod (q ^ m - 1)) * (q : ZMod (q ^ m - 1)) ^ 0).val = α ^ (1 + j) :=
      CyclicCode.pow_eq_pow_of_cast_eq hα.pow_eq_one (by simp)
    rw [aeval_def, ← eval_map, hG, ← hcast]
    exact eval_P hr
  have hdvd3 := (map_dvd_map (algebraMap (ZMod q) (GaloisField q m))
    (algebraMap (ZMod q) (GaloisField q m)).injective hmon).2 hdvd2
  rw [hG] at hdvd3
  exact eq_of_monic_of_dvd_of_natDegree_le (P_monic δ) (hmon.map _) hdvd1
    (natDegree_le_of_dvd hdvd3 (P_monic δ).ne_zero)

/-! ### Qudit BCH codes -/

/-- **Dual-containing BCH codes over `𝔽_q`.** If `δ - 1 + q ≤ q^{⌈m/2⌉}`, the narrow-sense
primitive BCH code of designed distance `δ` contains its dual. -/
theorem dual_le [NeZero m] (hm : 2 ≤ m) (hα : IsPrimitiveRoot α (q ^ m - 1)) {δ : ℕ}
    (hδ : δ - 1 + q ≤ q ^ ((m + 1) / 2)) :
    (gen (q ^ m - 1) (bchGen (ZMod q) α 1 δ)).dual ≤ gen (q ^ m - 1) (bchGen (ZMod q) α 1 δ) := by
  obtain ⟨h, hh⟩ := bchGen_dvd (K := ZMod q) hα 1 δ
  refine dual_le_of_roots hα hh.symm (bchGen_monic α 1 δ) ((S q m δ).image ZMod.val)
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
    refine add_ne_zero (q := q) hm hx1 (by omega) hy1 (by omega) a b ?_
    have := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
    simpa using this

/-- `𝔽_{q^m}` has a primitive `(q^m - 1)`-th root of unity. -/
theorem exists_primitive (hm : m ≠ 0) : ∃ α : GaloisField q m, IsPrimitiveRoot α (q ^ m - 1) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField q m)ˣ)
  have h1 := orderOf_eq_card_of_forall_mem_zpowers hg
  have h2 : Nat.card (GaloisField q m)ˣ = q ^ m - 1 := by
    rw [Nat.card_units, GaloisField.card q m hm]
  refine ⟨g, ?_⟩
  have := IsPrimitiveRoot.orderOf (g : GaloisField q m)
  rwa [orderOf_units, h1, h2] at this

open QuditStabCode in
/-- **Qudit BCH codes.** For a prime `q`, `m ≥ 2` and `δ - 1 + q ≤ q^{⌈m/2⌉}` there is a qudit
stabilizer code over `𝔽_q` on `n = q^m - 1` qudits with at least `n - 2m(δ - 1)` logical qudits
and distance at least `δ`. -/
theorem exists_quditBCH (hm : 2 ≤ m) {δ : ℕ} (hδ : δ - 1 + q ≤ q ^ ((m + 1) / 2)) :
    ∃ (n : ℕ) (_ : NeZero n) (Q : QuditStabCode q (ZMod n)),
      n = q ^ m - 1 ∧ n - 2 * ((δ - 1) * m) ≤ Q.numLogical ∧ δ ≤ Q.distance := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨α, hα⟩ := exists_primitive (q := q) (m := m) (by omega)
  have hdual := dual_le hm hα hδ
  obtain ⟨hk, hd⟩ := bch_params (K := ZMod q) hα 1 δ
  obtain ⟨hQ1, hQ2⟩ := quantum_params (p := q) hdual (d := δ) hd
  refine ⟨q ^ m - 1, inferInstance, _, rfl, ?_, hQ2⟩
  rw [GaloisField.finrank q (by omega : m ≠ 0)] at hk
  generalize finrank (ZMod q) (gen (q ^ m - 1) (bchGen (ZMod q) α 1 δ)) = K at hk hQ1
  omega

end CyclicCode.QuditBCH
