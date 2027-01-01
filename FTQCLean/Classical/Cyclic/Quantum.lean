/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Cyclic.Dual
import FTQCLean.Classical.Cyclic.BCHBound
import FTQCLean.Stabilizer.Qudit.Prime

/-!
# Quantum codes from dual-containing cyclic codes

A cyclic code containing its dual gives a CSS code (`CyclicCode.quantum_params`): from
`C^⊥ ≤ C` of dimension `k` and minimum weight `d` over `𝔽_p`, the qudit CSS code with both
check codes `C^⊥` has `2k - n` logical qudits and distance at least `d`.

**Zeros of the dual.** At an `n`-th root of unity `β`, the reversed check word of `h` takes the
value `h(β⁻¹)` (`CyclicCode.aeval_toPoly_rev_fold`). So if `g` splits over an extension as
`∏_{j ∈ S} (X - α^j)` for a primitive `n`-th root of unity `α`, the dual of `gen g` is generated
by a polynomial vanishing at `α^j` whenever `-j ∉ S`. If `S ∩ (-S) = ∅`, that polynomial is a
multiple of `g` and `gen g` contains its dual (`CyclicCode.dual_le_of_roots`).

## References

* A. M. Steane, *Enlargement of Calderbank–Shor–Steane quantum codes*, IEEE Trans. Inf. Theory
  45 (1999).
* M. Grassl, T. Beth and M. Rötteler, *On optimal quantum codes*, Int. J. Quantum Inf. 2 (2004).
-/

open Polynomial Finset Module

namespace CyclicCode

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ} [NeZero n]

omit [NeZero n] in
/-- `β^a = β^b` for an `n`-th root of unity `β` and `a ≡ b` modulo `n`. -/
theorem pow_eq_pow_of_cast_eq {β : L} (hβ : β ^ n = 1) {a b : ℕ}
    (h : (a : ZMod n) = (b : ZMod n)) : β ^ a = β ^ b := by
  rw [← Nat.mod_add_div a n, ← Nat.mod_add_div b n, pow_add, pow_add, pow_mul, pow_mul, hβ,
    one_pow, one_pow, mul_one, mul_one, (ZMod.natCast_eq_natCast_iff' a b n).1 h]

/-- At an `n`-th root of unity, a polynomial agrees with its fold. -/
theorem aeval_eq_aeval_toPoly_fold {β : L} (hβ : β ^ n = 1) (p : K[X]) :
    aeval β p = aeval β (toPoly K (fold K n p)) := by
  have h1 : fold K n (p - toPoly K (fold K n p)) = 0 := by rw [map_sub, fold_toPoly, sub_self]
  obtain ⟨q, hq⟩ := (fold_eq_zero_iff _).1 h1
  have h2 : aeval β (p - toPoly K (fold K n p)) = 0 := by
    rw [hq, map_mul]
    simp [hβ]
  rwa [map_sub, sub_eq_zero] at h2

/-- At an `n`-th root of unity `β`, the reversed word of `c` evaluates to `c(β⁻¹)`. -/
theorem aeval_toPoly_rev {β : L} (hβ : β ^ n = 1) (c : ZMod n → K) :
    aeval β (toPoly K (rev c)) = aeval β⁻¹ (toPoly K c) := by
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne n)] at hβ
    exact zero_ne_one hβ
  rw [aeval_toPoly, aeval_toPoly]
  refine Fintype.sum_equiv (Equiv.neg (ZMod n)) _ _ fun i => ?_
  simp only [rev, Equiv.neg_apply]
  congr 1
  rw [inv_pow]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← pow_add]
  calc β ^ (i.val + (-i).val) = β ^ 0 := pow_eq_pow_of_cast_eq hβ (by simp)
    _ = 1 := pow_zero β

/-- At an `n`-th root of unity `β`, the reversed check word of `h` evaluates to `h(β⁻¹)`. -/
theorem aeval_toPoly_rev_fold {β : L} (hβ : β ^ n = 1) (h : K[X]) :
    aeval β (toPoly K (rev (fold K n h))) = aeval β⁻¹ h := by
  rw [aeval_toPoly_rev hβ, ← aeval_eq_aeval_toPoly_fold (by rw [inv_pow, hβ, inv_one])]

omit [NeZero n] in
/-- Multiples generate smaller cyclic codes. -/
theorem gen_le_gen_of_dvd {p q : K[X]} (hpq : p ∣ q) : gen n q ≤ gen n p := by
  obtain ⟨r, rfl⟩ := hpq
  intro c hc
  obtain ⟨f, rfl⟩ := mem_gen.1 hc
  exact mem_gen.2 ⟨r * f, by rw [mul_assoc]⟩

omit [NeZero n] in
/-- A polynomial vanishing at distinct powers of a primitive `n`-th root of unity is divisible by
the product of the corresponding linear factors. -/
theorem prod_X_sub_C_pow_dvd {α : L} (hα : IsPrimitiveRoot α n) {σ : Type*} {S : Finset σ}
    {e : σ → ℕ} (he : ∀ j ∈ S, e j < n) (hinj : Set.InjOn e S) {F : L[X]}
    (hF : ∀ j ∈ S, F.eval (α ^ e j) = 0) : ∏ j ∈ S, (X - C (α ^ e j)) ∣ F :=
  Finset.prod_dvd_of_coprime (fun _ hi _ hj hij => (isCoprime_X_sub_C_of_isUnit_sub
    (sub_ne_zero.2 fun h => hij (hinj hi hj (hα.pow_inj (he _ hi) (he _ hj) h))).isUnit))
    fun j hj => dvd_iff_isRoot.2 (hF j hj)

omit [NeZero n] in
/-- A monic polynomial over `K` of degree at most `|S|` with the zeros `α^j`, `j ∈ S ⊆ [0, n)`,
splits over `L` as `∏_{j ∈ S} (X - α^j)`. -/
theorem map_eq_prod_X_sub_C {α : L} (hα : IsPrimitiveRoot α n) {S : Finset ℕ}
    (hS : ∀ j ∈ S, j < n) {g : K[X]} (hg : g.Monic) (hroot : ∀ j ∈ S, aeval (α ^ j) g = 0)
    (hdeg : g.natDegree ≤ S.card) :
    g.map (algebraMap K L) = ∏ j ∈ S, (X - C (α ^ j)) := by
  refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _)
    (hg.map _) (prod_X_sub_C_pow_dvd hα (e := fun j => j) hS Function.injective_id.injOn
      fun j hj => by rw [eval_map_algebraMap, hroot j hj]) ?_
  rwa [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _,
    Finset.sum_congr rfl fun j _ => natDegree_X_sub_C (α ^ j), natDegree_map, Finset.sum_const,
    smul_eq_mul, mul_one]

/-- **Dual-containing cyclic codes.** Let `α` be a primitive `n`-th root of unity in `L` and
`g h = X^n - 1` with `g` monic splitting over `L` as `∏_{j ∈ S} (X - α^j)`, `S ⊆ [0, n)`. If no
two exponents in `S` (possibly equal) sum to a multiple of `n`, then `gen g` contains its dual. -/
theorem dual_le_of_roots {α : L} (hα : IsPrimitiveRoot α n) {g h : K[X]}
    (hgh : g * h = X ^ n - 1) (hg : g.Monic) (S : Finset ℕ) (hS : ∀ j ∈ S, j < n)
    (hsplit : g.map (algebraMap K L) = ∏ j ∈ S, (X - C (α ^ j)))
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, ¬ n ∣ i + j) : (gen n g).dual ≤ gen n g := by
  rw [dual_gen hgh]
  refine gen_le_gen_of_dvd ?_
  set q := toPoly K (rev (fold K n h))
  rw [← map_dvd_map (algebraMap K L) (algebraMap K L).injective hg, hsplit]
  refine prod_X_sub_C_pow_dvd hα (e := fun j => j) hS Function.injective_id.injOn fun j hj => ?_
  rw [eval_map_algebraMap]
  have hβn : (α ^ j) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hα.pow_eq_one, one_pow]
  rw [aeval_toPoly_rev_fold hβn]
  set γ := (α ^ j)⁻¹
  have hγn : γ ^ n = 1 := by rw [inv_pow, hβn, inv_one]
  have hgh' : aeval γ g * aeval γ h = 0 := by
    rw [← map_mul, hgh]
    simp [hγn]
  have hgγ : aeval γ g ≠ 0 := by
    rw [aeval_def, ← eval_map, hsplit, eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun i hi => ?_
    simp only [eval_sub, eval_X, eval_C]
    intro h0
    rw [sub_eq_zero, inv_eq_iff_eq_inv, ← inv_pow] at h0
    have h1 : α ^ (i + j) = 1 := by
      rw [pow_add, h0, ← mul_pow, mul_inv_cancel₀ (hα.ne_zero (NeZero.ne n)), one_pow]
    exact hdisj i hi j hj (hα.dvd_of_pow_eq_one _ h1)
  exact (mul_eq_zero.1 hgh').resolve_left hgγ

end CyclicCode

namespace CyclicCode

open QuditStabCode

variable {p : ℕ} [Fact p.Prime] {n : ℕ} [NeZero n]

/-- **Quantum codes from dual-containing cyclic codes.** If a cyclic code `C` over `𝔽_p` contains
its dual, has dimension `k` and every nonzero codeword has weight at least `d`, the qudit CSS code
with both check codes `C^⊥` has `2k - n` logical qudits and distance at least `d`. -/
theorem quantum_params {C : LinearCode (ZMod p) (ZMod n)} (hC : C.dual ≤ C) {d : ℕ}
    (hd : ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c) :
    let Q := ofCSS (C_X := C.dual) (C_Z := C.dual) (by rwa [LinearCode.dual_dual])
    Q.numLogical + 2 * (n - finrank (ZMod p) C) = n ∧ (d : ℕ∞) ≤ Q.distance := by
  intro Q
  have hdim := LinearCode.finrank_dual_add_finrank C
  rw [ZMod.card] at hdim
  refine ⟨?_, ?_⟩
  · have h := numLogical_ofCSS_add (C_X := C.dual) (C_Z := C.dual) (by rwa [LinearCode.dual_dual])
    rw [ZMod.card] at h
    change Q.numLogical + _ + _ = n at h
    omega
  · refine le_trans ?_ (min_minDist_le_distance_ofCSS _)
    rw [LinearCode.dual_dual, min_self]
    exact (LinearCode.natCast_le_minDist_iff C).2 hd
end CyclicCode
