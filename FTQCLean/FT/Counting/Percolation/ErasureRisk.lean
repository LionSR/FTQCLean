/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ErrorStructure.Erasure.ErasurePacking
import FTQCLean.FT.Counting.Percolation.ToricPercolation

/-!
# Pauli erasure risk at and above one half

A consequence of the stabilizer cleaning identity. For a code encoding `k`
qubits, at erasure rate at least one half, even a decoder given the
erased set and syndrome fails on a fraction at least
`(1 - 4 ^ (-k)) / 2` of independent uniform Pauli draws on that set.

The proof also allows different rates at the different sites. We use
`Percolation.sum_mul_faultWeight_mono` for the monotonicity of product
expectations. The result is about logical Pauli recovery.
-/

open Finset

namespace StabCode

variable {ι : Type*} [Fintype ι] (C : StabCode ι)

/-- The best logical failure probability for uniform Pauli inputs on the
given erasure, as in `erasure_packing`. -/
noncomputable def erasureRisk (E : Finset ι) : ℝ :=
  1 - (1 / 2 : ℝ) ^ C.logicalCount E

theorem erasureRisk_nonneg (E : Finset ι) : 0 ≤ C.erasureRisk E :=
  sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))

theorem erasureRisk_mono : Monotone C.erasureRisk := by
  intro A B h
  exact sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (C.logicalCount_mono h)) 1

variable [DecidableEq ι] {R : Type*}

/-- Logical failure when a full uniform Pauli word is restricted to
the erased sites. Bits outside the erasure are drawn but ignored. -/
noncomputable def erasureFailure (E : Finset ι) (r : Symp ι F2 → R)
    (D : R → Symp ι F2) : ℝ := by
  classical
  exact ∑ a with ¬ C.Recovered E r D a, 1 / (Fintype.card (Symp ι F2) : ℝ)

open Classical in
private theorem failure_eq (E : Finset ι) (r : Symp ι F2 → R) (D : R → Symp ι F2) :
    C.erasureFailure E r D =
      1 - (#{a | C.Recovered E r D a} : ℝ) / Fintype.card (Symp ι F2) := by
  classical
  have h := sum_filter_add_sum_filter_not (s := univ) (C.Recovered E r D)
    (fun _ => 1 / (Fintype.card (Symp ι F2) : ℝ))
  rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one] at h
  rw [show ∑ _a : Symp ι F2, 1 / (Fintype.card (Symp ι F2) : ℝ) = 1 by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_self (by positivity)]] at h
  exact eq_sub_of_add_eq' h

/-- **Minimum failure for a fixed erasure.** The optimum over all
corrections from the observed syndrome is attained, including if the
observation is the entire physical record of a circuit. -/
theorem least_erasureFailure (E : Finset ι) (r : Symp ι F2 → R)
    (obs : ∀ a b, r a = r b ↔ Symp.restrict (E : Set ι) (a - b) ∈ Symp.dual C.hat) :
    IsLeast (Set.range (C.erasureFailure E r)) (C.erasureRisk E) := by
  classical
  have hN : (0 : ℝ) < Fintype.card (Symp ι F2) := by positivity
  have hpow : (0 : ℝ) < 2 ^ C.logicalCount E := by positivity
  constructor
  · obtain ⟨D, hd⟩ := exists_erasure_recovery E r
    refine ⟨D, ?_⟩
    rw [failure_eq, erasureRisk, one_div, inv_pow]
    congr 1
    rw [← one_div, div_eq_div_iff hN.ne' hpow.ne', one_mul]
    exact_mod_cast (C.erasure_packing E r obs D).2 hd
  · rintro _ ⟨D, rfl⟩
    rw [failure_eq, erasureRisk, one_div, inv_pow]
    refine sub_le_sub_left ?_ _
    rw [← one_div, div_le_div_iff₀ hN hpow, one_mul]
    exact_mod_cast (C.erasure_packing E r obs D).1

/-- The success probabilities on complementary erasures multiply to
the chance of guessing an arbitrary logical Pauli. -/
theorem erasureRisk_mul_compl (E : Finset ι) :
    (1 - C.erasureRisk E) * (1 - C.erasureRisk Eᶜ) =
      (1 / 4) ^ C.numLogical := by
  rw [erasureRisk, erasureRisk, sub_sub_cancel, sub_sub_cancel, ← pow_add,
    logicalCount_add_logicalCount_compl, pow_mul]
  norm_num

/-- **Complement tradeoff.** A bound uniform in the number of physical
qubits and valid also for degenerate stabilizers. -/
theorem erasureRisk_add_compl (E : Finset ι) :
    1 - (1 / 4 : ℝ) ^ C.numLogical ≤ C.erasureRisk E + C.erasureRisk Eᶜ := by
  rw [← C.erasureRisk_mul_compl E]
  nlinarith [mul_nonneg (C.erasureRisk_nonneg E) (C.erasureRisk_nonneg Eᶜ)]

/-- Average risk over independent erasures with the given rates. -/
noncomputable def meanErasureRisk (q : ι → ℝ) : ℝ :=
  ∑ E, C.erasureRisk E * faultWeight q E

theorem meanErasureRisk_mono {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hpq : ∀ i, p i ≤ q i) (hq : ∀ i, q i ≤ 1) :
    C.meanErasureRisk p ≤ C.meanErasureRisk q :=
  Percolation.sum_mul_faultWeight_mono C.erasureRisk_mono hp hpq hq

/-- **Paired channels.** The sum of the two optimal failure probabilities
for rates `p` and `1 - p` is at least `1 - 4 ^ (-k)`. -/
theorem meanErasureRisk_add_compl {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) :
    1 - (1 / 4 : ℝ) ^ C.numLogical ≤
      C.meanErasureRisk p + C.meanErasureRisk (fun i => 1 - p i) := by
  let e : Equiv.Perm (Finset ι) := Function.Involutive.toPerm compl compl_involutive
  have law (E : Finset ι) : faultWeight (fun i => 1 - p i) (e E) = faultWeight p E := by
    change faultWeight _ Eᶜ = _
    simp only [faultWeight, compl_compl, sub_sub_cancel, mul_comm]
  have h := sum_le_sum (s := univ) fun E _ =>
    mul_le_mul_of_nonneg_right (C.erasureRisk_add_compl E) (faultWeight_nonneg hp hp' E)
  simp only [← mul_sum, sum_faultWeight, mul_one, add_mul, sum_add_distrib] at h
  unfold meanErasureRisk
  rw [← Equiv.sum_comp e (fun E => C.erasureRisk E * faultWeight (fun i => 1 - p i) E)]
  simp_rw [law]
  exact h

/-- **Failure floor at half erasure.** If every site is erased with
probability at least one half, the dimension alone gives this obstruction. -/
theorem meanErasureRisk_ge_half {q : ι → ℝ} (hq : ∀ i, 1 / 2 ≤ q i) (hq' : ∀ i, q i ≤ 1) :
    (1 - (1 / 4 : ℝ) ^ C.numLogical) / 2 ≤ C.meanErasureRisk q := by
  have a := C.meanErasureRisk_add_compl (p := q) (fun i => by linarith [hq i]) hq'
  have b := C.meanErasureRisk_mono (p := fun i => 1 - q i) (q := q)
    (fun i => sub_nonneg.mpr (hq' i)) (fun i => by linarith [hq i]) hq'
  linarith

end StabCode
