/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.WeightEnumerator
import FTQCLean.Stabilizer.Hilbert.Detection

/-!
# Linear programming bounds for general quantum codes

This file connects the weight enumerators of general quantum codes
(`FTQCLean.Quantum.Code.WeightEnumerator`) with those of stabilizer codes and uses them to rule
out codes by linear programming.

* **Propositions 7.5 and 7.6.** For the code space of a stabilizer `S`, the general
  coefficients `A_j`, `B_j` (Definitions 7.1, 7.2) are the numbers of elements of weight `j` of
  `S` and of `N̂(S)`, as counted in `FTQCLean.Stabilizer.MacWilliams`; the shadow coefficients
  `Sh_j` (Definition 7.4) count the Rains shadow of `FTQCLean.Stabilizer.ShadowEnumerator`.
  The first is computed from the projector `Π = 2^{-r} ∑_{M ∈ S} M` (eqs. (7.27)-(7.31)); the
  other two then follow from the general and the stabilizer MacWilliams identities.
* **Pure versus non-degenerate.** For stabilizer codes, purity (Definition 7.3) is the same as
  non-degeneracy.
* **The linear programming bound** (Section 7.4.4, eqs. (7.103)-(7.110)) for every code of
  dimension `K ≥ 2ⁿ⁻ʳ`, with the dual certificates `StabCode.shadowLPWeight` of the stabilizer
  case: the constraints used, Theorems 7.7-7.9, hold for all codes.
* **There is no `((3, 2, 2))` code** (Section 7.4.4, eqs. (7.111)-(7.123)), following the book:
  MacWilliams and Theorem 7.7 force `A(x) = 1 + 3x³` and `B(x) = 1 + 9x² + 6x³`, and then
  `Sh_0 = -1/2 < 0`. Consequently there is no `[[3, 1, 2]]` stabilizer code.
* Further general non-existence results from the certificates of the stabilizer case:
  no `((4, K, 3))` and no `((7, K, 4))`, `((8, K, 4))`, `((9, K, 4))`, `((10, K, 5))` code with
  `K ≥ 2`, and no `((7, K, 3))` code with `K ≥ 4`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 7.4: Propositions 7.5, 7.6, Definition 7.3, Section 7.4.4; E. M. Rains, *Quantum shadow
enumerators*, IEEE Trans. Inform. Theory 45 (1999), 2361-2366.

## Main statements

* `StabCode.weightCoeff_codeSpace`: Proposition 7.5.
* `StabCode.dualWeightCoeff_codeSpace`: Proposition 7.6.
* `StabCode.shadowCoeff_codeSpace`: the shadow coefficients of a stabilizer code.
* `StabCode.isPure_codeSpace_iff_not_isDegenerateFor`: pure is non-degenerate for stabilizer
  codes.
* `QCode.exists_hasParams_of_le`: a code of dimension at least `m` contains an `((n, m, d))`
  subcode.
* `QCode.not_distGE_of_shadowLP`, `QCode.not_distGE_of_shadowLP_le`: the linear programming
  bound for general codes.
* `QCode.weightCoeff_eq_of_hasParams_three_two_two`,
  `QCode.shadowCoeff_zero_eq_of_hasParams_three_two_two`, `QCode.not_hasParams_three_two_two`,
  `QCode.not_distGE_two_of_card_three`: there is no `((3, K, 2))` code with `K ≥ 2`.
* `StabCode.not_distGE_two_of_card_three`: there is no `[[3, k, 2]]` code with `k ≥ 1`.
* `QCode.not_distGE_three_of_card_four`, `QCode.not_distGE_three_of_card_seven`,
  `QCode.not_distGE_four_of_card_seven`, `QCode.not_distGE_four_of_card_eight`,
  `QCode.not_distGE_four_of_card_nine`, `QCode.not_distGE_five_of_card_ten`.
-/

open Matrix Finset Module

/-! ### Stabilizer codes: Propositions 7.5 and 7.6 -/

namespace StabCode

open Pauli QCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : StabCode ι)

/-- The values of the character `k ↦ i^k` have absolute value one. -/
theorem _root_.Pauli.normSq_phaseChar (a : ZMod 4) : Complex.normSq (phaseChar a) = 1 := by
  rw [phaseChar_apply, map_pow, Complex.normSq_I, one_pow]

/-- `|S|⁻¹ 2ⁿ = K`: the number of elements of a stabilizer times the dimension of its code space
is `2ⁿ`. -/
theorem inv_card_mul_two_pow :
    (Nat.card S : ℂ)⁻¹ * (2 : ℂ) ^ Fintype.card ι = (finrank ℂ S.codeSpace : ℂ) := by
  have h := S.finrank_codeSpace_mul_card
  have hcard : (Nat.card S : ℂ) ≠ 0 := by
    rw [S.card_eq]
    exact_mod_cast (pow_pos two_pos S.rank).ne'
  rw [inv_mul_eq_iff_eq_mul₀ hcard, mul_comm]
  exact_mod_cast h.symm

open Classical in
/-- The Pauli coefficients of the projector of a stabilizer code: `|tr (σ_v Π)|²` is `K²` when
`v` is the class of an element of the stabilizer and `0` otherwise (Gottesman, proof of
Proposition 7.5, eqs. (7.27)-(7.31)). -/
theorem normSq_trace_sigma_mul_projMatrix_codeSpace (v : Symp ι F2) :
    Complex.normSq (sigma v * S.codeSpace.projMatrix).trace =
      if v ∈ S.hat then (finrank ℂ S.codeSpace : ℝ) ^ 2 else 0 := by
  have hterm : ∀ P : Pauli ι, (sigma v * toMatrix P).trace =
      if v = P.toSymp then (2 : ℂ) ^ Fintype.card ι * phaseChar (P.phase - (herm v).phase)
      else 0 := by
    intro P
    rw [← conjTranspose_sigma v, sigma,
      GenPauli.trace_conjTranspose_mul_toMatrix phaseChar isPrimitive_phaseChar_toPhase,
      toSymp_herm, ZMod.card, Nat.cast_ofNat]
  rw [← S.projector_eq_projMatrix, projector, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.mul_sum, Matrix.trace_sum, smul_eq_mul]
  simp_rw [hterm]
  split_ifs with hv
  · obtain ⟨P₀, hP₀, rfl⟩ := mem_hat.1 hv
    rw [sum_eq_single P₀, ite_eq_left rfl, ← mul_assoc, inv_card_mul_two_pow, Complex.normSq_mul,
      Complex.normSq_natCast, normSq_phaseChar, mul_one, pow_two]
    · intro P hP hne
      rw [ite_eq_right]
      intro h
      exact hne (S.eq_of_toSymp_eq (mem_filter.1 hP).2 hP₀ h.symm)
    · intro h
      exact absurd (mem_filter.2 ⟨mem_univ _, hP₀⟩) h
  · rw [sum_eq_zero, mul_zero, map_zero]
    intro P hP
    rw [ite_eq_right]
    rintro rfl
    exact hv (toSymp_mem_hat (mem_filter.1 hP).2)

/-- **Proposition 7.5.** For the code space of a stabilizer `S`, the coefficient `A_j` of the
general weight enumerator (Definition 7.1) is the number of elements of `S` of weight `j`
(Gottesman, Proposition 7.5, eq. (7.26)). -/
theorem weightCoeff_codeSpace (j : ℕ) : S.codeSpace.weightCoeff j = S.weightCount j := by
  classical
  have hK : ((finrank ℂ S.codeSpace : ℝ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (by exact_mod_cast ((finrank_pos_iff _).2 S.codeSpace_ne_bot).ne')
  rw [weightCoeff]
  simp_rw [normSq_trace_sigma_mul_projMatrix_codeSpace]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_left_comm,
    inv_mul_cancel₀ hK, mul_one, weightCount, ← Set.ncard_coe_finset]
  congr 2
  ext v
  simp [and_comm]

/-- **Proposition 7.6.** For the code space of a stabilizer `S`, the coefficient `B_j` of the
general dual weight enumerator (Definition 7.2) is the number of classes of the normalizer
`N̂(S)` of weight `j` (Gottesman, Proposition 7.6, eq. (7.35)). The proof goes through the general
quantum MacWilliams identity (Theorem 7.8) and its stabilizer form. -/
theorem dualWeightCoeff_codeSpace (j : ℕ) :
    S.codeSpace.dualWeightCoeff j = S.dualWeightCount j := by
  have h := S.codeSpace.macWilliams j
  simp_rw [weightCoeff_codeSpace] at h
  rw [← S.macWilliams (R := ℝ) j, S.finrank_codeSpace, ← S.rank_add_numLogical, pow_add] at h
  push_cast at h
  have h2 : (2 : ℝ) ^ S.rank * 2 ^ S.numLogical ≠ 0 := by positivity
  apply mul_left_cancel₀ h2
  linear_combination h

/-- For the code space of a stabilizer `S`, the general shadow coefficient `Sh_j`
(Definition 7.4) is the number of elements of weight `j` of the Rains shadow of `S`. -/
theorem shadowCoeff_codeSpace (j : ℕ) : S.codeSpace.shadowCoeff j = S.shadowCount j := by
  have h := S.codeSpace.shadow_macWilliams j
  simp_rw [weightCoeff_codeSpace] at h
  rw [← S.shadow_macWilliams (R := ℝ) j, S.finrank_codeSpace, ← S.rank_add_numLogical,
    pow_add] at h
  push_cast at h
  have h2 : (2 : ℝ) ^ S.rank * 2 ^ S.numLogical ≠ 0 := by positivity
  apply mul_left_cancel₀ h2
  linear_combination h

/-- For a stabilizer code, purity in the sense of Definition 7.3 means that neither the
stabilizer nor the normalizer has classes of weight `0 < j < d`. -/
theorem isPure_codeSpace_iff {d : ℕ} :
    S.codeSpace.IsPure d ↔
      ∀ j, 0 < j → j < d → S.weightCount j = 0 ∧ S.dualWeightCount j = 0 := by
  simp only [IsPure, weightCoeff_codeSpace, dualWeightCoeff_codeSpace, Nat.cast_eq_zero]

/-- **For stabilizer codes, pure is the same as non-degenerate** (Gottesman, discussion after
Definition 7.3): a stabilizer of distance at least `2 t + 1` gives a pure code exactly when it
is not degenerate for errors of weight at most `t`. -/
theorem isPure_codeSpace_iff_not_isDegenerateFor {t : ℕ} (h : S.DistGE (2 * t + 1)) :
    S.codeSpace.IsPure (2 * t + 1) ↔ ¬ S.IsDegenerateFor t := by
  rw [isPure_codeSpace_iff, isDegenerateFor_iff_exists_weightCount_pos]
  have hB := distGE_iff_dualWeightCount_eq.1 h
  constructor
  · rintro hp ⟨j, hj, hjt, hpos⟩
    rw [(hp j hj (by omega)).1] at hpos
    exact lt_irrefl 0 hpos
  · intro hnd j hj hjd
    have hA : S.weightCount j = 0 := by
      by_contra hne
      exact hnd ⟨j, hj, by omega, Nat.pos_of_ne_zero hne⟩
    exact ⟨hA, by rw [hB j hj hjd, hA]⟩

end StabCode

/-! ### The linear programming bound for general codes -/

namespace QCode

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A subspace of dimension at least `m` contains a subspace of dimension exactly `m`. -/
theorem exists_le_finrank_eq {n : Type*} [Finite n] (Q : Submodule ℂ (n → ℂ)) {m : ℕ}
    (hm : m ≤ finrank ℂ Q) : ∃ Q' ≤ Q, finrank ℂ Q' = m := by
  let b := Module.finBasis ℂ Q
  let f : Fin m → (n → ℂ) := fun i => (b (Fin.castLE hm i) : n → ℂ)
  have hli : LinearIndependent ℂ f :=
    (b.linearIndependent.comp _ (Fin.castLE_injective hm)).map' Q.subtype Q.ker_subtype
  refine ⟨Submodule.span ℂ (Set.range f), Submodule.span_le.2 ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (b _).property
  · rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- A code of dimension at least `m` and distance at least `d` contains a code of dimension
exactly `m` and distance at least `d`. -/
theorem exists_hasParams_of_le {Q : QCode (ι → F2)} {d m : ℕ}
    (h : DistGE (X := fun _ : ι => F2) Q d) (hm : m ≤ finrank ℂ Q) :
    ∃ Q' ≤ Q, HasParams (X := fun _ : ι => F2) Q' m d := by
  obtain ⟨Q', hle, hQ'⟩ := exists_le_finrank_eq Q hm
  exact ⟨Q', hle, hQ', h.anti hle⟩

variable (Q : QCode (ι → F2))

/-- The MacWilliams identity for a code of dimension `K = 2ⁿ / 2ʳ`: `2ʳ B_j = ∑ A_i K_j(i)`. -/
theorem macWilliams_of_finrank_mul {r : ℕ} (hK : finrank ℂ Q * 2 ^ r = 2 ^ Fintype.card ι)
    (j : ℕ) :
    (2 : ℝ) ^ r * Q.dualWeightCoeff j = ∑ i ∈ range (Fintype.card ι + 1),
      Q.weightCoeff i * (krawtchouk 3 (Fintype.card ι) j i : ℝ) := by
  have h := Q.macWilliams j
  have hK' : (finrank ℂ Q : ℝ) * 2 ^ r = 2 ^ Fintype.card ι := by exact_mod_cast hK
  have hK0 : (finrank ℂ Q : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hK'
    exact pow_ne_zero _ two_ne_zero hK'.symm
  apply mul_left_cancel₀ hK0
  rw [← h, ← hK']
  ring

/-- The shadow identity for a code of dimension `K = 2ⁿ / 2ʳ`:
`2ʳ Sh_j = ∑ (-1)^i A_i K_j(i)`. -/
theorem shadow_macWilliams_of_finrank_mul {r : ℕ}
    (hK : finrank ℂ Q * 2 ^ r = 2 ^ Fintype.card ι) (j : ℕ) :
    (2 : ℝ) ^ r * Q.shadowCoeff j = ∑ i ∈ range (Fintype.card ι + 1),
      (-1) ^ i * Q.weightCoeff i * (krawtchouk 3 (Fintype.card ι) j i : ℝ) := by
  have h := Q.shadow_macWilliams j
  have hK' : (finrank ℂ Q : ℝ) * 2 ^ r = 2 ^ Fintype.card ι := by exact_mod_cast hK
  have hK0 : (finrank ℂ Q : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hK'
    exact pow_ne_zero _ two_ne_zero hK'.symm
  apply mul_left_cancel₀ hK0
  rw [← h, ← hK']
  ring

/-- The dual-primal pairing of the shadow linear program for a general code of dimension
`K = 2ⁿ / 2ʳ`, with the certificate weights `StabCode.shadowLPWeight` of the stabilizer case:
`∑_i A_i w_i = ∑_j wB_j 2ʳ (B_j - A_j) - ∑_j wS_j 2ʳ Sh_j`. -/
theorem sum_weightCoeff_mul_shadowLPWeight {r : ℕ}
    (hK : finrank ℂ Q * 2 ^ r = 2 ^ Fintype.card ι) (wB wS : ℕ → ℤ) :
    ∑ i ∈ range (Fintype.card ι + 1),
        Q.weightCoeff i * (StabCode.shadowLPWeight (Fintype.card ι) r wB wS i : ℝ) =
      ∑ j ∈ range (Fintype.card ι + 1),
          (wB j : ℝ) * ((2 : ℝ) ^ r * (Q.dualWeightCoeff j - Q.weightCoeff j)) -
        ∑ j ∈ range (Fintype.card ι + 1), (wS j : ℝ) * ((2 : ℝ) ^ r * Q.shadowCoeff j) := by
  set n := Fintype.card ι
  have hB : ∀ j ∈ range (n + 1), (2 : ℝ) ^ r * (Q.dualWeightCoeff j - Q.weightCoeff j) =
      ∑ i ∈ range (n + 1), Q.weightCoeff i *
        ((krawtchouk 3 n j i : ℝ) - if i = j then (2 : ℝ) ^ r else 0) := by
    intro j hj
    rw [mul_sub, Q.macWilliams_of_finrank_mul hK j]
    simp_rw [mul_sub, sum_sub_distrib, mul_ite, mul_zero]
    rw [sum_ite_eq' _ j (fun i => Q.weightCoeff i * (2 : ℝ) ^ r), ite_eq_left hj, mul_comm]
  have hS : ∀ j ∈ range (n + 1), (2 : ℝ) ^ r * Q.shadowCoeff j =
      ∑ i ∈ range (n + 1), Q.weightCoeff i * ((-1 : ℝ) ^ i * krawtchouk 3 n j i) := by
    intro j _
    rw [Q.shadow_macWilliams_of_finrank_mul hK j]
    exact sum_congr rfl fun i _ => by ring
  calc ∑ i ∈ range (n + 1), Q.weightCoeff i * (StabCode.shadowLPWeight n r wB wS i : ℝ)
      = ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), Q.weightCoeff i *
          ((wB j : ℝ) * ((krawtchouk 3 n j i : ℝ) - if i = j then (2 : ℝ) ^ r else 0) -
            (wS j : ℝ) * ((-1 : ℝ) ^ i * krawtchouk 3 n j i)) := by
        refine sum_congr rfl fun i _ => ?_
        rw [StabCode.shadowLPWeight, Int.cast_sum, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        push_cast
        split_ifs <;> ring
    _ = ∑ j ∈ range (n + 1), ∑ i ∈ range (n + 1),
          ((wB j : ℝ) * (Q.weightCoeff i *
              ((krawtchouk 3 n j i : ℝ) - if i = j then (2 : ℝ) ^ r else 0)) -
            (wS j : ℝ) * (Q.weightCoeff i * ((-1 : ℝ) ^ i * krawtchouk 3 n j i))) := by
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = ∑ j ∈ range (n + 1),
          ((wB j : ℝ) * ((2 : ℝ) ^ r * (Q.dualWeightCoeff j - Q.weightCoeff j)) -
            (wS j : ℝ) * ((2 : ℝ) ^ r * Q.shadowCoeff j)) := by
        refine sum_congr rfl fun j hj => ?_
        rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hB j hj, hS j hj]
    _ = _ := sum_sub_distrib _ _

/-- **The shadow linear programming bound for general quantum codes** (Gottesman,
Section 7.4.4, eqs. (7.103)-(7.110)). Let `Q` be a code on `n` qubits of dimension
`K = 2ⁿ / 2ʳ`. A certificate `(wB, wS)` with `wB j ≤ 0` for `d ≤ j ≤ n`, `wS j ≥ 0`,
`w_0 > 0` and `w_i ≥ 0` for `0 < i ≤ n`, where `w = StabCode.shadowLPWeight n r wB wS`, shows
that `Q` does not have distance `d`. The certificates are those of the stabilizer case
(`StabCode.not_distGE_of_shadowLP`): the linear program uses only Theorems 7.7, 7.8 and 7.9,
which hold for all codes. -/
theorem not_distGE_of_shadowLP {r d : ℕ} (hK : finrank ℂ Q * 2 ^ r = 2 ^ Fintype.card ι)
    (wB wS : ℕ → ℤ)
    (hwB : ∀ j ∈ range (Fintype.card ι + 1), d ≤ j → wB j ≤ 0)
    (hwS : ∀ j ∈ range (Fintype.card ι + 1), 0 ≤ wS j)
    (h0 : 0 < StabCode.shadowLPWeight (Fintype.card ι) r wB wS 0)
    (hpos : ∀ i ∈ range (Fintype.card ι + 1), 0 < i →
      0 ≤ StabCode.shadowLPWeight (Fintype.card ι) r wB wS i) :
    ¬ DistGE (X := fun _ : ι => F2) Q d := by
  intro hd
  set n := Fintype.card ι
  have hQ : Q ≠ ⊥ := by
    rintro rfl
    rw [finrank_bot, zero_mul] at hK
    exact pow_ne_zero _ two_ne_zero hK.symm
  have hle : ∑ i ∈ range (n + 1),
      Q.weightCoeff i * (StabCode.shadowLPWeight n r wB wS i : ℝ) ≤ 0 := by
    rw [Q.sum_weightCoeff_mul_shadowLPWeight hK]
    have hB_le : ∑ j ∈ range (n + 1),
        (wB j : ℝ) * ((2 : ℝ) ^ r * (Q.dualWeightCoeff j - Q.weightCoeff j)) ≤ 0 := by
      refine sum_nonpos fun j hj => ?_
      by_cases hjd : j < d
      · rw [hd.weightCoeff_eq hjd, sub_self, mul_zero, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hwB j hj (not_lt.1 hjd))
          (mul_nonneg (by positivity) (sub_nonneg.2 (Q.weightCoeff_le_dualWeightCoeff j)))
    have hS_ge : 0 ≤ ∑ j ∈ range (n + 1), (wS j : ℝ) * ((2 : ℝ) ^ r * Q.shadowCoeff j) :=
      sum_nonneg fun j hj => mul_nonneg (by exact_mod_cast hwS j hj)
        (mul_nonneg (by positivity) (Q.shadowCoeff_nonneg j))
    linarith
  have hgt : 0 < ∑ i ∈ range (n + 1),
      Q.weightCoeff i * (StabCode.shadowLPWeight n r wB wS i : ℝ) := by
    rw [sum_range_succ']
    have hrest : 0 ≤ ∑ k ∈ range n,
        Q.weightCoeff (k + 1) * (StabCode.shadowLPWeight n r wB wS (k + 1) : ℝ) :=
      sum_nonneg fun k hk => by
        have := hpos (k + 1) (mem_range.2 (Nat.succ_lt_succ (mem_range.1 hk))) (Nat.succ_pos k)
        exact mul_nonneg (Q.weightCoeff_nonneg _) (by exact_mod_cast this)
    have hzero : Q.weightCoeff 0 * (StabCode.shadowLPWeight n r wB wS 0 : ℝ) =
        (StabCode.shadowLPWeight n r wB wS 0 : ℝ) := by
      rw [Q.weightCoeff_zero hQ, one_mul]
    have h0' : (0 : ℝ) < StabCode.shadowLPWeight n r wB wS 0 := by exact_mod_cast h0
    linarith
  linarith

/-- The shadow linear programming bound for codes of dimension at least `2ⁿ⁻ʳ`: such a code
contains a subcode of dimension exactly `2ⁿ⁻ʳ` and the same distance. -/
theorem not_distGE_of_shadowLP_le {r d : ℕ} (hr : r ≤ Fintype.card ι)
    (hK : 2 ^ (Fintype.card ι - r) ≤ finrank ℂ Q) (wB wS : ℕ → ℤ)
    (hwB : ∀ j ∈ range (Fintype.card ι + 1), d ≤ j → wB j ≤ 0)
    (hwS : ∀ j ∈ range (Fintype.card ι + 1), 0 ≤ wS j)
    (h0 : 0 < StabCode.shadowLPWeight (Fintype.card ι) r wB wS 0)
    (hpos : ∀ i ∈ range (Fintype.card ι + 1), 0 < i →
      0 ≤ StabCode.shadowLPWeight (Fintype.card ι) r wB wS i) :
    ¬ DistGE (X := fun _ : ι => F2) Q d := by
  intro hd
  obtain ⟨Q', _, hQ'⟩ := exists_hasParams_of_le hd hK
  refine not_distGE_of_shadowLP Q' ?_ wB wS hwB hwS h0 hpos hQ'.distGE
  rw [hQ'.finrank_eq, ← pow_add, Nat.sub_add_cancel hr]

end QCode

/-! ### Section 7.4.4: there is no `((3, 2, 2))` code -/

namespace QCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → F2))

/-- The quaternary Krawtchouk polynomials for `n = 3` (Gottesman, eqs. (7.113)-(7.116)). -/
private theorem krawtchouk_three :
    (krawtchouk 3 3 0 0 = 1 ∧ krawtchouk 3 3 0 1 = 1 ∧ krawtchouk 3 3 0 2 = 1 ∧
      krawtchouk 3 3 0 3 = 1) ∧
    (krawtchouk 3 3 1 0 = 9 ∧ krawtchouk 3 3 1 1 = 5 ∧ krawtchouk 3 3 1 2 = 1 ∧
      krawtchouk 3 3 1 3 = -3) ∧
    (krawtchouk 3 3 2 0 = 27 ∧ krawtchouk 3 3 2 1 = 3 ∧ krawtchouk 3 3 2 2 = -5 ∧
      krawtchouk 3 3 2 3 = 3) ∧
    (krawtchouk 3 3 3 0 = 27 ∧ krawtchouk 3 3 3 1 = -9 ∧ krawtchouk 3 3 3 2 = 3 ∧
      krawtchouk 3 3 3 3 = -1) := by
  decide

/-- The four MacWilliams equations of a `((3, 2))` code (Gottesman, eqs. (7.111)-(7.116)):
`4 B_j = ∑_i K_j(i) A_i`. -/
theorem macWilliams_three_two (hn : Fintype.card ι = 3) (hK : finrank ℂ Q = 2) :
    4 * Q.dualWeightCoeff 0 =
        Q.weightCoeff 0 + Q.weightCoeff 1 + Q.weightCoeff 2 + Q.weightCoeff 3 ∧
      4 * Q.dualWeightCoeff 1 =
        9 * Q.weightCoeff 0 + 5 * Q.weightCoeff 1 + Q.weightCoeff 2 - 3 * Q.weightCoeff 3 ∧
      4 * Q.dualWeightCoeff 2 =
        27 * Q.weightCoeff 0 + 3 * Q.weightCoeff 1 - 5 * Q.weightCoeff 2 + 3 * Q.weightCoeff 3 ∧
      4 * Q.dualWeightCoeff 3 =
        27 * Q.weightCoeff 0 - 9 * Q.weightCoeff 1 + 3 * Q.weightCoeff 2 - Q.weightCoeff 3 := by
  obtain ⟨⟨k00, k01, k02, k03⟩, ⟨k10, k11, k12, k13⟩, ⟨k20, k21, k22, k23⟩,
    ⟨k30, k31, k32, k33⟩⟩ := krawtchouk_three
  have hK' : (finrank ℂ Q : ℝ) = 2 := by exact_mod_cast hK
  have h := fun j => Q.macWilliams j
  simp only [hn, hK', sum_range_succ, sum_range_zero, zero_add] at h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [k00, k01, k02, k03, k10, k11, k12, k13, k20, k21, k22, k23, k30, k31, k32, k33]
    at h0 h1 h2 h3
  push_cast at h0 h1 h2 h3
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The shadow equation `4 Sh_0 = A_0 - A_1 + A_2 - A_3` of a `((3, 2))` code
(Gottesman, eq. (7.121) at `x = 0`). -/
theorem shadow_macWilliams_three_two_zero (hn : Fintype.card ι = 3) (hK : finrank ℂ Q = 2) :
    4 * Q.shadowCoeff 0 =
      Q.weightCoeff 0 - Q.weightCoeff 1 + Q.weightCoeff 2 - Q.weightCoeff 3 := by
  have hK' : (finrank ℂ Q : ℝ) = 2 := by exact_mod_cast hK
  have h := Q.shadow_macWilliams 0
  simp only [hn, hK', sum_range_succ, sum_range_zero, zero_add, krawtchouk_zero_left] at h
  push_cast at h
  linarith

/-- **A `((3, 2, 2))` code would have weight enumerator `A(x) = 1 + 3x³` and dual weight
enumerator `B(x) = 1 + 9x² + 6x³`** (Gottesman, Section 7.4.4, eqs. (7.117)-(7.120) and the
text after them): the quantum MacWilliams identity with Theorem 7.7 alone does not rule out
the parameters, but determines the enumerators. -/
theorem weightCoeff_eq_of_hasParams_three_two_two (hn : Fintype.card ι = 3)
    (h : HasParams (X := fun _ : ι => F2) Q 2 2) :
    Q.weightCoeff 0 = 1 ∧ Q.weightCoeff 1 = 0 ∧ Q.weightCoeff 2 = 0 ∧ Q.weightCoeff 3 = 3 ∧
      Q.dualWeightCoeff 0 = 1 ∧ Q.dualWeightCoeff 1 = 0 ∧ Q.dualWeightCoeff 2 = 9 ∧
        Q.dualWeightCoeff 3 = 6 := by
  have hQ : Q ≠ ⊥ := by
    rintro rfl
    have := h.finrank_eq
    rw [finrank_bot] at this
    omega
  obtain ⟨h0, h1, h2, h3⟩ := Q.macWilliams_three_two hn h.finrank_eq
  have hA0 := Q.weightCoeff_zero hQ
  have hB0 := Q.dualWeightCoeff_zero hQ
  have hB1 : Q.weightCoeff 1 = Q.dualWeightCoeff 1 := h.distGE.weightCoeff_eq (by norm_num)
  have hA1 := Q.weightCoeff_nonneg 1
  have hA2 := Q.weightCoeff_nonneg 2
  -- equations (7.117) and (7.118)
  have e117 : Q.weightCoeff 1 + Q.weightCoeff 2 + Q.weightCoeff 3 = 3 := by linarith
  have e118 : Q.weightCoeff 1 + Q.weightCoeff 2 - 3 * Q.weightCoeff 3 = -9 := by linarith
  have hA3 : Q.weightCoeff 3 = 3 := by linarith
  have hA1' : Q.weightCoeff 1 = 0 := by linarith
  have hA2' : Q.weightCoeff 2 = 0 := by linarith
  refine ⟨hA0, hA1', hA2', hA3, hB0, by linarith, by linarith, by linarith⟩

/-- A `((3, 2, 2))` code would have `Sh_0 = -1/2` (Gottesman, eqs. (7.121)-(7.123)). -/
theorem shadowCoeff_zero_eq_of_hasParams_three_two_two (hn : Fintype.card ι = 3)
    (h : HasParams (X := fun _ : ι => F2) Q 2 2) : Q.shadowCoeff 0 = -1 / 2 := by
  obtain ⟨hA0, hA1, hA2, hA3, -⟩ := Q.weightCoeff_eq_of_hasParams_three_two_two hn h
  have hS := Q.shadow_macWilliams_three_two_zero hn h.finrank_eq
  rw [hA0, hA1, hA2, hA3] at hS
  linarith

/-- **There is no `((3, 2, 2))` code** (Gottesman, Section 7.4.4): the shadow coefficient
`Sh_0` would be `-1/2`, against the shadow inequality `Sh_0 ≥ 0` of Theorem 7.9. The code is
allowed by the quantum Singleton bound. -/
theorem not_hasParams_three_two_two (hn : Fintype.card ι = 3) :
    ¬ HasParams (X := fun _ : ι => F2) Q 2 2 := fun h => by
  have h1 := Q.shadowCoeff_zero_eq_of_hasParams_three_two_two hn h
  have h2 := Q.shadowCoeff_nonneg 0
  linarith

/-- There is no `((3, K, 2))` code with `K ≥ 2`: a code of three qubits and distance two
encodes at most one state. -/
theorem not_distGE_two_of_card_three (hn : Fintype.card ι = 3) (hK : 2 ≤ finrank ℂ Q) :
    ¬ DistGE (X := fun _ : ι => F2) Q 2 := fun hd => by
  obtain ⟨Q', _, hQ'⟩ := exists_hasParams_of_le hd hK
  exact Q'.not_hasParams_three_two_two hn hQ'

/-- The same result from an explicit dual certificate of the shadow linear program. -/
theorem not_distGE_two_of_card_three' (hn : Fintype.card ι = 3) (hK : 2 ≤ finrank ℂ Q) :
    ¬ DistGE (X := fun _ : ι => F2) Q 2 := by
  let wB : ℕ → ℤ := fun j => match j with | 0 => 1 | 1 => 1 | _ => 0
  let wS : ℕ → ℤ := fun j => match j with | 0 => 2 | _ => 0
  refine Q.not_distGE_of_shadowLP_le (r := 2) (by omega) (by rw [hn]; simpa using hK) wB wS
    ?_ ?_ ?_ ?_ <;> rw [hn] <;> decide

/-- There is no `((3, K, 3))` code with `K ≥ 2`. -/
theorem not_distGE_three_of_card_three (hn : Fintype.card ι = 3) (hK : 2 ≤ finrank ℂ Q) :
    ¬ DistGE (X := fun _ : ι => F2) Q 3 := fun hd =>
  Q.not_distGE_two_of_card_three hn hK (hd.mono (by norm_num))

/-! ### Further non-existence results for general codes -/

/-- There is no `((4, K, 3))` code with `K ≥ 2` (general codes, not only stabilizer codes). -/
theorem not_distGE_three_of_card_four (hn : Fintype.card ι = 4) (hK : 2 ≤ finrank ℂ Q) :
    ¬ DistGE (X := fun _ : ι => F2) Q 3 := by
  let wB : ℕ → ℤ := fun j => match j with | 0 => 6 | 1 => 1 | 2 => 1 | _ => 0
  let wS : ℕ → ℤ := fun _ => 0
  refine Q.not_distGE_of_shadowLP_le (r := 3) (by omega) (by rw [hn]; simpa using hK) wB wS
    ?_ ?_ ?_ ?_ <;> rw [hn] <;> decide

/-- There is no `((7, K, 3))` code with `K ≥ 4`. -/
theorem not_distGE_three_of_card_seven (hn : Fintype.card ι = 7) (hK : 4 ≤ finrank ℂ Q) :
    ¬ DistGE (X := fun _ : ι => F2) Q 3 := by
  let wB : ℕ → ℤ := fun j => match j with | 0 => 5 | 1 => 2 | 2 => 1 | _ => 0
  let wS : ℕ → ℤ := fun j => match j with | 0 => 2 | 1 => 2 | _ => 0
  refine Q.not_distGE_of_shadowLP_le (r := 5) (by omega) (by rw [hn]; simpa using hK) wB wS
    ?_ ?_ ?_ ?_ <;> rw [hn] <;> decide

/-- There is no `((7, K, 4))` code with `K ≥ 2`. -/
theorem not_distGE_four_of_card_seven (hn : Fintype.card ι = 7) (hK : 2 ≤ finrank ℂ Q) :
    ¬ DistGE (X := fun _ : ι => F2) Q 4 := by
  let wB : ℕ → ℤ := fun j => match j with | 0 => 13 | 1 => 7 | 2 => 3 | 3 => 1 | _ => 0
  let wS : ℕ → ℤ := fun j => match j with | 0 => 8 | _ => 0
  refine Q.not_distGE_of_shadowLP_le (r := 6) (by omega) (by rw [hn]; simpa using hK) wB wS
    ?_ ?_ ?_ ?_ <;> rw [hn] <;> decide

/-- There is no `((8, K, 4))` code with `K ≥ 2`. -/
theorem not_distGE_four_of_card_eight (hn : Fintype.card ι = 8) (hK : 2 ≤ finrank ℂ Q) :
    ¬ DistGE (X := fun _ : ι => F2) Q 4 := by
  let wB : ℕ → ℤ := fun j => match j with | 0 => 8 | 1 => 5 | 2 => 2 | 3 => 1 | _ => 0
  let wS : ℕ → ℤ := fun j => match j with | 1 => 4 | _ => 0
  refine Q.not_distGE_of_shadowLP_le (r := 7) (by omega) (by rw [hn]; simpa using hK) wB wS
    ?_ ?_ ?_ ?_ <;> rw [hn] <;> decide

/-- There is no `((9, K, 4))` code with `K ≥ 2`. -/
theorem not_distGE_four_of_card_nine (hn : Fintype.card ι = 9) (hK : 2 ≤ finrank ℂ Q) :
    ¬ DistGE (X := fun _ : ι => F2) Q 4 := by
  let wB : ℕ → ℤ := fun j => match j with | 0 => 4 | 1 => 4 | 2 => 1 | 3 => 1 | _ => 0
  let wS : ℕ → ℤ := fun j => match j with | 0 => 8 | 2 => 2 | _ => 0
  refine Q.not_distGE_of_shadowLP_le (r := 8) (by omega) (by rw [hn]; simpa using hK) wB wS
    ?_ ?_ ?_ ?_ <;> rw [hn] <;> decide

/-- There is no `((10, K, 5))` code with `K ≥ 2`. -/
theorem not_distGE_five_of_card_ten (hn : Fintype.card ι = 10) (hK : 2 ≤ finrank ℂ Q) :
    ¬ DistGE (X := fun _ : ι => F2) Q 5 := by
  let wB : ℕ → ℤ := fun j =>
    match j with | 0 => 390 | 1 => 128 | 2 => 88 | 3 => 33 | 4 => 13 | _ => 0
  let wS : ℕ → ℤ := fun j => match j with | 2 => 16 | 3 => 12 | _ => 0
  refine Q.not_distGE_of_shadowLP_le (r := 9) (by omega) (by rw [hn]; simpa using hK) wB wS
    ?_ ?_ ?_ ?_ <;> rw [hn] <;> decide

end QCode

namespace StabCode

variable {ι : Type*} [Fintype ι]

/-- **There is no `[[3, k, 2]]` stabilizer code with `k ≥ 1`** (Gottesman, Section 7.4.4,
"it is easy to show that there is no `[[3, 1, 2]]` stabilizer code"), as a consequence of the
general result for `((3, 2, 2))` codes. -/
theorem not_distGE_two_of_card_three (S : StabCode ι) (hn : Fintype.card ι = 3)
    (hk : 1 ≤ S.numLogical) : ¬ S.DistGE 2 := by
  classical
  rw [← distGE_codeSpace_iff]
  refine S.codeSpace.not_distGE_two_of_card_three hn ?_
  rw [finrank_codeSpace]
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ S.numLogical := Nat.pow_le_pow_right two_pos hk

end StabCode
