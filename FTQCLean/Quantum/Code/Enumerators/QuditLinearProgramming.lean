/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Enumerators.LinearProgramming
import FTQCLean.Quantum.Code.Enumerators.QuditEnumerator

/-!
# The linear programming bound for qudit codes

Gottesman discusses the linear programming bounds for qubit codes only, remarking that "these
bounds can be generalized to apply to qudits" (Section 7.4, p. 118, and after Theorem 7.8). This
file proves the qudit linear programming bound for all codes on registers of any dimension
`d`, from the qudit versions of Theorems 7.7 and 7.8 of
`FTQCLean.Quantum.Code.Enumerators.QuditEnumerator`, and uses it beyond the quantum Singleton bound.

* `QCode.not_distGE_of_quditLP`: a dual certificate `wB` with `wB_j ≤ 0` for `j ≥ d'` and
  weights `w_i = ∑_j wB_j (K K_j(i) - dⁿ [i = j])` with `w_0 > 0`, `w_i ≥ 0` excludes a code of
  dimension `K` and distance `d'`.
* `QCode.not_distGE_three_of_card_eleven`: there is no `((11, K, 3))₃` code with `K ≥ 3⁷`, so no
  `[[11, 7, 3]]₃` code, although the quantum Singleton bound allows it.

The qudit shadow inequality (the qudit analogue of Theorem 7.9) is not formalized.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 7.4 (Theorems 7.7, 7.8 and the remarks on qudits); E. M. Rains, *Nonbinary quantum
codes*, IEEE Trans. Inform. Theory 45 (1999), 1827-1832.

## Main definitions

* `QCode.quditLPWeight`.

## Main statements

* `QCode.sum_quditWeightCoeff_mul_quditLPWeight`: the dual-primal pairing.
* `QCode.not_distGE_of_quditLP`, `QCode.not_distGE_of_quditLP_le`: the qudit LP bound.
* `QCode.not_distGE_three_of_card_eleven`, `QuditStabCode.not_distGE_three_of_card_eleven`.
-/

open Finset Module

namespace QCode

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weights of the qudit linear program with dual certificate `wB` for codes of dimension
`K` on `n` registers of dimension `d`:
`w_i = ∑_{j ≤ n} wB_j (K K_j(i) - dⁿ [i = j])`, with the Krawtchouk polynomials of the alphabet
of `d²` letters. -/
def quditLPWeight (d n K : ℕ) (wB : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ j ∈ range (n + 1),
    wB j * ((K : ℤ) * krawtchouk (d ^ 2 - 1) n j i - if i = j then (d : ℤ) ^ n else 0)

variable (Q : QCode (ι → ZMod d))

/-- **The dual-primal pairing of the qudit linear program**: by the qudit MacWilliams identity
`dⁿ B_j = K ∑_i A_i K_j(i)`, `∑_i A_i w_i = ∑_j wB_j dⁿ (B_j - A_j)`. -/
theorem sum_quditWeightCoeff_mul_quditLPWeight (wB : ℕ → ℤ) :
    ∑ i ∈ range (Fintype.card ι + 1), Q.quditWeightCoeff i *
        (quditLPWeight d (Fintype.card ι) (finrank ℂ Q) wB i : ℝ) =
      ∑ j ∈ range (Fintype.card ι + 1), (wB j : ℝ) *
        ((d : ℝ) ^ Fintype.card ι * (Q.quditDualWeightCoeff j - Q.quditWeightCoeff j)) := by
  set n := Fintype.card ι
  have hB : ∀ j ∈ range (n + 1), (d : ℝ) ^ n * (Q.quditDualWeightCoeff j - Q.quditWeightCoeff j) =
      ∑ i ∈ range (n + 1), Q.quditWeightCoeff i *
        ((finrank ℂ Q : ℝ) * (krawtchouk (d ^ 2 - 1) n j i : ℝ) -
          if i = j then (d : ℝ) ^ n else 0) := by
    intro j hj
    rw [mul_sub, Q.quditMacWilliams j]
    simp_rw [mul_sub, sum_sub_distrib, mul_ite, mul_zero]
    rw [sum_ite_eq' _ j (fun i => Q.quditWeightCoeff i * (d : ℝ) ^ n), ite_eq_left hj, mul_sum,
      mul_comm (Q.quditWeightCoeff j)]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  calc ∑ i ∈ range (n + 1), Q.quditWeightCoeff i *
        (quditLPWeight d n (finrank ℂ Q) wB i : ℝ)
      = ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), (wB j : ℝ) * (Q.quditWeightCoeff i *
          ((finrank ℂ Q : ℝ) * (krawtchouk (d ^ 2 - 1) n j i : ℝ) -
            if i = j then (d : ℝ) ^ n else 0)) := by
        refine sum_congr rfl fun i _ => ?_
        rw [quditLPWeight, Int.cast_sum, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        push_cast
        split_ifs <;> ring
    _ = ∑ j ∈ range (n + 1), (wB j : ℝ) * ∑ i ∈ range (n + 1), Q.quditWeightCoeff i *
          ((finrank ℂ Q : ℝ) * (krawtchouk (d ^ 2 - 1) n j i : ℝ) -
            if i = j then (d : ℝ) ^ n else 0) := by
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => by rw [mul_sum]
    _ = _ := sum_congr rfl fun j hj => by rw [hB j hj]

/-- **The linear programming bound for qudit codes** (Gottesman, Section 7.4, remark after
Theorem 7.8, p. 118: the bounds "can be generalized to apply to qudits"; Theorems 7.7 and 7.8 for
qudits). Let `Q` be a nonzero code of dimension `K` on `n` registers of dimension `d`. A
certificate `wB` with `wB_j ≤ 0` for `d' ≤ j ≤ n`, `w_0 > 0` and `w_i ≥ 0` for `0 < i ≤ n`,
`w = quditLPWeight d n K wB`, shows that `Q` does not have distance `d'`. The linear program uses
only `A_0 = 1`, `0 ≤ A_j ≤ B_j`, `A_j = B_j` for `j < d'` and the qudit MacWilliams identity,
which hold for all qudit codes. -/
theorem not_distGE_of_quditLP (hQ : Q ≠ ⊥) {d' : ℕ} (wB : ℕ → ℤ)
    (hwB : ∀ j ∈ range (Fintype.card ι + 1), d' ≤ j → wB j ≤ 0)
    (h0 : 0 < quditLPWeight d (Fintype.card ι) (finrank ℂ Q) wB 0)
    (hpos : ∀ i ∈ range (Fintype.card ι + 1), 0 < i →
      0 ≤ quditLPWeight d (Fintype.card ι) (finrank ℂ Q) wB i) :
    ¬ DistGE (X := fun _ : ι => ZMod d) Q d' := by
  intro hd
  set n := Fintype.card ι
  have hle : ∑ i ∈ range (n + 1), Q.quditWeightCoeff i *
      (quditLPWeight d n (finrank ℂ Q) wB i : ℝ) ≤ 0 := by
    rw [Q.sum_quditWeightCoeff_mul_quditLPWeight]
    refine sum_nonpos fun j hj => ?_
    by_cases hjd : j < d'
    · rw [hd.quditWeightCoeff_eq hjd, sub_self, mul_zero, mul_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hwB j hj (not_lt.1 hjd))
        (mul_nonneg (by positivity)
          (sub_nonneg.2 (Q.quditWeightCoeff_le_quditDualWeightCoeff j)))
  have hgt : 0 < ∑ i ∈ range (n + 1), Q.quditWeightCoeff i *
      (quditLPWeight d n (finrank ℂ Q) wB i : ℝ) := by
    rw [sum_range_succ']
    have hrest : 0 ≤ ∑ k ∈ range n,
        Q.quditWeightCoeff (k + 1) * (quditLPWeight d n (finrank ℂ Q) wB (k + 1) : ℝ) :=
      sum_nonneg fun k hk => by
        have := hpos (k + 1) (mem_range.2 (Nat.succ_lt_succ (mem_range.1 hk))) (Nat.succ_pos k)
        exact mul_nonneg (Q.quditWeightCoeff_nonneg _) (by exact_mod_cast this)
    have hzero : Q.quditWeightCoeff 0 * (quditLPWeight d n (finrank ℂ Q) wB 0 : ℝ) =
        (quditLPWeight d n (finrank ℂ Q) wB 0 : ℝ) := by
      rw [Q.quditWeightCoeff_zero hQ, one_mul]
    have h0' : (0 : ℝ) < quditLPWeight d n (finrank ℂ Q) wB 0 := by exact_mod_cast h0
    linarith
  linarith

/-- The qudit linear programming bound for codes of dimension at least `K ≥ 1`: such a code
contains a subcode of dimension exactly `K` and at least the same distance. -/
theorem not_distGE_of_quditLP_le {K d' : ℕ} (hK1 : 1 ≤ K) (hK : K ≤ finrank ℂ Q) (wB : ℕ → ℤ)
    (hwB : ∀ j ∈ range (Fintype.card ι + 1), d' ≤ j → wB j ≤ 0)
    (h0 : 0 < quditLPWeight d (Fintype.card ι) K wB 0)
    (hpos : ∀ i ∈ range (Fintype.card ι + 1), 0 < i →
      0 ≤ quditLPWeight d (Fintype.card ι) K wB i) :
    ¬ DistGE (X := fun _ : ι => ZMod d) Q d' := by
  intro hd
  obtain ⟨Q', hle, hQ'⟩ := exists_le_finrank_eq Q hK
  have hQ'0 : Q' ≠ ⊥ := by
    rintro rfl
    rw [finrank_bot] at hQ'
    omega
  exact not_distGE_of_quditLP Q' hQ'0 wB hwB (hQ' ▸ h0) (hQ' ▸ hpos) (hd.anti hle)

/-- **There is no `((11, K, 3))₃` qutrit code with `K ≥ 3⁷`**, although the quantum Singleton
bound `K ≤ 3^(n - 2 (d - 1))` allows `K = 3⁷`: the qudit linear program with the certificate
`wB = (37, 1, 1, 0, ...)` excludes it. In particular there is no `[[11, 7, 3]]₃` code (the length
bound `n ≤ q² + 1` for distance-three quantum MDS codes, here for `q = 3`). -/
theorem not_distGE_three_of_card_eleven (Q : QCode (ι → ZMod 3)) (hn : Fintype.card ι = 11)
    (hK : 3 ^ 7 ≤ finrank ℂ Q) : ¬ DistGE (X := fun _ : ι => ZMod 3) Q 3 := by
  let wB : ℕ → ℤ := fun j => match j with | 0 => 37 | 1 => 1 | 2 => 1 | _ => 0
  refine Q.not_distGE_of_quditLP_le (K := 3 ^ 7) (by norm_num) hK wB ?_ ?_ ?_ <;> rw [hn] <;>
    decide

end QCode

namespace QuditStabCode

/-- **There is no `[[11, 7, 3]]₃` qutrit stabilizer code** (more generally none with `k ≥ 7`). -/
theorem not_distGE_three_of_card_eleven {ι : Type*} [Fintype ι]
    (S : QuditStabCode 3 ι) (hn : Fintype.card ι = 11) (hk : 7 ≤ S.numLogical) :
    ¬ S.DistGE 3 := by
  classical
  rw [← distGE_codeSpace_iff]
  refine S.codeSpace.not_distGE_three_of_card_eleven hn ?_
  rw [finrank_codeSpace]
  exact Nat.pow_le_pow_right (by norm_num) hk

end QuditStabCode
