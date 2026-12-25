/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Delsarte
import FTQCLean.Stabilizer.CSS
import FTQCLean.Codes.Quantum.ReedMuller

/-!
# The shortest CSS codes with transversal Clifford group at distances `5`, `7` and `9`

A self-dual CSS code (`C_X = C_Z = C`) whose code `C` is doubly even has the transversal gates
`H^{⊗n}` and `S^{⊗n}`, which generate the logical Clifford group of one logical qubit
(`FTQCLean.FT.Transversal`). Jain et al. (arXiv:2408.12752) build such codes from doubly-even
self-dual classical codes, `[[7, 1, 3]]`, `[[17, 1, 5]]`, `[[23, 1, 7]]`, …, and conjecture that
these codes are the smallest with transversal Clifford group at their distances.

This file proves, for every self-dual doubly-even CSS code with one logical qubit:
`seventeen_le_card` (`d ≥ 5` forces `n ≥ 17`), `twentyThree_le_card` (`d ≥ 7` forces `n ≥ 23`)
and `fortyOne_le_card` (`d ≥ 9` forces `n ≥ 41`). With the `[[17, 1, 5]]`, `[[23, 1, 7]]` and
`[[41, 1, 9]]` codes (`FTQCLean.Codes.Quantum.DoublyEven41` for the last) these are the exact
smallest lengths. At distances `5` and `7` this agrees with the conjecture of Jain et al.; at
distance `9` the smallest code, of length `41`, is not of their form (their smallest code with
`d ≥ 9` has `47` qubits).

**Proof.** With `n = 2m + 1` and `C^⊥ = C ⊕ ⟨1⟩` (`lp_data`), the counts `A_w` of the words of `C`
of weight `w` vanish unless `4 ∣ w` and `w ≤ n - d` (the logical operators `1 + c` have weight
`n - wt(c) ≥ d`), `A_0 = 1`, and the MacWilliams identities in coefficient form
(`sum_krawtchouk`, proved from Delsarte's expansion of the Krawtchouk polynomials and a
character sum) read `∑_w A_w K_k(w) = 2^m (A_k + A_{n-k})` (`lp_eq`). For every odd `n` below the
bound the identities with `k ≤ 4` (`k ≤ 7` at distance `9`) are inconsistent; at distance `9`
the lengths `25, 31, 33, 39` also need `A_4 ≥ 0`. `omega` checks each case (`contra_n_d`).

## Not proved here

Non-CSS stabilizer codes, and CSS codes whose transversal Clifford gates are not the uniform
`H^{⊗n}`, `S^{⊗n}`, are not covered. We did not find these bounds in the literature; they may
follow from classifications of self-dual codes of length at most `22`, which we did not check.
-/

open Finset

namespace TransversalCliffordLength

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sgn_eq (a b : F2) : Delsarte.sgn a b = (-1) ^ (a * b).val := by
  revert a b
  decide

theorem neg_one_pow_eq (n : ℕ) : ((-1 : ℤ) ^ n) = if ((n : F2) = 0) then 1 else -1 := by
  rcases Nat.even_or_odd n with h | h
  · have hc : ((n : F2) = 0) := by
      obtain ⟨k, rfl⟩ := h
      push_cast
      rw [← two_mul]
      exact mul_eq_zero_of_left (by decide) _
    simp [h.neg_one_pow, hc]
  · have hc : ¬ ((n : F2) = 0) := by
      obtain ⟨k, rfl⟩ := h
      push_cast
      rw [show (2 * (k : F2) + 1) = 1 by
        rw [show (2 : F2) = 0 by decide, zero_mul, zero_add]]
      decide
    simp [h.neg_one_pow, hc]

omit [DecidableEq ι] in
/-- `∏ (-1)^{z_i u_i} = (-1)^{z · u}`. -/
theorem prod_sgn (z u : ι → F2) :
    ∏ i, Delsarte.sgn (z i) (u i) = if z ⬝ᵥ u = 0 then 1 else -1 := by
  simp only [sgn_eq]
  rw [prod_pow_eq_pow_sum, neg_one_pow_eq]
  congr 2
  rw [dotProduct, Nat.cast_sum]
  exact sum_congr rfl fun i _ => ZMod.natCast_zmod_val _

open Classical in
/-- **Character sums over a linear code.** -/
theorem sum_char (C : LinearCode F2 ι) (u : ι → F2) :
    ∑ c : C, (if (c : ι → F2) ⬝ᵥ u = 0 then (1 : ℤ) else -1) =
      if u ∈ C.dual then (Fintype.card C : ℤ) else 0 := by
  split_ifs with hu
  · rw [Fintype.card_eq_sum_ones, Nat.cast_sum]
    refine sum_congr rfl fun c _ => ?_
    simp [LinearCode.mem_dual.1 hu c c.property]
  · rw [LinearCode.mem_dual] at hu
    push Not at hu
    obtain ⟨c0, hc0, hne⟩ := hu
    have h1 : c0 ⬝ᵥ u = 1 := by
      generalize c0 ⬝ᵥ u = a at hne
      revert a
      decide
    set f : C → ℤ := fun c => if (c : ι → F2) ⬝ᵥ u = 0 then (1 : ℤ) else -1
    have hre : ∑ c : C, f (c + ⟨c0, hc0⟩) = ∑ c : C, f c :=
      Fintype.sum_equiv (Equiv.addRight (⟨c0, hc0⟩ : C)) _ _ fun c => rfl
    have hneg : ∀ c : C, f (c + ⟨c0, hc0⟩) = - f c := by
      intro c
      simp only [f, Submodule.coe_add, add_dotProduct, h1]
      generalize (c : ι → F2) ⬝ᵥ u = a
      revert a
      decide
    simp only [hneg, sum_neg_distrib] at hre
    change ∑ c : C, f c = 0
    linarith

open Classical in
/-- **The MacWilliams identity, coefficient form.** -/
theorem sum_krawtchouk (C : LinearCode F2 ι) (k : ℕ) :
    ∑ c ∈ univ.filter (· ∈ C), (krawtchouk 1 (Fintype.card ι) k (hammingNorm c) : ℤ) =
      Fintype.card C * #{u : ι → F2 | u ∈ C.dual ∧ hammingNorm u = k} := by
  rw [sum_subtype (univ.filter (· ∈ C)) (p := (· ∈ C)) (fun x => by simp)]
  change ∑ c : C, (krawtchouk 1 (Fintype.card ι) k (hammingNorm (c : ι → F2)) : ℤ) = _
  simp only [Delsarte.krawtchouk_eq_sum, prod_sgn]
  rw [sum_comm]
  simp only [sum_char]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm, filter_filter]
  congr 3
  ext u
  simp [and_comm]

open Classical in
/-- The number of codewords of weight `w`. -/
noncomputable def count (C : LinearCode F2 ι) (w : ℕ) : ℕ :=
  #{c : ι → F2 | c ∈ C ∧ hammingNorm c = w}

open Classical in
theorem sum_filter_eq_sum_count (C : LinearCode F2 ι) (f : ℕ → ℤ) :
    ∑ c ∈ univ.filter (· ∈ C), f (hammingNorm c) =
      ∑ w ∈ range (Fintype.card ι + 1), (count C w : ℤ) * f w := by
  rw [← sum_fiberwise_of_maps_to (g := hammingNorm) (t := range (Fintype.card ι + 1))
    (fun c _ => by simpa [Nat.lt_succ_iff] using hammingNorm_le_card_fintype)]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_congr rfl fun c hc => by rw [(mem_filter.1 hc).2], sum_const, nsmul_eq_mul, count,
    filter_filter]

omit [Fintype ι] [DecidableEq ι] in
theorem vadd_self (x : ι → F2) : x + x = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (x i)

omit [Fintype ι] [DecidableEq ι] in
theorem mem_sup_one_iff {C : LinearCode F2 ι} {u : ι → F2} :
    u ∈ C ⊔ Submodule.span F2 {(1 : ι → F2)} ↔ u ∈ C ∨ 1 + u ∈ C := by
  constructor
  · intro h
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 h
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rcases F2.eq_zero_or_eq_one a with rfl | rfl
    · left
      simpa using hy
    · right
      have : (1 : ι → F2) + (y + (1 : F2) • 1) = y := by
        rw [one_smul, add_comm y, ← add_assoc, vadd_self, zero_add]
      rwa [this]
  · rintro (h | h)
    · exact Submodule.mem_sup_left h
    · have : u = (1 + u) + 1 := by
        rw [add_comm (1 : ι → F2) u, add_assoc, vadd_self, add_zero]
      rw [this]
      exact Submodule.add_mem _ (Submodule.mem_sup_left h)
        (Submodule.mem_sup_right (Submodule.subset_span rfl))

open Classical in
/-- **The dual is the code and its complement.** -/
theorem card_dual_filter (C : LinearCode F2 ι) (h1 : (1 : ι → F2) ∉ C)
    (hdual : C.dual = C ⊔ Submodule.span F2 {(1 : ι → F2)}) {k : ℕ}
    (hk : k ≤ Fintype.card ι) :
    #{u : ι → F2 | u ∈ C.dual ∧ hammingNorm u = k} =
      count C k + count C (Fintype.card ι - k) := by
  have hsplit : (univ.filter fun u : ι → F2 => u ∈ C.dual ∧ hammingNorm u = k) =
      (univ.filter fun u : ι → F2 => u ∈ C ∧ hammingNorm u = k) ∪
        (univ.filter fun u : ι → F2 => 1 + u ∈ C ∧ hammingNorm u = k) := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_union, hdual, mem_sup_one_iff]
    tauto
  have hdisj : Disjoint (univ.filter fun u : ι → F2 => u ∈ C ∧ hammingNorm u = k)
      (univ.filter fun u : ι → F2 => 1 + u ∈ C ∧ hammingNorm u = k) := by
    rw [disjoint_filter]
    rintro u - ⟨hu, -⟩ ⟨hu', -⟩
    apply h1
    have : (1 : ι → F2) = (1 + u) + u := by
      rw [add_assoc, vadd_self, add_zero]
    rw [this]
    exact C.add_mem hu' hu
  rw [hsplit, card_union_of_disjoint hdisj, count, count]
  congr 1
  refine card_nbij' (fun u => 1 + u) (fun c => 1 + c) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hu ⊢
    refine ⟨hu.1, ?_⟩
    have := hammingNorm_one_add_add_hammingNorm u
    omega
  · intro c hc
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hc ⊢
    refine ⟨by rw [← add_assoc, vadd_self, zero_add]; exact hc.1, ?_⟩
    have := hammingNorm_one_add_add_hammingNorm c
    omega
  · intro u _
    simp [← add_assoc, vadd_self]
  · intro c _
    simp [← add_assoc, vadd_self]

open Classical in
/-- **The linear program.** For a code `C` with `C^⊥ = C ⊔ ⟨1⟩` and `|C| = 2^m`, the weight
counts satisfy `∑_w A_w K_k(w) = 2^m (A_k + A_{n-k})`. -/
theorem lp_eq (C : LinearCode F2 ι) (h1 : (1 : ι → F2) ∉ C)
    (hdual : C.dual = C ⊔ Submodule.span F2 {(1 : ι → F2)}) {m : ℕ}
    (hC : Fintype.card C = 2 ^ m) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    ∑ w ∈ range (Fintype.card ι + 1), (count C w : ℤ) * krawtchouk 1 (Fintype.card ι) k w =
      2 ^ m * ((count C k : ℤ) + count C (Fintype.card ι - k)) := by
  rw [← sum_filter_eq_sum_count C (fun w => krawtchouk 1 (Fintype.card ι) k w),
    sum_krawtchouk, card_dual_filter C h1 hdual hk, hC]
  push_cast
  ring

/-! ### The cases -/

theorem contra_5_5 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 5, ∑ w ∈ range (5 + 1), A w * krawtchouk 1 5 k w =
      2 ^ 2 * (A k + A (5 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 5 - 5) → A w = 0) : False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4
  simp only [
    hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 4 (by decide), hz 5 (by decide),
    zero_mul, add_zero]
    at e0 e1 e2 e3 e4
  simp only [
    show krawtchouk 1 5 0 0 = 1 from by decide, show krawtchouk 1 5 1 0 = 5 from by decide,
    show krawtchouk 1 5 2 0 = 10 from by decide, show krawtchouk 1 5 3 0 = 10 from by decide,
    show krawtchouk 1 5 4 0 = 5 from by decide]
    at e0 e1 e2 e3 e4
  omega

theorem contra_7_5 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 7, ∑ w ∈ range (7 + 1), A w * krawtchouk 1 7 k w =
      2 ^ 3 * (A k + A (7 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 7 - 5) → A w = 0) : False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4
  simp only [
    hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 4 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4
  simp only [
    show krawtchouk 1 7 0 0 = 1 from by decide, show krawtchouk 1 7 1 0 = 7 from by decide,
    show krawtchouk 1 7 2 0 = 21 from by decide, show krawtchouk 1 7 3 0 = 35 from by decide,
    show krawtchouk 1 7 4 0 = 35 from by decide]
    at e0 e1 e2 e3 e4
  omega

theorem contra_9_5 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 9, ∑ w ∈ range (9 + 1), A w * krawtchouk 1 9 k w =
      2 ^ 4 * (A k + A (9 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 9 - 5) → A w = 0) : False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4
  simp only [
    hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide), hz 6 (by decide),
    hz 7 (by decide), hz 8 (by decide), hz 9 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4
  simp only [
    show krawtchouk 1 9 0 0 = 1 from by decide, show krawtchouk 1 9 0 4 = 1 from by decide,
    show krawtchouk 1 9 1 0 = 9 from by decide, show krawtchouk 1 9 1 4 = 1 from by decide,
    show krawtchouk 1 9 2 0 = 36 from by decide, show krawtchouk 1 9 2 4 = -4 from by decide,
    show krawtchouk 1 9 3 0 = 84 from by decide, show krawtchouk 1 9 3 4 = -4 from by decide,
    show krawtchouk 1 9 4 0 = 126 from by decide, show krawtchouk 1 9 4 4 = 6 from by decide]
    at e0 e1 e2 e3 e4
  omega

theorem contra_11_5 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 11, ∑ w ∈ range (11 + 1), A w * krawtchouk 1 11 k w =
      2 ^ 5 * (A k + A (11 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 11 - 5) → A w = 0) : False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4
  simp only [
    hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide), hz 6 (by decide),
    hz 7 (by decide), hz 8 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    zero_mul, add_zero]
    at e0 e1 e2 e3 e4
  simp only [
    show krawtchouk 1 11 0 0 = 1 from by decide, show krawtchouk 1 11 0 4 = 1 from by decide,
    show krawtchouk 1 11 1 0 = 11 from by decide, show krawtchouk 1 11 1 4 = 3 from by decide,
    show krawtchouk 1 11 2 0 = 55 from by decide, show krawtchouk 1 11 2 4 = -1 from by decide,
    show krawtchouk 1 11 3 0 = 165 from by decide, show krawtchouk 1 11 3 4 = -11 from by decide,
    show krawtchouk 1 11 4 0 = 330 from by decide, show krawtchouk 1 11 4 4 = -6 from by decide]
    at e0 e1 e2 e3 e4
  omega

theorem contra_13_5 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 13, ∑ w ∈ range (13 + 1), A w * krawtchouk 1 13 k w =
      2 ^ 6 * (A k + A (13 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 13 - 5) → A w = 0) : False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4
  simp only [
    hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide), hz 6 (by decide),
    hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide), hz 12 (by decide),
    hz 13 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4
  simp only [
    show krawtchouk 1 13 0 0 = 1 from by decide, show krawtchouk 1 13 0 4 = 1 from by decide,
    show krawtchouk 1 13 0 8 = 1 from by decide, show krawtchouk 1 13 1 0 = 13 from by decide,
    show krawtchouk 1 13 1 4 = 5 from by decide, show krawtchouk 1 13 1 8 = -3 from by decide,
    show krawtchouk 1 13 2 0 = 78 from by decide, show krawtchouk 1 13 2 4 = 6 from by decide,
    show krawtchouk 1 13 2 8 = -2 from by decide, show krawtchouk 1 13 3 0 = 286 from by decide,
    show krawtchouk 1 13 3 4 = -10 from by decide, show krawtchouk 1 13 3 8 = 14 from by decide,
    show krawtchouk 1 13 4 0 = 715 from by decide, show krawtchouk 1 13 4 4 = -29 from by decide,
    show krawtchouk 1 13 4 8 = -5 from by decide]
    at e0 e1 e2 e3 e4
  omega

theorem contra_15_5 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 15, ∑ w ∈ range (15 + 1), A w * krawtchouk 1 15 k w =
      2 ^ 7 * (A k + A (15 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 15 - 5) → A w = 0) : False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4
  simp only [
    hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide), hz 6 (by decide),
    hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide), hz 12 (by decide),
    hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4
  simp only [
    show krawtchouk 1 15 0 0 = 1 from by decide, show krawtchouk 1 15 0 4 = 1 from by decide,
    show krawtchouk 1 15 0 8 = 1 from by decide, show krawtchouk 1 15 1 0 = 15 from by decide,
    show krawtchouk 1 15 1 4 = 7 from by decide, show krawtchouk 1 15 1 8 = -1 from by decide,
    show krawtchouk 1 15 2 0 = 105 from by decide, show krawtchouk 1 15 2 4 = 17 from by decide,
    show krawtchouk 1 15 2 8 = -7 from by decide, show krawtchouk 1 15 3 0 = 455 from by decide,
    show krawtchouk 1 15 3 4 = 7 from by decide, show krawtchouk 1 15 3 8 = 7 from by decide,
    show krawtchouk 1 15 4 0 = 1365 from by decide, show krawtchouk 1 15 4 4 = -43 from by decide,
    show krawtchouk 1 15 4 8 = 21 from by decide]
    at e0 e1 e2 e3 e4
  omega

theorem contra_7_7 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 7, ∑ w ∈ range (7 + 1), A w * krawtchouk 1 7 k w =
      2 ^ 3 * (A k + A (7 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 7 - 7) → A w = 0) : False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4
  simp only [
    hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 4 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4
  simp only [
    show krawtchouk 1 7 0 0 = 1 from by decide, show krawtchouk 1 7 1 0 = 7 from by decide,
    show krawtchouk 1 7 2 0 = 21 from by decide, show krawtchouk 1 7 3 0 = 35 from by decide,
    show krawtchouk 1 7 4 0 = 35 from by decide]
    at e0 e1 e2 e3 e4
  omega

theorem contra_9_7 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 9, ∑ w ∈ range (9 + 1), A w * krawtchouk 1 9 k w =
      2 ^ 4 * (A k + A (9 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 9 - 7) → A w = 0) : False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4
  simp only [
    hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 4 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 8 (by decide), hz 9 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4
  simp only [
    show krawtchouk 1 9 0 0 = 1 from by decide, show krawtchouk 1 9 1 0 = 9 from by decide,
    show krawtchouk 1 9 2 0 = 36 from by decide, show krawtchouk 1 9 3 0 = 84 from by decide,
    show krawtchouk 1 9 4 0 = 126 from by decide]
    at e0 e1 e2 e3 e4
  omega

theorem contra_11_7 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 11, ∑ w ∈ range (11 + 1), A w * krawtchouk 1 11 k w =
      2 ^ 5 * (A k + A (11 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 11 - 7) → A w = 0) : False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4
  simp only [
    hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide), hz 6 (by decide),
    hz 7 (by decide), hz 8 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    zero_mul, add_zero]
    at e0 e1 e2 e3 e4
  simp only [
    show krawtchouk 1 11 0 0 = 1 from by decide, show krawtchouk 1 11 0 4 = 1 from by decide,
    show krawtchouk 1 11 1 0 = 11 from by decide, show krawtchouk 1 11 1 4 = 3 from by decide,
    show krawtchouk 1 11 2 0 = 55 from by decide, show krawtchouk 1 11 2 4 = -1 from by decide,
    show krawtchouk 1 11 3 0 = 165 from by decide, show krawtchouk 1 11 3 4 = -11 from by decide,
    show krawtchouk 1 11 4 0 = 330 from by decide, show krawtchouk 1 11 4 4 = -6 from by decide]
    at e0 e1 e2 e3 e4
  omega

theorem contra_13_7 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 13, ∑ w ∈ range (13 + 1), A w * krawtchouk 1 13 k w =
      2 ^ 6 * (A k + A (13 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 13 - 7) → A w = 0) : False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4
  simp only [
    hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide), hz 6 (by decide),
    hz 7 (by decide), hz 8 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 12 (by decide), hz 13 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4
  simp only [
    show krawtchouk 1 13 0 0 = 1 from by decide, show krawtchouk 1 13 0 4 = 1 from by decide,
    show krawtchouk 1 13 1 0 = 13 from by decide, show krawtchouk 1 13 1 4 = 5 from by decide,
    show krawtchouk 1 13 2 0 = 78 from by decide, show krawtchouk 1 13 2 4 = 6 from by decide,
    show krawtchouk 1 13 3 0 = 286 from by decide, show krawtchouk 1 13 3 4 = -10 from by decide,
    show krawtchouk 1 13 4 0 = 715 from by decide, show krawtchouk 1 13 4 4 = -29 from by decide]
    at e0 e1 e2 e3 e4
  omega

theorem contra_15_7 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 15, ∑ w ∈ range (15 + 1), A w * krawtchouk 1 15 k w =
      2 ^ 7 * (A k + A (15 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 15 - 7) → A w = 0) : False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4
  simp only [
    hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide), hz 6 (by decide),
    hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide), hz 12 (by decide),
    hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4
  simp only [
    show krawtchouk 1 15 0 0 = 1 from by decide, show krawtchouk 1 15 0 4 = 1 from by decide,
    show krawtchouk 1 15 0 8 = 1 from by decide, show krawtchouk 1 15 1 0 = 15 from by decide,
    show krawtchouk 1 15 1 4 = 7 from by decide, show krawtchouk 1 15 1 8 = -1 from by decide,
    show krawtchouk 1 15 2 0 = 105 from by decide, show krawtchouk 1 15 2 4 = 17 from by decide,
    show krawtchouk 1 15 2 8 = -7 from by decide, show krawtchouk 1 15 3 0 = 455 from by decide,
    show krawtchouk 1 15 3 4 = 7 from by decide, show krawtchouk 1 15 3 8 = 7 from by decide,
    show krawtchouk 1 15 4 0 = 1365 from by decide, show krawtchouk 1 15 4 4 = -43 from by decide,
    show krawtchouk 1 15 4 8 = 21 from by decide]
    at e0 e1 e2 e3 e4
  omega

theorem contra_17_7 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 17, ∑ w ∈ range (17 + 1), A w * krawtchouk 1 17 k w =
      2 ^ 8 * (A k + A (17 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 17 - 7) → A w = 0) : False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4
  simp only [
    hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide), hz 6 (by decide),
    hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide), hz 12 (by decide),
    hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 16 (by decide), hz 17 (by decide),
    zero_mul, add_zero]
    at e0 e1 e2 e3 e4
  simp only [
    show krawtchouk 1 17 0 0 = 1 from by decide, show krawtchouk 1 17 0 4 = 1 from by decide,
    show krawtchouk 1 17 0 8 = 1 from by decide, show krawtchouk 1 17 1 0 = 17 from by decide,
    show krawtchouk 1 17 1 4 = 9 from by decide, show krawtchouk 1 17 1 8 = 1 from by decide,
    show krawtchouk 1 17 2 0 = 136 from by decide, show krawtchouk 1 17 2 4 = 32 from by decide,
    show krawtchouk 1 17 2 8 = -8 from by decide, show krawtchouk 1 17 3 0 = 680 from by decide,
    show krawtchouk 1 17 3 4 = 48 from by decide, show krawtchouk 1 17 3 8 = -8 from by decide,
    show krawtchouk 1 17 4 0 = 2380 from by decide, show krawtchouk 1 17 4 4 = -12 from by decide,
    show krawtchouk 1 17 4 8 = 28 from by decide]
    at e0 e1 e2 e3 e4
  omega

theorem contra_19_7 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 19, ∑ w ∈ range (19 + 1), A w * krawtchouk 1 19 k w =
      2 ^ 9 * (A k + A (19 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 19 - 7) → A w = 0) : False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4
  simp only [
    hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide), hz 6 (by decide),
    hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide), hz 13 (by decide),
    hz 14 (by decide), hz 15 (by decide), hz 16 (by decide), hz 17 (by decide), hz 18 (by decide),
    hz 19 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4
  simp only [
    show krawtchouk 1 19 0 0 = 1 from by decide, show krawtchouk 1 19 0 4 = 1 from by decide,
    show krawtchouk 1 19 0 8 = 1 from by decide, show krawtchouk 1 19 0 12 = 1 from by decide,
    show krawtchouk 1 19 1 0 = 19 from by decide, show krawtchouk 1 19 1 4 = 11 from by decide,
    show krawtchouk 1 19 1 8 = 3 from by decide, show krawtchouk 1 19 1 12 = -5 from by decide,
    show krawtchouk 1 19 2 0 = 171 from by decide, show krawtchouk 1 19 2 4 = 51 from by decide,
    show krawtchouk 1 19 2 8 = -5 from by decide, show krawtchouk 1 19 2 12 = 3 from by decide,
    show krawtchouk 1 19 3 0 = 969 from by decide, show krawtchouk 1 19 3 4 = 121 from by decide,
    show krawtchouk 1 19 3 8 = -23 from by decide, show krawtchouk 1 19 3 12 = 25 from by decide,
    show krawtchouk 1 19 4 0 = 3876 from by decide, show krawtchouk 1 19 4 4 = 116 from by decide,
    show krawtchouk 1 19 4 8 = 4 from by decide, show krawtchouk 1 19 4 12 = -44 from by decide]
    at e0 e1 e2 e3 e4
  omega

theorem contra_21_7 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 21, ∑ w ∈ range (21 + 1), A w * krawtchouk 1 21 k w =
      2 ^ 10 * (A k + A (21 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 21 - 7) → A w = 0) : False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4
  simp only [
    hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide), hz 6 (by decide),
    hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide), hz 13 (by decide),
    hz 14 (by decide), hz 15 (by decide), hz 16 (by decide), hz 17 (by decide), hz 18 (by decide),
    hz 19 (by decide), hz 20 (by decide), hz 21 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4
  simp only [
    show krawtchouk 1 21 0 0 = 1 from by decide, show krawtchouk 1 21 0 4 = 1 from by decide,
    show krawtchouk 1 21 0 8 = 1 from by decide, show krawtchouk 1 21 0 12 = 1 from by decide,
    show krawtchouk 1 21 1 0 = 21 from by decide, show krawtchouk 1 21 1 4 = 13 from by decide,
    show krawtchouk 1 21 1 8 = 5 from by decide, show krawtchouk 1 21 1 12 = -3 from by decide,
    show krawtchouk 1 21 2 0 = 210 from by decide, show krawtchouk 1 21 2 4 = 74 from by decide,
    show krawtchouk 1 21 2 8 = 2 from by decide, show krawtchouk 1 21 2 12 = -6 from by decide,
    show krawtchouk 1 21 3 0 = 1330 from by decide, show krawtchouk 1 21 3 4 = 234 from by decide,
    show krawtchouk 1 21 3 8 = -30 from by decide, show krawtchouk 1 21 3 12 = 26 from by decide,
    show krawtchouk 1 21 4 0 = 5985 from by decide, show krawtchouk 1 21 4 4 = 409 from by decide,
    show krawtchouk 1 21 4 8 = -47 from by decide, show krawtchouk 1 21 4 12 = 9 from by decide]
    at e0 e1 e2 e3 e4
  omega

/-! ### Codes with transversal Clifford group -/

open Classical in
/-- **The data of the linear program** for a self-dual doubly-even CSS code with one logical qubit
and `X`-distance at least `d`, on `n` qubits: `n = 2m + 1`, `d ≤ n`, the weight counts `A_w` of
`C_X` satisfy `A_0 = 1`, vanish unless `4 ∣ w` and `w ≤ n - d`, and satisfy the MacWilliams
equations of `lp_eq`. -/
theorem lp_data (Q : CSSCode ι) (hSD : Q.IsSelfDual) (hDE : Q.IsDoublyEven)
    (hk : Q.toStabCode.numLogical = 1) {d : ℕ} (hd : Q.XDistGE d) :
    ∃ m, Fintype.card ι = 2 * m + 1 ∧ d ≤ Fintype.card ι ∧
      (fun w => (count Q.C_X w : ℤ)) 0 = 1 ∧
      (∀ w, ¬ (4 ∣ w ∧ w ≤ Fintype.card ι - d) → (count Q.C_X w : ℤ) = 0) ∧
      ∀ k ≤ Fintype.card ι, ∑ w ∈ range (Fintype.card ι + 1),
        (count Q.C_X w : ℤ) * krawtchouk 1 (Fintype.card ι) k w =
          2 ^ m * ((count Q.C_X k : ℤ) + count Q.C_X (Fintype.card ι - k)) := by
  set C := Q.C_X with hCdef
  set n := Fintype.card ι with hn
  have hZ : Q.C_Z = C := hSD.symm
  -- dimensions
  have hadd := Q.numLogical_toStabCode_add
  rw [hk, hZ] at hadd
  set m := Module.finrank F2 C
  have hn2 : n = 2 * m + 1 := by omega
  have hcard : Fintype.card C = 2 ^ m := by
    rw [Module.card_eq_pow_finrank (K := F2), ZMod.card]
  -- the all-ones vector
  have hw1 : hammingNorm (1 : ι → F2) = n := by simp [hammingNorm, hn]
  have h1mem : (1 : ι → F2) ∈ C.dual := by
    rw [LinearCode.mem_dual]
    intro x hx
    have h4 := hDE x hx
    rw [dotProduct, show (∑ i, x i * (1 : ι → F2) i) = ∑ i, x i by simp,
      sum_zmod_two_eq_hammingNorm]
    obtain ⟨t, ht⟩ := h4
    rw [ht]
    push_cast
    rw [show (4 : F2) = 0 by decide, zero_mul]
  have h1not : (1 : ι → F2) ∉ C := by
    intro h
    have := hDE _ h
    rw [hw1] at this
    omega
  -- the dual
  have hdual : C.dual = C ⊔ Submodule.span F2 {(1 : ι → F2)} := by
    have h1ne : (1 : ι → F2) ≠ 0 := fun h0 => h1not (h0 ▸ C.zero_mem)
    have hle : C ⊔ Submodule.span F2 {(1 : ι → F2)} ≤ C.dual :=
      sup_le (by have := Q.orth; rwa [hZ] at this)
        ((Submodule.span_singleton_le_iff_mem _ _).2 h1mem)
    have hinf : C ⊓ Submodule.span F2 {(1 : ι → F2)} = ⊥ := by
      refine eq_bot_iff.2 fun v hv => ?_
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv.2
      rcases F2.eq_zero_or_eq_one c with rfl | rfl
      · simp
      · rw [one_smul] at hv
        exact absurd hv.1 h1not
    have hdd := LinearCode.finrank_dual_add_finrank C
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq C (Submodule.span F2 {(1 : ι → F2)})
    rw [hinf, finrank_bot, add_zero, finrank_span_singleton h1ne] at hsup
    have hfr : Module.finrank F2 ↥(C ⊔ Submodule.span F2 {(1 : ι → F2)}) =
        Module.finrank F2 C.dual := by
      rw [← hn] at hdd
      omega
    exact (Submodule.eq_of_le_of_finrank_eq hle hfr).symm
  -- the distance
  have hwt : ∀ c ∈ C, hammingNorm c ≤ n - d ∧ d ≤ n := by
    intro c hc
    have hmem : 1 + c ∈ Q.C_Z.dual := by
      rw [hZ, hdual]
      exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.subset_span rfl))
        (Submodule.mem_sup_left hc)
    have hnot : 1 + c ∉ Q.C_X := by
      intro h
      apply h1not
      have : (1 : ι → F2) = (1 + c) + c := by rw [add_assoc, vadd_self, add_zero]
      rw [this]
      exact C.add_mem h hc
    have hge : d ≤ hammingNorm (1 + c) := by
      by_contra hlt
      exact hnot (hd _ hmem (not_le.1 hlt))
    have := hammingNorm_one_add_add_hammingNorm c
    rw [← hn] at this
    omega
  refine ⟨m, hn2, (hwt 0 C.zero_mem).2, ?_, ?_, fun k hk => lp_eq C h1not hdual hcard hk⟩
  · have : (univ.filter fun c : ι → F2 => c ∈ C ∧ hammingNorm c = 0) = {0} := by
      ext c
      simp only [mem_filter, mem_univ, true_and, mem_singleton, hammingNorm_eq_zero]
      constructor
      · exact fun h => h.2
      · rintro rfl
        exact ⟨C.zero_mem, rfl⟩
    change ((count C 0 : ℕ) : ℤ) = 1
    rw [count, this, card_singleton, Nat.cast_one]
  · intro w hw
    have : (univ.filter fun c : ι → F2 => c ∈ C ∧ hammingNorm c = w) = ∅ := by
      ext c
      simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
      intro hc hcw
      exact hw ⟨hcw ▸ hDE c hc, hcw ▸ (hwt c hc).1⟩
    change ((count C w : ℕ) : ℤ) = 0
    rw [count, this, card_empty, Nat.cast_zero]

omit [DecidableEq ι] in
/-- **A self-dual doubly-even CSS code with one logical qubit and distance at least `5` has at
least `17` qubits**, so the `[[17, 1, 5]]` color code is the smallest. -/
theorem seventeen_le_card (Q : CSSCode ι) (hSD : Q.IsSelfDual) (hDE : Q.IsDoublyEven)
    (hk : Q.toStabCode.numLogical = 1) (hd : Q.XDistGE 5) : 17 ≤ Fintype.card ι := by
  classical
  obtain ⟨m, hn, hdn, h0, hz, hE⟩ := lp_data Q hSD hDE hk hd
  generalize Fintype.card ι = n at hn hdn hz hE ⊢
  by_contra hlt
  have : n = 5 ∨ n = 7 ∨ n = 9 ∨ n = 11 ∨ n = 13 ∨ n = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain rfl : m = 2 := by omega
    exact contra_5_5 _ hE h0 hz
  · obtain rfl : m = 3 := by omega
    exact contra_7_5 _ hE h0 hz
  · obtain rfl : m = 4 := by omega
    exact contra_9_5 _ hE h0 hz
  · obtain rfl : m = 5 := by omega
    exact contra_11_5 _ hE h0 hz
  · obtain rfl : m = 6 := by omega
    exact contra_13_5 _ hE h0 hz
  · obtain rfl : m = 7 := by omega
    exact contra_15_5 _ hE h0 hz

omit [DecidableEq ι] in
/-- **A self-dual doubly-even CSS code with one logical qubit and distance at least `7` has at
least `23` qubits**, so the `[[23, 1, 7]]` Golay code is the smallest. -/
theorem twentyThree_le_card (Q : CSSCode ι) (hSD : Q.IsSelfDual) (hDE : Q.IsDoublyEven)
    (hk : Q.toStabCode.numLogical = 1) (hd : Q.XDistGE 7) : 23 ≤ Fintype.card ι := by
  classical
  obtain ⟨m, hn, hdn, h0, hz, hE⟩ := lp_data Q hSD hDE hk hd
  generalize Fintype.card ι = n at hn hdn hz hE ⊢
  by_contra hlt
  have : n = 7 ∨ n = 9 ∨ n = 11 ∨ n = 13 ∨ n = 15 ∨ n = 17 ∨ n = 19 ∨ n = 21 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain rfl : m = 3 := by omega
    exact contra_7_7 _ hE h0 hz
  · obtain rfl : m = 4 := by omega
    exact contra_9_7 _ hE h0 hz
  · obtain rfl : m = 5 := by omega
    exact contra_11_7 _ hE h0 hz
  · obtain rfl : m = 6 := by omega
    exact contra_13_7 _ hE h0 hz
  · obtain rfl : m = 7 := by omega
    exact contra_15_7 _ hE h0 hz
  · obtain rfl : m = 8 := by omega
    exact contra_17_7 _ hE h0 hz
  · obtain rfl : m = 9 := by omega
    exact contra_19_7 _ hE h0 hz
  · obtain rfl : m = 10 := by omega
    exact contra_21_7 _ hE h0 hz

/-! ### Distance `9` -/

theorem contra_9_9 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 9, ∑ w ∈ range (9 + 1), A w * krawtchouk 1 9 k w =
      2 ^ 4 * (A k + A (9 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 9 - 9) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  have e5 := hE 5 (by norm_num)
  have e6 := hE 6 (by norm_num)
  have e7 := hE 7 (by norm_num)
  have n4 := hnn 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [
    hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 4 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 8 (by decide), hz 9 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [
    show krawtchouk 1 9 0 0 = 1 from by decide, show krawtchouk 1 9 1 0 = 9 from by decide,
    show krawtchouk 1 9 2 0 = 36 from by decide, show krawtchouk 1 9 3 0 = 84 from by decide,
    show krawtchouk 1 9 4 0 = 126 from by decide, show krawtchouk 1 9 5 0 = 126 from by decide,
    show krawtchouk 1 9 6 0 = 84 from by decide, show krawtchouk 1 9 7 0 = 36 from by decide]
    at e0 e1 e2 e3 e4 e5 e6 e7
  omega

theorem contra_11_9 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 11, ∑ w ∈ range (11 + 1), A w * krawtchouk 1 11 k w =
      2 ^ 5 * (A k + A (11 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 11 - 9) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  have e5 := hE 5 (by norm_num)
  have e6 := hE 6 (by norm_num)
  have e7 := hE 7 (by norm_num)
  have n4 := hnn 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [
    hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 4 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 8 (by decide), hz 9 (by decide), hz 10 (by decide),
    hz 11 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [
    show krawtchouk 1 11 0 0 = 1 from by decide, show krawtchouk 1 11 1 0 = 11 from by decide,
    show krawtchouk 1 11 2 0 = 55 from by decide, show krawtchouk 1 11 3 0 = 165 from by decide,
    show krawtchouk 1 11 4 0 = 330 from by decide, show krawtchouk 1 11 5 0 = 462 from by decide,
    show krawtchouk 1 11 6 0 = 462 from by decide, show krawtchouk 1 11 7 0 = 330 from by decide]
    at e0 e1 e2 e3 e4 e5 e6 e7
  omega

theorem contra_13_9 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 13, ∑ w ∈ range (13 + 1), A w * krawtchouk 1 13 k w =
      2 ^ 6 * (A k + A (13 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 13 - 9) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  have e5 := hE 5 (by norm_num)
  have e6 := hE 6 (by norm_num)
  have e7 := hE 7 (by norm_num)
  have n4 := hnn 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [
    hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide), hz 6 (by decide),
    hz 7 (by decide), hz 8 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 12 (by decide), hz 13 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [
    show krawtchouk 1 13 0 0 = 1 from by decide, show krawtchouk 1 13 0 4 = 1 from by decide,
    show krawtchouk 1 13 1 0 = 13 from by decide, show krawtchouk 1 13 1 4 = 5 from by decide,
    show krawtchouk 1 13 2 0 = 78 from by decide, show krawtchouk 1 13 2 4 = 6 from by decide,
    show krawtchouk 1 13 3 0 = 286 from by decide, show krawtchouk 1 13 3 4 = -10 from by decide,
    show krawtchouk 1 13 4 0 = 715 from by decide, show krawtchouk 1 13 4 4 = -29 from by decide,
    show krawtchouk 1 13 5 0 = 1287 from by decide, show krawtchouk 1 13 5 4 = -9 from by decide,
    show krawtchouk 1 13 6 0 = 1716 from by decide, show krawtchouk 1 13 6 4 = 36 from by decide,
    show krawtchouk 1 13 7 0 = 1716 from by decide, show krawtchouk 1 13 7 4 = 36 from by decide]
    at e0 e1 e2 e3 e4 e5 e6 e7
  omega

theorem contra_15_9 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 15, ∑ w ∈ range (15 + 1), A w * krawtchouk 1 15 k w =
      2 ^ 7 * (A k + A (15 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 15 - 9) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  have e5 := hE 5 (by norm_num)
  have e6 := hE 6 (by norm_num)
  have e7 := hE 7 (by norm_num)
  have n4 := hnn 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [
    hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide), hz 6 (by decide),
    hz 7 (by decide), hz 8 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 12 (by decide), hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [
    show krawtchouk 1 15 0 0 = 1 from by decide, show krawtchouk 1 15 0 4 = 1 from by decide,
    show krawtchouk 1 15 1 0 = 15 from by decide, show krawtchouk 1 15 1 4 = 7 from by decide,
    show krawtchouk 1 15 2 0 = 105 from by decide, show krawtchouk 1 15 2 4 = 17 from by decide,
    show krawtchouk 1 15 3 0 = 455 from by decide, show krawtchouk 1 15 3 4 = 7 from by decide,
    show krawtchouk 1 15 4 0 = 1365 from by decide, show krawtchouk 1 15 4 4 = -43 from by decide,
    show krawtchouk 1 15 5 0 = 3003 from by decide, show krawtchouk 1 15 5 4 = -77 from by decide,
    show krawtchouk 1 15 6 0 = 5005 from by decide, show krawtchouk 1 15 6 4 = -11 from by decide,
    show krawtchouk 1 15 7 0 = 6435 from by decide, show krawtchouk 1 15 7 4 = 99 from by decide]
    at e0 e1 e2 e3 e4 e5 e6 e7
  omega

theorem contra_17_9 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 17, ∑ w ∈ range (17 + 1), A w * krawtchouk 1 17 k w =
      2 ^ 8 * (A k + A (17 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 17 - 9) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  have e5 := hE 5 (by norm_num)
  have e6 := hE 6 (by norm_num)
  have e7 := hE 7 (by norm_num)
  have n4 := hnn 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [
    hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide), hz 6 (by decide),
    hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide), hz 12 (by decide),
    hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 16 (by decide), hz 17 (by decide),
    zero_mul, add_zero]
    at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [
    show krawtchouk 1 17 0 0 = 1 from by decide, show krawtchouk 1 17 0 4 = 1 from by decide,
    show krawtchouk 1 17 0 8 = 1 from by decide, show krawtchouk 1 17 1 0 = 17 from by decide,
    show krawtchouk 1 17 1 4 = 9 from by decide, show krawtchouk 1 17 1 8 = 1 from by decide,
    show krawtchouk 1 17 2 0 = 136 from by decide, show krawtchouk 1 17 2 4 = 32 from by decide,
    show krawtchouk 1 17 2 8 = -8 from by decide, show krawtchouk 1 17 3 0 = 680 from by decide,
    show krawtchouk 1 17 3 4 = 48 from by decide, show krawtchouk 1 17 3 8 = -8 from by decide,
    show krawtchouk 1 17 4 0 = 2380 from by decide, show krawtchouk 1 17 4 4 = -12 from by decide,
    show krawtchouk 1 17 4 8 = 28 from by decide, show krawtchouk 1 17 5 0 = 6188 from by decide,
    show krawtchouk 1 17 5 4 = -156 from by decide, show krawtchouk 1 17 5 8 = 28 from by decide,
    show krawtchouk 1 17 6 0 = 12376 from by decide, show krawtchouk 1 17 6 4 = -208 from by decide,
    show krawtchouk 1 17 6 8 = -56 from by decide, show krawtchouk 1 17 7 0 = 19448 from by decide,
    show krawtchouk 1 17 7 4 = 0 from by decide, show krawtchouk 1 17 7 8 = -56 from by decide]
    at e0 e1 e2 e3 e4 e5 e6 e7
  omega

theorem contra_19_9 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 19, ∑ w ∈ range (19 + 1), A w * krawtchouk 1 19 k w =
      2 ^ 9 * (A k + A (19 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 19 - 9) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  have e5 := hE 5 (by norm_num)
  have e6 := hE 6 (by norm_num)
  have e7 := hE 7 (by norm_num)
  have n4 := hnn 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [
    hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide), hz 6 (by decide),
    hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide), hz 12 (by decide),
    hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 16 (by decide), hz 17 (by decide),
    hz 18 (by decide), hz 19 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [
    show krawtchouk 1 19 0 0 = 1 from by decide, show krawtchouk 1 19 0 4 = 1 from by decide,
    show krawtchouk 1 19 0 8 = 1 from by decide, show krawtchouk 1 19 1 0 = 19 from by decide,
    show krawtchouk 1 19 1 4 = 11 from by decide, show krawtchouk 1 19 1 8 = 3 from by decide,
    show krawtchouk 1 19 2 0 = 171 from by decide, show krawtchouk 1 19 2 4 = 51 from by decide,
    show krawtchouk 1 19 2 8 = -5 from by decide, show krawtchouk 1 19 3 0 = 969 from by decide,
    show krawtchouk 1 19 3 4 = 121 from by decide, show krawtchouk 1 19 3 8 = -23 from by decide,
    show krawtchouk 1 19 4 0 = 3876 from by decide, show krawtchouk 1 19 4 4 = 116 from by decide,
    show krawtchouk 1 19 4 8 = 4 from by decide, show krawtchouk 1 19 5 0 = 11628 from by decide,
    show krawtchouk 1 19 5 4 = -132 from by decide, show krawtchouk 1 19 5 8 = 76 from by decide,
    show krawtchouk 1 19 6 0 = 27132 from by decide, show krawtchouk 1 19 6 4 = -532 from by decide,
    show krawtchouk 1 19 6 8 = 28 from by decide, show krawtchouk 1 19 7 0 = 50388 from by decide,
    show krawtchouk 1 19 7 4 = -572 from by decide, show krawtchouk 1 19 7 8 = -140 from by decide]
    at e0 e1 e2 e3 e4 e5 e6 e7
  omega

theorem contra_21_9 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 21, ∑ w ∈ range (21 + 1), A w * krawtchouk 1 21 k w =
      2 ^ 10 * (A k + A (21 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 21 - 9) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  have e5 := hE 5 (by norm_num)
  have e6 := hE 6 (by norm_num)
  have e7 := hE 7 (by norm_num)
  have n4 := hnn 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [
    hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide), hz 6 (by decide),
    hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide), hz 13 (by decide),
    hz 14 (by decide), hz 15 (by decide), hz 16 (by decide), hz 17 (by decide), hz 18 (by decide),
    hz 19 (by decide), hz 20 (by decide), hz 21 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [
    show krawtchouk 1 21 0 0 = 1 from by decide, show krawtchouk 1 21 0 4 = 1 from by decide,
    show krawtchouk 1 21 0 8 = 1 from by decide, show krawtchouk 1 21 0 12 = 1 from by decide,
    show krawtchouk 1 21 1 0 = 21 from by decide, show krawtchouk 1 21 1 4 = 13 from by decide,
    show krawtchouk 1 21 1 8 = 5 from by decide, show krawtchouk 1 21 1 12 = -3 from by decide,
    show krawtchouk 1 21 2 0 = 210 from by decide, show krawtchouk 1 21 2 4 = 74 from by decide,
    show krawtchouk 1 21 2 8 = 2 from by decide, show krawtchouk 1 21 2 12 = -6 from by decide,
    show krawtchouk 1 21 3 0 = 1330 from by decide, show krawtchouk 1 21 3 4 = 234 from by decide,
    show krawtchouk 1 21 3 8 = -30 from by decide, show krawtchouk 1 21 3 12 = 26 from by decide,
    show krawtchouk 1 21 4 0 = 5985 from by decide, show krawtchouk 1 21 4 4 = 409 from by decide,
    show krawtchouk 1 21 4 8 = -47 from by decide, show krawtchouk 1 21 4 12 = 9 from by decide,
    show krawtchouk 1 21 5 0 = 20349 from by decide, show krawtchouk 1 21 5 4 = 221 from by decide,
    show krawtchouk 1 21 5 8 = 61 from by decide, show krawtchouk 1 21 5 12 = -99 from by decide,
    show krawtchouk 1 21 6 0 = 54264 from by decide, show krawtchouk 1 21 6 4 = -680 from by decide,
    show krawtchouk 1 21 6 8 = 184 from by decide, show krawtchouk 1 21 6 12 = 24 from by decide,
    show krawtchouk 1 21 7 0 = 116280 from by decide,
    show krawtchouk 1 21 7 4 = -1768 from by decide, show krawtchouk 1 21 7 8 = -8 from by decide,
    show krawtchouk 1 21 7 12 = 216 from by decide]
    at e0 e1 e2 e3 e4 e5 e6 e7
  omega

theorem contra_23_9 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 23, ∑ w ∈ range (23 + 1), A w * krawtchouk 1 23 k w =
      2 ^ 11 * (A k + A (23 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 23 - 9) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  have e5 := hE 5 (by norm_num)
  have e6 := hE 6 (by norm_num)
  have e7 := hE 7 (by norm_num)
  have n4 := hnn 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [
    hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide), hz 6 (by decide),
    hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide), hz 13 (by decide),
    hz 14 (by decide), hz 15 (by decide), hz 16 (by decide), hz 17 (by decide), hz 18 (by decide),
    hz 19 (by decide), hz 20 (by decide), hz 21 (by decide), hz 22 (by decide), hz 23 (by decide),
    zero_mul, add_zero]
    at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [
    show krawtchouk 1 23 0 0 = 1 from by decide, show krawtchouk 1 23 0 4 = 1 from by decide,
    show krawtchouk 1 23 0 8 = 1 from by decide, show krawtchouk 1 23 0 12 = 1 from by decide,
    show krawtchouk 1 23 1 0 = 23 from by decide, show krawtchouk 1 23 1 4 = 15 from by decide,
    show krawtchouk 1 23 1 8 = 7 from by decide, show krawtchouk 1 23 1 12 = -1 from by decide,
    show krawtchouk 1 23 2 0 = 253 from by decide, show krawtchouk 1 23 2 4 = 101 from by decide,
    show krawtchouk 1 23 2 8 = 13 from by decide, show krawtchouk 1 23 2 12 = -11 from by decide,
    show krawtchouk 1 23 3 0 = 1771 from by decide, show krawtchouk 1 23 3 4 = 395 from by decide,
    show krawtchouk 1 23 3 8 = -21 from by decide, show krawtchouk 1 23 3 12 = 11 from by decide,
    show krawtchouk 1 23 4 0 = 8855 from by decide, show krawtchouk 1 23 4 4 = 951 from by decide,
    show krawtchouk 1 23 4 8 = -105 from by decide, show krawtchouk 1 23 4 12 = 55 from by decide,
    show krawtchouk 1 23 5 0 = 33649 from by decide, show krawtchouk 1 23 5 4 = 1273 from by decide,
    show krawtchouk 1 23 5 8 = -63 from by decide, show krawtchouk 1 23 5 12 = -55 from by decide,
    show krawtchouk 1 23 6 0 = 100947 from by decide, show krawtchouk 1 23 6 4 = 171 from by decide,
    show krawtchouk 1 23 6 8 = 259 from by decide, show krawtchouk 1 23 6 12 = -165 from by decide,
    show krawtchouk 1 23 7 0 = 245157 from by decide,
    show krawtchouk 1 23 7 4 = -2907 from by decide, show krawtchouk 1 23 7 8 = 421 from by decide,
    show krawtchouk 1 23 7 12 = 165 from by decide]
    at e0 e1 e2 e3 e4 e5 e6 e7
  omega

theorem contra_25_9 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 25, ∑ w ∈ range (25 + 1), A w * krawtchouk 1 25 k w =
      2 ^ 12 * (A k + A (25 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 25 - 9) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  have e5 := hE 5 (by norm_num)
  have e6 := hE 6 (by norm_num)
  have e7 := hE 7 (by norm_num)
  have n4 := hnn 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [
    hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide), hz 6 (by decide),
    hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide), hz 13 (by decide),
    hz 14 (by decide), hz 15 (by decide), hz 17 (by decide), hz 18 (by decide), hz 19 (by decide),
    hz 20 (by decide), hz 21 (by decide), hz 22 (by decide), hz 23 (by decide), hz 24 (by decide),
    hz 25 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [
    show krawtchouk 1 25 0 0 = 1 from by decide, show krawtchouk 1 25 0 4 = 1 from by decide,
    show krawtchouk 1 25 0 8 = 1 from by decide, show krawtchouk 1 25 0 12 = 1 from by decide,
    show krawtchouk 1 25 0 16 = 1 from by decide, show krawtchouk 1 25 1 0 = 25 from by decide,
    show krawtchouk 1 25 1 4 = 17 from by decide, show krawtchouk 1 25 1 8 = 9 from by decide,
    show krawtchouk 1 25 1 12 = 1 from by decide, show krawtchouk 1 25 1 16 = -7 from by decide,
    show krawtchouk 1 25 2 0 = 300 from by decide, show krawtchouk 1 25 2 4 = 132 from by decide,
    show krawtchouk 1 25 2 8 = 28 from by decide, show krawtchouk 1 25 2 12 = -12 from by decide,
    show krawtchouk 1 25 2 16 = 12 from by decide, show krawtchouk 1 25 3 0 = 2300 from by decide,
    show krawtchouk 1 25 3 4 = 612 from by decide, show krawtchouk 1 25 3 8 = 12 from by decide,
    show krawtchouk 1 25 3 12 = -12 from by decide, show krawtchouk 1 25 3 16 = 28 from by decide,
    show krawtchouk 1 25 4 0 = 12650 from by decide, show krawtchouk 1 25 4 4 = 1842 from by decide,
    show krawtchouk 1 25 4 8 = -134 from by decide, show krawtchouk 1 25 4 12 = 66 from by decide,
    show krawtchouk 1 25 4 16 = -118 from by decide,
    show krawtchouk 1 25 5 0 = 53130 from by decide, show krawtchouk 1 25 5 4 = 3570 from by decide,
    show krawtchouk 1 25 5 8 = -294 from by decide, show krawtchouk 1 25 5 12 = 66 from by decide,
    show krawtchouk 1 25 5 16 = 42 from by decide, show krawtchouk 1 25 6 0 = 177100 from by decide,
    show krawtchouk 1 25 6 4 = 3668 from by decide, show krawtchouk 1 25 6 8 = 28 from by decide,
    show krawtchouk 1 25 6 12 = -220 from by decide, show krawtchouk 1 25 6 16 = 364 from by decide,
    show krawtchouk 1 25 7 0 = 480700 from by decide,
    show krawtchouk 1 25 7 4 = -1292 from by decide, show krawtchouk 1 25 7 8 = 876 from by decide,
    show krawtchouk 1 25 7 12 = -220 from by decide,
    show krawtchouk 1 25 7 16 = -484 from by decide]
    at e0 e1 e2 e3 e4 e5 e6 e7
  omega

theorem contra_27_9 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 27, ∑ w ∈ range (27 + 1), A w * krawtchouk 1 27 k w =
      2 ^ 13 * (A k + A (27 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 27 - 9) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  have e5 := hE 5 (by norm_num)
  have e6 := hE 6 (by norm_num)
  have e7 := hE 7 (by norm_num)
  have n4 := hnn 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [
    hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide), hz 6 (by decide),
    hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide), hz 13 (by decide),
    hz 14 (by decide), hz 15 (by decide), hz 17 (by decide), hz 18 (by decide), hz 19 (by decide),
    hz 20 (by decide), hz 21 (by decide), hz 22 (by decide), hz 23 (by decide), hz 24 (by decide),
    hz 25 (by decide), hz 26 (by decide), hz 27 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [
    show krawtchouk 1 27 0 0 = 1 from by decide, show krawtchouk 1 27 0 4 = 1 from by decide,
    show krawtchouk 1 27 0 8 = 1 from by decide, show krawtchouk 1 27 0 12 = 1 from by decide,
    show krawtchouk 1 27 0 16 = 1 from by decide, show krawtchouk 1 27 1 0 = 27 from by decide,
    show krawtchouk 1 27 1 4 = 19 from by decide, show krawtchouk 1 27 1 8 = 11 from by decide,
    show krawtchouk 1 27 1 12 = 3 from by decide, show krawtchouk 1 27 1 16 = -5 from by decide,
    show krawtchouk 1 27 2 0 = 351 from by decide, show krawtchouk 1 27 2 4 = 167 from by decide,
    show krawtchouk 1 27 2 8 = 47 from by decide, show krawtchouk 1 27 2 12 = -9 from by decide,
    show krawtchouk 1 27 2 16 = -1 from by decide, show krawtchouk 1 27 3 0 = 2925 from by decide,
    show krawtchouk 1 27 3 4 = 893 from by decide, show krawtchouk 1 27 3 8 = 77 from by decide,
    show krawtchouk 1 27 3 12 = -35 from by decide, show krawtchouk 1 27 3 16 = 45 from by decide,
    show krawtchouk 1 27 4 0 = 17550 from by decide, show krawtchouk 1 27 4 4 = 3198 from by decide,
    show krawtchouk 1 27 4 8 = -82 from by decide, show krawtchouk 1 27 4 12 = 30 from by decide,
    show krawtchouk 1 27 4 16 = -50 from by decide, show krawtchouk 1 27 5 0 = 80730 from by decide,
    show krawtchouk 1 27 5 4 = 7866 from by decide, show krawtchouk 1 27 5 8 = -550 from by decide,
    show krawtchouk 1 27 5 12 = 186 from by decide, show krawtchouk 1 27 5 16 = -166 from by decide,
    show krawtchouk 1 27 6 0 = 296010 from by decide,
    show krawtchouk 1 27 6 4 = 12650 from by decide, show krawtchouk 1 27 6 8 = -694 from by decide,
    show krawtchouk 1 27 6 12 = -22 from by decide, show krawtchouk 1 27 6 16 = 330 from by decide,
    show krawtchouk 1 27 7 0 = 888030 from by decide,
    show krawtchouk 1 27 7 4 = 9614 from by decide, show krawtchouk 1 27 7 8 = 638 from by decide,
    show krawtchouk 1 27 7 12 = -594 from by decide, show krawtchouk 1 27 7 16 = 286 from by decide]
    at e0 e1 e2 e3 e4 e5 e6 e7
  omega

theorem contra_29_9 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 29, ∑ w ∈ range (29 + 1), A w * krawtchouk 1 29 k w =
      2 ^ 14 * (A k + A (29 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 29 - 9) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  have e5 := hE 5 (by norm_num)
  have e6 := hE 6 (by norm_num)
  have e7 := hE 7 (by norm_num)
  have n4 := hnn 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [
    hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide), hz 6 (by decide),
    hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide), hz 13 (by decide),
    hz 14 (by decide), hz 15 (by decide), hz 17 (by decide), hz 18 (by decide), hz 19 (by decide),
    hz 21 (by decide), hz 22 (by decide), hz 23 (by decide), hz 24 (by decide), hz 25 (by decide),
    hz 26 (by decide), hz 27 (by decide), hz 28 (by decide), hz 29 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [
    show krawtchouk 1 29 0 0 = 1 from by decide, show krawtchouk 1 29 0 4 = 1 from by decide,
    show krawtchouk 1 29 0 8 = 1 from by decide, show krawtchouk 1 29 0 12 = 1 from by decide,
    show krawtchouk 1 29 0 16 = 1 from by decide, show krawtchouk 1 29 0 20 = 1 from by decide,
    show krawtchouk 1 29 1 0 = 29 from by decide, show krawtchouk 1 29 1 4 = 21 from by decide,
    show krawtchouk 1 29 1 8 = 13 from by decide, show krawtchouk 1 29 1 12 = 5 from by decide,
    show krawtchouk 1 29 1 16 = -3 from by decide, show krawtchouk 1 29 1 20 = -11 from by decide,
    show krawtchouk 1 29 2 0 = 406 from by decide, show krawtchouk 1 29 2 4 = 206 from by decide,
    show krawtchouk 1 29 2 8 = 70 from by decide, show krawtchouk 1 29 2 12 = -2 from by decide,
    show krawtchouk 1 29 2 16 = -10 from by decide, show krawtchouk 1 29 2 20 = 46 from by decide,
    show krawtchouk 1 29 3 0 = 3654 from by decide, show krawtchouk 1 29 3 4 = 1246 from by decide,
    show krawtchouk 1 29 3 8 = 182 from by decide, show krawtchouk 1 29 3 12 = -50 from by decide,
    show krawtchouk 1 29 3 16 = 38 from by decide, show krawtchouk 1 29 3 20 = -66 from by decide,
    show krawtchouk 1 29 4 0 = 23751 from by decide, show krawtchouk 1 29 4 4 = 5151 from by decide,
    show krawtchouk 1 29 4 8 = 119 from by decide, show krawtchouk 1 29 4 12 = -49 from by decide,
    show krawtchouk 1 29 4 16 = 39 from by decide, show krawtchouk 1 29 4 20 = -129 from by decide,
    show krawtchouk 1 29 5 0 = 118755 from by decide,
    show krawtchouk 1 29 5 4 = 15155 from by decide, show krawtchouk 1 29 5 8 = -637 from by decide,
    show krawtchouk 1 29 5 12 = 211 from by decide, show krawtchouk 1 29 5 16 = -221 from by decide,
    show krawtchouk 1 29 5 20 = 627 from by decide,
    show krawtchouk 1 29 6 0 = 475020 from by decide,
    show krawtchouk 1 29 6 4 = 31580 from by decide,
    show krawtchouk 1 29 6 8 = -1876 from by decide, show krawtchouk 1 29 6 12 = 380 from by decide,
    show krawtchouk 1 29 6 16 = -52 from by decide, show krawtchouk 1 29 6 20 = -612 from by decide,
    show krawtchouk 1 29 7 0 = 1560780 from by decide,
    show krawtchouk 1 29 7 4 = 42780 from by decide,
    show krawtchouk 1 29 7 8 = -1300 from by decide,
    show krawtchouk 1 29 7 12 = -452 from by decide, show krawtchouk 1 29 7 16 = 780 from by decide,
    show krawtchouk 1 29 7 20 = -1188 from by decide]
    at e0 e1 e2 e3 e4 e5 e6 e7
  omega

theorem contra_31_9 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 31, ∑ w ∈ range (31 + 1), A w * krawtchouk 1 31 k w =
      2 ^ 15 * (A k + A (31 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 31 - 9) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  have e5 := hE 5 (by norm_num)
  have e6 := hE 6 (by norm_num)
  have e7 := hE 7 (by norm_num)
  have n4 := hnn 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [
    hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide), hz 6 (by decide),
    hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide), hz 13 (by decide),
    hz 14 (by decide), hz 15 (by decide), hz 17 (by decide), hz 18 (by decide), hz 19 (by decide),
    hz 21 (by decide), hz 22 (by decide), hz 23 (by decide), hz 24 (by decide), hz 25 (by decide),
    hz 26 (by decide), hz 27 (by decide), hz 28 (by decide), hz 29 (by decide), hz 30 (by decide),
    hz 31 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [
    show krawtchouk 1 31 0 0 = 1 from by decide, show krawtchouk 1 31 0 4 = 1 from by decide,
    show krawtchouk 1 31 0 8 = 1 from by decide, show krawtchouk 1 31 0 12 = 1 from by decide,
    show krawtchouk 1 31 0 16 = 1 from by decide, show krawtchouk 1 31 0 20 = 1 from by decide,
    show krawtchouk 1 31 1 0 = 31 from by decide, show krawtchouk 1 31 1 4 = 23 from by decide,
    show krawtchouk 1 31 1 8 = 15 from by decide, show krawtchouk 1 31 1 12 = 7 from by decide,
    show krawtchouk 1 31 1 16 = -1 from by decide, show krawtchouk 1 31 1 20 = -9 from by decide,
    show krawtchouk 1 31 2 0 = 465 from by decide, show krawtchouk 1 31 2 4 = 249 from by decide,
    show krawtchouk 1 31 2 8 = 97 from by decide, show krawtchouk 1 31 2 12 = 9 from by decide,
    show krawtchouk 1 31 2 16 = -15 from by decide, show krawtchouk 1 31 2 20 = 25 from by decide,
    show krawtchouk 1 31 3 0 = 4495 from by decide, show krawtchouk 1 31 3 4 = 1679 from by decide,
    show krawtchouk 1 31 3 8 = 335 from by decide, show krawtchouk 1 31 3 12 = -49 from by decide,
    show krawtchouk 1 31 3 16 = 15 from by decide, show krawtchouk 1 31 3 20 = 15 from by decide,
    show krawtchouk 1 31 4 0 = 31465 from by decide, show krawtchouk 1 31 4 4 = 7849 from by decide,
    show krawtchouk 1 31 4 8 = 553 from by decide, show krawtchouk 1 31 4 12 = -151 from by decide,
    show krawtchouk 1 31 4 16 = 105 from by decide, show krawtchouk 1 31 4 20 = -215 from by decide,
    show krawtchouk 1 31 5 0 = 169911 from by decide,
    show krawtchouk 1 31 5 4 = 26703 from by decide, show krawtchouk 1 31 5 8 = -217 from by decide,
    show krawtchouk 1 31 5 12 = 63 from by decide, show krawtchouk 1 31 5 16 = -105 from by decide,
    show krawtchouk 1 31 5 20 = 303 from by decide,
    show krawtchouk 1 31 6 0 = 736281 from by decide,
    show krawtchouk 1 31 6 4 = 67041 from by decide,
    show krawtchouk 1 31 6 8 = -3031 from by decide, show krawtchouk 1 31 6 12 = 753 from by decide,
    show krawtchouk 1 31 6 16 = -455 from by decide, show krawtchouk 1 31 6 20 = 513 from by decide,
    show krawtchouk 1 31 7 0 = 2629575 from by decide,
    show krawtchouk 1 31 7 4 = 121095 from by decide,
    show krawtchouk 1 31 7 8 = -5689 from by decide, show krawtchouk 1 31 7 12 = 519 from by decide,
    show krawtchouk 1 31 7 16 = 455 from by decide,
    show krawtchouk 1 31 7 20 = -1785 from by decide]
    at e0 e1 e2 e3 e4 e5 e6 e7
  omega

theorem contra_33_9 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 33, ∑ w ∈ range (33 + 1), A w * krawtchouk 1 33 k w =
      2 ^ 16 * (A k + A (33 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 33 - 9) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  have e5 := hE 5 (by norm_num)
  have e6 := hE 6 (by norm_num)
  have e7 := hE 7 (by norm_num)
  have n4 := hnn 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [
    hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide), hz 6 (by decide),
    hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide), hz 13 (by decide),
    hz 14 (by decide), hz 15 (by decide), hz 17 (by decide), hz 18 (by decide), hz 19 (by decide),
    hz 21 (by decide), hz 22 (by decide), hz 23 (by decide), hz 25 (by decide), hz 26 (by decide),
    hz 27 (by decide), hz 28 (by decide), hz 29 (by decide), hz 30 (by decide), hz 31 (by decide),
    hz 32 (by decide), hz 33 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [
    show krawtchouk 1 33 0 0 = 1 from by decide, show krawtchouk 1 33 0 4 = 1 from by decide,
    show krawtchouk 1 33 0 8 = 1 from by decide, show krawtchouk 1 33 0 12 = 1 from by decide,
    show krawtchouk 1 33 0 16 = 1 from by decide, show krawtchouk 1 33 0 20 = 1 from by decide,
    show krawtchouk 1 33 0 24 = 1 from by decide, show krawtchouk 1 33 1 0 = 33 from by decide,
    show krawtchouk 1 33 1 4 = 25 from by decide, show krawtchouk 1 33 1 8 = 17 from by decide,
    show krawtchouk 1 33 1 12 = 9 from by decide, show krawtchouk 1 33 1 16 = 1 from by decide,
    show krawtchouk 1 33 1 20 = -7 from by decide, show krawtchouk 1 33 1 24 = -15 from by decide,
    show krawtchouk 1 33 2 0 = 528 from by decide, show krawtchouk 1 33 2 4 = 296 from by decide,
    show krawtchouk 1 33 2 8 = 128 from by decide, show krawtchouk 1 33 2 12 = 24 from by decide,
    show krawtchouk 1 33 2 16 = -16 from by decide, show krawtchouk 1 33 2 20 = 8 from by decide,
    show krawtchouk 1 33 2 24 = 96 from by decide, show krawtchouk 1 33 3 0 = 5456 from by decide,
    show krawtchouk 1 33 3 4 = 2200 from by decide, show krawtchouk 1 33 3 8 = 544 from by decide,
    show krawtchouk 1 33 3 12 = -24 from by decide, show krawtchouk 1 33 3 16 = -16 from by decide,
    show krawtchouk 1 33 3 20 = 56 from by decide, show krawtchouk 1 33 3 24 = -320 from by decide,
    show krawtchouk 1 33 4 0 = 40920 from by decide,
    show krawtchouk 1 33 4 4 = 11456 from by decide, show krawtchouk 1 33 4 8 = 1320 from by decide,
    show krawtchouk 1 33 4 12 = -240 from by decide, show krawtchouk 1 33 4 16 = 120 from by decide,
    show krawtchouk 1 33 4 20 = -160 from by decide, show krawtchouk 1 33 4 24 = 456 from by decide,
    show krawtchouk 1 33 5 0 = 237336 from by decide,
    show krawtchouk 1 33 5 4 = 44080 from by decide, show krawtchouk 1 33 5 8 = 1224 from by decide,
    show krawtchouk 1 33 5 12 = -288 from by decide, show krawtchouk 1 33 5 16 = 120 from by decide,
    show krawtchouk 1 33 5 20 = -112 from by decide, show krawtchouk 1 33 5 24 = 552 from by decide,
    show krawtchouk 1 33 6 0 = 1107568 from by decide,
    show krawtchouk 1 33 6 4 = 128296 from by decide,
    show krawtchouk 1 33 6 8 = -2912 from by decide, show krawtchouk 1 33 6 12 = 728 from by decide,
    show krawtchouk 1 33 6 16 = -560 from by decide, show krawtchouk 1 33 6 20 = 904 from by decide,
    show krawtchouk 1 33 6 24 = -3584 from by decide,
    show krawtchouk 1 33 7 0 = 4272048 from by decide,
    show krawtchouk 1 33 7 4 = 281880 from by decide,
    show krawtchouk 1 33 7 8 = -11968 from by decide,
    show krawtchouk 1 33 7 12 = 2088 from by decide,
    show krawtchouk 1 33 7 16 = -560 from by decide,
    show krawtchouk 1 33 7 20 = -456 from by decide,
    show krawtchouk 1 33 7 24 = 5472 from by decide]
    at e0 e1 e2 e3 e4 e5 e6 e7
  omega

theorem contra_35_9 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 35, ∑ w ∈ range (35 + 1), A w * krawtchouk 1 35 k w =
      2 ^ 17 * (A k + A (35 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 35 - 9) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  have e5 := hE 5 (by norm_num)
  have e6 := hE 6 (by norm_num)
  have e7 := hE 7 (by norm_num)
  have n4 := hnn 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [
    hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide), hz 6 (by decide),
    hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide), hz 13 (by decide),
    hz 14 (by decide), hz 15 (by decide), hz 17 (by decide), hz 18 (by decide), hz 19 (by decide),
    hz 21 (by decide), hz 22 (by decide), hz 23 (by decide), hz 25 (by decide), hz 26 (by decide),
    hz 27 (by decide), hz 28 (by decide), hz 29 (by decide), hz 30 (by decide), hz 31 (by decide),
    hz 32 (by decide), hz 33 (by decide), hz 34 (by decide), hz 35 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [
    show krawtchouk 1 35 0 0 = 1 from by decide, show krawtchouk 1 35 0 4 = 1 from by decide,
    show krawtchouk 1 35 0 8 = 1 from by decide, show krawtchouk 1 35 0 12 = 1 from by decide,
    show krawtchouk 1 35 0 16 = 1 from by decide, show krawtchouk 1 35 0 20 = 1 from by decide,
    show krawtchouk 1 35 0 24 = 1 from by decide, show krawtchouk 1 35 1 0 = 35 from by decide,
    show krawtchouk 1 35 1 4 = 27 from by decide, show krawtchouk 1 35 1 8 = 19 from by decide,
    show krawtchouk 1 35 1 12 = 11 from by decide, show krawtchouk 1 35 1 16 = 3 from by decide,
    show krawtchouk 1 35 1 20 = -5 from by decide, show krawtchouk 1 35 1 24 = -13 from by decide,
    show krawtchouk 1 35 2 0 = 595 from by decide, show krawtchouk 1 35 2 4 = 347 from by decide,
    show krawtchouk 1 35 2 8 = 163 from by decide, show krawtchouk 1 35 2 12 = 43 from by decide,
    show krawtchouk 1 35 2 16 = -13 from by decide, show krawtchouk 1 35 2 20 = -5 from by decide,
    show krawtchouk 1 35 2 24 = 67 from by decide, show krawtchouk 1 35 3 0 = 6545 from by decide,
    show krawtchouk 1 35 3 4 = 2817 from by decide, show krawtchouk 1 35 3 8 = 817 from by decide,
    show krawtchouk 1 35 3 12 = 33 from by decide, show krawtchouk 1 35 3 16 = -47 from by decide,
    show krawtchouk 1 35 3 20 = 65 from by decide, show krawtchouk 1 35 3 24 = -143 from by decide,
    show krawtchouk 1 35 4 0 = 52360 from by decide,
    show krawtchouk 1 35 4 4 = 16152 from by decide, show krawtchouk 1 35 4 8 = 2536 from by decide,
    show krawtchouk 1 35 4 12 = -264 from by decide, show krawtchouk 1 35 4 16 = 72 from by decide,
    show krawtchouk 1 35 4 20 = -40 from by decide, show krawtchouk 1 35 4 24 = -88 from by decide,
    show krawtchouk 1 35 5 0 = 324632 from by decide,
    show krawtchouk 1 35 5 4 = 69192 from by decide, show krawtchouk 1 35 5 8 = 4408 from by decide,
    show krawtchouk 1 35 5 12 = -792 from by decide, show krawtchouk 1 35 5 16 = 344 from by decide,
    show krawtchouk 1 35 5 20 = -376 from by decide,
    show krawtchouk 1 35 5 24 = 1144 from by decide,
    show krawtchouk 1 35 6 0 = 1623160 from by decide,
    show krawtchouk 1 35 6 4 = 227912 from by decide, show krawtchouk 1 35 6 8 = 856 from by decide,
    show krawtchouk 1 35 6 12 = -88 from by decide, show krawtchouk 1 35 6 16 = -200 from by decide,
    show krawtchouk 1 35 6 20 = 520 from by decide,
    show krawtchouk 1 35 6 24 = -2024 from by decide,
    show krawtchouk 1 35 7 0 = 6724520 from by decide,
    show krawtchouk 1 35 7 4 = 582552 from by decide,
    show krawtchouk 1 35 7 8 = -16568 from by decide,
    show krawtchouk 1 35 7 12 = 3256 from by decide,
    show krawtchouk 1 35 7 16 = -1560 from by decide,
    show krawtchouk 1 35 7 20 = 1240 from by decide,
    show krawtchouk 1 35 7 24 = -1144 from by decide]
    at e0 e1 e2 e3 e4 e5 e6 e7
  omega

theorem contra_37_9 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 37, ∑ w ∈ range (37 + 1), A w * krawtchouk 1 37 k w =
      2 ^ 18 * (A k + A (37 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 37 - 9) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  have e5 := hE 5 (by norm_num)
  have e6 := hE 6 (by norm_num)
  have e7 := hE 7 (by norm_num)
  have n4 := hnn 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [
    hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide), hz 6 (by decide),
    hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide), hz 13 (by decide),
    hz 14 (by decide), hz 15 (by decide), hz 17 (by decide), hz 18 (by decide), hz 19 (by decide),
    hz 21 (by decide), hz 22 (by decide), hz 23 (by decide), hz 25 (by decide), hz 26 (by decide),
    hz 27 (by decide), hz 29 (by decide), hz 30 (by decide), hz 31 (by decide), hz 32 (by decide),
    hz 33 (by decide), hz 34 (by decide), hz 35 (by decide), hz 36 (by decide), hz 37 (by decide),
    zero_mul, add_zero]
    at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [
    show krawtchouk 1 37 0 0 = 1 from by decide, show krawtchouk 1 37 0 4 = 1 from by decide,
    show krawtchouk 1 37 0 8 = 1 from by decide, show krawtchouk 1 37 0 12 = 1 from by decide,
    show krawtchouk 1 37 0 16 = 1 from by decide, show krawtchouk 1 37 0 20 = 1 from by decide,
    show krawtchouk 1 37 0 24 = 1 from by decide, show krawtchouk 1 37 0 28 = 1 from by decide,
    show krawtchouk 1 37 1 0 = 37 from by decide, show krawtchouk 1 37 1 4 = 29 from by decide,
    show krawtchouk 1 37 1 8 = 21 from by decide, show krawtchouk 1 37 1 12 = 13 from by decide,
    show krawtchouk 1 37 1 16 = 5 from by decide, show krawtchouk 1 37 1 20 = -3 from by decide,
    show krawtchouk 1 37 1 24 = -11 from by decide, show krawtchouk 1 37 1 28 = -19 from by decide,
    show krawtchouk 1 37 2 0 = 666 from by decide, show krawtchouk 1 37 2 4 = 402 from by decide,
    show krawtchouk 1 37 2 8 = 202 from by decide, show krawtchouk 1 37 2 12 = 66 from by decide,
    show krawtchouk 1 37 2 16 = -6 from by decide, show krawtchouk 1 37 2 20 = -14 from by decide,
    show krawtchouk 1 37 2 24 = 42 from by decide, show krawtchouk 1 37 2 28 = 162 from by decide,
    show krawtchouk 1 37 3 0 = 7770 from by decide, show krawtchouk 1 37 3 4 = 3538 from by decide,
    show krawtchouk 1 37 3 8 = 1162 from by decide, show krawtchouk 1 37 3 12 = 130 from by decide,
    show krawtchouk 1 37 3 16 = -70 from by decide, show krawtchouk 1 37 3 20 = 50 from by decide,
    show krawtchouk 1 37 3 24 = -22 from by decide, show krawtchouk 1 37 3 28 = -798 from by decide,
    show krawtchouk 1 37 4 0 = 66045 from by decide,
    show krawtchouk 1 37 4 4 = 22133 from by decide, show krawtchouk 1 37 4 8 = 4333 from by decide,
    show krawtchouk 1 37 4 12 = -155 from by decide, show krawtchouk 1 37 4 16 = -35 from by decide,
    show krawtchouk 1 37 4 20 = 85 from by decide, show krawtchouk 1 37 4 24 = -307 from by decide,
    show krawtchouk 1 37 4 28 = 2373 from by decide,
    show krawtchouk 1 37 5 0 = 435897 from by decide,
    show krawtchouk 1 37 5 4 = 104313 from by decide,
    show krawtchouk 1 37 5 8 = 10297 from by decide,
    show krawtchouk 1 37 5 12 = -1287 from by decide,
    show krawtchouk 1 37 5 16 = 441 from by decide, show krawtchouk 1 37 5 20 = -391 from by decide,
    show krawtchouk 1 37 5 24 = 825 from by decide,
    show krawtchouk 1 37 5 28 = -3591 from by decide,
    show krawtchouk 1 37 6 0 = 2324784 from by decide,
    show krawtchouk 1 37 6 4 = 382448 from by decide,
    show krawtchouk 1 37 6 8 = 12208 from by decide,
    show krawtchouk 1 37 6 12 = -1936 from by decide,
    show krawtchouk 1 37 6 16 = 560 from by decide, show krawtchouk 1 37 6 20 = -272 from by decide,
    show krawtchouk 1 37 6 24 = 176 from by decide,
    show krawtchouk 1 37 6 28 = -1680 from by decide,
    show krawtchouk 1 37 7 0 = 10295472 from by decide,
    show krawtchouk 1 37 7 4 = 1107568 from by decide,
    show krawtchouk 1 37 7 8 = -10448 from by decide,
    show krawtchouk 1 37 7 12 = 2288 from by decide,
    show krawtchouk 1 37 7 16 = -1616 from by decide,
    show krawtchouk 1 37 7 20 = 1904 from by decide,
    show krawtchouk 1 37 7 24 = -4048 from by decide,
    show krawtchouk 1 37 7 28 = 20976 from by decide]
    at e0 e1 e2 e3 e4 e5 e6 e7
  omega

theorem contra_39_9 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 39, ∑ w ∈ range (39 + 1), A w * krawtchouk 1 39 k w =
      2 ^ 19 * (A k + A (39 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 39 - 9) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  have e5 := hE 5 (by norm_num)
  have e6 := hE 6 (by norm_num)
  have e7 := hE 7 (by norm_num)
  have n4 := hnn 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [
    hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide), hz 6 (by decide),
    hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide), hz 13 (by decide),
    hz 14 (by decide), hz 15 (by decide), hz 17 (by decide), hz 18 (by decide), hz 19 (by decide),
    hz 21 (by decide), hz 22 (by decide), hz 23 (by decide), hz 25 (by decide), hz 26 (by decide),
    hz 27 (by decide), hz 29 (by decide), hz 30 (by decide), hz 31 (by decide), hz 32 (by decide),
    hz 33 (by decide), hz 34 (by decide), hz 35 (by decide), hz 36 (by decide), hz 37 (by decide),
    hz 38 (by decide), hz 39 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [
    show krawtchouk 1 39 0 0 = 1 from by decide, show krawtchouk 1 39 0 4 = 1 from by decide,
    show krawtchouk 1 39 0 8 = 1 from by decide, show krawtchouk 1 39 0 12 = 1 from by decide,
    show krawtchouk 1 39 0 16 = 1 from by decide, show krawtchouk 1 39 0 20 = 1 from by decide,
    show krawtchouk 1 39 0 24 = 1 from by decide, show krawtchouk 1 39 0 28 = 1 from by decide,
    show krawtchouk 1 39 1 0 = 39 from by decide, show krawtchouk 1 39 1 4 = 31 from by decide,
    show krawtchouk 1 39 1 8 = 23 from by decide, show krawtchouk 1 39 1 12 = 15 from by decide,
    show krawtchouk 1 39 1 16 = 7 from by decide, show krawtchouk 1 39 1 20 = -1 from by decide,
    show krawtchouk 1 39 1 24 = -9 from by decide, show krawtchouk 1 39 1 28 = -17 from by decide,
    show krawtchouk 1 39 2 0 = 741 from by decide, show krawtchouk 1 39 2 4 = 461 from by decide,
    show krawtchouk 1 39 2 8 = 245 from by decide, show krawtchouk 1 39 2 12 = 93 from by decide,
    show krawtchouk 1 39 2 16 = 5 from by decide, show krawtchouk 1 39 2 20 = -19 from by decide,
    show krawtchouk 1 39 2 24 = 21 from by decide, show krawtchouk 1 39 2 28 = 125 from by decide,
    show krawtchouk 1 39 3 0 = 9139 from by decide, show krawtchouk 1 39 3 4 = 4371 from by decide,
    show krawtchouk 1 39 3 8 = 1587 from by decide, show krawtchouk 1 39 3 12 = 275 from by decide,
    show krawtchouk 1 39 3 16 = -77 from by decide, show krawtchouk 1 39 3 20 = 19 from by decide,
    show krawtchouk 1 39 3 24 = 51 from by decide, show krawtchouk 1 39 3 28 = -493 from by decide,
    show krawtchouk 1 39 4 0 = 82251 from by decide,
    show krawtchouk 1 39 4 4 = 29611 from by decide, show krawtchouk 1 39 4 8 = 6859 from by decide,
    show krawtchouk 1 39 4 12 = 171 from by decide, show krawtchouk 1 39 4 16 = -181 from by decide,
    show krawtchouk 1 39 4 20 = 171 from by decide, show krawtchouk 1 39 4 24 = -309 from by decide,
    show krawtchouk 1 39 4 28 = 939 from by decide,
    show krawtchouk 1 39 5 0 = 575757 from by decide,
    show krawtchouk 1 39 5 4 = 152117 from by decide,
    show krawtchouk 1 39 5 8 = 20125 from by decide,
    show krawtchouk 1 39 5 12 = -1467 from by decide,
    show krawtchouk 1 39 5 16 = 301 from by decide, show krawtchouk 1 39 5 20 = -171 from by decide,
    show krawtchouk 1 39 5 24 = 189 from by decide, show krawtchouk 1 39 5 28 = 357 from by decide,
    show krawtchouk 1 39 6 0 = 3262623 from by decide,
    show krawtchouk 1 39 6 4 = 613207 from by decide,
    show krawtchouk 1 39 6 8 = 37135 from by decide,
    show krawtchouk 1 39 6 12 = -4665 from by decide,
    show krawtchouk 1 39 6 16 = 1407 from by decide,
    show krawtchouk 1 39 6 20 = -969 from by decide,
    show krawtchouk 1 39 6 24 = 1519 from by decide,
    show krawtchouk 1 39 6 28 = -6489 from by decide,
    show krawtchouk 1 39 7 0 = 15380937 from by decide,
    show krawtchouk 1 39 7 4 = 1976777 from by decide,
    show krawtchouk 1 39 7 8 = 24265 from by decide,
    show krawtchouk 1 39 7 12 = -2871 from by decide,
    show krawtchouk 1 39 7 16 = -55 from by decide, show krawtchouk 1 39 7 20 = 969 from by decide,
    show krawtchouk 1 39 7 24 = -2871 from by decide,
    show krawtchouk 1 39 7 28 = 14025 from by decide]
    at e0 e1 e2 e3 e4 e5 e6 e7
  omega

omit [DecidableEq ι] in
/-- **A self-dual doubly-even CSS code with one logical qubit and distance at least `9` has at
least `41` qubits**, so the `[[41, 1, 9]]` code `DoublyEven41.css` is the smallest. -/
theorem fortyOne_le_card (Q : CSSCode ι) (hSD : Q.IsSelfDual) (hDE : Q.IsDoublyEven)
    (hk : Q.toStabCode.numLogical = 1) (hd : Q.XDistGE 9) : 41 ≤ Fintype.card ι := by
  classical
  obtain ⟨m, hn, hdn, h0, hz, hE⟩ := lp_data Q hSD hDE hk hd
  have hnn : ∀ w, 0 ≤ (count Q.C_X w : ℤ) := fun w => Nat.cast_nonneg _
  generalize Fintype.card ι = n at hn hdn hz hE ⊢
  by_contra hlt
  have :
    n = 9 ∨ n = 11 ∨ n = 13 ∨ n = 15 ∨ n = 17 ∨ n = 19 ∨ n = 21 ∨ n = 23 ∨ n = 25 ∨ n = 27 ∨
      n = 29 ∨ n = 31 ∨ n = 33 ∨ n = 35 ∨ n = 37 ∨ n = 39 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · obtain rfl : m = 4 := by omega
    exact contra_9_9 _ hE h0 hz hnn
  · obtain rfl : m = 5 := by omega
    exact contra_11_9 _ hE h0 hz hnn
  · obtain rfl : m = 6 := by omega
    exact contra_13_9 _ hE h0 hz hnn
  · obtain rfl : m = 7 := by omega
    exact contra_15_9 _ hE h0 hz hnn
  · obtain rfl : m = 8 := by omega
    exact contra_17_9 _ hE h0 hz hnn
  · obtain rfl : m = 9 := by omega
    exact contra_19_9 _ hE h0 hz hnn
  · obtain rfl : m = 10 := by omega
    exact contra_21_9 _ hE h0 hz hnn
  · obtain rfl : m = 11 := by omega
    exact contra_23_9 _ hE h0 hz hnn
  · obtain rfl : m = 12 := by omega
    exact contra_25_9 _ hE h0 hz hnn
  · obtain rfl : m = 13 := by omega
    exact contra_27_9 _ hE h0 hz hnn
  · obtain rfl : m = 14 := by omega
    exact contra_29_9 _ hE h0 hz hnn
  · obtain rfl : m = 15 := by omega
    exact contra_31_9 _ hE h0 hz hnn
  · obtain rfl : m = 16 := by omega
    exact contra_33_9 _ hE h0 hz hnn
  · obtain rfl : m = 17 := by omega
    exact contra_35_9 _ hE h0 hz hnn
  · obtain rfl : m = 18 := by omega
    exact contra_37_9 _ hE h0 hz hnn
  · obtain rfl : m = 19 := by omega
    exact contra_39_9 _ hE h0 hz hnn

end TransversalCliffordLength
