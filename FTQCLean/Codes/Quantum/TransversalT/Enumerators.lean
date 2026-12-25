/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Delsarte
import FTQCLean.Classical.BinaryMacWilliams
import FTQCLean.Classical.QaryMacWilliams

/-!
# Weight enumerators of a code and a coset, for codes with transversal `T`

Let `D` be a binary linear code of length `n` (the X stabilizers of a CSS code) and `x` a vector
(a logical X operator). Write `A_i` and `B_i` for the numbers of vectors of weight `i` in `D` and
in the coset `x + D`, and `P_k`, `Q_k` for the numbers of vectors `u ∈ D^⊥` of weight `k` with
`x · u = 0` and `x · u = 1`. The MacWilliams transform of the coset gives (`sum_krawtchouk_A`,
`sum_krawtchouk_B`)

  `∑_i K_k(i) A_i = |D| (P_k + Q_k)`,  `∑_i K_k(i) B_i = |D| (P_k - Q_k)`.

If every vector of `D` has weight divisible by 8 and every vector of `x + D` has weight `r`
modulo 8, then `D` is self-orthogonal and orthogonal to `x` (`dotProduct_eq_zero_of_mod_eight`),
so `A_k ≤ P_k` (`A_le_P`).
-/

open Finset

namespace TransversalT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Characters -/

theorem sgn_cast (a b : ZMod 2) : ((Delsarte.sgn a b : ℤ) : ℂ) = LinearCode.sgn (a * b) := by
  rcases LinearCode.zmod2_cases a with rfl | rfl <;>
    rcases LinearCode.zmod2_cases b with rfl | rfl <;>
      simp [Delsarte.sgn, LinearCode.sgn, ZMod.val_one]

/-- `K_k(wt z) = ∑_{wt u = k} (-1)^{z · u}`. -/
theorem krawtchouk_eq_sum_sgn (z : ι → ZMod 2) (k : ℕ) :
    ((krawtchouk 1 (Fintype.card ι) k (hammingNorm z) : ℤ) : ℂ) =
      ∑ u : ι → ZMod 2 with hammingNorm u = k, LinearCode.sgn (z ⬝ᵥ u) := by
  rw [Delsarte.krawtchouk_eq_sum, Int.cast_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [Int.cast_prod, dotProduct, LinearCode.sgn_sum]
  exact prod_congr rfl fun i _ => sgn_cast _ _

/-- **MacWilliams transform of a coset.** -/
theorem sum_coset_krawtchouk (D : LinearCode (ZMod 2) ι) (y : ι → ZMod 2) (k : ℕ) :
    ∑ a ∈ LinearCode.words D,
        ((krawtchouk 1 (Fintype.card ι) k (hammingNorm (y + a)) : ℤ) : ℂ) =
      (#(LinearCode.words D) : ℂ) *
        ∑ u ∈ (LinearCode.words D.dual).filter (fun u => hammingNorm u = k),
          LinearCode.sgn (y ⬝ᵥ u) := by
  classical
  simp only [krawtchouk_eq_sum_sgn]
  rw [sum_comm]
  simp only [add_dotProduct, LinearCode.sgn_add, ← mul_sum, LinearCode.sum_sgn_dotProduct]
  simp only [mul_ite, mul_zero]
  rw [← sum_filter, filter_filter, mul_sum]
  refine sum_congr ?_ fun _ _ => mul_comm _ _
  ext u
  simp [LinearCode.mem_words, and_comm]

/-! ### Weight counts -/

variable (D : LinearCode (ZMod 2) ι) (x : ι → ZMod 2)

/-- The number of vectors of weight `i` in `D`. -/
noncomputable def A (i : ℕ) : ℕ := #((LinearCode.words D).filter fun a => hammingNorm a = i)

/-- The number of vectors of weight `i` in the coset `x + D`. -/
noncomputable def B (i : ℕ) : ℕ :=
  #((LinearCode.words D).filter fun a => hammingNorm (x + a) = i)

/-- The number of `u ∈ D^⊥` of weight `k` with `x · u = 0`. -/
noncomputable def P (k : ℕ) : ℕ :=
  #((LinearCode.words D.dual).filter fun u => hammingNorm u = k ∧ x ⬝ᵥ u = 0)

/-- The number of `u ∈ D^⊥` of weight `k` with `x · u = 1`. -/
noncomputable def Q (k : ℕ) : ℕ :=
  #((LinearCode.words D.dual).filter fun u => hammingNorm u = k ∧ x ⬝ᵥ u ≠ 0)

theorem sum_sgn_eq_P_sub_Q (k : ℕ) :
    ∑ u ∈ (LinearCode.words D.dual).filter (fun u => hammingNorm u = k),
        LinearCode.sgn (x ⬝ᵥ u) = (P D x k : ℂ) - Q D x k := by
  rw [← sum_filter_add_sum_filter_not _ (fun u => x ⬝ᵥ u = 0)]
  have h1 : ∀ u ∈ ((LinearCode.words D.dual).filter (fun u => hammingNorm u = k)).filter
      (fun u => x ⬝ᵥ u = 0), LinearCode.sgn (x ⬝ᵥ u) = 1 := by
    intro u hu
    rw [(mem_filter.1 hu).2, LinearCode.sgn_zero]
  have h2 : ∀ u ∈ ((LinearCode.words D.dual).filter (fun u => hammingNorm u = k)).filter
      (fun u => ¬ x ⬝ᵥ u = 0), LinearCode.sgn (x ⬝ᵥ u) = -1 := by
    intro u hu
    rw [LinearCode.eq_one_of_ne_zero (mem_filter.1 hu).2, LinearCode.sgn_one]
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_const, sum_const, filter_filter, filter_filter]
  simp [P, Q, sub_eq_add_neg]

theorem sum_fiber (y : ι → ZMod 2) (f : ℕ → ℤ) :
    ∑ i ∈ range (Fintype.card ι + 1),
        f i * #((LinearCode.words D).filter fun a => hammingNorm (y + a) = i) =
      ∑ a ∈ LinearCode.words D, f (hammingNorm (y + a)) := by
  symm
  rw [← sum_fiberwise_of_maps_to (s := LinearCode.words D) (t := range (Fintype.card ι + 1))
    (g := fun a => hammingNorm (y + a))
    (fun a _ => mem_range.2 (Nat.lt_succ_of_le hammingNorm_le_card_fintype))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr rfl fun a ha => by rw [(mem_filter.1 ha).2], sum_const, nsmul_eq_mul, mul_comm]

/-- `∑_i K_k(i) B_i = |D| (P_k - Q_k)`. -/
theorem sum_krawtchouk_B (k : ℕ) :
    ∑ i ∈ range (Fintype.card ι + 1), krawtchouk 1 (Fintype.card ι) k i * (B D x i : ℤ) =
      #(LinearCode.words D) * ((P D x k : ℤ) - Q D x k) := by
  have h := sum_coset_krawtchouk D x k
  rw [sum_sgn_eq_P_sub_Q] at h
  simp only [B]
  rw [sum_fiber D x (fun i => krawtchouk 1 (Fintype.card ι) k i)]
  exact_mod_cast h

/-- `∑_i K_k(i) A_i = |D| (P_k + Q_k)`. -/
theorem sum_krawtchouk_A (k : ℕ) :
    ∑ i ∈ range (Fintype.card ι + 1), krawtchouk 1 (Fintype.card ι) k i * (A D i : ℤ) =
      #(LinearCode.words D) * ((P D x k : ℤ) + Q D x k) := by
  have h := sum_coset_krawtchouk D 0 k
  simp only [zero_dotProduct, LinearCode.sgn_zero, sum_const, nsmul_eq_mul, mul_one,
    zero_add] at h
  have hc : #((LinearCode.words D.dual).filter fun u => hammingNorm u = k) = P D x k + Q D x k := by
    rw [P, Q, ← card_union_of_disjoint]
    · congr 1
      ext u
      simp only [mem_filter, mem_union]
      tauto
    · rw [disjoint_filter]
      intro u _ h1 h2
      exact h2.2 h1.2
  rw [hc] at h
  have := sum_fiber D 0 (fun i => krawtchouk 1 (Fintype.card ι) k i)
  simp only [zero_add] at this
  simp only [A]
  rw [this]
  exact_mod_cast h

/-! ### Orthogonality from weights modulo 8 -/

omit [DecidableEq ι] in
theorem hammingNorm_add_add_two_mul (a b : ι → ZMod 2) :
    hammingNorm (a + b) + 2 * #(univ.filter fun i => a i = 1 ∧ b i = 1) =
      hammingNorm a + hammingNorm b := by
  simp only [hammingNorm, card_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases LinearCode.zmod2_cases (a i) with h | h <;>
    rcases LinearCode.zmod2_cases (b i) with h' | h' <;> simp [h, h']
  rfl

omit [DecidableEq ι] in
theorem dotProduct_eq_card (a b : ι → ZMod 2) :
    a ⬝ᵥ b = (#(univ.filter fun i => a i = 1 ∧ b i = 1) : ZMod 2) := by
  rw [dotProduct, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rcases LinearCode.zmod2_cases (a i) with h | h <;>
    rcases LinearCode.zmod2_cases (b i) with h' | h' <;> simp [h, h']

omit [DecidableEq ι] in
/-- If `wt a ≡ s`, `wt b ≡ 0` and `wt (a + b) ≡ s` modulo 8, then `a · b = 0`. -/
theorem dotProduct_eq_zero_of_mod_eight {a b : ι → ZMod 2} {s : ℕ}
    (ha : hammingNorm a % 8 = s) (hb : hammingNorm b % 8 = 0) (hab : hammingNorm (a + b) % 8 = s) :
    a ⬝ᵥ b = 0 := by
  have h := hammingNorm_add_add_two_mul a b
  rw [dotProduct_eq_card, ZMod.natCast_eq_zero_iff_even]
  set c := #(univ.filter fun i => a i = 1 ∧ b i = 1)
  have : c % 4 = 0 := by omega
  exact ⟨c / 2, by omega⟩

variable {D x}

/-- Every vector of `D` lies in `D^⊥` and is orthogonal to `x`, so `A_k ≤ P_k`. -/
theorem A_le_P {r : ℕ} (h8 : ∀ a ∈ D, hammingNorm a % 8 = 0)
    (hr : ∀ a ∈ D, hammingNorm (x + a) % 8 = r) (k : ℕ) : A D k ≤ P D x k := by
  refine card_le_card fun a ha => ?_
  simp only [mem_filter, LinearCode.mem_words] at ha ⊢
  refine ⟨LinearCode.mem_dual.2 fun b hb => ?_, ha.2, ?_⟩
  · have := dotProduct_eq_zero_of_mod_eight (h8 b hb) (h8 a ha.1)
      (h8 (b + a) (D.add_mem hb ha.1))
    exact this
  · have h0 := hr 0 D.zero_mem
    rw [add_zero] at h0
    exact dotProduct_eq_zero_of_mod_eight h0 (h8 a ha.1) (hr a ha.1)

end TransversalT
