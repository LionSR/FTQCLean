/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.TypeClasses
import Mathlib.GroupTheory.Perm.DomMulAct

/-!
# Exact size of a type class and the lower bound of the method of types

Continuing `FTQCLean.ForMathlib.Coding.TypeClasses`:

* `count_comp_perm`, `exists_perm_comp_eq` : sequences of the same type are permutations of
  each other.
* `card_typeClass_mul_prod_factorial` : **the multinomial count** `|T_c| · ∏ c_a! = n!`.
  The permutations of `Fin n` act transitively on `T_c`, with stabiliser `∏ Perm (fibre)`.
* `factorial_mul_pow_le` : `c! · c^{c'} ≤ c'! · c^c`.
* `prob_typeClass_le` : under `P = c/n` the type class `T_c` is the most likely one.
* `exp_le_card_typeClass` : **the lower bound** `exp(n H(c/n)) ≤ (n+1)^{|α|} |T_c|`, matching
  the upper bound `card_typeClass_le_exp` up to the polynomial factor.
* `exp_le_prob_typeClass` : **the Sanov-type lower bound**
  `exp(-n D(c/n ‖ P)) ≤ (n+1)^{|α|} Pⁿ(T_c)`, matching `sum_typeClass_prodDist_le_exp`.

## References

* I. Csiszár, J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  2nd ed., Cambridge (2011), Lemma 2.3.
* T. M. Cover, J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley (2006),
  Theorem 11.1.3.
-/

open Finset Real NoiselessCoding Equiv

namespace MethodOfTypes

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

omit [Fintype α] in
theorem count_comp_perm (x : Fin n → α) (σ : Perm (Fin n)) : count (x ∘ σ) = count x := by
  funext a
  unfold count
  refine card_equiv σ fun i => ?_
  simp

omit [Fintype α] in
theorem card_subtype_eq_count (x : Fin n → α) (a : α) :
    Fintype.card {i // x i = a} = count x a := by
  rw [Fintype.card_subtype, count]

omit [Fintype α] in
/-- Two sequences of the same type differ by a permutation of positions. -/
theorem exists_perm_comp_eq {x y : Fin n → α} (h : count x = count y) :
    ∃ σ : Perm (Fin n), x ∘ σ = y := by
  have e : ∀ a, {i // y i = a} ≃ {i // x i = a} := fun a =>
    Fintype.equivOfCardEq (by rw [card_subtype_eq_count, card_subtype_eq_count, h])
  exact ⟨ofFiberEquiv e, funext fun i => ofFiberEquiv_map e i⟩

/-- **The multinomial count**: `|T_c| · ∏ c_a! = n!` (for a nonempty type class). -/
theorem card_typeClass_mul_prod_factorial {c : α → ℕ} {x₀ : Fin n → α}
    (hx₀ : x₀ ∈ typeClass n c) : #(typeClass n c) * ∏ a, (c a).factorial = n.factorial := by
  have hc : count x₀ = c := (mem_filter.mp hx₀).2
  have hmaps : ∀ σ ∈ (univ : Finset (Perm (Fin n))), x₀ ∘ ⇑σ ∈ typeClass n c := by
    intro σ _
    rw [typeClass, mem_filter, count_comp_perm, hc]
    exact ⟨mem_univ _, rfl⟩
  have hfib : ∀ y ∈ typeClass n c,
      #((univ.filter fun σ : Perm (Fin n) => x₀ ∘ ⇑σ = y)) = ∏ a, (c a).factorial := by
    intro y hy
    obtain ⟨τ, hτ⟩ := exists_perm_comp_eq (hc.trans (mem_filter.mp hy).2.symm)
    have h1 : #((univ.filter fun σ : Perm (Fin n) => x₀ ∘ ⇑σ = y)) =
        #((univ.filter fun σ : Perm (Fin n) => x₀ ∘ ⇑σ = x₀)) := by
      refine card_nbij' (fun σ => σ * τ⁻¹) (fun σ => σ * τ) ?_ ?_ ?_ ?_
      · intro σ hσ
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
        rw [Perm.coe_mul, ← Function.comp_assoc, hσ, ← hτ, Function.comp_assoc, ← Perm.coe_mul,
          mul_inv_cancel, Perm.coe_one, Function.comp_id]
      · intro σ hσ
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
        rw [Perm.coe_mul, ← Function.comp_assoc, hσ, hτ]
      · intro σ _; simp
      · intro σ _; simp
    rw [h1, ← Fintype.card_subtype, DomMulAct.stabilizer_card x₀]
    refine prod_congr rfl fun a _ => ?_
    rw [card_subtype_eq_count, hc]
  have := card_eq_sum_card_fiberwise hmaps
  rw [card_univ, Fintype.card_perm, Fintype.card_fin, sum_congr rfl hfib, sum_const,
    smul_eq_mul] at this
  exact this.symm

/-- Every `c` with `∑ c = n` is the type of some sequence. -/
theorem typeClass_nonempty {c : α → ℕ} (hc : ∑ a, c a = n) : (typeClass n c).Nonempty := by
  have hcard : Fintype.card (Fin n) = Fintype.card (Σ a, Fin (c a)) := by
    rw [Fintype.card_fin, Fintype.card_sigma]
    simp [hc]
  let e : Fin n ≃ Σ a, Fin (c a) := Fintype.equivOfCardEq hcard
  refine ⟨fun i => (e i).1, mem_filter.mpr ⟨mem_univ _, funext fun a => ?_⟩⟩
  rw [count, ← Fintype.card_subtype]
  calc Fintype.card {i // (e i).1 = a} = Fintype.card {s : Σ a, Fin (c a) // s.1 = a} :=
        Fintype.card_congr (e.subtypeEquiv fun _ => Iff.rfl)
    _ = c a := by
        rw [Fintype.card_congr (Equiv.sigmaSubtype a), Fintype.card_fin]

/-- `c! · c^{c'} ≤ c'! · c^c`. -/
theorem factorial_mul_pow_le (c c' : ℕ) :
    c.factorial * c ^ c' ≤ c'.factorial * c ^ c := by
  rcases le_total c c' with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 := Nat.factorial_mul_pow_le_factorial (m := c) (n := d)
    have h2 : c ^ d ≤ (c + 1) ^ d := Nat.pow_le_pow_left (by omega) d
    calc c.factorial * c ^ (c + d) = c.factorial * c ^ d * c ^ c := by ring
      _ ≤ c.factorial * (c + 1) ^ d * c ^ c := by gcongr
      _ ≤ (c + d).factorial * c ^ c := by gcongr
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 := Nat.factorial_mul_descFactorial (show d ≤ c' + d by omega)
    rw [show c' + d - d = c' by omega] at h1
    have h2 := Nat.descFactorial_le_pow (c' + d) d
    calc (c' + d).factorial * (c' + d) ^ c' = c'.factorial * (c' + d).descFactorial d *
          (c' + d) ^ c' := by rw [h1]
      _ ≤ c'.factorial * (c' + d) ^ d * (c' + d) ^ c' := by gcongr
      _ = c'.factorial * (c' + d) ^ (c' + d) := by ring

/-- Under `P = c/n`, no type class is more likely than `T_c`. -/
theorem prob_typeClass_le {c c' : α → ℕ} (hc : ∑ a, c a = n) (hc' : ∑ a, c' a = n) :
    ∑ x ∈ typeClass n c', prodDist n (fun a => (c a : ℝ) / n) x ≤
      ∑ x ∈ typeClass n c, prodDist n (fun a => (c a : ℝ) / n) x := by
  rw [sum_typeClass_prodDist, sum_typeClass_prodDist]
  obtain ⟨x₀, hx₀⟩ := typeClass_nonempty hc
  obtain ⟨x₁, hx₁⟩ := typeClass_nonempty hc'
  have hT := card_typeClass_mul_prod_factorial hx₀
  have hT' := card_typeClass_mul_prod_factorial hx₁
  simp_rw [div_pow]
  rw [prod_div_distrib, prod_div_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, hc, hc']
  rw [mul_div_assoc', mul_div_assoc']
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h0 : ∀ a, c a = 0 := fun a => by
      have := single_le_sum (fun a _ => Nat.zero_le (c a)) (mem_univ a); omega
    have h0' : ∀ a, c' a = 0 := fun a => by
      have := single_le_sum (fun a _ => Nat.zero_le (c' a)) (mem_univ a); omega
    simp only [h0, h0', pow_zero, prod_const_one, mul_one, div_one]
    exact_mod_cast (by
      have : #(typeClass 0 c') = #(typeClass 0 c) := by
        have e : c' = c := funext fun a => by rw [h0, h0']
        rw [e]
      rw [this] : (#(typeClass 0 c') : ℝ) ≤ #(typeClass 0 c))
  have hnn : (0 : ℝ) < (n : ℝ) ^ n := by positivity
  rw [div_le_div_iff_of_pos_right hnn]
  -- clear the factorials
  have hF : (0 : ℝ) < (∏ a, ((c a).factorial : ℝ)) * ∏ a, ((c' a).factorial : ℝ) := by
    positivity
  refine le_of_mul_le_mul_right ?_ hF
  have hT_r : (#(typeClass n c) : ℝ) * ∏ a, ((c a).factorial : ℝ) = n.factorial := by
    exact_mod_cast hT
  have hT'_r : (#(typeClass n c') : ℝ) * ∏ a, ((c' a).factorial : ℝ) = n.factorial := by
    exact_mod_cast hT'
  have key : (∏ a, ((c a).factorial : ℝ)) * ∏ a, ((c a : ℝ) ^ c' a) ≤
      (∏ a, ((c' a).factorial : ℝ)) * ∏ a, ((c a : ℝ) ^ c a) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun a _ => by positivity) fun a _ => ?_
    exact_mod_cast factorial_mul_pow_le (c a) (c' a)
  have hnf : (0 : ℝ) ≤ n.factorial := by positivity
  calc (#(typeClass n c') : ℝ) * (∏ a, ((c a : ℝ) ^ c' a)) *
        ((∏ a, ((c a).factorial : ℝ)) * ∏ a, ((c' a).factorial : ℝ))
      = n.factorial * ((∏ a, ((c a).factorial : ℝ)) * ∏ a, ((c a : ℝ) ^ c' a)) := by
        rw [← hT'_r]; ring
    _ ≤ n.factorial * ((∏ a, ((c' a).factorial : ℝ)) * ∏ a, ((c a : ℝ) ^ c a)) :=
        mul_le_mul_of_nonneg_left key hnf
    _ = (#(typeClass n c) : ℝ) * (∏ a, ((c a : ℝ) ^ c a)) *
        ((∏ a, ((c a).factorial : ℝ)) * ∏ a, ((c' a).factorial : ℝ)) := by
        rw [← hT_r]; ring

omit [DecidableEq α] in
/-- `∏ (c_a/n)^{c_a} = exp(-n H(c/n))`. -/
theorem prod_pow_eq_exp {c : α → ℕ} (hc : ∑ a, c a = n) :
    ∏ a, ((c a : ℝ) / n) ^ c a = exp (-(n * DiscreteEntropy.H fun a => (c a : ℝ) / n)) := by
  rw [DiscreteEntropy.H, mul_sum, ← sum_neg_distrib, exp_sum]
  refine prod_congr rfl fun a _ => ?_
  rcases Nat.eq_zero_or_pos (c a) with h0 | hpos
  · simp [h0]
  · have hn : (0 : ℝ) < n := by
      have : c a ≤ n := hc ▸ single_le_sum (fun a _ => Nat.zero_le (c a)) (mem_univ a)
      exact_mod_cast hpos.trans_le this
    have hca : (0 : ℝ) < (c a : ℝ) / n := by
      have : (0 : ℝ) < c a := by exact_mod_cast hpos
      positivity
    rw [← rpow_natCast, rpow_def_of_pos hca, negMulLog]
    congr 1
    field_simp

/-- **Lower bound of the method of types**: `exp(n H(c/n)) ≤ (n+1)^{|α|} |T_c|`. -/
theorem exp_le_card_typeClass {c : α → ℕ} (hc : ∑ a, c a = n) (hn : 0 < n) :
    exp (n * DiscreteEntropy.H fun a => (c a : ℝ) / n) ≤
      ((n + 1) ^ Fintype.card α : ℝ) * #(typeClass n c) := by
  set P : α → ℝ := fun a => (c a : ℝ) / n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hP1 : ∑ a, P a = 1 := by
    simp only [P]
    rw [← sum_div, div_eq_one_iff_eq hn'.ne']
    exact_mod_cast hc
  set t := (univ : Finset (Fin n → α)).image count
  have hsplit : ∑ c' ∈ t, ∑ x ∈ typeClass n c', prodDist n P x = 1 := by
    rw [← sum_prodDist (n := n) hP1]
    exact sum_fiberwise_of_maps_to (fun x _ => mem_image_of_mem count (mem_univ x)) _
  have hle : (1 : ℝ) ≤ #t * ∑ x ∈ typeClass n c, prodDist n P x := by
    rw [← hsplit, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun c' hc' => ?_
    obtain ⟨x, -, rfl⟩ := mem_image.mp hc'
    exact prob_typeClass_le hc (sum_count x)
  have ht : (#t : ℝ) ≤ (n + 1) ^ Fintype.card α := by exact_mod_cast card_types_le
  rw [sum_typeClass_prodDist, prod_pow_eq_exp hc] at hle
  have hpos : 0 ≤ (#(typeClass n c) : ℝ) * exp (-(n * DiscreteEntropy.H P)) := by positivity
  have h2 := hle.trans (mul_le_mul_of_nonneg_right ht hpos)
  have h3 := mul_le_mul_of_nonneg_right h2 (exp_pos (n * DiscreteEntropy.H P)).le
  rw [one_mul, mul_assoc, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at h3
  exact h3

/-- **Sanov-type lower bound**: for `P > 0` and a type `c` with `Q = c/n`,
`exp(-n D(Q ‖ P)) ≤ (n+1)^{|α|} Pⁿ(T_c)`. -/
theorem exp_le_prob_typeClass {c : α → ℕ} (hc : ∑ a, c a = n) (hn : 0 < n) {P : α → ℝ}
    (hP : ∀ a, 0 < P a) :
    exp (-(n * klDiv (fun a => (c a : ℝ) / n) P)) ≤
      ((n + 1) ^ Fintype.card α : ℝ) * ∑ x ∈ typeClass n c, prodDist n P x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcard := exp_le_card_typeClass hc hn
  rw [sum_typeClass_prodDist]
  have hprodP : ∏ a, P a ^ c a = exp (∑ a, (c a : ℝ) * log (P a)) := by
    rw [exp_sum]
    refine prod_congr rfl fun a _ => ?_
    rw [← rpow_natCast, rpow_def_of_pos (hP a), mul_comm]
  have hsplit : -(n * klDiv (fun a => (c a : ℝ) / n) P) =
      n * DiscreteEntropy.H (fun a => (c a : ℝ) / n) + ∑ a, (c a : ℝ) * log (P a) := by
    rw [klDiv, DiscreteEntropy.H, mul_sum, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rcases Nat.eq_zero_or_pos (c a) with h0 | hpos
    · simp [h0]
    · have hca : (0 : ℝ) < (c a : ℝ) / n := by
        have : (0 : ℝ) < c a := by exact_mod_cast hpos
        positivity
      rw [negMulLog, log_div hca.ne' (hP a).ne']
      field_simp
      ring
  rw [hsplit, exp_add, hprodP]
  have h := mul_le_mul_of_nonneg_right hcard (exp_pos (∑ a, (c a : ℝ) * log (P a))).le
  calc exp (n * DiscreteEntropy.H fun a => (c a : ℝ) / n) * exp (∑ a, (c a : ℝ) * log (P a))
      ≤ ((n + 1) ^ Fintype.card α : ℝ) * #(typeClass n c) *
          exp (∑ a, (c a : ℝ) * log (P a)) := h
    _ = _ := by ring

end MethodOfTypes
