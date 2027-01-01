/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.BlockSize.Collisions
import FTQCLean.FT.Memory.BlockSize.Provision

/-!
# Truncated Pauli enumerators for reliable storage

A finite refinement of the collision estimate. Restrict the pairs to
a weight ball. For each error that actually fails, both the ordered
pair with its chosen correction and its reverse contribute to the
collision sum. The reversed pairs are disjoint from the original ones,
including when two words tie. This saves an additional factor of two.
-/

open Finset IsLocalStochastic.Count

namespace StabCode.Memory

variable {ι κ J B : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [DecidableEq B] {S : StabCode ι} {M : κ → Pauli ι} {p z : ℝ} {s n k : ℕ}

open Classical in
private theorem half_pairs (hM : S.IsGeneratedBy M) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (q : (κ → F2) → Symp ι F2) (hq : CosetDecoding.IsMinWeightDecoder
      (sympSyndrome M) Symp.weight q) (s : ℕ) :
    let T := univ.filter fun x : Symp ι F2 => x.weight ≤ s
    let A := T.filter fun x => x - q (sympSyndrome M x) ∉ S.hat
    2 * ∑ x ∈ A, (z ^ 2) ^ x.weight ≤
      ∑ u ∈ T ×ˢ T with u.1 - u.2 ∈ Symp.dual S.hat ∧ u.1 - u.2 ∉ S.hat,
        z ^ u.1.weight * z ^ u.2.weight := by
  intro T A
  let R (x : Symp ι F2) := q (sympSyndrome M x)
  let f (x : Symp ι F2) := (x,R x)
  let g (x : Symp ι F2) := (R x,x)
  let a (u : Symp ι F2 × Symp ι F2) := z ^ u.1.weight * z ^ u.2.weight
  have hs (x : Symp ι F2) (hx : x ∈ A) : x ∈ T ∧ R x ∈ T ∧
      x - R x ∈ Symp.dual S.hat ∧ x - R x ∉ S.hat := by
    obtain ⟨ht,hn⟩ := mem_filter.mp hx
    exact ⟨ht,mem_filter.mpr ⟨mem_univ _,(hq x).2.trans (mem_filter.mp ht).2⟩,
      (hM.sympSyndrome_eq_iff _ _).mp (hq x).1.symm,hn⟩
  have hd : Disjoint (A.image f) (A.image g) := by
    rw [Finset.disjoint_left]
    intro u h₁ h₂
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h₁
    obtain ⟨y,_,he⟩ := mem_image.mp h₂
    apply (hs x hx).2.2.2
    change (R y,y) = (x,R x) at he
    have h : R (R y) = R y := congrArg q (hq y).1
    rw [← (Prod.mk.inj he).1,h,sub_self]
    exact zero_mem _
  have hsub : A.image f ∪ A.image g ⊆ (T ×ˢ T).filter fun u =>
      u.1 - u.2 ∈ Symp.dual S.hat ∧ u.1 - u.2 ∉ S.hat := by
    intro u hu
    rcases mem_union.mp hu with h|h
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨h₁,h₂,h₃⟩ := hs x hx
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h₁,h₂⟩,h₃⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hs x hx
    refine mem_filter.mpr ⟨mem_product.mpr ⟨h₂,h₁⟩,?_⟩
    change R x - x ∈ Symp.dual S.hat ∧ R x - x ∉ S.hat
    rw [← neg_sub,Submodule.neg_mem_iff,Submodule.neg_mem_iff]
    exact ⟨h₃,h₄⟩
  have ha (x : Symp ι F2) : (z ^ 2) ^ x.weight ≤ a (f x) := by
    rw [← pow_mul,two_mul,pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz hz' (hq x).2) (by positivity)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := a) hsub
    (fun _ _ _ => by unfold a; positivity))
  rw [two_mul,sum_union hd,
    sum_image (show Function.Injective f from fun _ _ h => congrArg Prod.fst h).injOn,
    sum_image (show Function.Injective g from fun _ _ h => congrArg Prod.snd h).injOn]
  exact add_le_add (sum_le_sum fun x _ => ha x)
    (sum_le_sum fun x _ => (ha x).trans_eq (mul_comm _ _))

/-- A truncated enumerator, in particular at the square root of the
physical fault rate. -/
noncomputable def partialBall (n s : ℕ) (z : ℝ) :=
  ∑ j ∈ range (s + 1), (n.choose j : ℝ) * (3 * z) ^ j

theorem sum_partialBall (s : ℕ) (z : ℝ) :
    ∑ x : Symp ι F2 with x.weight ≤ s, z ^ x.weight = partialBall (Fintype.card ι) s z := by
  let T := univ.filter fun x : Symp ι F2 => x.weight ≤ s
  have hm : ∀ x ∈ T, x.weight ∈ range (s + 1) :=
    fun x hx => mem_range.mpr (Nat.lt_add_one_of_le (mem_filter.mp hx).2)
  rw [← sum_fiberwise_of_maps_to' (g := Symp.weight) hm (fun j => z ^ j)]
  refine sum_congr rfl fun j hj => ?_
  have hc := Symp.card_weight_eq (ι := ι) j
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at hc
  have he : T.filter (fun x => x.weight = j) =
      univ.filter (fun x : Symp ι F2 => x.weight = j) := by
    ext x
    simp only [T,mem_filter,mem_univ,true_and]
    exact and_iff_right_of_imp fun h => h.symm ▸ Nat.le_of_lt_succ (mem_range.mp hj)
  rw [he,sum_const,nsmul_eq_mul,hc]
  push_cast
  ring

/-- **Finite block selection** using the exact local-stochastic count
tail and a truncated enumerator for the lower layers. -/
theorem stores_of_partialBall (block : J → B) (hk : k ≤ n) (hs : s < n)
    (hz : 0 ≤ z) (hz' : z ≤ 1) {ε : ℝ} (he : Fintype.card J *
      (sharp n (s + 1) (z ^ 2) + (partialBall n s z) ^ 2 / 2 ^ (n - k + 1)) ≤ ε) :
    Stores n k block (z ^ 2) ε := by
  classical
  let T := univ.filter fun x : Symp (Fin n) F2 => x.weight ≤ s
  let a (u : Symp (Fin n) F2 × Symp (Fin n) F2) := z ^ u.1.weight * z ^ u.2.weight
  obtain ⟨S,hS,h⟩ := exists_weighted_logical (k := k) (by simpa)
    (T ×ˢ T) (fun u => u.1 - u.2) a (fun _ _ => by unfold a; positivity)
  have heq : ∑ u ∈ T ×ˢ T, a u = (partialBall n s z) ^ 2 := by
    rw [sum_product]
    simp only [a,← mul_sum,← sum_mul,T,sum_partialBall,Fintype.card_fin,sq]
  rw [heq,Fintype.card_fin] at h
  obtain ⟨M,hM⟩ := S.exists_isBasis
  obtain ⟨q,hq⟩ := CosetDecoding.exists_isMinWeightDecoder (sympSyndrome M) Symp.weight
  let A := T.filter fun x => x - q (sympSyndrome M x) ∉ S.hat
  have hu : ∑ x ∈ A, (z ^ 2) ^ x.weight ≤ (partialBall n s z) ^ 2 / 2 ^ (n - k + 1) := by
    rw [pow_succ (2 : ℝ) (n - k),← div_div,le_div_iff₀ (by norm_num : (0 : ℝ) < 2),mul_comm]
    exact (half_pairs hM.isGeneratedBy hz hz' q hq s).trans h
  have hp' : z ^ 2 ≤ 1 := pow_le_one₀ hz hz'
  refine ⟨S,M,hM,hS.ge,?_⟩
  have hrel := reliable_of_exceptions (S := S) (M := M) block (sq_nonneg _) hp'
    (s := s) (by simpa) q A (fun x hx hh => mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,hx⟩,hh⟩)
  rw [Fintype.card_fin] at hrel
  exact hrel.mono ((mul_le_mul_of_nonneg_left (add_le_add_right hu _)
    (Nat.cast_nonneg _)).trans he)

/-- Integer-order tail estimate without large binomial coefficients. -/
theorem sharp_factorial {j t : ℕ} (ht : t ≤ n) (hj : j ≤ t) (hp : 0 ≤ p)
    (hp' : p ≤ 1) : sharp n t p ≤ (n * p) ^ j / t.descFactorial j := by
  refine (minimum ht hp hp' j hj).trans ?_
  rw [bound,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,← div_div,
    mul_pow]
  conv_rhs => rw [← div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div (α := ℝ) j n) (by positivity))
    (by positivity)

/-- A lower estimate using the actual minimizing factorial moment.
All bases are small even when the block length is large. -/
theorem sharp_factorial_lower {j t : ℕ} (ht : t ≤ n) (hj : order n t p = j)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ((↑(n + 1 - j) : ℝ) * p) ^ j / t.descFactorial j ≤ sharp n t p := by
  have hu : j ≤ t := hj ▸ order_le ht hp hp'
  have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hc : (0 : ℝ) < t.choose j := by exact_mod_cast Nat.choose_pos hu
  have hb : (↑(n + 1 - j) : ℝ) ^ j ≤ (j.factorial : ℝ) * n.choose j := by
    exact_mod_cast (Nat.pow_sub_le_descFactorial n j).trans_eq
      (Nat.descFactorial_eq_factorial_mul_choose n j)
  rw [sharp,hj,bound,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,mul_pow]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hb (pow_nonneg hp j)]

private theorem exp_tail {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a)
    (hs : (s : ℝ) ≤ a * x) :
    (∑ j ∈ range (s + 1), x ^ j / j.factorial) * (1 - a) ≤ x ^ s / s.factorial := by
  induction s with
  | zero => simpa using ha
  | succ s ih =>
    have h₁ : 0 < (s.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos s
    have h₂ : (s : ℝ) + 1 ≤ a * x := by simpa using hs
    have h₃ : x ^ s / (s.factorial : ℝ) ≤ a * (x ^ (s + 1) / (s + 1).factorial) := by
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
      field_simp
      linarith only [mul_le_mul_of_nonneg_right h₂ (pow_nonneg hx s)]
    rw [sum_range_succ,add_mul]
    linarith only [ih (by linarith only [h₂]),h₃]

theorem partialBall_nonneg (n s : ℕ) (hz : 0 ≤ z) : 0 ≤ partialBall n s z :=
  sum_nonneg (fun _ _ => by positivity)

/-- Geometric summation backwards from the last shell. Both the
cutoff and the ratio may be supplied as exact numerical values. -/
theorem partialBall_le (hz : 0 ≤ z) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hs : (s : ℝ) ≤ a * (n * (3 * z))) :
    partialBall n s z ≤ (n * (3 * z)) ^ s / s.factorial / (1 - a) := by
  rw [le_div_iff₀ (sub_pos.mpr ha')]
  refine le_trans ?_ (exp_tail (by positivity) ha hs)
  refine mul_le_mul_of_nonneg_right (sum_le_sum (fun j _ => ?_)) (sub_nonneg.mpr ha'.le)
  conv_rhs => rw [mul_pow,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div (α := ℝ) j n) (by positivity)

end StabCode.Memory
