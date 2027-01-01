/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.TensorCodes.RandomRobustPuncture
import FTQCLean.Stabilizer.Bounds.RandomCodes

/-!
# Random local codes for quantum Tanner codes

Leverrier–Zémor take the local codes of a quantum Tanner code at random: `C_A` spanned by the rows
of a uniformly random `k × n` matrix `G`, and `C_B` the kernel of a uniformly random `k × n`
matrix `H`. Then `C_A^⊥ = ker G` and `C_B^⊥` is spanned by the rows of `H`, so the dual pair has
the same shape with the two sides exchanged.

A pair `(G, H)` is **good** (`LinearCode.GoodPair`) if `G` and `H` both generate `[n, k, d + 1]`
codes, their kernels have distance at least `d + 1`, and neither `C_A ⊞ C_B` nor
`C_B^⊥ ⊞ C_A^⊥` nor any of their puncturings removing at most `p` positions has a bad light word.
A good pair gives local codes with all the properties used by the quantum Tanner construction:
dimensions adding to `n`, four distances, robustness of both dual tensor codes and of all their
puncturings (`LinearCode.GoodPair.isRobust`, `LinearCode.GoodPair.isRobust_dual`,
`LinearCode.GoodPair.isRobust_puncture`, `LinearCode.GoodPair.isRobust_dual_puncture`).

The fraction of bad pairs is at most
`2 (q^k V_q(n, d) / q^n + V_q(n, d) / q^k + (2^{2n} + 1) V_q(n², w) (q^p / q^k)^{q₀})`
(`LinearCode.card_not_goodPair_le`): the Gilbert–Varshamov union bounds for the four distances,
and Theorem 9 of Leverrier–Zémor for both dual tensor codes.

## References

* A. Leverrier and G. Zémor, *Quantum Tanner codes*, FOCS 2022, arXiv:2202.13641, Theorem 9 and
  Theorem 18.
-/

open Finset Module
open scoped Matrix

namespace LinearCode

universe u

variable {K ι : Type*} {A B : Type u} [Field K]

/-- Monotonicity of robustness in its parameters. -/
theorem IsRobust.mono [DecidableEq K] [Fintype A] [Fintype B] {C₁ : LinearCode K A}
    {C₂ : LinearCode K B} {d₁ d₂ w d₁' d₂' w' : ℕ} (h : IsRobust C₁ C₂ d₁ d₂ w)
    (h₁ : d₁' ≤ d₁) (h₂ : d₂' ≤ d₂) (hw : w' ≤ w) : IsRobust C₁ C₂ d₁' d₂' w' := by
  intro x hx hxw
  obtain ⟨R, S, hR, hS, hvan⟩ := h x hx (hxw.trans hw)
  exact ⟨R, S, le_trans (Nat.mul_le_mul_left _ h₂) hR, le_trans (Nat.mul_le_mul_left _ h₁) hS,
    hvan⟩

theorem le_hammingNorm_of_generates [DecidableEq K] [Fintype ι] {k d : ℕ}
    {G : Matrix (Fin k) ι K} (h : Generates k d G) :
    ∀ x ∈ ofGenerator G, x ≠ 0 → d + 1 ≤ hammingNorm x := fun x hx hx0 => by
  have := h.2.trans (minDist_le_hammingNorm _ hx hx0)
  exact_mod_cast this

/-! ### Good pairs -/

section Good

variable [DecidableEq K] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- A **good pair** of random matrices `G` (generating `C_A`) and `H` (checking `C_B`). -/
structure GoodPair (k d p w ℓ m : ℕ) (G : Matrix (Fin k) A K) (H : Matrix (Fin k) B K) :
    Prop where
  gen_G : Generates k d G
  ker_G : ∀ x ∈ ofCheck G, x ≠ 0 → d + 1 ≤ hammingNorm x
  gen_H : Generates k d H
  ker_H : ∀ x ∈ ofCheck H, x ≠ 0 → d + 1 ≤ hammingNorm x
  rob : NoBadLight (ofGenerator G) (ofCheck H) p w ℓ m
  rob' : NoBadLight (ofGenerator H) (ofCheck G) p w ℓ m

namespace GoodPair

variable {k d p w ℓ m : ℕ} {G : Matrix (Fin k) A K} {H : Matrix (Fin k) B K}

theorem dist_A (h : GoodPair k d p w ℓ m G H) :
    ∀ x ∈ ofGenerator G, x ≠ 0 → d + 1 ≤ hammingNorm x :=
  le_hammingNorm_of_generates h.gen_G

theorem dist_B (h : GoodPair k d p w ℓ m G H) :
    ∀ x ∈ ofCheck H, x ≠ 0 → d + 1 ≤ hammingNorm x := h.ker_H

theorem dist_A_dual (h : GoodPair k d p w ℓ m G H) :
    ∀ x ∈ (ofGenerator G).dual, x ≠ 0 → d + 1 ≤ hammingNorm x := by
  rw [dual_ofGenerator]; exact h.ker_G

theorem dist_B_dual (h : GoodPair k d p w ℓ m G H) :
    ∀ x ∈ (ofCheck H).dual, x ≠ 0 → d + 1 ≤ hammingNorm x := by
  rw [dual_ofCheck]; exact le_hammingNorm_of_generates h.gen_H

theorem finrank_A (h : GoodPair k d p w ℓ m G H) : finrank K (ofGenerator G) = k := h.gen_G.1

theorem finrank_B (h : GoodPair k d p w ℓ m G H) :
    finrank K (ofCheck H) + k = Fintype.card B := by
  have := finrank_dual_add_finrank (ofGenerator H)
  rw [dual_ofGenerator, h.gen_H.1] at this
  exact this

/-- A good pair makes `C_A ⊞ C_B` robust. -/
theorem isRobust (h : GoodPair k d p w ℓ m G H) (hm : m - 1 < d + 1)
    (hw : w / (ℓ + 1) < d + 1) :
    IsRobust (ofGenerator G) (ofCheck H) (d + 1 - (m - 1)) (d + 1 - w / (ℓ + 1)) w :=
  h.rob.isRobust h.dist_A h.dist_B hm hw

/-- A good pair makes `C_A^⊥ ⊞ C_B^⊥` robust. -/
theorem isRobust_dual (h : GoodPair k d p w ℓ m G H) (hm : m - 1 < d + 1)
    (hw : w / (ℓ + 1) < d + 1) :
    IsRobust (ofGenerator G).dual (ofCheck H).dual (d + 1 - w / (ℓ + 1)) (d + 1 - (m - 1)) w := by
  rw [dual_ofGenerator, dual_ofCheck]
  exact (h.rob'.isRobust (le_hammingNorm_of_generates h.gen_H) h.ker_G hm hw).symm

/-- A good pair makes every puncturing of `C_A ⊞ C_B` removing at most `p` positions robust. -/
theorem isRobust_puncture (h : GoodPair k d p w ℓ m G H) (hm : m - 1 + p < d + 1)
    (hw : w / (ℓ + 1) + p < d + 1) (A' : Finset A) (B' : Finset B)
    (hAB : A'ᶜ.card + B'ᶜ.card ≤ p) :
    IsRobust ((ofGenerator G).puncture A') ((ofCheck H).puncture B')
      (d + 1 - p - (m - 1)) (d + 1 - p - w / (ℓ + 1)) w :=
  h.rob.isRobust_puncture h.dist_A h.dist_B hm hw A' B' hAB

/-- A good pair makes every puncturing of `C_A^⊥ ⊞ C_B^⊥` removing at most `p` positions
robust. -/
theorem isRobust_dual_puncture (h : GoodPair k d p w ℓ m G H) (hm : m - 1 + p < d + 1)
    (hw : w / (ℓ + 1) + p < d + 1) (A' : Finset A) (B' : Finset B)
    (hAB : A'ᶜ.card + B'ᶜ.card ≤ p) :
    IsRobust ((ofGenerator G).dual.puncture A') ((ofCheck H).dual.puncture B')
      (d + 1 - p - w / (ℓ + 1)) (d + 1 - p - (m - 1)) w := by
  rw [dual_ofGenerator, dual_ofCheck]
  exact (h.rob'.isRobust_puncture (le_hammingNorm_of_generates h.gen_H) h.ker_G hm hw B' A'
    (by omega)).symm

end GoodPair

/-! ### Counting bad pairs -/

section Pairs

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The union bound for two events, relative to the size `N` of the space. -/
theorem card_filter_or_le {P Q : α → Prop} {_ : DecidablePred P} {_ : DecidablePred Q}
    {N x y : ℝ} (hP : (#{a | P a} : ℝ) ≤ N * x)
    (hQ : (#{a | Q a} : ℝ) ≤ N * y) : (#{a | P a ∨ Q a} : ℝ) ≤ N * (x + y) := by
  classical
  rw [filter_or, mul_add]
  refine le_trans ?_ (add_le_add hP hQ)
  exact_mod_cast card_union_le _ _

/-- **Counting bad pairs.** Let every bad pair `(a, b)` have a bad member or satisfy one of two
joint events. If the bad members have density at most `x` on both sides, and the joint events have
density at most `y`, then the bad pairs have density at most `2 (x + y)`. -/
theorem card_bad_pairs_le {P R : α × β → Prop} {R' : β × α → Prop} {Q : α → Prop} {Q' : β → Prop}
    {_ : DecidablePred P} {_ : DecidablePred R} {_ : DecidablePred R'} {_ : DecidablePred Q}
    {_ : DecidablePred Q'} {x y : ℝ} (hP : ∀ a b, P (a, b) → Q a ∨ Q' b ∨ R (a, b) ∨ R' (b, a))
    (hQ : (#{a | Q a} : ℝ) ≤ Fintype.card α * x) (hQ' : (#{b | Q' b} : ℝ) ≤ Fintype.card β * x)
    (hR : (#{p | R p} : ℝ) ≤ Fintype.card α * Fintype.card β * y)
    (hR' : (#{p | R' p} : ℝ) ≤ Fintype.card β * Fintype.card α * y) :
    (#{p | P p} : ℝ) ≤ Fintype.card α * Fintype.card β * (2 * (x + y)) := by
  have e1 : (#{p : α × β | Q p.1} : ℝ) ≤ Fintype.card α * Fintype.card β * x := by
    rw [show ({p : α × β | Q p.1} : Finset _) = ({a | Q a} : Finset α) ×ˢ univ by ext; simp,
      card_product, Nat.cast_mul, card_univ, mul_right_comm]
    exact mul_le_mul_of_nonneg_right hQ (Nat.cast_nonneg _)
  have e2 : (#{p : α × β | Q' p.2} : ℝ) ≤ Fintype.card α * Fintype.card β * x := by
    rw [show ({p : α × β | Q' p.2} : Finset _) = univ ×ˢ ({b | Q' b} : Finset β) by ext; simp,
      card_product, Nat.cast_mul, card_univ, mul_assoc]
    exact mul_le_mul_of_nonneg_left hQ' (Nat.cast_nonneg _)
  have e4 : (#{p : α × β | R' p.swap} : ℝ) ≤ Fintype.card α * Fintype.card β * y := by
    rw [mul_comm (Fintype.card α : ℝ)]
    have h : #{p : α × β | R' p.swap} = #{p | R' p} :=
      card_equiv (Equiv.prodComm α β) fun p => by simp
    rwa [h]
  have hsub : #{p | P p} ≤ #{p : α × β | Q p.1 ∨ Q' p.2 ∨ R p ∨ R' p.swap} :=
    card_le_card (monotone_filter_right _ fun p _ hp => hP p.1 p.2 hp)
  have h := card_filter_or_le e1 (card_filter_or_le e2 (card_filter_or_le hR e4))
  calc (#{p | P p} : ℝ) ≤ #{p : α × β | Q p.1 ∨ Q' p.2 ∨ R p ∨ R' p.swap} := Nat.cast_le.2 hsub
    _ ≤ _ := h
    _ = _ := by ring

end Pairs

omit [DecidableEq K] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
/-- Counting pairs fiberwise. -/
theorem card_filter_pair_le {α β : Type*} [Fintype α] [Fintype β] {P : α × β → Prop}
    {_ : DecidablePred P} {b : ℝ} (h : ∀ x, (#{y | P (x, y)} : ℝ) ≤ b) :
    (#(univ.filter P) : ℝ) ≤ Fintype.card α * b := by
  have : #(univ.filter P) = ∑ x, #{y | P (x, y)} := by
    rw [card_filter, Fintype.sum_prod_type]
    exact sum_congr rfl fun x _ => (card_filter _ _).symm
  rw [this, Nat.cast_sum, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  exact sum_le_sum fun x _ => h x

variable [Fintype K]

open scoped Classical in
/-- **Random local codes are good** (Leverrier–Zémor, Theorems 9 and 18). For uniformly random
`k × n` matrices `G` and `H`, with `p ≤ k` and `q₀ ℓ + p < d + 1`, the fraction of pairs that are
not good is at most
`2 (q^k V_q(n, d) / q^n + V_q(n, d) / q^k + (2^{2n} + 1) V_q(n², w) (q^p / q^k)^{q₀})`. -/
theorem card_not_goodPair_le {n k d p w ℓ q₀ : ℕ} (hA : Fintype.card A = n)
    (hB : Fintype.card B = n) (hn : 1 ≤ n) (hpk : p ≤ k) (hq : q₀ * ℓ + p < d + 1) :
    (#{GH : Matrix (Fin k) A K × Matrix (Fin k) B K |
        ¬ GoodPair k d p w ℓ ((q₀ - 1) * ℓ + 1) GH.1 GH.2} : ℝ) ≤
      Fintype.card (Matrix (Fin k) A K) * Fintype.card (Matrix (Fin k) B K) *
        (2 * ((Fintype.card K : ℝ) ^ k * hammingBallCard (Fintype.card K) n d /
            (Fintype.card K : ℝ) ^ n +
          hammingBallCard (Fintype.card K) n d / (Fintype.card K : ℝ) ^ k +
          (2 ^ (2 * n) + 1) * hammingBallCard (Fintype.card K) (n * n) w *
            ((Fintype.card K : ℝ) ^ p / (Fintype.card K : ℝ) ^ k) ^ q₀)) := by
  set q := Fintype.card K
  set m := (q₀ - 1) * ℓ + 1
  set V := hammingBallCard q n d
  set θ : ℝ := (q : ℝ) ^ p / (q : ℝ) ^ k
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Fintype.card_pos
  have hq0 : (0 : ℝ) < q := by linarith
  have hcard : ∀ (ι : Type _) [Fintype ι] [DecidableEq ι], Fintype.card ι = n →
      (Fintype.card (Matrix (Fin k) ι K) : ℝ) = (q : ℝ) ^ (k * n) := by
    intro ι _ _ hι
    rw [Fintype.card_eq_nat_card]
    simp [Matrix, ← pow_mul, mul_comm, q, ← hι]
  -- the four distance events
  have hgen : ∀ (ι : Type _) [Fintype ι] [DecidableEq ι], Fintype.card ι = n →
      (#{G : Matrix (Fin k) ι K | ¬ Generates k d G} : ℝ) ≤
        Fintype.card (Matrix (Fin k) ι K) * ((q : ℝ) ^ k * V / (q : ℝ) ^ n) := by
    intro ι _ _ hι
    have h := card_not_generates_div_le (K := K) (ι := ι) k d
    rw [hι, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)] at h
    refine le_trans (le_of_eq ?_) (h.trans ?_)
    · congr 2
    · rw [mul_comm]
      gcongr
      have : q ^ k - 1 ≤ q ^ k := Nat.sub_le _ _
      exact_mod_cast this
  have hker : ∀ (ι : Type _) [Fintype ι] [DecidableEq ι], Fintype.card ι = n →
      (#{G : Matrix (Fin k) ι K | ¬ ∀ x ∈ ofCheck G, x ≠ 0 → d + 1 ≤ hammingNorm x} : ℝ) ≤
        Fintype.card (Matrix (Fin k) ι K) * (V / (q : ℝ) ^ k) := by
    intro ι _ _ hι
    have h := card_exists_light_mem_ofCheck_le (K := K) (ι := ι) k d
    rw [hι] at h
    have h' : (#{G : Matrix (Fin k) ι K | ¬ ∀ x ∈ ofCheck G, x ≠ 0 → d + 1 ≤ hammingNorm x} : ℝ)
        ≤ V * ((q : ℝ) ^ (n - 1)) ^ k := by
      have : #{G : Matrix (Fin k) ι K | ¬ ∀ x ∈ ofCheck G, x ≠ 0 → d + 1 ≤ hammingNorm x} ≤
          #{H : Matrix (Fin k) ι K | ∃ x ∈ ofCheck H, x ≠ 0 ∧ hammingNorm x ≤ d} := by
        refine card_le_card fun G hG => ?_
        simp only [mem_filter, mem_univ, true_and, not_forall, not_le] at hG ⊢
        obtain ⟨x, hx, hx0, hxd⟩ := hG
        exact ⟨x, hx, hx0, by omega⟩
      exact_mod_cast this.trans h
    refine h'.trans (le_of_eq ?_)
    have hexp : k * n = (n - 1) * k + k := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hn, mul_comm]
    rw [hcard ι hι, ← pow_mul, hexp, pow_add]
    field_simp
  -- the two robustness events
  have hrob : ∀ (ι₁ ι₂ : Type _) [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂],
      Fintype.card ι₁ = n → Fintype.card ι₂ = n → ∀ C₁ : LinearCode K ι₁,
      (∀ a ∈ C₁, a ≠ 0 → d + 1 ≤ hammingNorm a) →
      (#{H : Matrix (Fin k) ι₂ K | ¬ NoBadLight C₁ (ofCheck H) p w ℓ m} : ℝ) ≤
        Fintype.card (Matrix (Fin k) ι₂ K) *
          ((2 ^ (2 * n) + 1) * hammingBallCard q (n * n) w * θ ^ q₀) := by
    intro ι₁ ι₂ _ _ _ _ h₁ h₂ C₁ hC₁
    have h := card_not_noBadLight_le (ι₂ := ι₂) C₁ hC₁ (r := k) (w := w) hpk hq
    rw [h₁, h₂, ← two_mul] at h
    refine h.trans (le_of_eq ?_)
    rw [hcard ι₂ h₂, mul_comm k n]
    ring
  have hpair : ∀ (ι₁ ι₂ : Type u) [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂],
      Fintype.card ι₁ = n → Fintype.card ι₂ = n →
      (#{GH : Matrix (Fin k) ι₁ K × Matrix (Fin k) ι₂ K |
          Generates k d GH.1 ∧ ¬ NoBadLight (ofGenerator GH.1) (ofCheck GH.2) p w ℓ m} : ℝ) ≤
        Fintype.card (Matrix (Fin k) ι₁ K) * Fintype.card (Matrix (Fin k) ι₂ K) *
          ((2 ^ (2 * n) + 1) * hammingBallCard q (n * n) w * θ ^ q₀) := by
    intro ι₁ ι₂ _ _ _ _ h₁ h₂
    rw [mul_assoc]
    refine card_filter_pair_le fun G => ?_
    by_cases hG : Generates k d G
    · refine le_trans ?_ (hrob ι₁ ι₂ h₁ h₂ _ (le_hammingNorm_of_generates hG))
      refine Nat.cast_le.2 (card_le_card fun H hH => ?_)
      simp only [mem_filter, mem_univ, true_and] at hH ⊢
      exact hH.2
    · simp only [hG, false_and, filter_false, card_empty, Nat.cast_zero]
      positivity
  refine card_bad_pairs_le (fun G H hGH => ?_) (card_filter_or_le (hgen A hA) (hker A hA))
    (card_filter_or_le (hgen B hB) (hker B hB)) (hpair A B hA hB) (hpair B A hB hA)
  by_contra hc
  simp only [not_or, not_and, not_not] at hc
  obtain ⟨⟨c1, c2⟩, ⟨c3, c4⟩, c5, c6⟩ := hc
  exact hGH ⟨c1, c2, c3, c4, c5 c1, c6 c3⟩

end Good

end LinearCode
