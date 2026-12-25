/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.RandomRobustPuncture
import FTQCLean.Stabilizer.RandomCodes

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

omit [DecidableEq K] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
/-- Counting pairs by their first component. -/
theorem card_filter_fst_le {α β : Type*} [Fintype α] [Fintype β] {P : α × β → Prop}
    {_ : DecidablePred P} (Q : α → Prop) [DecidablePred Q] (h : ∀ xy, P xy → Q xy.1) :
    #(univ.filter P) ≤ #{x | Q x} * Fintype.card β := by
  rw [← card_univ, ← card_product]
  exact card_le_card fun xy hxy => mem_product.2
    ⟨mem_filter.2 ⟨mem_univ _, h xy (mem_filter.1 hxy).2⟩, mem_univ _⟩

omit [DecidableEq K] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
/-- Counting pairs by their second component. -/
theorem card_filter_snd_le {α β : Type*} [Fintype α] [Fintype β] {P : α × β → Prop}
    {_ : DecidablePred P} (Q : β → Prop) [DecidablePred Q] (h : ∀ xy, P xy → Q xy.2) :
    #(univ.filter P) ≤ Fintype.card α * #{y | Q y} := by
  rw [← card_univ, ← card_product]
  exact card_le_card fun xy hxy => mem_product.2
    ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, h xy (mem_filter.1 hxy).2⟩⟩

omit [DecidableEq K] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem card_union6_le {α : Type*} [DecidableEq α] (s₁ s₂ s₃ s₄ s₅ s₆ : Finset α) :
    #(s₁ ∪ s₂ ∪ s₃ ∪ s₄ ∪ (s₅ ∪ s₆)) ≤ #s₁ + #s₂ + #s₃ + #s₄ + (#s₅ + #s₆) := by
  have := card_union_le (s₁ ∪ s₂ ∪ s₃ ∪ s₄) (s₅ ∪ s₆)
  have := card_union_le (s₁ ∪ s₂ ∪ s₃) s₄
  have := card_union_le (s₁ ∪ s₂) s₃
  have := card_union_le s₁ s₂
  have := card_union_le s₅ s₆
  omega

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
  set NA := Fintype.card (Matrix (Fin k) A K)
  set NB := Fintype.card (Matrix (Fin k) B K)
  have hNA : (NA : ℝ) = (q : ℝ) ^ (k * n) := hcard A hA
  have hNB : (NB : ℝ) = (q : ℝ) ^ (k * n) := hcard B hB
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
  -- the union
  have hsub : ({GH : Matrix (Fin k) A K × Matrix (Fin k) B K |
      ¬ GoodPair k d p w ℓ m GH.1 GH.2} : Finset _) ⊆
      (({GH : Matrix (Fin k) A K × Matrix (Fin k) B K | ¬ Generates k d GH.1} : Finset _) ∪
        ({GH : Matrix (Fin k) A K × Matrix (Fin k) B K |
          ¬ ∀ x ∈ ofCheck GH.1, x ≠ 0 → d + 1 ≤ hammingNorm x} : Finset _) ∪
        ({GH : Matrix (Fin k) A K × Matrix (Fin k) B K | ¬ Generates k d GH.2} : Finset _) ∪
        ({GH : Matrix (Fin k) A K × Matrix (Fin k) B K |
          ¬ ∀ x ∈ ofCheck GH.2, x ≠ 0 → d + 1 ≤ hammingNorm x} : Finset _)) ∪
      (({GH : Matrix (Fin k) A K × Matrix (Fin k) B K |
          Generates k d GH.1 ∧ ¬ NoBadLight (ofGenerator GH.1) (ofCheck GH.2) p w ℓ m} :
            Finset _) ∪
        ({GH : Matrix (Fin k) A K × Matrix (Fin k) B K |
          Generates k d GH.2 ∧ ¬ NoBadLight (ofGenerator GH.2) (ofCheck GH.1) p w ℓ m} :
            Finset _)) := by
    intro GH hGH
    simp only [mem_filter, mem_univ, true_and] at hGH
    simp only [mem_union, mem_filter, mem_univ, true_and]
    by_contra hc
    simp only [not_or, not_and, not_not] at hc
    obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5, c6⟩ := hc
    exact hGH ⟨c1, c2, c3, c4, c5 c1, c6 c3⟩
  have e1 : (#{GH : Matrix (Fin k) A K × Matrix (Fin k) B K | ¬ Generates k d GH.1} : ℝ) ≤
      NA * NB * ((q : ℝ) ^ k * V / (q : ℝ) ^ n) := by
    refine le_trans (Nat.cast_le.2 (card_filter_fst_le (fun G => ¬ Generates k d G)
      fun _ h => h)) ?_
    push_cast
    have := hgen A hA
    nlinarith [show (0 : ℝ) ≤ NB from Nat.cast_nonneg _]
  have e2 : (#{GH : Matrix (Fin k) A K × Matrix (Fin k) B K |
      ¬ ∀ x ∈ ofCheck GH.1, x ≠ 0 → d + 1 ≤ hammingNorm x} : ℝ) ≤ NA * NB * (V / (q : ℝ) ^ k) := by
    refine le_trans (Nat.cast_le.2 (card_filter_fst_le (fun G : Matrix (Fin k) A K =>
      ¬ ∀ x ∈ ofCheck G, x ≠ 0 → d + 1 ≤ hammingNorm x) fun _ h => h)) ?_
    push_cast
    have := hker A hA
    nlinarith [show (0 : ℝ) ≤ NB from Nat.cast_nonneg _]
  have e3 : (#{GH : Matrix (Fin k) A K × Matrix (Fin k) B K | ¬ Generates k d GH.2} : ℝ) ≤
      NA * NB * ((q : ℝ) ^ k * V / (q : ℝ) ^ n) := by
    refine le_trans (Nat.cast_le.2 (card_filter_snd_le (fun H => ¬ Generates k d H)
      fun _ h => h)) ?_
    push_cast
    have := hgen B hB
    nlinarith [show (0 : ℝ) ≤ NA from Nat.cast_nonneg _]
  have e4 : (#{GH : Matrix (Fin k) A K × Matrix (Fin k) B K |
      ¬ ∀ x ∈ ofCheck GH.2, x ≠ 0 → d + 1 ≤ hammingNorm x} : ℝ) ≤ NA * NB * (V / (q : ℝ) ^ k) := by
    refine le_trans (Nat.cast_le.2 (card_filter_snd_le (fun H : Matrix (Fin k) B K =>
      ¬ ∀ x ∈ ofCheck H, x ≠ 0 → d + 1 ≤ hammingNorm x) fun _ h => h)) ?_
    push_cast
    have := hker B hB
    nlinarith [show (0 : ℝ) ≤ NA from Nat.cast_nonneg _]
  have e5 : (#{GH : Matrix (Fin k) A K × Matrix (Fin k) B K |
      Generates k d GH.1 ∧ ¬ NoBadLight (ofGenerator GH.1) (ofCheck GH.2) p w ℓ m} : ℝ) ≤
      NA * NB * ((2 ^ (2 * n) + 1) * hammingBallCard q (n * n) w * θ ^ q₀) := by
    rw [mul_assoc]
    refine card_filter_pair_le fun G => ?_
    by_cases hG : Generates k d G
    · refine le_trans ?_ (hrob A B hA hB _ (le_hammingNorm_of_generates hG))
      refine Nat.cast_le.2 (card_le_card fun H hH => ?_)
      simp only [mem_filter, mem_univ, true_and] at hH ⊢
      exact hH.2
    · simp only [hG, false_and, filter_false, card_empty, Nat.cast_zero]
      positivity
  have e6 : (#{GH : Matrix (Fin k) A K × Matrix (Fin k) B K |
      Generates k d GH.2 ∧ ¬ NoBadLight (ofGenerator GH.2) (ofCheck GH.1) p w ℓ m} : ℝ) ≤
      NA * NB * ((2 ^ (2 * n) + 1) * hammingBallCard q (n * n) w * θ ^ q₀) := by
    have hswap : #{GH : Matrix (Fin k) A K × Matrix (Fin k) B K |
        Generates k d GH.2 ∧ ¬ NoBadLight (ofGenerator GH.2) (ofCheck GH.1) p w ℓ m} =
        #{HG : Matrix (Fin k) B K × Matrix (Fin k) A K |
          Generates k d HG.1 ∧ ¬ NoBadLight (ofGenerator HG.1) (ofCheck HG.2) p w ℓ m} := by
      refine card_bij (fun GH _ => GH.swap) (fun GH hGH => ?_) (fun _ _ _ _ h => ?_)
        fun HG hHG => ⟨HG.swap, ?_, rfl⟩
      · simp only [mem_filter, mem_univ, true_and] at hGH ⊢
        exact hGH
      · exact Prod.swap_injective h
      · simp only [mem_filter, mem_univ, true_and] at hHG ⊢
        exact hHG
    rw [hswap, mul_comm (NA : ℝ), mul_assoc]
    refine card_filter_pair_le fun H => ?_
    by_cases hH : Generates k d H
    · refine le_trans ?_ (hrob B A hB hA _ (le_hammingNorm_of_generates hH))
      refine Nat.cast_le.2 (card_le_card fun G hG => ?_)
      simp only [mem_filter, mem_univ, true_and] at hG ⊢
      exact hG.2
    · simp only [hH, false_and, filter_false, card_empty, Nat.cast_zero]
      positivity
  have htot := card_le_card hsub
  have hu : (#{GH : Matrix (Fin k) A K × Matrix (Fin k) B K |
      ¬ GoodPair k d p w ℓ m GH.1 GH.2} : ℝ) ≤
      #{GH : Matrix (Fin k) A K × Matrix (Fin k) B K | ¬ Generates k d GH.1} +
      #{GH : Matrix (Fin k) A K × Matrix (Fin k) B K |
        ¬ ∀ x ∈ ofCheck GH.1, x ≠ 0 → d + 1 ≤ hammingNorm x} +
      #{GH : Matrix (Fin k) A K × Matrix (Fin k) B K | ¬ Generates k d GH.2} +
      #{GH : Matrix (Fin k) A K × Matrix (Fin k) B K |
        ¬ ∀ x ∈ ofCheck GH.2, x ≠ 0 → d + 1 ≤ hammingNorm x} +
      (#{GH : Matrix (Fin k) A K × Matrix (Fin k) B K |
        Generates k d GH.1 ∧ ¬ NoBadLight (ofGenerator GH.1) (ofCheck GH.2) p w ℓ m} +
      #{GH : Matrix (Fin k) A K × Matrix (Fin k) B K |
        Generates k d GH.2 ∧ ¬ NoBadLight (ofGenerator GH.2) (ofCheck GH.1) p w ℓ m}) := by
    exact_mod_cast htot.trans (card_union6_le _ _ _ _ _ _)
  refine hu.trans ?_
  have : (0 : ℝ) ≤ NA * NB := by positivity
  nlinarith [e1, e2, e3, e4, e5, e6]

end Good

end LinearCode
