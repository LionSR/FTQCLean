/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.RomanoffLemma
import FTQCLean.ForMathlib.FiniteField.ShiftedPrimeSieve
import FTQCLean.ForMathlib.FiniteField.SchnirelmannGoldbach

/-!
# Romanoff's theorem

The integers of the form `p + 2^k` (`p` prime, `k ≥ 1`) have positive lower density
(Romanoff, 1934): `Romanoff.romanoff` gives `c > 0` with

`c X ≤ #{n ≤ X | n = p + 2^k}` for all `X ≥ 200`.

## Proof

Let `P(X)` be the pairs `(p, k)` with `p + 2^k ≤ X` and `φ(p, k) = p + 2^k`.

* **Many pairs** (`card_P_ge`): primes `p ≤ X/2` and `2^k ≤ X/2` give
  `|P(X)| ≥ π(X/2) log₂(X/2) ≥ X / 18`.
* **Few collisions** (`card_coll_le'`): a collision `p + 2^k = p' + 2^{k'}` with `k < k'` makes
  `p', p' + 2^k (2^m - 1)` a prime pair (`m = k' - k`). The sieve bound
  `ShiftedPrimeSieve.card_le_log_sq` counts these by `≪ H(2^m - 1)² X / log² X`, and
  Romanoff's lemma `∑_{m ≤ K} H(2^m - 1)² ≪ K` (`RomanoffLemma.sum_H_sq_le`) with
  `K ≈ log₂ X` gives `O(X)` collisions in total.
* **Cauchy–Schwarz** over the fibres of `φ` (`card_sq_le`):
  `|P|² ≤ |φ(P)| · #collisions`, so `|φ(P)| ≫ X`.
-/

open Finset Real

namespace Romanoff

open GoldbachSieve (H one_le_H)

/-- Cauchy–Schwarz for fibres: `|s|² ≤ |φ(s)| · #{(a, b) ∈ s² | φ a = φ b}`. -/
lemma card_sq_le {α β : Type*} [DecidableEq β] (s : Finset α) (φ : α → β) :
    (#s : ℝ) ^ 2 ≤ #(s.image φ) * #{x ∈ s ×ˢ s | φ x.1 = φ x.2} := by
  classical
  have h1 : (#s : ℝ) = ∑ y ∈ s.image φ, (#{a ∈ s | φ a = y} : ℝ) := by
    exact_mod_cast card_eq_sum_card_image φ s
  have h2 : (#{x ∈ s ×ˢ s | φ x.1 = φ x.2} : ℝ) =
      ∑ y ∈ s.image φ, (#{a ∈ s | φ a = y} : ℝ) ^ 2 := by
    have hmaps : ∀ x ∈ {x ∈ s ×ˢ s | φ x.1 = φ x.2}, φ x.1 ∈ s.image φ := by
      intro x hx
      simp only [mem_filter, mem_product] at hx
      exact mem_image_of_mem _ hx.1.1
    rw [card_eq_sum_card_fiberwise hmaps]
    push_cast
    refine sum_congr rfl fun y _ => ?_
    rw [sq, ← Nat.cast_mul, ← card_product]
    congr 2
    ext x
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨⟨h1, h4⟩, h2, h3 ▸ h4⟩
    · rintro ⟨⟨h1, h4⟩, h2, h3⟩
      exact ⟨⟨⟨h1, h2⟩, h4.trans h3.symm⟩, h4⟩
  rw [h1, h2]
  exact sq_sum_le_card_mul_sum_sq

lemma H_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : H (a * b) ≤ H a * H b := by
  rw [H, H, H, Nat.primeFactors_mul ha hb, ← prod_union_inter]
  have h1 : 1 ≤ ∏ p ∈ a.primeFactors ∩ b.primeFactors, (1 + 1 / (p : ℝ)) :=
    one_le_prod₀ fun _ _ => le_add_of_nonneg_right (by positivity)
  have h0 : 0 ≤ ∏ p ∈ a.primeFactors ∪ b.primeFactors, (1 + 1 / (p : ℝ)) :=
    prod_nonneg fun _ _ => by positivity
  nlinarith

lemma H_two_pow {k : ℕ} (hk : k ≠ 0) : H (2 ^ k) = 3 / 2 := by
  rw [H, Nat.primeFactors_prime_pow hk Nat.prime_two]; norm_num

/-- Prime pairs with difference `2^k (2^m - 1)`. -/
lemma card_pairs_le (X k m : ℕ) (hX : 1 ≤ X) (hm : 0 < m) :
    (#{q ∈ range (X + 1) | q.Prime ∧ (q + 2 ^ k * (2 ^ m - 1)).Prime} : ℝ) ≤
      7200 * H (2 ^ m - 1) ^ 2 * (X + 1 : ℕ) / log (X + 1 : ℕ) ^ 2 +
        9 * Real.sqrt (X + 1 : ℕ) := by
  have hm1 : 2 ^ m - 1 ≠ 0 := RomanoffLemma.two_pow_sub_one_ne_zero hm
  have hh : 0 < 2 ^ k * (2 ^ m - 1) := Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero hm1)
  have h := ShiftedPrimeSieve.card_le_log_sq (2 ^ k * (2 ^ m - 1)) (X + 1) hh (by omega)
  have hH : H (2 * (2 ^ k * (2 ^ m - 1))) ≤ 3 / 2 * H (2 ^ m - 1) := by
    rw [← mul_assoc, ← pow_succ']
    exact (H_mul_le (by positivity) hm1).trans (le_of_eq (by rw [H_two_pow (by omega)]))
  have hH0 : 0 ≤ H (2 * (2 ^ k * (2 ^ m - 1))) := le_trans zero_le_one (one_le_H _)
  have hsq : H (2 * (2 ^ k * (2 ^ m - 1))) ^ 2 ≤ 9 / 4 * H (2 ^ m - 1) ^ 2 := by
    have := pow_le_pow_left₀ hH0 hH 2
    nlinarith
  have hl : 0 < log (X + 1 : ℕ) := log_pos (by exact_mod_cast (by omega : 1 < X + 1))
  have hmain : 3200 * H (2 * (2 ^ k * (2 ^ m - 1))) ^ 2 * (X + 1 : ℕ) / log (X + 1 : ℕ) ^ 2 ≤
      7200 * H (2 ^ m - 1) ^ 2 * (X + 1 : ℕ) / log (X + 1 : ℕ) ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hX0 : (0 : ℝ) ≤ (X + 1 : ℕ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hsq hX0]
  calc _ ≤ _ := h
    _ ≤ _ := by linarith

/-- The pairs `(p, k)` with `p` prime, `1 ≤ k ≤ log₂ X` and `p + 2^k ≤ X`. -/
def P (X : ℕ) : Finset (ℕ × ℕ) :=
  {x ∈ {p ∈ range (X + 1) | p.Prime} ×ˢ Ioc 0 (Nat.log 2 X) | x.1 + 2 ^ x.2 ≤ X}

/-- `(p, k) ↦ p + 2^k`. -/
def φ (x : ℕ × ℕ) : ℕ := x.1 + 2 ^ x.2

lemma mem_P {X : ℕ} {x : ℕ × ℕ} :
    x ∈ P X ↔ x.1.Prime ∧ 0 < x.2 ∧ x.2 ≤ Nat.log 2 X ∧ x.1 + 2 ^ x.2 ≤ X := by
  simp only [P, mem_filter, mem_product, mem_range, mem_Ioc]
  constructor
  · rintro ⟨⟨⟨_, h2⟩, h3, h4⟩, h5⟩; exact ⟨h2, h3, h4, h5⟩
  · rintro ⟨h2, h3, h4, h5⟩
    exact ⟨⟨⟨Nat.lt_succ_of_le (le_trans (Nat.le_add_right _ _) h5), h2⟩, h3, h4⟩, h5⟩

/-- The off-diagonal collisions with `k < k'`. -/
lemma card_offdiag_le (X : ℕ) (hX : 1 ≤ X) :
    (#{x ∈ P X ×ˢ P X | φ x.1 = φ x.2 ∧ x.1.2 < x.2.2} : ℝ) ≤
      Nat.log 2 X * ∑ m ∈ Ioc 0 (Nat.log 2 X),
        (7200 * H (2 ^ m - 1) ^ 2 * (X + 1 : ℕ) / log (X + 1 : ℕ) ^ 2 +
          9 * Real.sqrt (X + 1 : ℕ)) := by
  classical
  set K := Nat.log 2 X
  set B : ℕ → ℝ := fun m => 7200 * H (2 ^ m - 1) ^ 2 * (X + 1 : ℕ) / log (X + 1 : ℕ) ^ 2 +
    9 * Real.sqrt (X + 1 : ℕ)
  have hB0 : ∀ m, 0 ≤ B m := fun m => by
    have := one_le_H (2 ^ m - 1)
    positivity
  set Cl := {x ∈ P X ×ˢ P X | φ x.1 = φ x.2 ∧ x.1.2 < x.2.2}
  set T := {kk ∈ Ioc 0 K ×ˢ Ioc 0 K | kk.1 < kk.2}
  have hmaps : ∀ x ∈ Cl, (x.1.2, x.2.2) ∈ T := by
    intro x hx
    simp only [Cl, mem_filter, mem_product] at hx
    have h1 := mem_P.mp hx.1.1
    have h2 := mem_P.mp hx.1.2
    simp only [T, mem_filter, mem_product, mem_Ioc]
    exact ⟨⟨⟨h1.2.1, h1.2.2.1⟩, h2.2.1, h2.2.2.1⟩, hx.2.2⟩
  have hfib : ∀ kk ∈ T, (#{x ∈ Cl | (x.1.2, x.2.2) = kk} : ℝ) ≤ B (kk.2 - kk.1) := by
    rintro ⟨k, k'⟩ hkk
    simp only [T, mem_filter, mem_product, mem_Ioc] at hkk
    obtain ⟨⟨⟨hk0, _⟩, hk'0, _⟩, hlt⟩ := hkk
    obtain ⟨m, rfl⟩ : ∃ m, k' = k + m := ⟨k' - k, by omega⟩
    have hm : 0 < m := by omega
    simp only [Nat.add_sub_cancel_left]
    have hpow : 2 ^ (k + m) = 2 ^ k * 2 ^ m := pow_add 2 k m
    have hsub : 2 ^ k * (2 ^ m - 1) = 2 ^ k * 2 ^ m - 2 ^ k := Nat.mul_sub_one _ _
    have hge : 2 ^ k ≤ 2 ^ k * 2 ^ m := Nat.le_mul_of_pos_right _ (by positivity)
    have hle : #{x ∈ Cl | (x.1.2, x.2.2) = (k, k + m)} ≤
        #{q ∈ range (X + 1) | q.Prime ∧ (q + 2 ^ k * (2 ^ m - 1)).Prime} := by
      refine card_le_card_of_injOn (fun x => x.2.1) (fun x hx => ?_) fun x hx y hy hxy => ?_
      · simp only [Cl, coe_filter, Set.mem_ofPred_eq, mem_filter, mem_product,
          Prod.mk.injEq] at hx
        obtain ⟨⟨⟨hx1, hx2⟩, hφ, _⟩, hk1, hk2⟩ := hx
        have h1 := mem_P.mp hx1
        have h2 := mem_P.mp hx2
        simp only [φ] at hφ
        rw [hk1, hk2, hpow] at hφ
        simp only [mem_coe, mem_filter, mem_range]
        refine ⟨Nat.lt_succ_of_le (le_trans (Nat.le_add_right _ _) h2.2.2.2), h2.1, ?_⟩
        have : x.2.1 + 2 ^ k * (2 ^ m - 1) = x.1.1 := by
          rw [hsub]
          generalize 2 ^ k * 2 ^ m = A at *
          generalize 2 ^ k = a at *
          omega
        rw [this]; exact h1.1
      · simp only [Cl, coe_filter, Set.mem_ofPred_eq, mem_filter, Prod.mk.injEq] at hx hy
        obtain ⟨⟨_, hφx, _⟩, hkx1, hkx2⟩ := hx
        obtain ⟨⟨_, hφy, _⟩, hky1, hky2⟩ := hy
        simp only [φ] at hφx hφy
        simp only at hxy
        have h1 : x.1.1 = y.1.1 := by
          rw [hkx1, hkx2] at hφx; rw [hky1, hky2] at hφy
          generalize 2 ^ k = a at *
          generalize 2 ^ (k + m) = A at *
          omega
        exact Prod.ext (Prod.ext h1 (hkx1.trans hky1.symm)) (Prod.ext hxy (hkx2.trans hky2.symm))
    calc (#{x ∈ Cl | (x.1.2, x.2.2) = (k, k + m)} : ℝ)
        ≤ #{q ∈ range (X + 1) | q.Prime ∧ (q + 2 ^ k * (2 ^ m - 1)).Prime} := by
          exact_mod_cast hle
      _ ≤ B m := card_pairs_le X k m hX hm
  have hsumT : ∑ kk ∈ T, B (kk.2 - kk.1) ≤ K * ∑ m ∈ Ioc 0 K, B m := by
    calc ∑ kk ∈ T, B (kk.2 - kk.1)
        = ∑ k ∈ Ioc 0 K, ∑ k' ∈ Ioc 0 K, if k < k' then B (k' - k) else 0 := by
          rw [← sum_product' (f := fun k k' => if k < k' then B (k' - k) else 0), ← sum_filter]
      _ ≤ ∑ k ∈ Ioc 0 K, ∑ m ∈ Ioc 0 K, B m := by
          refine sum_le_sum fun k hk => ?_
          rw [← sum_filter]
          calc ∑ k' ∈ Ioc 0 K with k < k', B (k' - k)
              = ∑ m ∈ {k' ∈ Ioc 0 K | k < k'}.image (fun k' => k' - k), B m := by
                rw [sum_image]
                intro a ha b hb hab
                simp only [coe_filter, Set.mem_ofPred_eq] at ha hb
                simp only at hab
                omega
            _ ≤ ∑ m ∈ Ioc 0 K, B m := by
                refine sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun m _ _ => hB0 m
                obtain ⟨k', hk', rfl⟩ := mem_image.mp hm
                simp only [mem_filter, mem_Ioc] at hk' ⊢
                omega
      _ = K * ∑ m ∈ Ioc 0 K, B m := by
          rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.sub_zero]
  calc (#Cl : ℝ) = ∑ kk ∈ T, (#{x ∈ Cl | (x.1.2, x.2.2) = kk} : ℝ) := by
        exact_mod_cast card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ kk ∈ T, B (kk.2 - kk.1) := sum_le_sum hfib
    _ ≤ _ := hsumT

/-- All collisions: `#{(a, b) ∈ P² | φ a = φ b} ≤ |P| + 2 K ∑_{m ≤ K} B(m)`. -/
lemma card_coll_le (X : ℕ) (hX : 1 ≤ X) :
    (#{x ∈ P X ×ˢ P X | φ x.1 = φ x.2} : ℝ) ≤ #(P X) +
      2 * (Nat.log 2 X * ∑ m ∈ Ioc 0 (Nat.log 2 X),
        (7200 * H (2 ^ m - 1) ^ 2 * (X + 1 : ℕ) / log (X + 1 : ℕ) ^ 2 +
          9 * Real.sqrt (X + 1 : ℕ))) := by
  classical
  set C := {x ∈ P X ×ˢ P X | φ x.1 = φ x.2}
  set D := {x ∈ P X ×ˢ P X | φ x.1 = φ x.2 ∧ x.1.2 = x.2.2}
  set L := {x ∈ P X ×ˢ P X | φ x.1 = φ x.2 ∧ x.1.2 < x.2.2}
  set G := {x ∈ P X ×ˢ P X | φ x.1 = φ x.2 ∧ x.2.2 < x.1.2}
  have hsub : C ⊆ D ∪ L ∪ G := by
    intro x hx
    simp only [C, D, L, G, mem_union, mem_filter] at hx ⊢
    rcases lt_trichotomy x.1.2 x.2.2 with h | h | h
    · exact Or.inl (Or.inr ⟨hx.1, hx.2, h⟩)
    · exact Or.inl (Or.inl ⟨hx.1, hx.2, h⟩)
    · exact Or.inr ⟨hx.1, hx.2, h⟩
  have hD : #D ≤ #(P X) := by
    refine card_le_card_of_injOn Prod.fst (fun x hx => ?_) fun x hx y hy hxy => ?_
    · simp only [D, coe_filter, Set.mem_ofPred_eq, mem_product] at hx
      exact hx.1.1
    · simp only [D, coe_filter, Set.mem_ofPred_eq, mem_product] at hx hy
      have h2 : x.2.2 = y.2.2 := by rw [← hx.2.2, ← hy.2.2, hxy]
      have h1 : x.2.1 = y.2.1 := by
        have e1 := hx.2.1; have e2 := hy.2.1
        simp only [φ] at e1 e2
        rw [hxy, h2] at e1
        omega
      exact Prod.ext hxy (Prod.ext h1 h2)
  have hG : #G ≤ #L := by
    refine card_le_card_of_injOn Prod.swap (fun x hx => ?_) fun x _ y _ hxy => by
      simpa using hxy
    simp only [G, L, coe_filter, Set.mem_ofPred_eq, mem_product, Prod.fst_swap,
      Prod.snd_swap] at hx ⊢
    exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2.1.symm, hx.2.2⟩
  have hL := card_offdiag_le X hX
  have hC : #C ≤ #D + #L + #G :=
    (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have hC' : (#C : ℝ) ≤ #D + #L + #G := by exact_mod_cast hC
  have hD' : (#D : ℝ) ≤ #(P X) := by exact_mod_cast hD
  have hG' : (#G : ℝ) ≤ #L := by exact_mod_cast hG
  linarith

lemma log_two_ge : (1 : ℝ) / 2 < log 2 := by have := Real.log_two_gt_d9; linarith

lemma log_le_of_pow_le {K X : ℕ} (h : 2 ^ K ≤ X) : (K : ℝ) * log 2 ≤ log X := by
  have h' : ((2 ^ K : ℕ) : ℝ) ≤ X := by exact_mod_cast h
  push_cast at h'
  calc (K : ℝ) * log 2 = log ((2 : ℝ) ^ K) := by rw [Real.log_pow]
    _ ≤ log X := log_le_log (by positivity) h'

/-- `|P(X)| ≥ X / 18` for `X ≥ 200`. -/
lemma card_P_ge (X : ℕ) (hX : 200 ≤ X) : (X : ℝ) / 18 ≤ #(P X) := by
  set n := X / 2
  have hn : 100 ≤ n := by omega
  set S' := {p ∈ range (n + 1) | p.Prime}
  set K' := Ioc 0 (Nat.log 2 n)
  have hsub : S' ×ˢ K' ⊆ P X := by
    intro x hx
    simp only [S', K', mem_product, mem_filter, mem_range, mem_Ioc] at hx
    have hpow : 2 ^ x.2 ≤ n :=
      (Nat.pow_le_pow_right (by norm_num) hx.2.2).trans (Nat.pow_log_le_self 2 (by omega))
    refine mem_P.mpr ⟨hx.1.2, hx.2.1, hx.2.2.trans (Nat.log_mono_right (Nat.div_le_self _ _)),
      by omega⟩
  have hcard : (#S' : ℝ) * Nat.log 2 n ≤ #(P X) := by
    have := card_le_card hsub
    rw [card_product, Nat.card_Ioc, Nat.sub_zero] at this
    exact_mod_cast this
  have h1 := SchnirelmannGoldbach.card_primes_ge n hn
  have hn100 : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 2 ≤ log n := by
    rw [le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    have : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    nlinarith [exp_pos 1]
  have hL : log n / 2 ≤ Nat.log 2 n := by
    have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hlt' : log n < (Nat.log 2 n + 1 : ℕ) * log 2 := by
      have : (n : ℝ) < ((2 ^ (Nat.log 2 n + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
      push_cast at this
      calc log n < log ((2 : ℝ) ^ (Nat.log 2 n + 1)) := log_lt_log (by linarith) this
        _ = _ := by rw [Real.log_pow]
    have h2 := Real.log_two_lt_d9
    push_cast at hlt'
    have h0 : (0 : ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
    nlinarith
  have hX3 : (X : ℝ) ≤ 3 * n := by
    have : X ≤ 3 * n := by omega
    exact_mod_cast this
  have hlog0 : 0 < log n := by linarith
  have hS0 : 0 ≤ (n : ℝ) / (3 * log n) := by positivity
  calc (X : ℝ) / 18 ≤ n / 6 := by linarith
    _ = n / (3 * log n) * (log n / 2) := by field_simp; ring
    _ ≤ #S' * Nat.log 2 n := mul_le_mul h1 hL (by positivity) (Nat.cast_nonneg _)
    _ ≤ _ := hcard

/-- The constant in the collision bound. -/
noncomputable def A : ℝ := 235929600 * exp 36 + 2304

lemma A_pos : 0 < A := by unfold A; positivity

/-- Collisions are `O(X)`: `#{(a, b) ∈ P² | φ a = φ b} ≤ |P| + A X`. -/
lemma card_coll_le' (X : ℕ) (hX : 2 ≤ X) :
    (#{x ∈ P X ×ˢ P X | φ x.1 = φ x.2} : ℝ) ≤ #(P X) + A * X := by
  have h := card_coll_le X (by omega)
  set K := Nat.log 2 X
  set Y : ℝ := ((X + 1 : ℕ) : ℝ)
  have hY : (3 : ℝ) ≤ Y := by simp only [Y]; exact_mod_cast (by omega : 3 ≤ X + 1)
  have hlY : 0 < log Y := log_pos (by linarith)
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hYX : Y ≤ 2 * X := by simp only [Y]; push_cast; linarith
  have hK : (K : ℝ) ≤ 2 * log Y := by
    have h1 := log_le_of_pow_le (Nat.pow_log_le_self 2 (by omega : X ≠ 0))
    have h2 : log X ≤ log Y := log_le_log (by linarith) (by simp only [Y]; push_cast; linarith)
    have h3 := log_two_ge
    have h0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    nlinarith
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hK2 : (K : ℝ) ^ 2 ≤ 4 * log Y ^ 2 := by nlinarith
  have hsum := RomanoffLemma.sum_H_sq_le K
  have hB : ∑ m ∈ Ioc 0 K, (7200 * H (2 ^ m - 1) ^ 2 * Y / log Y ^ 2 + 9 * Real.sqrt Y) ≤
      7200 * Y / log Y ^ 2 * (2048 * exp 36 * K) + 9 * K * Real.sqrt Y := by
    rw [sum_add_distrib, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
    have e : ∑ m ∈ Ioc 0 K, 7200 * H (2 ^ m - 1) ^ 2 * Y / log Y ^ 2 =
        7200 * Y / log Y ^ 2 * ∑ m ∈ Ioc 0 K, H (2 ^ m - 1) ^ 2 := by
      rw [mul_sum]; refine sum_congr rfl fun m _ => by ring
    rw [e]
    have : 7200 * Y / log Y ^ 2 * ∑ m ∈ Ioc 0 K, H (2 ^ m - 1) ^ 2 ≤
        7200 * Y / log Y ^ 2 * (2048 * exp 36 * K) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    linarith
  have hL4 := SchnirelmannGoldbach.log_pow_four_le (x := Y) (by linarith)
  have hsq : log Y ^ 2 ≤ 16 * Real.sqrt Y := by
    have h1 : log Y ^ 2 = Real.sqrt (log Y ^ 4) := by
      rw [show log Y ^ 4 = (log Y ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [h1]
    calc Real.sqrt (log Y ^ 4) ≤ Real.sqrt (256 * Y) := Real.sqrt_le_sqrt hL4
      _ = 16 * Real.sqrt Y := by
        rw [Real.sqrt_mul (by norm_num), show (256 : ℝ) = 16 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
  have hsY : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt (by linarith)
  have hs0 : 0 ≤ Real.sqrt Y := Real.sqrt_nonneg _
  have t1 : (K : ℝ) * (7200 * Y / log Y ^ 2 * (2048 * exp 36 * K)) ≤
      4 * 7200 * 2048 * exp 36 * Y := by
    have e : (K : ℝ) * (7200 * Y / log Y ^ 2 * (2048 * exp 36 * K)) =
        7200 * 2048 * exp 36 * Y * (K ^ 2 / log Y ^ 2) := by ring
    rw [e]
    have : (K : ℝ) ^ 2 / log Y ^ 2 ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hE : 0 ≤ 7200 * 2048 * exp 36 * Y := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hE]
  have t2 : (K : ℝ) * (9 * K * Real.sqrt Y) ≤ 9 * 64 * Y := by
    have : (K : ℝ) ^ 2 * Real.sqrt Y ≤ 64 * Y := by
      calc (K : ℝ) ^ 2 * Real.sqrt Y ≤ (4 * log Y ^ 2) * Real.sqrt Y :=
            mul_le_mul_of_nonneg_right hK2 hs0
        _ ≤ (4 * (16 * Real.sqrt Y)) * Real.sqrt Y :=
            mul_le_mul_of_nonneg_right (by linarith) hs0
        _ = 64 * Y := by rw [mul_assoc, mul_assoc, hsY]; ring
    nlinarith
  have hE : 2 * (K * ∑ m ∈ Ioc 0 K,
      (7200 * H (2 ^ m - 1) ^ 2 * Y / log Y ^ 2 + 9 * Real.sqrt Y)) ≤ A * X := by
    have := mul_le_mul_of_nonneg_left hB hK0
    have hA : 2 * (4 * 7200 * 2048 * exp 36 * Y + 9 * 64 * Y) ≤ A * X := by
      unfold A
      have : 0 ≤ exp 36 := (exp_pos _).le
      nlinarith
    nlinarith
  linarith

/-- **Romanoff's theorem** (1934), quantitative form: for `X ≥ 200`, at least
`X / (18 + 324 A)` integers in `[1, X]` are of the form `p + 2^k` (`p` prime, `k ≥ 1`). -/
theorem card_image_ge (X : ℕ) (hX : 200 ≤ X) : X / (18 + 324 * A) ≤ #((P X).image φ) := by
  classical
  have hcs := card_sq_le (P X) φ
  have hP := card_P_ge X hX
  have hC := card_coll_le' X (by omega)
  have hA := A_pos
  set t : ℝ := (#(P X) : ℝ)
  set I : ℝ := (#((P X).image φ) : ℝ)
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hI0 : 0 ≤ I := Nat.cast_nonneg _
  have ht0 : 0 < t := by linarith [div_pos hX0 (by norm_num : (0 : ℝ) < 18)]
  have key : t ^ 2 ≤ I * (t + A * X) :=
    hcs.trans (mul_le_mul_of_nonneg_left hC hI0)
  have h1 : (X : ℝ) * (t + A * X) ≤ t ^ 2 * (18 + 324 * A) := by
    have a1 : (X : ℝ) ≤ 18 * t := by linarith
    have a2 : (X : ℝ) * X ≤ 324 * t ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left a2 hA.le]
  have h2 : (X : ℝ) * (t + A * X) ≤ I * (18 + 324 * A) * (t + A * X) := by
    calc (X : ℝ) * (t + A * X) ≤ t ^ 2 * (18 + 324 * A) := h1
      _ ≤ I * (t + A * X) * (18 + 324 * A) :=
          mul_le_mul_of_nonneg_right key (by positivity)
      _ = _ := by ring
  have h3 := le_of_mul_le_mul_right h2 (by positivity)
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Romanoff's theorem**: the integers of the form `p + 2^k` (`p` prime, `k ≥ 1`) have positive
lower density: there is `c > 0` with `c X ≤ #{n ≤ X | n = p + 2^k}` for all `X ≥ 200`. -/
theorem romanoff : ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 200 ≤ X →
    c * X ≤ #{n ∈ Icc 1 X | ∃ k ∈ range (n + 1), 0 < k ∧ 2 ^ k ≤ n ∧ (n - 2 ^ k).Prime} := by
  classical
  refine ⟨1 / (18 + 324 * A), by have := A_pos; positivity, fun X hX => ?_⟩
  have h := card_image_ge X hX
  have hsub : (P X).image φ ⊆
      {n ∈ Icc 1 X | ∃ k ∈ range (n + 1), 0 < k ∧ 2 ^ k ≤ n ∧ (n - 2 ^ k).Prime} := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hn
    obtain ⟨hp, hk, _, hle⟩ := mem_P.mp hx
    have hlt : x.2 < 2 ^ x.2 := Nat.lt_two_pow_self
    have h2 := hp.two_le
    simp only [φ, mem_filter, mem_Icc, mem_range]
    refine ⟨⟨by omega, hle⟩, x.2, by omega, hk, by omega, ?_⟩
    rw [Nat.add_sub_cancel]; exact hp
  have := card_le_card hsub
  calc 1 / (18 + 324 * A) * (X : ℝ) = X / (18 + 324 * A) := by ring
    _ ≤ #((P X).image φ) := h
    _ ≤ _ := by exact_mod_cast this

end Romanoff
