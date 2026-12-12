/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.SemiprimeCount
import FTQCLean.ForMathlib.FiniteField.PrimeNumberTheorem
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-!
# Landau's theorem on semiprimes: `π₂(N) ~ N log log N / log N`

`Semiprimes.card_pairs_le` and `Semiprimes.card_pairs_ge` give the order of magnitude of the
number `π₂(N) = #(pairs N)` of products `p q ≤ N` of two primes. With the prime number theorem
(`ElementaryPNT.tendsto_primeCounting_mul_log_div`) we get the asymptotic.

## Proof

* **Upper bound.** `π₂(N) ≤ ∑_{p ≤ √N} π(N/p)`, and `π(N/p) ≤ (1+η) (N/p) / log(N/p)`
  (monotonicity of `t / log t`). For `p ≤ A = ⌊N^δ⌋` we have `log(N/p) ≥ (1-δ) log N`, and for
  `p ≤ √N` we have `log(N/p) ≥ log N / 2`. Mertens' theorem
  (`Mertens.abs_sum_inv_sub_log_log_le`) bounds `∑_{p ≤ A} 1/p ≤ log log N + 11` and
  `∑_{A < p ≤ √N} 1/p ≤ log(1/δ) + 22`.
* **Lower bound.** Counting only `p ≤ A < q`,
  `π₂(N) ≥ ∑_{p ≤ A} (π(N/p) - π(A)) ≥ (1-η) N/log N · ∑_{p ≤ A} 1/p - A(A+1)`, with
  `∑_{p ≤ A} 1/p ≥ log log N + log(δ/2) - 11` and `A(A+1) ≤ 2√N`.

## Main results

* `Semiprimes.card_pairs_le_sum`, `Semiprimes.sum_le_card_pairs`: the counting bounds.
* `Semiprimes.pnt_bounds`: the prime number theorem as two-sided bounds.
* `Semiprimes.card_pairs_upper`, `Semiprimes.card_pairs_lower`: the two estimates.
* `Semiprimes.eventually_bounds`: `(1-e) N log log N < π₂(N) log N < (1+e) N log log N`.
* `Semiprimes.tendsto_card_pairs`: `π₂(N) log N / (N log log N) → 1`.
-/

open Finset Real Filter Topology

namespace Semiprimes

lemma inner_eq_zero {N p : ℕ} (hp : Nat.sqrt N < p) :
    #{q ∈ Nat.primesLE N | p ≤ q ∧ p * q ≤ N} = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro q - ⟨hpq, hN⟩
  have : p * p ≤ N := (Nat.mul_le_mul_left p hpq).trans hN
  exact absurd (Nat.le_sqrt.2 this) (not_le.2 hp)

lemma inner_le (N p : ℕ) (hp : 0 < p) :
    #{q ∈ Nat.primesLE N | p ≤ q ∧ p * q ≤ N} ≤ Nat.primeCounting (N / p) := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  refine card_le_card fun q hq => ?_
  simp only [mem_filter, mem_primesLE] at hq ⊢
  exact ⟨(Nat.le_div_iff_mul_le hp).2 (by rw [mul_comm]; exact hq.2.2), hq.1.2⟩

/-- `π₂(N) ≤ ∑_{p ≤ √N} π(N/p)`. -/
lemma card_pairs_le_sum (N : ℕ) :
    #(pairs N) ≤ ∑ p ∈ Nat.primesLE (Nat.sqrt N), Nat.primeCounting (N / p) := by
  rw [card_pairs_eq]
  have hsub : Nat.primesLE (Nat.sqrt N) ⊆ Nat.primesLE N := by
    intro p hp
    rw [mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans (Nat.sqrt_le_self N), hp.2⟩
  rw [← sum_subset hsub (fun p hp hp' => by
    rw [mem_primesLE] at hp hp'
    exact inner_eq_zero (not_le.1 fun h => hp' ⟨h, hp.2⟩))]
  exact sum_le_sum fun p hp => inner_le N p (mem_primesLE.1 hp).2.pos

lemma inner_ge {N p A : ℕ} (hpA : p ≤ A) (hp : 0 < p) :
    Nat.primeCounting (N / p) ≤ Nat.primeCounting A +
      #{q ∈ Nat.primesLE N | p ≤ q ∧ p * q ≤ N} := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro q hq
  rw [mem_primesLE] at hq
  rw [mem_union, mem_filter, mem_primesLE, mem_primesLE]
  by_cases hqA : q ≤ A
  · exact Or.inl ⟨hqA, hq.2⟩
  · push Not at hqA
    have hpq : p * q ≤ N := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp).1 hq.1
    exact Or.inr ⟨⟨(Nat.le_mul_of_pos_left q hp).trans hpq, hq.2⟩, by omega, hpq⟩

/-- `∑_{p ≤ A} (π(N/p) - π(A)) ≤ π₂(N)` for `A ≤ √N`. -/
lemma sum_le_card_pairs {N A : ℕ} (hA : A ≤ N) :
    ∑ p ∈ Nat.primesLE A, ((Nat.primeCounting (N / p) : ℝ) - Nat.primeCounting A) ≤
      #(pairs N) := by
  rw [card_pairs_eq]
  have hsub : Nat.primesLE A ⊆ Nat.primesLE N := by
    intro p hp
    rw [mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans hA, hp.2⟩
  push_cast
  calc ∑ p ∈ Nat.primesLE A, ((Nat.primeCounting (N / p) : ℝ) - Nat.primeCounting A)
      ≤ ∑ p ∈ Nat.primesLE A, (#{q ∈ Nat.primesLE N | p ≤ q ∧ p * q ≤ N} : ℝ) := by
        refine sum_le_sum fun p hp => ?_
        rw [mem_primesLE] at hp
        have := inner_ge (N := N) hp.1 hp.2.pos
        have : (Nat.primeCounting (N / p) : ℝ) ≤ Nat.primeCounting A +
            #{q ∈ Nat.primesLE N | p ≤ q ∧ p * q ≤ N} := by exact_mod_cast this
        linarith
    _ ≤ ∑ p ∈ Nat.primesLE N, (#{q ∈ Nat.primesLE N | p ≤ q ∧ p * q ≤ N} : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity

/-- The prime number theorem as two-sided bounds. -/
lemma pnt_bounds {η : ℝ} (hη : 0 < η) : ∃ M₀ : ℕ, 3 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M →
    (1 - η) * M / Real.log M ≤ Nat.primeCounting M ∧
      (Nat.primeCounting M : ℝ) ≤ (1 + η) * M / Real.log M := by
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.1 ElementaryPNT.tendsto_primeCounting_mul_log_div η hη
  refine ⟨max M₁ 3, le_max_right _ _, fun M hM => ?_⟩
  have h := hM₁ M ((le_max_left _ _).trans hM)
  have hM3 : (3 : ℝ) ≤ M := by exact_mod_cast (le_max_right _ _).trans hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hl : 0 < Real.log M := Real.log_pos (by linarith)
  rw [Real.dist_eq, abs_lt] at h
  obtain ⟨h1, h2⟩ := h
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hM0] at h2
  rw [lt_sub_iff_add_lt, lt_div_iff₀ hM0] at h1
  constructor
  · rw [div_le_iff₀ hl]; linarith
  · rw [le_div_iff₀ hl]; linarith

lemma div_log_mono {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) : a / Real.log a ≤ b / Real.log b := by
  have he : Real.exp 1 ≤ a := by have := Real.exp_one_lt_d9; linarith
  have h := Real.log_div_self_antitoneOn (Set.mem_Ici.2 he) (Set.mem_Ici.2 (he.trans hab)) hab
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  have hlb : 0 < Real.log b := Real.log_pos (by linarith)
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  rw [div_le_div_iff₀ hla hlb]
  rw [div_le_div_iff₀ hb0 ha0] at h
  linarith

lemma sqrt_le_div {N p : ℕ} (hp : 0 < p) (hpN : p ≤ Nat.sqrt N) : Nat.sqrt N ≤ N / p := by
  have hs : 0 < Nat.sqrt N := hp.trans_le hpN
  refine le_trans ?_ (Nat.div_le_div_left hpN hp)
  rw [Nat.le_div_iff_mul_le hs]
  exact Nat.sqrt_le N

/-- Upper bound for `π(N/p)` from the prime number theorem. -/
lemma pi_div_upper {η : ℝ} {M₀ : ℕ} (hM₀ : 3 ≤ M₀)
    (hM : ∀ M : ℕ, M₀ ≤ M → (Nat.primeCounting M : ℝ) ≤ (1 + η) * M / Real.log M)
    (hη : 0 ≤ η) {N p : ℕ} (hp : 0 < p) (hpN : p ≤ Nat.sqrt N) (hN : M₀ ≤ Nat.sqrt N)
    {c : ℝ} (hc : 0 < c) (hN1 : 0 < Real.log N) (hlog : c * Real.log N ≤ Real.log ((N : ℝ) / p)) :
    (Nat.primeCounting (N / p) : ℝ) ≤ (1 + η) * ((N : ℝ) / p) / (c * Real.log N) := by
  have hMge : M₀ ≤ N / p := hN.trans (sqrt_le_div hp hpN)
  have h3 : (3 : ℝ) ≤ ((N / p : ℕ) : ℝ) := by exact_mod_cast hM₀.trans hMge
  have hle : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := Nat.cast_div_le
  refine (hM _ hMge).trans ?_
  have hmono := div_log_mono h3 hle
  have hl : 0 < c * Real.log N := by positivity
  have hNp : 0 < Real.log ((N : ℝ) / p) := lt_of_lt_of_le hl hlog
  calc (1 + η) * ((N / p : ℕ) : ℝ) / Real.log ((N / p : ℕ) : ℝ)
      = (1 + η) * (((N / p : ℕ) : ℝ) / Real.log ((N / p : ℕ) : ℝ)) := by ring
    _ ≤ (1 + η) * ((N : ℝ) / p / Real.log ((N : ℝ) / p)) := by gcongr
    _ ≤ (1 + η) * ((N : ℝ) / p / (c * Real.log N)) := by
        gcongr
    _ = (1 + η) * ((N : ℝ) / p) / (c * Real.log N) := by ring

/-- Lower bound for `π(N/p)` from the prime number theorem. -/
lemma pi_div_lower {η : ℝ} {M₀ : ℕ} (hM₀ : 3 ≤ M₀)
    (hM : ∀ M : ℕ, M₀ ≤ M → (1 - η) * M / Real.log M ≤ (Nat.primeCounting M : ℝ))
    (hη : η ≤ 1) {N p : ℕ} (hp : 0 < p) (hpN : p ≤ Nat.sqrt N) (hN : M₀ ≤ Nat.sqrt N) :
    (1 - η) * ((N : ℝ) / p - 1) / Real.log N ≤ (Nat.primeCounting (N / p) : ℝ) := by
  have hMge : M₀ ≤ N / p := hN.trans (sqrt_le_div hp hpN)
  have h3 : (3 : ℝ) ≤ ((N / p : ℕ) : ℝ) := by exact_mod_cast hM₀.trans hMge
  refine le_trans ?_ (hM _ hMge)
  have hlM : 0 < Real.log ((N / p : ℕ) : ℝ) := Real.log_pos (by linarith)
  have hMN : ((N / p : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.div_le_self N p
  have hlN : Real.log ((N / p : ℕ) : ℝ) ≤ Real.log N := Real.log_le_log (by linarith) hMN
  have hge : (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
    have h := Nat.lt_div_mul_add hp (a := N)
    have : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
    rw [div_sub_one hp0.ne', div_le_iff₀ hp0]
    linarith
  have h1η : 0 ≤ 1 - η := by linarith
  calc (1 - η) * ((N : ℝ) / p - 1) / Real.log N
      ≤ (1 - η) * ((N / p : ℕ) : ℝ) / Real.log N := by gcongr
    _ ≤ (1 - η) * ((N / p : ℕ) : ℝ) / Real.log ((N / p : ℕ) : ℝ) := by
        gcongr

/-- `S(x) = ∑_{p ≤ x} 1/p`. -/
noncomputable def S (x : ℕ) : ℝ := ∑ p ∈ Nat.primesLE x, 1 / (p : ℝ)

lemma primesLE_filter {A s : ℕ} (hA : A ≤ s) :
    {p ∈ Nat.primesLE s | p ≤ A} = Nat.primesLE A := by
  ext p
  simp only [mem_filter, mem_primesLE]
  constructor
  · rintro ⟨⟨-, hp⟩, hpA⟩; exact ⟨hpA, hp⟩
  · rintro ⟨hpA, hp⟩; exact ⟨⟨hpA.trans hA, hp⟩, hpA⟩

lemma sum_filter_not_eq {A s : ℕ} (hA : A ≤ s) :
    ∑ p ∈ Nat.primesLE s with ¬ p ≤ A, 1 / (p : ℝ) = S s - S A := by
  have h := sum_filter_add_sum_filter_not (Nat.primesLE s) (fun p => p ≤ A) (fun p => 1 / (p : ℝ))
  rw [primesLE_filter hA] at h
  rw [S, S, ← h]
  ring

/-- The upper bound `π₂(N) ≤ (1+η) N/log N · (S(A)/(1-δ) + 2 (S(√N) - S(A)))`. -/
lemma card_pairs_upper {η δ : ℝ} {M₀ : ℕ} (hM₀ : 3 ≤ M₀)
    (hM : ∀ M : ℕ, M₀ ≤ M → (Nat.primeCounting M : ℝ) ≤ (1 + η) * M / Real.log M)
    (hη : 0 ≤ η) (hδ1 : δ < 1) {N A : ℕ} (hN : M₀ ≤ Nat.sqrt N)
    (hA : A ≤ Nat.sqrt N) (hAδ : (A : ℝ) ≤ (N : ℝ) ^ δ) (hN1 : 0 < Real.log N) :
    (#(pairs N) : ℝ) ≤ (1 + η) * N / Real.log N *
      (1 / (1 - δ) * S A + 2 * (S (Nat.sqrt N) - S A)) := by
  have h0 : (#(pairs N) : ℝ) ≤
      ∑ p ∈ Nat.primesLE (Nat.sqrt N), (Nat.primeCounting (N / p) : ℝ) := by
    exact_mod_cast card_pairs_le_sum N
  refine h0.trans ?_
  have hN0 : (0 : ℝ) < N := by
    by_contra h
    push Not at h
    have : (N : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [this, Real.log_zero] at hN1
    exact lt_irrefl _ hN1
  have hterm : ∀ p ∈ Nat.primesLE (Nat.sqrt N), (Nat.primeCounting (N / p) : ℝ) ≤
      (1 + η) * N / Real.log N *
        ((if p ≤ A then 1 / (1 - δ) else 2) * (1 / (p : ℝ))) := by
    intro p hp
    rw [mem_primesLE] at hp
    have hp0 : 0 < p := hp.2.pos
    have hp0' : (0 : ℝ) < p := by exact_mod_cast hp0
    have hlogp : Real.log ((N : ℝ) / p) = Real.log N - Real.log p :=
      Real.log_div hN0.ne' hp0'.ne'
    split_ifs with hpA
    · have hlp : Real.log p ≤ δ * Real.log N := by
        have : (p : ℝ) ≤ (N : ℝ) ^ δ := le_trans (by exact_mod_cast hpA) hAδ
        have := Real.log_le_log hp0' this
        rwa [Real.log_rpow hN0] at this
      have h := pi_div_upper hM₀ hM hη hp0 hp.1 hN (c := 1 - δ) (by linarith) hN1
        (by rw [hlogp]; linarith)
      refine h.trans (le_of_eq ?_)
      field_simp
    · have hlp : Real.log p ≤ 1 / 2 * Real.log N := by
        have h1 : (p : ℝ) ≤ Real.sqrt N :=
          le_trans (by exact_mod_cast hp.1) Real.nat_sqrt_le_real_sqrt
        have := Real.log_le_log hp0' h1
        rw [Real.log_sqrt hN0.le] at this
        linarith
      have h := pi_div_upper hM₀ hM hη hp0 hp.1 hN (c := 1 / 2) (by norm_num) hN1
        (by rw [hlogp]; linarith)
      refine h.trans (le_of_eq ?_)
      field_simp
  refine (sum_le_sum hterm).trans (le_of_eq ?_)
  rw [← mul_sum]
  congr 1
  simp_rw [ite_mul]
  rw [sum_ite, ← mul_sum, ← mul_sum, primesLE_filter hA, sum_filter_not_eq hA]
  rfl

/-- The lower bound `(1-η) N/log N · S(A) - A(A+1) ≤ π₂(N)`. -/
lemma card_pairs_lower {η : ℝ} {M₀ : ℕ} (hM₀ : 3 ≤ M₀)
    (hM : ∀ M : ℕ, M₀ ≤ M → (1 - η) * M / Real.log M ≤ (Nat.primeCounting M : ℝ))
    (hη0 : 0 ≤ η) (hη : η ≤ 1) {N A : ℕ} (hN : M₀ ≤ Nat.sqrt N)
    (hA : A ≤ Nat.sqrt N) (hN1 : 1 ≤ Real.log N) :
    (1 - η) * N / Real.log N * S A - A * (A + 1) ≤ (#(pairs N) : ℝ) := by
  refine le_trans ?_ (sum_le_card_pairs (hA.trans (Nat.sqrt_le_self N)))
  have hπA : (Nat.primeCounting A : ℝ) ≤ A := by
    have : Nat.primeCounting A ≤ A := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      calc #(Nat.primesLE A) ≤ #(Ioc 0 A) := card_le_card fun p hp => by
            rw [mem_primesLE] at hp; exact mem_Ioc.2 ⟨hp.2.pos, hp.1⟩
        _ = A := by simp
    exact_mod_cast this
  have hl0 : 0 < Real.log N := by linarith
  have hterm : ∀ p ∈ Nat.primesLE A, (1 - η) * N / Real.log N * (1 / (p : ℝ)) - (1 + A) ≤
      (Nat.primeCounting (N / p) : ℝ) - Nat.primeCounting A := by
    intro p hp
    rw [mem_primesLE] at hp
    have hp0 := hp.2.pos
    have hp0' : (0 : ℝ) < p := by exact_mod_cast hp0
    have h := pi_div_lower hM₀ hM hη hp0 (hp.1.trans hA) hN
    have e : (1 - η) * ((N : ℝ) / p - 1) / Real.log N =
        (1 - η) * N / Real.log N * (1 / (p : ℝ)) - (1 - η) / Real.log N := by
      field_simp
    have hle : (1 - η) / Real.log N ≤ 1 := by
      rw [div_le_one hl0]; linarith
    linarith
  refine le_trans ?_ (sum_le_sum hterm)
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.primesLE_card_eq_primeCounting]
  have : (Nat.primeCounting A : ℝ) * (1 + A) ≤ A * (A + 1) := by
    nlinarith [(Nat.cast_nonneg A : (0 : ℝ) ≤ A),
      (Nat.cast_nonneg (Nat.primeCounting A) : (0 : ℝ) ≤ _)]
  rw [S]
  linarith

lemma S_bound {x : ℕ} (hx : 2 ≤ x) : |S x - Real.log (Real.log x)| ≤ 11 :=
  Mertens.abs_sum_inv_sub_log_log_le x hx

/-- Final algebra for the lower bound. -/
lemma lower_alg {e η N LL SA Aa lN P sN Cl D : ℝ} (he0 : 0 < e) (he1 : e ≤ 1) (hη : η = e / 8)
    (hCl : Cl = (1 - η) * (11 - D)) (hN0 : 0 < N) (hlN0 : 0 < lN) (hLL1 : 1 ≤ LL)
    (hL : (1 - η) * N / lN * SA - Aa ≤ P) (hSAl : D + LL - 11 ≤ SA) (hAa : Aa ≤ 2 * sN)
    (hsq : sN * sN = N) (h5 : lN < e / 8 * sN) (hsN : 0 < sN) (hClLL : Cl ≤ e / 4 * LL) :
    (1 - e) * (N * LL) < P * lN := by
  have h := mul_le_mul_of_nonneg_right hL hlN0.le
  have e3 : ((1 - η) * N / lN * SA - Aa) * lN = (1 - η) * N * SA - Aa * lN := by
    field_simp
  rw [e3] at h
  have h1η : 0 ≤ (1 - η) * N := by
    have : 0 ≤ 1 - η := by rw [hη]; linarith
    positivity
  have h' := mul_le_mul_of_nonneg_left hSAl h1η
  have h'' : Aa * lN ≤ 2 * sN * lN := mul_le_mul_of_nonneg_right hAa hlN0.le
  have e4 : (1 - η) * N * (D + LL - 11) = N * LL - e / 8 * (N * LL) - N * Cl := by
    rw [hCl, hη]; ring
  have q2 : N * Cl ≤ e / 4 * (N * LL) := by
    have := mul_le_mul_of_nonneg_left hClLL hN0.le
    have e5 : N * (e / 4 * LL) = e / 4 * (N * LL) := by ring
    linarith
  have q3 : e * N ≤ e * (N * LL) := by
    have : N ≤ N * LL := le_mul_of_one_le_right hN0.le hLL1
    exact mul_le_mul_of_nonneg_left this he0.le
  have hsqrtN : 2 * sN * lN < e / 4 * N := by
    have h7 := mul_lt_mul_of_pos_left h5 (by linarith : (0 : ℝ) < 2 * sN)
    have e6 : 2 * sN * (e / 8 * sN) = e / 4 * (sN * sN) := by ring
    rw [e6, hsq] at h7
    linarith
  have e7 : (1 - e) * (N * LL) = N * LL - e * (N * LL) := by ring
  have q4 : 0 ≤ e * (N * LL) := by
    have : 0 ≤ LL := by linarith
    positivity
  rw [e7]
  linarith

/-- Final algebra for the upper bound. -/
lemma upper_alg {e η δ N LL SA Ss lN P Cu L1 : ℝ} (he0 : 0 < e) (he1 : e ≤ 1) (hη : η = e / 8)
    (hδ : δ = e / 8) (hCu : Cu = (1 + η) * (11 / (1 - δ) + 2 * (L1 + 22))) (hN0 : 0 < N)
    (hlN0 : 0 < lN) (hLL0 : 0 < LL)
    (hU : P ≤ (1 + η) * N / lN * (1 / (1 - δ) * SA + 2 * (Ss - SA)))
    (hSA' : SA ≤ LL + 11) (hdiff : Ss - SA ≤ L1 + 22) (hCuLL : Cu < e / 2 * LL) :
    P * lN < (1 + e) * (N * LL) := by
  have h1δ : 0 < 1 - δ := by rw [hδ]; linarith
  have h1η : 0 < 1 + η := by rw [hη]; linarith
  have hbr : 1 / (1 - δ) * SA + 2 * (Ss - SA) ≤ LL / (1 - δ) + Cu / (1 + η) := by
    have : 1 / (1 - δ) * SA ≤ 1 / (1 - δ) * (LL + 11) :=
      mul_le_mul_of_nonneg_left hSA' (by positivity)
    have e1 : Cu / (1 + η) = 11 / (1 - δ) + 2 * (L1 + 22) := by
      rw [hCu]; field_simp
    have e2 : 1 / (1 - δ) * (LL + 11) = LL / (1 - δ) + 11 / (1 - δ) := by ring
    linarith
  have hratio : (1 + η) / (1 - δ) ≤ 1 + e / 2 := by
    rw [div_le_iff₀ h1δ, hη, hδ]
    nlinarith [mul_nonneg he0.le (by linarith : (0 : ℝ) ≤ 4 - e)]
  have h := mul_le_mul_of_nonneg_right hU hlN0.le
  have e3 : (1 + η) * N / lN * (1 / (1 - δ) * SA + 2 * (Ss - SA)) * lN =
      (1 + η) * N * (1 / (1 - δ) * SA + 2 * (Ss - SA)) := by
    field_simp
  rw [e3] at h
  have h' : (1 + η) * N * (1 / (1 - δ) * SA + 2 * (Ss - SA)) ≤
      (1 + η) * N * (LL / (1 - δ) + Cu / (1 + η)) :=
    mul_le_mul_of_nonneg_left hbr (by positivity)
  have e4 : (1 + η) * N * (LL / (1 - δ) + Cu / (1 + η)) =
      (1 + η) / (1 - δ) * (N * LL) + N * Cu := by
    field_simp
  have h'' : (1 + η) / (1 - δ) * (N * LL) ≤ (1 + e / 2) * (N * LL) :=
    mul_le_mul_of_nonneg_right hratio (by positivity)
  have q1 : N * Cu < e / 2 * (N * LL) := by
    have := mul_lt_mul_of_pos_left hCuLL hN0
    have e5 : N * (e / 2 * LL) = e / 2 * (N * LL) := by ring
    linarith
  have e8 : (1 + e) * (N * LL) = (1 + e / 2) * (N * LL) + e / 2 * (N * LL) := by ring
  rw [e8]
  linarith

/-- The main estimate: for `0 < e ≤ 1`, eventually
`(1 - e) N log log N < π₂(N) log N < (1 + e) N log log N`. -/
lemma eventually_bounds {e : ℝ} (he0 : 0 < e) (he1 : e ≤ 1) :
    ∀ᶠ N : ℕ in atTop, 0 < (N : ℝ) * Real.log (Real.log N) ∧
      (1 - e) * (N * Real.log (Real.log N)) < (#(pairs N) : ℝ) * Real.log N ∧
      (#(pairs N) : ℝ) * Real.log N < (1 + e) * (N * Real.log (Real.log N)) := by
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = e / 8 := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = e / 8 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 / 8 := by rw [hδ]; linarith
  obtain ⟨M₀, hM₀3, hMb⟩ := pnt_bounds hη0
  obtain ⟨Cu, hCu⟩ : ∃ Cu : ℝ, Cu = (1 + η) * (11 / (1 - δ) + 2 * (Real.log (1 / δ) + 22)) :=
    ⟨_, rfl⟩
  obtain ⟨Cl, hCl⟩ : ∃ Cl : ℝ, Cl = (1 - η) * (11 - Real.log (δ / 2)) := ⟨_, rfl⟩
  have hlogδ : Real.log (δ / 2) < 0 := Real.log_neg (by positivity) (by linarith)
  have hlog1δ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hCu0 : 0 ≤ Cu := by
    have : 0 < 1 - δ := by linarith
    rw [hCu]; positivity
  have hCl0 : 0 ≤ Cl := by
    have : 0 ≤ 1 - η := by rw [hη]; linarith
    have : 0 ≤ 11 - Real.log (δ / 2) := by linarith
    rw [hCl]; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 + 2 * Cu / e + 4 * Cl / e := ⟨_, rfl⟩
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := tendsto_log_atTop.comp hn
  have hE1 : ∀ᶠ N : ℕ in atTop, M₀ ≤ Nat.sqrt N :=
    (eventually_ge_atTop (M₀ * M₀)).mono fun N h => Nat.le_sqrt.2 h
  have hE2 : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ (N : ℝ) ^ δ :=
    ((tendsto_rpow_atTop hδ0).comp hn).eventually_ge_atTop 2
  have hE3 : ∀ᶠ N : ℕ in atTop, max 1 (2 * Real.log 2 / δ) ≤ Real.log N :=
    hlog.eventually_ge_atTop _
  have hE4 : ∀ᶠ N : ℕ in atTop, K ≤ Real.log (Real.log N) :=
    (tendsto_log_atTop.comp hlog).eventually_ge_atTop K
  have hE5 : ∀ᶠ N : ℕ in atTop, Real.log N / (N : ℝ) ^ (1 / 2 : ℝ) < e / 8 :=
    ((ElementaryPNT.tendsto_log_div_rpow (r := 1 / 2) (by norm_num)).comp hn).eventually
      (gt_mem_nhds (by positivity))
  filter_upwards [hE1, hE2, hE3, hE4, hE5, eventually_ge_atTop 1] with N h1 h2 h3 h4 h5 h6
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast h6
  have hN0 : (0 : ℝ) < N := by linarith
  have hlN1 : 1 ≤ Real.log N := (le_max_left _ _).trans h3
  have hlN0 : 0 < Real.log N := by linarith
  have hlNδ : 2 * Real.log 2 ≤ δ * Real.log N := by
    have := (le_max_right _ _).trans h3
    rw [div_le_iff₀ hδ0] at this
    linarith
  set LL := Real.log (Real.log N) with hLL
  have hK1 : 1 ≤ K := by
    have : 0 ≤ 2 * Cu / e := by positivity
    have : 0 ≤ 4 * Cl / e := by positivity
    linarith
  have hLL1 : 1 ≤ LL := hK1.trans h4
  have hLL0 : 0 < LL := by linarith
  set A := ⌊(N : ℝ) ^ δ⌋₊ with hAdef
  have hNδ0 : 0 ≤ (N : ℝ) ^ δ := Real.rpow_nonneg hN0.le _
  have hAδ : (A : ℝ) ≤ (N : ℝ) ^ δ := Nat.floor_le hNδ0
  have hA2 : 2 ≤ A := Nat.le_floor (by exact_mod_cast h2)
  have hA2' : (2 : ℝ) ≤ A := by exact_mod_cast hA2
  have hAgt : (N : ℝ) ^ δ - 1 < A := by have := Nat.lt_floor_add_one ((N : ℝ) ^ δ); linarith
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
  have hsqrt1 : 1 ≤ Real.sqrt N := by rw [Real.one_le_sqrt]; exact hN1
  have hAA : (A : ℝ) * A ≤ Real.sqrt N := by
    calc (A : ℝ) * A ≤ (N : ℝ) ^ δ * (N : ℝ) ^ δ := by gcongr
      _ = (N : ℝ) ^ (δ + δ) := (Real.rpow_add hN0 δ δ).symm
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = Real.sqrt N := (Real.sqrt_eq_rpow _).symm
  have hsqN : Real.sqrt N ≤ N := by
    have := mul_le_mul_of_nonneg_left hsqrt1 (Real.sqrt_nonneg (N : ℝ))
    linarith
  have hAs : A ≤ Nat.sqrt N := by
    refine Nat.le_sqrt.2 ?_
    have : (A : ℝ) * A ≤ N := hAA.trans hsqN
    exact_mod_cast this
  have hs2 : 2 ≤ Nat.sqrt N := le_trans (by omega) h1
  have hSA := S_bound hA2
  have hSs := S_bound hs2
  have hlA0 : 0 < Real.log A := Real.log_pos (by linarith)
  have hLLA_ge : Real.log (δ / 2) + LL ≤ Real.log (Real.log A) := by
    have hA' : (N : ℝ) ^ δ / 2 ≤ A := by linarith
    have hlA : δ / 2 * Real.log N ≤ Real.log A := by
      have := Real.log_le_log (by positivity) hA'
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hN0] at this
      linarith
    have := Real.log_le_log (by positivity) hlA
    rw [Real.log_mul (by positivity) hlN0.ne'] at this
    exact this
  have hLLA_le : Real.log (Real.log A) ≤ LL := by
    have hAN : (A : ℝ) ≤ N := hAδ.trans (by
      calc (N : ℝ) ^ δ ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        _ = N := Real.rpow_one _)
    exact Real.log_le_log hlA0 (Real.log_le_log (by linarith) hAN)
  have hLLs : Real.log (Real.log (Nat.sqrt N)) ≤ LL - Real.log 2 := by
    have hs2' : (2 : ℝ) ≤ Nat.sqrt N := by exact_mod_cast hs2
    have hls0 : 0 < Real.log (Nat.sqrt N) := Real.log_pos (by linarith)
    have hls : Real.log (Nat.sqrt N) ≤ Real.log N / 2 := by
      have := Real.log_le_log (by linarith) (Real.nat_sqrt_le_real_sqrt (a := N))
      rw [Real.log_sqrt hN0.le] at this
      exact this
    have := Real.log_le_log hls0 hls
    rw [Real.log_div hlN0.ne' (by norm_num)] at this
    exact this
  have hlog12 : Real.log (δ / 2) = -Real.log (1 / δ) - Real.log 2 := by
    rw [Real.log_div hδ0.ne' (by norm_num), one_div, Real.log_inv]
    ring
  rw [abs_le] at hSA hSs
  have hCuLL : Cu < e / 2 * LL := by
    have : 2 * Cu / e < LL := by linarith [(by positivity : 0 ≤ 4 * Cl / e)]
    rw [div_lt_iff₀ he0] at this
    linarith
  have hClLL : Cl ≤ e / 4 * LL := by
    have : 4 * Cl / e ≤ LL := by linarith [(by positivity : 0 ≤ 2 * Cu / e)]
    rw [div_le_iff₀ he0] at this
    linarith
  refine ⟨by positivity, ?_, ?_⟩
  · have hL := card_pairs_lower hM₀3 (fun M hM => (hMb M hM).1) hη0.le (by rw [hη]; linarith)
      h1 hAs hlN1
    have hA1 : (A : ℝ) ≤ A * A := le_mul_of_one_le_right (by linarith) (by linarith)
    have hAA1 : (A : ℝ) * (A + 1) ≤ 2 * Real.sqrt N := by
      have e0 : (A : ℝ) * (A + 1) = A * A + A := by ring
      linarith
    have h5' : Real.log N < e / 8 * Real.sqrt N := by
      rw [← Real.sqrt_eq_rpow, div_lt_iff₀ (by linarith)] at h5
      exact h5
    exact lower_alg he0 he1 hη hCl hN0 hlN0 hLL1 hL (by linarith [hSA.1]) hAA1 hsq h5'
      (by linarith) hClLL
  · have hU := card_pairs_upper hM₀3 (fun M hM => (hMb M hM).2) hη0.le (by linarith) h1 hAs
      hAδ hlN0
    exact upper_alg he0 he1 hη hδ hCu hN0 hlN0 hLL0 hU (by linarith [hSA.2])
      (by linarith [hSs.2, hSA.1]) hCuLL

/-- **Landau's theorem** (1900): `π₂(N) ~ N log log N / log N`, where `π₂(N) = #(pairs N)` counts
the products `p q ≤ N` of two primes. -/
theorem tendsto_card_pairs :
    Tendsto (fun N : ℕ => (#(pairs N) : ℝ) * Real.log N / (N * Real.log (Real.log N))) atTop
      (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (eventually_bounds (lt_min hε one_pos)
    (min_le_right ε 1))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hD, hlo, hhi⟩ := hN₀ N hN
  have hm : min ε 1 ≤ ε := min_le_left _ _
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hD]
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hD]
    nlinarith

end Semiprimes
