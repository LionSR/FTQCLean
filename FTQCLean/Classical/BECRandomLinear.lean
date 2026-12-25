/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.BECConverse
import FTQCLean.Classical.Bounds

/-!
# Random linear codes achieve the capacity of the erasure channel

Elias's theorem: for every rate `R < 1 - ε` there are linear codes of rate at least `R` whose
messages are recovered from the unerased symbols with probability tending to `1`.

**Fibers.** For a nonzero message `c` and a set `S` of unerased positions, the map
`G ↦ (c G)|_S` on `k × N` generator matrices takes each value equally often
(`BEC.card_filter_restrict_eq`), so the generator matrices with `(c G)|_S = 0` are a fraction
`q^{-|S|}` of all (`BEC.card_pow_mul_card_filter_restrict`).

**Union bound.** Hence a fraction at most `q^{k - |S|}` of all generator matrices has a nonzero
message vanishing on `S` (`BEC.card_pow_mul_card_bad_le`); every other generator matrix
recovers each message from its restriction to `S` (`BEC.injective_of_not_bad`).

**Averaging.** If at least `k + t` positions survive, the failure fraction is at most `q^{-t}`;
by Chebyshev's inequality for the upper tail of the number of erasures (`BEC.prob_erased_ge`)
fewer survive with probability at most `ε (1 - ε) N / (N - k - t - ε N)²`. Averaging over
generator matrices gives one whose failure probability is at most the sum
(`BEC.exists_generator`), and for `k ≥ R N` with `R < 1 - ε` this tends to `0`
(`BEC.exists_linear_code`).

## References

* P. Elias, *Coding for noisy channels*, IRE Convention Record (1955).
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, §7.1.5.
-/

open Finset Matrix

namespace BEC

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- **Chebyshev, upper tail**: at least `t > ε N` erasures occur with probability at most
`ε (1 - ε) N / (t - ε N)²`. -/
theorem prob_erased_ge {ε t : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (ht : ε * Fintype.card P < t) :
    ∑ E : P → Bool, weight ε E * (if t ≤ (erased E : ℝ) then 1 else 0) ≤
      ε * (1 - ε) * Fintype.card P / (t - ε * Fintype.card P) ^ 2 := by
  have hpos : 0 < (t - ε * Fintype.card P) ^ 2 := by
    have : 0 < t - ε * Fintype.card P := by linarith
    positivity
  have hv := sum_weight_sq (P := P) ε
  rw [le_div_iff₀ hpos, ← hv, Finset.sum_mul]
  refine Finset.sum_le_sum fun E _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg h0 h1 E)
  split_ifs with h
  · rw [one_mul]
    have : t - ε * Fintype.card P ≤ erased E - ε * Fintype.card P := by linarith
    nlinarith
  · rw [zero_mul]; positivity

omit [DecidableEq P] in
/-- The number of unerased positions. -/
theorem card_unerased (E : P → Bool) :
    Fintype.card {p // E p = false} = Fintype.card P - erased E := by
  classical
  rw [Fintype.card_subtype, erased]
  have := Finset.card_filter_add_card_filter_not (s := (univ : Finset P)) (fun p => E p = true)
  rw [Finset.card_univ] at this
  have heq : ({p | ¬ E p = true} : Finset P) = ({p | E p = false} : Finset P) := by
    ext; simp
  rw [heq] at this
  omega

omit [DecidableEq P] in
theorem erased_le (E : P → Bool) : erased E ≤ Fintype.card P := by
  rw [erased]; exact (Finset.card_le_univ _).trans_eq Finset.card_univ

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- For a nonzero message `c`, the map `G ↦ (c G)|_S` takes each value equally often. -/
theorem card_filter_restrict_eq {k : ℕ} {c : Fin k → K} (hc : c ≠ 0) (E : P → Bool)
    (y : {p // E p = false} → K) :
    #{G : Matrix (Fin k) P K | ∀ p : {p // E p = false}, (c ᵥ* G) p = y p} =
      #{G : Matrix (Fin k) P K | ∀ p : {p // E p = false}, (c ᵥ* G) p = 0} := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
  rw [Pi.zero_apply] at hi
  obtain ⟨x, hx⟩ : ∃ x : P → K, ∀ p : {p // E p = false}, x p = y p :=
    ⟨fun p => if h : E p = false then y ⟨p, h⟩ else 0, fun p => by simp [p.property]⟩
  set M : Matrix (Fin k) P K := Matrix.of fun i' j => if i' = i then (c i)⁻¹ * x j else 0
  have hM : c ᵥ* M = x := by
    ext j
    simp [M, Matrix.vecMul, dotProduct, mul_ite, mul_inv_cancel_left₀ hi]
  refine card_nbij' (· - M) (· + M) ?_ ?_ ?_ ?_ <;> intro G hG <;>
    simp_all [Matrix.vecMul_sub, Matrix.vecMul_add]

/-- For a nonzero message `c`, the generator matrices with `(c G)|_S = 0` are a fraction
`q^{-|S|}` of all generator matrices. -/
theorem card_pow_mul_card_filter_restrict {k : ℕ} {c : Fin k → K} (hc : c ≠ 0) (E : P → Bool) :
    Fintype.card K ^ Fintype.card {p // E p = false} *
        #{G : Matrix (Fin k) P K | ∀ p : {p // E p = false}, (c ᵥ* G) p = 0} =
      Fintype.card (Matrix (Fin k) P K) := by
  have h := card_eq_sum_card_fiberwise
    (f := fun G : Matrix (Fin k) P K => fun p : {p // E p = false} => (c ᵥ* G) p)
    (s := univ) (t := univ) (by simp)
  rw [card_univ] at h
  rw [h, sum_congr rfl fun y _ => ?_, sum_const, card_univ, Fintype.card_fun, smul_eq_mul]
  rw [← card_filter_restrict_eq hc E y]
  congr 1

/-- The generator matrices with a nonzero message vanishing on the unerased positions. -/
def bad (k : ℕ) (E : P → Bool) : Finset (Matrix (Fin k) P K) :=
  {G | ∃ c : Fin k → K, c ≠ 0 ∧ ∀ p : {p // E p = false}, (c ᵥ* G) p = 0}

/-- **Union bound**: a fraction at most `q^{k - |S|}` of all generator matrices is bad. -/
theorem card_pow_mul_card_bad_le (k : ℕ) (E : P → Bool) :
    Fintype.card K ^ Fintype.card {p // E p = false} * #(bad (K := K) k E) ≤
      Fintype.card K ^ k * Fintype.card (Matrix (Fin k) P K) := by
  have hsub : bad (K := K) k E ⊆ (univ.filter fun c : Fin k → K => c ≠ 0).biUnion fun c =>
      ({G : Matrix (Fin k) P K | ∀ p : {p // E p = false}, (c ᵥ* G) p = 0} : Finset _) := by
    intro G hG
    simp only [bad, mem_filter, mem_univ, true_and] at hG
    obtain ⟨c, hc, h⟩ := hG
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨c, hc, h⟩
  calc Fintype.card K ^ Fintype.card {p // E p = false} * #(bad (K := K) k E)
      ≤ Fintype.card K ^ Fintype.card {p // E p = false} *
          ∑ c ∈ univ.filter fun c : Fin k → K => c ≠ 0,
            #({G : Matrix (Fin k) P K | ∀ p : {p // E p = false}, (c ᵥ* G) p = 0} :
              Finset _) :=
        Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ c ∈ univ.filter fun c : Fin k → K => c ≠ 0, Fintype.card (Matrix (Fin k) P K) := by
        rw [mul_sum]
        refine sum_congr rfl fun c hc => ?_
        exact card_pow_mul_card_filter_restrict (mem_filter.1 hc).2 E
    _ ≤ ∑ _c : Fin k → K, Fintype.card (Matrix (Fin k) P K) :=
        sum_le_sum_of_subset (filter_subset _ _)
    _ = Fintype.card K ^ k * Fintype.card (Matrix (Fin k) P K) := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul]

/-- A generator matrix that is not bad recovers every message from its unerased symbols. -/
theorem injective_of_not_bad {k : ℕ} {E : P → Bool} {G : Matrix (Fin k) P K}
    (hG : G ∉ bad k E) :
    Function.Injective fun (m : Fin k → K) (p : {p // E p = false}) => (m ᵥ* G) p := by
  intro m m' h
  by_contra hne
  apply hG
  simp only [bad, mem_filter, mem_univ, true_and]
  refine ⟨m - m', sub_ne_zero.2 hne, fun p => ?_⟩
  rw [Matrix.sub_vecMul, Pi.sub_apply, sub_eq_zero]
  exact congrFun h p

/-- The probability that the generator matrix `G` fails to recover the message. -/
def failProb (ε : ℝ) {k : ℕ} (G : Matrix (Fin k) P K) : ℝ :=
  ∑ E : P → Bool, weight ε E * (if G ∈ bad k E then 1 else 0)

/-- If at least `k + t` positions survive, a fraction at most `q^{-t}` of all generator matrices
is bad. -/
theorem card_bad_le (k t : ℕ) (E : P → Bool) :
    (#(bad (K := K) k E) : ℝ) ≤ Fintype.card (Matrix (Fin k) P K) *
      ((if (Fintype.card P : ℝ) - k - t ≤ erased E then 1 else 0) +
        1 / (Fintype.card K : ℝ) ^ t) := by
  set M := Fintype.card (Matrix (Fin k) P K)
  have hM : (#(bad (K := K) k E) : ℝ) ≤ M := by exact_mod_cast card_le_univ _
  have hq : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  split_ifs with h
  · have : 0 ≤ (M : ℝ) * (1 / (Fintype.card K : ℝ) ^ t) := by positivity
    linarith
  · push Not at h
    have hS : k + t ≤ Fintype.card {p // E p = false} := by
      rw [card_unerased]
      have := erased_le E
      have h' : ((erased E + k + t : ℕ) : ℝ) < Fintype.card P := by push_cast; linarith
      have : erased E + k + t < Fintype.card P := by exact_mod_cast h'
      omega
    have hb := card_pow_mul_card_bad_le (K := K) k E
    have h2 : Fintype.card K ^ (k + t) * #(bad (K := K) k E) ≤ Fintype.card K ^ k * M :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Fintype.card_pos hS)).trans hb
    rw [pow_add, mul_assoc] at h2
    have h3 : Fintype.card K ^ t * #(bad (K := K) k E) ≤ M :=
      Nat.le_of_mul_le_mul_left h2 (by positivity)
    have h4 : (Fintype.card K : ℝ) ^ t * #(bad (K := K) k E) ≤ M := by exact_mod_cast h3
    rw [zero_add, mul_one_div, le_div_iff₀ (by positivity)]
    linarith

/-- **Elias's theorem, finite form.** If `ε N + k + t < N`, some `k × N` generator matrix fails
with probability at most `ε (1 - ε) N / (N - k - t - ε N)² + q^{-t}`. -/
theorem exists_generator {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (k t : ℕ)
    (ht : ε * Fintype.card P + k + t < Fintype.card P) :
    ∃ G : Matrix (Fin k) P K, failProb ε G ≤
      ε * (1 - ε) * Fintype.card P / (Fintype.card P - k - t - ε * Fintype.card P) ^ 2 +
        1 / (Fintype.card K : ℝ) ^ t := by
  set M := Fintype.card (Matrix (Fin k) P K)
  have hsum : ∑ G : Matrix (Fin k) P K, failProb ε G ≤ ∑ _G : Matrix (Fin k) P K,
      (ε * (1 - ε) * Fintype.card P / (Fintype.card P - k - t - ε * Fintype.card P) ^ 2 +
        1 / (Fintype.card K : ℝ) ^ t) := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    simp only [failProb]
    rw [sum_comm]
    simp_rw [← mul_sum]
    have hc : ∀ E : P → Bool,
        ∑ G : Matrix (Fin k) P K, (if G ∈ bad k E then (1 : ℝ) else 0) = #(bad (K := K) k E) := by
      intro E
      rw [sum_boole, filter_mem_eq_inter, univ_inter]
    simp_rw [hc]
    calc ∑ E : P → Bool, weight ε E * (#(bad (K := K) k E) : ℝ)
        ≤ ∑ E : P → Bool, weight ε E * (M * ((if (Fintype.card P : ℝ) - k - t ≤ erased E
            then 1 else 0) + 1 / (Fintype.card K : ℝ) ^ t)) :=
          sum_le_sum fun E _ =>
            mul_le_mul_of_nonneg_left (card_bad_le k t E) (weight_nonneg h0 h1 E)
      _ = M * ((∑ E : P → Bool, weight ε E * (if (Fintype.card P : ℝ) - k - t ≤ erased E
            then 1 else 0)) + (∑ E : P → Bool, weight ε E) * (1 / (Fintype.card K : ℝ) ^ t)) := by
          rw [sum_mul, ← sum_add_distrib, mul_sum]
          exact sum_congr rfl fun E _ => by ring
      _ ≤ M * (ε * (1 - ε) * Fintype.card P /
            (Fintype.card P - k - t - ε * Fintype.card P) ^ 2 +
              1 / (Fintype.card K : ℝ) ^ t) := by
          rw [sum_weight, one_mul]
          gcongr
          exact prob_erased_ge h0 h1 (by linarith)
  obtain ⟨G, -, hG⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨G, hG⟩

/-- **Random linear codes achieve the erasure capacity** (Elias). For every rate
`0 ≤ R < 1 - ε` and every `η > 0` there is a linear code of length `N` and dimension `k ≥ R N`
that fails with probability at most `η`. -/
theorem exists_linear_code {ε R η : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hR0 : 0 ≤ R) (hR : R < 1 - ε)
    (hη : 0 < η) :
    ∃ (N k : ℕ) (G : Matrix (Fin k) (Fin N) K), R * N ≤ k ∧ failProb ε G ≤ η := by
  set δ := 1 - ε - R with hδ
  have hδ0 : 0 < δ := by linarith
  have hq : (2 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (half_pos hη) (by norm_num : (1 / 2 : ℝ) < 1)
  set N : ℕ := ⌈2 * (1 + t) / δ + 2 / (δ ^ 2 * η)⌉₊ + 1
  have hN1 : 2 * (1 + t) / δ + 2 / (δ ^ 2 * η) < N := by
    have := Nat.le_ceil (2 * (1 + t) / δ + 2 / (δ ^ 2 * η))
    push_cast [N]
    linarith
  have hNa : 2 * (1 + t) / δ < N := by
    have : 0 ≤ 2 / (δ ^ 2 * η) := by positivity
    linarith
  have hNb : 2 / (δ ^ 2 * η) < N := by
    have : 0 ≤ 2 * (1 + t) / δ := by positivity
    linarith
  have hNa' : 2 * (1 + t) < δ * N := by rw [div_lt_iff₀ hδ0] at hNa; linarith
  have hNb' : 2 < δ ^ 2 * η * N := by rw [div_lt_iff₀ (by positivity)] at hNb; linarith
  set k : ℕ := ⌈R * N⌉₊
  have hk : (k : ℝ) < R * N + 1 := Nat.ceil_lt_add_one (by positivity)
  have hcard : (Fintype.card (Fin N) : ℝ) = N := by simp
  obtain ⟨G, hG⟩ := exists_generator (P := Fin N) (K := K) h0 h1 k t (by rw [hcard]; nlinarith)
  refine ⟨N, k, G, Nat.le_ceil _, hG.trans ?_⟩
  rw [hcard]
  have hx : δ * N / 2 ≤ N - k - t - ε * N := by nlinarith
  have hxpos : 0 < δ * N / 2 := by positivity
  have hcheb : ε * (1 - ε) * N / (N - k - t - ε * N) ^ 2 ≤ η / 2 := by
    have hee : ε * (1 - ε) ≤ 1 / 4 := by nlinarith [sq_nonneg (ε - 1 / 2)]
    have hnum : 0 ≤ ε * (1 - ε) * N := by
      have : 0 ≤ 1 - ε := by linarith
      positivity
    calc ε * (1 - ε) * N / (N - k - t - ε * N) ^ 2 ≤ ε * (1 - ε) * N / (δ * N / 2) ^ 2 :=
          div_le_div_of_nonneg_left hnum (by positivity) (pow_le_pow_left₀ hxpos.le hx 2)
      _ ≤ η / 2 := by
          rw [div_le_iff₀ (by positivity)]
          have hNpos : (0 : ℝ) < N := by positivity
          nlinarith
  have hpow : 1 / (Fintype.card K : ℝ) ^ t ≤ (1 / 2) ^ t := by
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) hq t)
  linarith

end BEC
