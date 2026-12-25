/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.BECRandomLinear
import FTQCLean.ForMathlib.Combinatorics.BinomialEntropy

/-!
# Shannon's coding theorem for the binary symmetric channel

Random linear codes with bounded-distance decoding achieve every rate below
`1 - h₂(p)` on the binary symmetric channel with crossover probability `p < 1/2`.

**The channel.** Each position is flipped independently with probability `p`; the flip pattern
`E` has the same law as an erasure pattern (`BEC.weight`), and the error word is
`BSC.flip E`, of weight `BEC.erased E` (`BSC.hammingNorm_flip`).

**Decoding.** A generator matrix `G` succeeds on `E` at radius `r` if at most `r` flips occur
and no nonzero codeword lies within distance `r` of the error word. Then every received word
`m G + e` has `m G` as its only codeword within distance `r` (`BSC.decode_unique`).

**Counting.** For a nonzero message `c`, the generator matrices with `c G` within distance `r` of
a fixed word are a fraction `V(N, r) / q^N` of all (`BSC.card_pow_mul_card_filter_dist_le`), so
by the union bound the bad generator matrices are a fraction at most `q^k V(N, r) / q^N`
(`BSC.card_pow_mul_card_bad_le`). Averaging, with Chebyshev for the number of flips, gives a
generator matrix failing with probability at most
`p (1 - p) N / (r + 1 - p N)² + 2^k V(N, r) / 2^N` (`BSC.exists_generator`).

**Rates.** With `r ≈ (p + γ) N` and `V(N, r) ≤ exp (N h(r / N))`, both terms vanish as `N → ∞`
whenever `R log 2 + h(p) < log 2` (`BSC.exists_linear_code`).

## References

* C. E. Shannon, *A mathematical theory of communication*, Bell Syst. Tech. J. 27 (1948).
* P. Elias, *Coding for noisy channels*, IRE Convention Record (1955).
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, §7.7.
-/

open Finset Matrix BEC

namespace BSC

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- The error word of the flip pattern `E`. -/
def flip (E : P → Bool) : P → F2 := fun i => if E i then 1 else 0

omit [DecidableEq P] in
theorem hammingNorm_flip (E : P → Bool) : hammingNorm (flip E) = erased E := by
  rw [hammingNorm, erased]
  congr 1
  ext i
  simp [flip]

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- For a nonzero message `c`, the generator matrices with `c G` within distance `r` of `e` are a
fraction `V(N, r) / q^N` of all generator matrices. -/
theorem card_pow_mul_card_filter_dist_le {k : ℕ} {c : Fin k → K} (hc : c ≠ 0) (e : P → K)
    (r : ℕ) :
    Fintype.card K ^ Fintype.card P *
        #{G : Matrix (Fin k) P K | hammingDist e (c ᵥ* G) ≤ r} =
      hammingBallCard (Fintype.card K) (Fintype.card P) r *
        Fintype.card (Matrix (Fin k) P K) := by
  classical
  have hfib : ∀ x ∈ ({x : P → K | hammingDist e x ≤ r} : Finset (P → K)),
      #{G ∈ ({G : Matrix (Fin k) P K | hammingDist e (c ᵥ* G) ≤ r} : Finset _) |
          c ᵥ* G = x} = #{G : Matrix (Fin k) P K | c ᵥ* G = 0} := by
    intro x hx
    rw [filter_filter, ← LinearCode.card_filter_vecMul_eq hc x]
    congr 1
    ext G
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp] at hx ⊢
    rintro rfl
    exact hx
  rw [card_eq_sum_card_fiberwise (f := fun G => c ᵥ* G) (t := {x : P → K | hammingDist e x ≤ r})
    (fun G hG => by simpa using hG), sum_congr rfl hfib, sum_const, smul_eq_mul,
    card_hammingDist_le, ← LinearCode.card_pow_mul_card_filter_vecMul_eq_zero hc]
  ring

/-- The generator matrices with a nonzero codeword within distance `r` of `e`. -/
def bad (k r : ℕ) (e : P → K) : Finset (Matrix (Fin k) P K) :=
  {G | ∃ c : Fin k → K, c ≠ 0 ∧ hammingDist e (c ᵥ* G) ≤ r}

/-- **Union bound**: the bad generator matrices are a fraction at most `q^k V(N, r) / q^N`. -/
theorem card_pow_mul_card_bad_le (k r : ℕ) (e : P → K) :
    Fintype.card K ^ Fintype.card P * #(bad k r e) ≤
      Fintype.card K ^ k * hammingBallCard (Fintype.card K) (Fintype.card P) r *
        Fintype.card (Matrix (Fin k) P K) := by
  have hsub : bad k r e ⊆ (univ.filter fun c : Fin k → K => c ≠ 0).biUnion fun c =>
      ({G : Matrix (Fin k) P K | hammingDist e (c ᵥ* G) ≤ r} : Finset _) := by
    intro G hG
    simp only [bad, mem_filter, mem_univ, true_and] at hG
    obtain ⟨c, hc, h⟩ := hG
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨c, hc, h⟩
  calc Fintype.card K ^ Fintype.card P * #(bad k r e)
      ≤ Fintype.card K ^ Fintype.card P *
          ∑ c ∈ univ.filter fun c : Fin k → K => c ≠ 0,
            #({G : Matrix (Fin k) P K | hammingDist e (c ᵥ* G) ≤ r} : Finset _) :=
        Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ c ∈ univ.filter fun c : Fin k → K => c ≠ 0,
          hammingBallCard (Fintype.card K) (Fintype.card P) r *
            Fintype.card (Matrix (Fin k) P K) := by
        rw [mul_sum]
        refine sum_congr rfl fun c hc => ?_
        exact card_pow_mul_card_filter_dist_le (mem_filter.1 hc).2 e r
    _ ≤ ∑ _c : Fin k → K, hammingBallCard (Fintype.card K) (Fintype.card P) r *
          Fintype.card (Matrix (Fin k) P K) :=
        sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul, mul_assoc]

/-- **Unique decoding.** If at most `r` flips occur and no nonzero codeword lies within distance
`r` of the error word, the transmitted codeword is the only codeword within distance `r` of the
received word. -/
theorem decode_unique {k r : ℕ} {G : Matrix (Fin k) P F2} {E : P → Bool}
    (hE : erased E ≤ r) (hG : G ∉ bad k r (flip E)) (m m' : Fin k → F2) :
    hammingDist (m' ᵥ* G) (m ᵥ* G + flip E) ≤ r ↔ m' = m := by
  constructor
  · intro h
    by_contra hne
    apply hG
    simp only [bad, mem_filter, mem_univ, true_and]
    refine ⟨m' - m, sub_ne_zero.2 hne, ?_⟩
    rw [hammingDist_comm, hammingDist_eq_hammingNorm] at h ⊢
    rw [← hammingNorm_neg] at h
    convert h using 2
    rw [Matrix.sub_vecMul]
    abel
  · rintro rfl
    rw [hammingDist_eq_hammingNorm, neg_add_cancel_left, hammingNorm_flip]
    exact hE

/-- The probability that the generator matrix `G` fails at radius `r` on the binary symmetric
channel with crossover probability `p`. -/
def failProb (p : ℝ) (r : ℕ) {k : ℕ} (G : Matrix (Fin k) P F2) : ℝ :=
  ∑ E : P → Bool, weight p E * (if r < erased E ∨ G ∈ bad k r (flip E) then 1 else 0)

/-- **Shannon's theorem for the BSC, finite form.** If `p N < r + 1`, some `k × N` generator
matrix fails with probability at most `p (1 - p) N / (r + 1 - p N)² + 2^k V(N, r) / 2^N`. -/
theorem exists_generator {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (k r : ℕ)
    (hr : p * Fintype.card P < r + 1) :
    ∃ G : Matrix (Fin k) P F2, failProb p r G ≤
      p * (1 - p) * Fintype.card P / (r + 1 - p * Fintype.card P) ^ 2 +
        (2 : ℝ) ^ k * hammingBallCard 2 (Fintype.card P) r / 2 ^ Fintype.card P := by
  set M := Fintype.card (Matrix (Fin k) P F2)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast Fintype.card_pos
  have hcardF2 : Fintype.card F2 = 2 := ZMod.card 2
  set B : ℝ := (2 : ℝ) ^ k * hammingBallCard 2 (Fintype.card P) r / 2 ^ Fintype.card P
  have hbad : ∀ E : P → Bool, (#(bad k r (flip E)) : ℝ) ≤ M * B := by
    intro E
    have h := card_pow_mul_card_bad_le (K := F2) k r (flip E)
    rw [hcardF2] at h
    have h' : (2 : ℝ) ^ Fintype.card P * #(bad k r (flip E)) ≤
        (2 : ℝ) ^ k * hammingBallCard 2 (Fintype.card P) r * M := by exact_mod_cast h
    simp only [B]
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith
  have hsum : ∑ G : Matrix (Fin k) P F2, failProb p r G ≤ ∑ _G : Matrix (Fin k) P F2,
      (p * (1 - p) * Fintype.card P / (r + 1 - p * Fintype.card P) ^ 2 + B) := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    simp only [failProb]
    rw [sum_comm]
    simp_rw [← mul_sum]
    have hc : ∀ E : P → Bool, ∑ G : Matrix (Fin k) P F2,
        (if r < erased E ∨ G ∈ bad k r (flip E) then (1 : ℝ) else 0) ≤
          M * ((if ((r : ℝ) + 1) ≤ erased E then 1 else 0) + B) := by
      intro E
      by_cases hE : r < erased E
      · have h' : ((r : ℝ) + 1) ≤ erased E := by exact_mod_cast hE
        simp only [hE, true_or, ite_true, sum_const, card_univ, nsmul_eq_mul, mul_one, h']
        have : 0 ≤ (M : ℝ) * B := by positivity
        change (M : ℝ) ≤ M * (1 + B)
        nlinarith
      · have h' : ¬ ((r : ℝ) + 1) ≤ erased E := by
          intro h''
          exact hE (by exact_mod_cast (by linarith : (r : ℝ) < erased E))
        simp only [hE, false_or, h', ite_false, zero_add]
        rw [sum_boole, filter_mem_eq_inter, univ_inter]
        exact hbad E
    calc ∑ E : P → Bool, weight p E * ∑ G : Matrix (Fin k) P F2,
          (if r < erased E ∨ G ∈ bad k r (flip E) then (1 : ℝ) else 0)
        ≤ ∑ E : P → Bool, weight p E *
            (M * ((if ((r : ℝ) + 1) ≤ erased E then 1 else 0) + B)) :=
          sum_le_sum fun E _ => mul_le_mul_of_nonneg_left (hc E) (weight_nonneg h0 h1 E)
      _ = M * ((∑ E : P → Bool, weight p E * (if ((r : ℝ) + 1) ≤ erased E then 1 else 0)) +
            (∑ E : P → Bool, weight p E) * B) := by
          rw [sum_mul, ← sum_add_distrib, mul_sum]
          exact sum_congr rfl fun E _ => by ring
      _ ≤ M * (p * (1 - p) * Fintype.card P / (r + 1 - p * Fintype.card P) ^ 2 + B) := by
          rw [sum_weight, one_mul]
          gcongr
          exact prob_erased_ge h0 h1 hr
  obtain ⟨G, -, hG⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨G, hG⟩

/-- For large `N`, both `e^{-cN}` and the Chebyshev bound `p (1 - p) N / x²` for the deviation
`x ≥ γ N` are small. -/
theorem exists_forall_ge_chebyshev_le {c γ η : ℝ} (hc : 0 < c) (hγ : 0 < γ) (hη : 0 < η) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → 0 < (N : ℝ) ∧ Real.exp (-(c * N)) ≤ η / 4 ∧
      ∀ p x : ℝ, 0 ≤ p → p ≤ 1 → γ * N ≤ x → p * (1 - p) * N / x ^ 2 ≤ η / 2 := by
  refine ⟨⌈4 / (c * η) + 1 / (2 * γ ^ 2 * η)⌉₊ + 1, fun N hN => ?_⟩
  have hN1 := Nat.lt_of_ceil_lt hN
  have h1 : 0 < 4 / (c * η) := by positivity
  have h2 : 0 < 1 / (2 * γ ^ 2 * η) := by positivity
  have hNa : 4 / (c * η) < N := by linarith
  have hNb : 1 / (2 * γ ^ 2 * η) < N := by linarith
  have hNpos : (0 : ℝ) < N := h1.trans hNa
  rw [div_lt_iff₀ (by positivity)] at hNa hNb
  refine ⟨hNpos, ?_, fun p x h0 h1 hx => ?_⟩
  · rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div, div_le_iff₀ hη]
    linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (c * N)) hη.le]
  · have hpp : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    have hnum : 0 ≤ p * (1 - p) * N := by
      have : 0 ≤ 1 - p := by linarith
      positivity
    calc p * (1 - p) * N / x ^ 2 ≤ p * (1 - p) * N / (γ * N) ^ 2 :=
          div_le_div_of_nonneg_left hnum (by positivity) (pow_le_pow_left₀ (by positivity) hx 2)
      _ ≤ η / 2 := by
          rw [div_le_iff₀ (by positivity)]
          linarith [mul_le_mul_of_nonneg_right hpp hNpos.le, mul_lt_mul_of_pos_right hNb hNpos]

/-- **Shannon's theorem for the BSC.** For crossover probability `0 ≤ p < 1/2`, every rate
`R ≥ 0` with `R log 2 + h(p) < log 2` (that is, `R < 1 - h₂(p)`), and every `η > 0`, there is a
binary linear code of length `N` and dimension `k ≥ R N` with a decoding radius `r` at which it
fails with probability at most `η`. -/
theorem exists_linear_code {p R η : ℝ} (h0 : 0 ≤ p) (hp : p < 1 / 2) (hR0 : 0 ≤ R)
    (hR : R * Real.log 2 + Real.binEntropy p < Real.log 2) (hη : 0 < η) :
    ∃ (N k r : ℕ) (G : Matrix (Fin k) (Fin N) F2), R * N ≤ k ∧ failProb p r G ≤ η := by
  set c0 := Real.log 2 - R * Real.log 2 - Real.binEntropy p with hc0
  have hc0pos : 0 < c0 := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨δ, hδ, hδh⟩ :=
    Metric.continuous_iff.1 Real.binEntropy_continuous p (c0 / 2) (by positivity)
  set γ := min (δ / 2) ((1 / 2 - p) / 2) with hγ
  have hγ0 : 0 < γ := lt_min (by positivity) (by linarith)
  have hγδ : γ < δ := (min_le_left _ _).trans_lt (by linarith)
  have hγp : p + γ ≤ 1 / 2 := by
    have := min_le_right (δ / 2) ((1 / 2 - p) / 2)
    linarith
  have hhγ : Real.binEntropy (p + γ) < Real.binEntropy p + c0 / 2 := by
    have hd : dist (p + γ) p < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hγ0]
      exact hγδ
    have := hδh (p + γ) hd
    rw [Real.dist_eq] at this
    linarith [le_abs_self (Real.binEntropy (p + γ) - Real.binEntropy p)]
  set c := c0 / 2 with hc
  have hcpos : 0 < c := by positivity
  obtain ⟨N, hN⟩ := exists_forall_ge_chebyshev_le hcpos hγ0 hη
  obtain ⟨hNpos, hexp, hcheb⟩ := hN N le_rfl
  set k : ℕ := ⌈R * N⌉₊
  have hk : (k : ℝ) < R * N + 1 := Nat.ceil_lt_add_one (by positivity)
  set r : ℕ := ⌊(p + γ) * N⌋₊
  have hr1 : (r : ℝ) ≤ (p + γ) * N := Nat.floor_le (by positivity)
  have hr2 : (p + γ) * N < r + 1 := Nat.lt_floor_add_one _
  have hcard : (Fintype.card (Fin N) : ℝ) = N := by simp
  obtain ⟨G, hG⟩ := exists_generator (P := Fin N) h0 (by linarith) k r
    (by rw [hcard]; linarith [mul_pos hγ0 hNpos])
  refine ⟨N, k, r, G, Nat.le_ceil _, hG.trans ?_⟩
  rw [hcard, Fintype.card_fin]
  have hcheb := hcheb p (r + 1 - p * N) h0 (by linarith) (by linarith)
  have hball : (hammingBallCard 2 N r : ℝ) ≤ Real.exp (N * Real.binEntropy (p + γ)) := by
    have h2r : r * 2 + N ≤ N * 2 := by
      have : (r : ℝ) * 2 + N ≤ N * 2 := by
        linarith [mul_le_mul_of_nonneg_right hγp hNpos.le]
      exact_mod_cast this
    have hV := hammingBallCard_le_exp_qaryEntropy (le_refl 2) h2r
    rw [Real.qaryEntropy_two] at hV
    refine hV.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hNpos.le))
    have hrN : (r : ℝ) / N ≤ p + γ := by
      rw [div_le_iff₀ hNpos]
      linarith
    have hrN0 : 0 ≤ (r : ℝ) / N := by positivity
    exact Real.binEntropy_strictMonoOn.monotoneOn ⟨hrN0, by norm_num; linarith⟩
      ⟨by linarith, by norm_num; linarith⟩ hrN
  have h2pow : ∀ n : ℕ, (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := fun n => by
    rw [Real.exp_natCast_mul, Real.exp_log two_pos]
  have hvol : (2 : ℝ) ^ k * hammingBallCard 2 N r / 2 ^ N ≤ η / 2 := by
    rw [div_le_iff₀ (by positivity)]
    calc (2 : ℝ) ^ k * hammingBallCard 2 N r
        ≤ Real.exp (k * Real.log 2) * Real.exp (N * Real.binEntropy (p + γ)) := by
          rw [h2pow k]
          gcongr
      _ = Real.exp (k * Real.log 2 + N * Real.binEntropy (p + γ)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (N * Real.log 2 + (Real.log 2 + -(c * N))) := by
          refine Real.exp_le_exp.2 ?_
          have hcN : c * N = (Real.log 2 - R * Real.log 2 - Real.binEntropy p) / 2 * N := by
            rw [hc, hc0]
          linarith [mul_le_mul_of_nonneg_right hk.le hlog2.le,
            mul_le_mul_of_nonneg_left hhγ.le hNpos.le]
      _ = 2 ^ N * (2 * Real.exp (-(c * N))) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log two_pos, ← h2pow N]
      _ ≤ η / 2 * 2 ^ N := by
          rw [mul_comm]
          gcongr
          linarith
  linarith

end BSC
