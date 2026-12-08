/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Bounds
import FTQCLean.Stabilizer.CodeCounting

/-!
# Random codes meet the Gilbert-Varshamov bound with high probability

Gottesman remarks after the proof of the Gilbert-Varshamov bound (Section 4.5.2, p. 74) that
"the proof can be strengthened to say not just that there exist codes with the parameters
`(n, K, d)_q`, but actually that a randomly chosen `(n, K)` code has distance at least `d` (with
high probability for large `n`)", and similarly the proof of the quantum Gilbert-Varshamov bound
(Section 7.1) counts the fraction of bad stabilizer codes. This file states the probabilistic
versions as exact counting inequalities, valid for every length.

**Random linear codes.** For a uniformly random `k × n` generator matrix `G` over `𝔽_q`, the
probability that `G` fails to generate an `[n, k]` code of distance at least `d + 1` (because
some nonzero message is encoded into a word of weight at most `d`; this includes every `G` of
rank less than `k`) is at most `(q^k - 1) V_q(n, d) / q^n`, where `V_q(n, d)` is the volume of a
Hamming ball of radius `d` (`LinearCode.card_not_generates_div_le`). In entropy form, for
`d / n ≤ 1 - 1 / q` the failure probability is at most
`exp (k log q + n H_q(d / n) - n log q)` (`LinearCode.card_not_generates_div_le_exp`), so a
random linear code of rate `k / n ≤ 1 - H_q(d / n) / log q - ε` has distance more than `d` with
probability at least `1 - e^{-ε n}`, for every `n`
(`LinearCode.one_sub_exp_le_card_generates_div`).

**Random unstructured codes.** For `K` independent uniformly random words, the probability that
two of them are at distance at most `d` (or coincide) is at most `(K choose 2) V_q(n, d) / q^n`
(`ClassicalCode.card_exists_close_pair_div_le`).

*Book imprecision.* The union bound for unstructured codes involves `K²` rather than the `K` of
the Gilbert-Varshamov condition (4.30). It is a standard fact (not formalized here) that random
unstructured `(n, K)` codes only have distance `d` with high probability at about half the
Gilbert-Varshamov rate, so at the full Gilbert-Varshamov rate the "randomly chosen code" of the
remark should be a random *linear* code, which is what the first result provides.

**Random stabilizer codes.** Among the `N` stabilizer codes with parameters `[[n, k]]`, the
fraction of codes with distance less than `d` is at most
`2^(n-k) (B - 1) (4^k - 1) / (4^n - 1)` with `B = ∑_{j < d} (n choose j) 3^j`
(`StabCode.card_not_distGE_div_le`), hence at most `2^k B / 2^n`
(`StabCode.card_not_distGE_div_le'`); in entropy form, for `d / n ≤ 3 / 4`, at most
`exp (k log 2 + n H_4(d / n) - n log 2)` (`StabCode.card_not_distGE_div_le_exp`). This is the
probabilistic form of the quantum Gilbert-Varshamov bound, Theorem 7.1 and eq. (7.6).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 4.5.2 (Theorem 4.18 and the remarks after it, pp. 73–74) and Section 7.1 (Theorem 7.1,
eqs. (7.1)–(7.6), pp. 109–110).

## Main statements

* `LinearCode.card_pow_mul_card_not_generates_le`, `LinearCode.card_not_generates_div_le`,
  `LinearCode.card_not_generates_div_le_exp`, `LinearCode.one_sub_exp_le_card_generates_div`.
* `ClassicalCode.card_pow_mul_card_exists_close_pair_le`,
  `ClassicalCode.card_exists_close_pair_div_le`.
* `StabCode.card_sub_one_mul_card_not_distGE_le`, `StabCode.card_not_distGE_div_le`,
  `StabCode.card_not_distGE_div_le'`, `StabCode.card_not_distGE_div_le_exp`.
-/

open Finset Module
open scoped Matrix

/-! ### Random linear codes -/

namespace LinearCode

variable {K ι : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype ι]

/-- A generator matrix `G` with `k` rows *generates an `[n, k, d + 1]` code*: the code it spans
has dimension `k` and distance at least `d + 1`. -/
def Generates (k d : ℕ) (G : Matrix (Fin k) ι K) : Prop :=
  finrank K (ofGenerator G) = k ∧ ((d + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (ofGenerator G :
    Set (ι → K))

omit [Fintype K] in
/-- If every nonzero message is encoded into a word of weight more than `d`, the generator matrix
generates an `[n, k, d + 1]` code. -/
theorem generates_of_forall {k d : ℕ} {G : Matrix (Fin k) ι K}
    (hgood : ∀ c : Fin k → K, c ≠ 0 → d + 1 ≤ hammingNorm (c ᵥ* G)) : Generates k d G := by
  have hli : LinearIndependent K G.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc0 : c = 0 := by
      by_contra hc0
      have h3 := hgood c hc0
      rw [Matrix.vecMul_eq_sum] at h3
      rw [show (∑ i, c i • G i) = 0 from hc] at h3
      simp at h3
    simp [hc0]
  exact ⟨by rw [← card_eq_finrank_of_ofGenerator_eq hli rfl, Fintype.card_fin],
    natCast_le_minDist_ofGenerator G hgood⟩

variable [DecidableEq ι]

open scoped Classical in
/-- **Union bound for random linear codes.** The number of `k × n` generator matrices that fail
to generate an `[n, k, d + 1]` code, times `q ^ n`, is at most `(q ^ k - 1) V_q(n, d)` times the
number of all generator matrices. -/
theorem card_pow_mul_card_not_generates_le (k d : ℕ) :
    Fintype.card K ^ Fintype.card ι * #{G : Matrix (Fin k) ι K | ¬ Generates k d G} ≤
      (Fintype.card K ^ k - 1) * hammingBallCard (Fintype.card K) (Fintype.card ι) d *
        Fintype.card (Matrix (Fin k) ι K) := by
  classical
  set q := Fintype.card K
  set n := Fintype.card ι
  set N := Fintype.card (Matrix (Fin k) ι K)
  set bad := (univ.filter fun c : Fin k → K => c ≠ 0).biUnion
    fun c => {G : Matrix (Fin k) ι K | hammingNorm (c ᵥ* G) ≤ d}
  have hsub : ({G : Matrix (Fin k) ι K | ¬ Generates k d G} : Finset _) ⊆ bad := by
    intro G hG
    simp only [mem_filter, mem_univ, true_and] at hG
    by_contra hGb
    refine hG (generates_of_forall fun c hc => ?_)
    by_contra hlt
    exact hGb (mem_biUnion.2 ⟨c, by simpa using hc, by simpa using (by omega :
      hammingNorm (c ᵥ* G) ≤ d)⟩)
  calc q ^ n * #{G : Matrix (Fin k) ι K | ¬ Generates k d G}
      ≤ q ^ n * #bad := Nat.mul_le_mul_left _ (card_le_card hsub)
    _ ≤ q ^ n * ∑ c ∈ univ.filter fun c : Fin k → K => c ≠ 0,
        #{G : Matrix (Fin k) ι K | hammingNorm (c ᵥ* G) ≤ d} :=
        Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ c ∈ univ.filter fun c : Fin k → K => c ≠ 0, hammingBallCard q n d * N := by
        rw [mul_sum]
        exact sum_congr rfl fun c hc =>
          card_pow_mul_card_filter_hammingNorm_vecMul_le (mem_filter.1 hc).2 d
    _ = (q ^ k - 1) * hammingBallCard q n d * N := by
        rw [sum_const, smul_eq_mul, filter_ne', card_erase_of_mem (mem_univ _), card_univ,
          Fintype.card_fun, Fintype.card_fin, mul_assoc]

open scoped Classical in
/-- **Random linear codes meet the Gilbert-Varshamov bound with high probability**: the
probability that a uniformly random `k × n` generator matrix fails to generate an `[n, k, d + 1]`
code is at most `(q ^ k - 1) V_q(n, d) / q ^ n` (Gottesman, remark after Theorem 4.18, p. 74). -/
theorem card_not_generates_div_le (k d : ℕ) :
    (#{G : Matrix (Fin k) ι K | ¬ Generates k d G} : ℝ) / Fintype.card (Matrix (Fin k) ι K) ≤
      ((Fintype.card K ^ k - 1 : ℕ) : ℝ) * hammingBallCard (Fintype.card K) (Fintype.card ι) d /
        (Fintype.card K : ℝ) ^ Fintype.card ι := by
  have hN : (0 : ℝ) < Fintype.card (Matrix (Fin k) ι K) := by exact_mod_cast Fintype.card_pos
  have hq : (0 : ℝ) < (Fintype.card K : ℝ) ^ Fintype.card ι := by
    have : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
    positivity
  rw [div_le_div_iff₀ hN hq]
  have h := card_pow_mul_card_not_generates_le (K := K) (ι := ι) k d
  have h' : ((Fintype.card K ^ Fintype.card ι * #{G : Matrix (Fin k) ι K | ¬ Generates k d G} :
      ℕ) : ℝ) ≤ (((Fintype.card K ^ k - 1) * hammingBallCard (Fintype.card K) (Fintype.card ι) d *
        Fintype.card (Matrix (Fin k) ι K) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  linarith

open scoped Classical in
/-- **Entropy form**: if `d / n ≤ 1 - 1 / q`, the probability that a uniformly random `k × n`
generator matrix fails to generate an `[n, k, d + 1]` code is at most
`exp (k log q + n H_q(d / n) - n log q)`, with `H_q` the `q`-ary entropy in natural units. -/
theorem card_not_generates_div_le_exp {k d : ℕ}
    (hd : d * Fintype.card K + Fintype.card ι ≤ Fintype.card ι * Fintype.card K) :
    (#{G : Matrix (Fin k) ι K | ¬ Generates k d G} : ℝ) / Fintype.card (Matrix (Fin k) ι K) ≤
      Real.exp (k * Real.log (Fintype.card K) +
        Fintype.card ι * Real.qaryEntropy (Fintype.card K) (d / Fintype.card ι) -
          Fintype.card ι * Real.log (Fintype.card K)) := by
  set q := Fintype.card K
  set n := Fintype.card ι
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hball := hammingBallCard_le_exp_qaryEntropy hq2 hd
  refine (card_not_generates_div_le k d).trans ?_
  have hqk : ((q ^ k - 1 : ℕ) : ℝ) ≤ (q : ℝ) ^ k := by
    have : q ^ k - 1 ≤ q ^ k := Nat.sub_le _ _
    exact_mod_cast this
  rw [div_le_iff₀ (by positivity), Real.exp_sub, div_mul_eq_mul_div,
    le_div_iff₀ (Real.exp_pos _), ← Real.log_pow, Real.exp_log (by positivity), Real.exp_add,
    ← Real.log_pow, Real.exp_log (by positivity)]
  calc ((q ^ k - 1 : ℕ) : ℝ) * hammingBallCard q n d * (q : ℝ) ^ n
      ≤ (q : ℝ) ^ k * Real.exp (n * Real.qaryEntropy q (d / n)) * (q : ℝ) ^ n := by
        gcongr
    _ = _ := by ring

open scoped Classical in
/-- **High probability**: if `k log q + n H_q(d / n) + n ε ≤ n log q` (rate below the
Gilbert-Varshamov rate by `ε / log q`) and `d / n ≤ 1 - 1 / q`, a uniformly random `k × n`
generator matrix generates an `[n, k, d + 1]` code with probability at least `1 - e^{-ε n}`. -/
theorem one_sub_exp_le_card_generates_div {k d : ℕ} {ε : ℝ}
    (hd : d * Fintype.card K + Fintype.card ι ≤ Fintype.card ι * Fintype.card K)
    (h : k * Real.log (Fintype.card K) +
        Fintype.card ι * Real.qaryEntropy (Fintype.card K) (d / Fintype.card ι) +
          Fintype.card ι * ε ≤ Fintype.card ι * Real.log (Fintype.card K)) :
    1 - Real.exp (-(Fintype.card ι * ε)) ≤
      (#{G : Matrix (Fin k) ι K | Generates k d G} : ℝ) / Fintype.card (Matrix (Fin k) ι K) := by
  classical
  have hN : (0 : ℝ) < Fintype.card (Matrix (Fin k) ι K) := by exact_mod_cast Fintype.card_pos
  have hsplit : (#{G : Matrix (Fin k) ι K | Generates k d G} : ℝ) +
      #{G : Matrix (Fin k) ι K | ¬ Generates k d G} = Fintype.card (Matrix (Fin k) ι K) := by
    exact_mod_cast card_filter_add_card_filter_not _
  have hbad := card_not_generates_div_le_exp (k := k) hd
  have hexp : Real.exp (k * Real.log (Fintype.card K) +
      Fintype.card ι * Real.qaryEntropy (Fintype.card K) (d / Fintype.card ι) -
        Fintype.card ι * Real.log (Fintype.card K)) ≤ Real.exp (-(Fintype.card ι * ε)) :=
    Real.exp_le_exp.2 (by linarith)
  have h1 : (#{G : Matrix (Fin k) ι K | Generates k d G} : ℝ) /
      Fintype.card (Matrix (Fin k) ι K) = 1 - (#{G : Matrix (Fin k) ι K | ¬ Generates k d G} : ℝ) /
        Fintype.card (Matrix (Fin k) ι K) := by
    rw [eq_sub_iff_add_eq, ← add_div, hsplit, div_self hN.ne']
  rw [h1]
  linarith

end LinearCode

/-! ### Random unstructured codes -/

namespace ClassicalCode

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- For two distinct positions `i ≠ j`, the number of `K`-tuples of words with `w i` and `w j`
at distance at most `d`, times `q ^ n`, is `V_q(n, d)` times the number of all tuples. -/
theorem card_pow_mul_card_filter_hammingDist_le {K : ℕ} {i j : Fin K} (hij : i ≠ j) (d : ℕ) :
    Fintype.card α ^ Fintype.card ι * #{w : Fin K → ι → α | hammingDist (w i) (w j) ≤ d} =
      hammingBallCard (Fintype.card α) (Fintype.card ι) d * Fintype.card (Fin K → ι → α) := by
  classical
  set R := {l : Fin K // l ≠ i} → ι → α
  let j' : {l : Fin K // l ≠ i} := ⟨j, hij.symm⟩
  have h1 : #{w : Fin K → ι → α | hammingDist (w i) (w j) ≤ d} =
      #{p : (ι → α) × R | hammingDist p.1 (p.2 j') ≤ d} :=
    card_equiv (Equiv.funSplitAt i (ι → α)) fun w => by
      simp only [mem_filter, mem_univ, true_and]; rfl
  have h2 : #{p : (ι → α) × R | hammingDist p.1 (p.2 j') ≤ d} =
      ∑ r : R, #{x : ι → α | hammingDist x (r j') ≤ d} := by
    rw [card_filter, Fintype.sum_prod_type_right]
    exact sum_congr rfl fun r _ => (card_filter _ _).symm
  have h3 : ∀ r : R, #{x : ι → α | hammingDist x (r j') ≤ d} =
      hammingBallCard (Fintype.card α) (Fintype.card ι) d := fun r => by
    rw [← card_hammingDist_le (r j') d]
    congr 1
    ext x
    simp [hammingDist_comm]
  have h4 : Fintype.card (Fin K → ι → α) = Fintype.card (ι → α) * Fintype.card R := by
    rw [Fintype.card_congr (Equiv.funSplitAt i (ι → α)), Fintype.card_prod]
  rw [h1, h2, sum_congr rfl fun r _ => h3 r, sum_const, card_univ, smul_eq_mul, h4]
  simp only [Fintype.card_fun]
  ring

/-- The number of pairs `i < j` in `Fin K` is `K choose 2`. -/
theorem card_filter_fst_lt_snd (K : ℕ) :
    #{p : Fin K × Fin K | p.1 < p.2} = K.choose 2 := by
  have h : #{p : Fin K × Fin K | p.1 < p.2} = ∑ j : Fin K, #(Iio j) := by
    rw [card_filter, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun j _ => ?_
    rw [← card_filter]
    congr 1
    ext i
    simp
  rw [h, sum_congr rfl fun j _ => Fin.card_Iio j, Fin.sum_univ_eq_sum_range (fun j => j) K,
    Nat.choose_two_right, ← sum_range_id_mul_two, Nat.mul_div_cancel _ two_pos]

/-- **Union bound for random unstructured codes.** The number of `K`-tuples of words in which two
words at different positions are at distance at most `d`, times `q ^ n`, is at most
`(K choose 2) V_q(n, d)` times the number of all tuples. -/
theorem card_pow_mul_card_exists_close_pair_le (K d : ℕ) :
    Fintype.card α ^ Fintype.card ι *
        #{w : Fin K → ι → α | ∃ i j, i ≠ j ∧ hammingDist (w i) (w j) ≤ d} ≤
      K.choose 2 * hammingBallCard (Fintype.card α) (Fintype.card ι) d *
        Fintype.card (Fin K → ι → α) := by
  classical
  set P := (univ : Finset (Fin K × Fin K)).filter fun p => p.1 < p.2
  have hsub : ({w : Fin K → ι → α | ∃ i j, i ≠ j ∧ hammingDist (w i) (w j) ≤ d} : Finset _) ⊆
      P.biUnion fun p => {w : Fin K → ι → α | hammingDist (w p.1) (w p.2) ≤ d} := by
    intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    obtain ⟨i, j, hij, hd⟩ := hw
    rcases lt_or_gt_of_ne hij with h | h
    · exact mem_biUnion.2 ⟨(i, j), by simp [P, h], by simpa using hd⟩
    · exact mem_biUnion.2 ⟨(j, i), by simp [P, h], by simpa [hammingDist_comm] using hd⟩
  calc Fintype.card α ^ Fintype.card ι *
        #{w : Fin K → ι → α | ∃ i j, i ≠ j ∧ hammingDist (w i) (w j) ≤ d}
      ≤ Fintype.card α ^ Fintype.card ι * ∑ p ∈ P,
          #{w : Fin K → ι → α | hammingDist (w p.1) (w p.2) ≤ d} :=
        Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ _p ∈ P, hammingBallCard (Fintype.card α) (Fintype.card ι) d *
          Fintype.card (Fin K → ι → α) := by
        rw [mul_sum]
        exact sum_congr rfl fun p hp =>
          card_pow_mul_card_filter_hammingDist_le (mem_filter.1 hp).2.ne d
    _ = _ := by rw [sum_const, smul_eq_mul, card_filter_fst_lt_snd, ← mul_assoc]

/-- **Random unstructured codes.** For `K` independent uniformly random words of length `n`, the
probability that two of them (at different positions) are at distance at most `d` is at most
`(K choose 2) V_q(n, d) / q ^ n`. When this is less than `1`, some tuple has `K` distinct words
at pairwise distance more than `d` (compare Gottesman, Theorem 4.18, whose condition (4.30)
involves `K` rather than `K choose 2`). -/
theorem card_exists_close_pair_div_le [Nonempty α] (K d : ℕ) :
    (#{w : Fin K → ι → α | ∃ i j, i ≠ j ∧ hammingDist (w i) (w j) ≤ d} : ℝ) /
        Fintype.card (Fin K → ι → α) ≤
      (K.choose 2 : ℝ) * hammingBallCard (Fintype.card α) (Fintype.card ι) d /
        (Fintype.card α : ℝ) ^ Fintype.card ι := by
  have hN : (0 : ℝ) < Fintype.card (Fin K → ι → α) := by exact_mod_cast Fintype.card_pos
  have hq : (0 : ℝ) < (Fintype.card α : ℝ) ^ Fintype.card ι := by
    have : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
    positivity
  rw [div_le_div_iff₀ hN hq]
  have h := card_pow_mul_card_exists_close_pair_le (α := α) (ι := ι) K d
  have h' : ((Fintype.card α ^ Fintype.card ι *
      #{w : Fin K → ι → α | ∃ i j, i ≠ j ∧ hammingDist (w i) (w j) ≤ d} : ℕ) : ℝ) ≤
      ((K.choose 2 * hammingBallCard (Fintype.card α) (Fintype.card ι) d *
        Fintype.card (Fin K → ι → α) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  linarith

end ClassicalCode

/-! ### Random stabilizer codes -/

namespace StabCode

variable {ι : Type*} [Fintype ι]

/-- **Union bound for random stabilizer codes.** If `N` is the number of `[[n, k]]` stabilizer
codes, the number of them with distance less than `d` satisfies
`(4^n - 1) · #bad ≤ N · 2^(n-k) (B - 1) (4^k - 1)` with `B = ∑_{j < d} (n choose j) 3^j`
(the counting in the proof of Gottesman, Theorem 7.1 and eq. (7.6), p. 110). -/
theorem card_sub_one_mul_card_not_distGE_le {k d : ℕ} (hk : k ≤ Fintype.card ι) :
    (4 ^ Fintype.card ι - 1) * Nat.card {S : StabCode ι // S.numLogical = k ∧ ¬ S.DistGE d} ≤
      Nat.card {S : StabCode ι // S.numLogical = k} *
        (2 ^ (Fintype.card ι - k) * (∑ j ∈ range d, (Fintype.card ι).choose j * 3 ^ j - 1) *
          (4 ^ k - 1)) := by
  classical
  set n := Fintype.card ι
  let _ : Fintype (StabCode ι) := Fintype.ofFinite _
  -- the nonzero error classes of weight less than `d`
  let E : Finset (Symp ι F2) := univ.filter fun u => u ≠ 0 ∧ Symp.weight u < d
  have hE : #E ≤ ∑ j ∈ range d, n.choose j * 3 ^ j - 1 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have : E = ∅ := by ext u; simp [E]
      rw [this, card_empty]
      exact Nat.zero_le _
    · have hEq : E = (univ.filter fun u : Symp ι F2 => Symp.weight u < d).erase 0 := by
        ext u
        simp [E, and_comm]
      have h0 : (0 : Symp ι F2) ∈ univ.filter fun u : Symp ι F2 => Symp.weight u < d := by
        simpa using hd
      rw [hEq, card_erase_of_mem h0, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
        Symp.card_weight_lt]
  -- the codes for which `u` is a nontrivial logical operator
  let L : Symp ι F2 → Finset (StabCode ι) := fun u =>
    univ.filter fun S => S.numLogical = k ∧ u ∈ Symp.dual S.hat ∧ u ∉ S.hat
  have hL : ∀ u ∈ E, (4 ^ n - 1) * #(L u) =
      Nat.card {S : StabCode ι // S.numLogical = k} * (2 ^ (n - k) * (4 ^ k - 1)) := by
    intro u hu
    have h := card_sub_one_mul_card_logical hk (mem_filter.1 hu).2.1
    rw [two_pow_add_sub_two_pow_sub hk, Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    exact h
  let bad : Finset (StabCode ι) := univ.filter fun S => S.numLogical = k ∧ ¬ S.DistGE d
  have hbad : Nat.card {S : StabCode ι // S.numLogical = k ∧ ¬ S.DistGE d} = #bad := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsub : bad ⊆ E.biUnion L := by
    intro S hS
    simp only [bad, mem_filter, mem_univ, true_and] at hS
    obtain ⟨hSk, hSd⟩ := hS
    rw [distGE_iff_symp] at hSd
    push Not at hSd
    obtain ⟨u, hu, hw, huS⟩ := hSd
    have hu0 : u ≠ 0 := fun h0 => huS (h0 ▸ S.hat.zero_mem)
    exact mem_biUnion.2 ⟨u, mem_filter.2 ⟨mem_univ _, hu0, hw⟩,
      mem_filter.2 ⟨mem_univ _, hSk, hu, huS⟩⟩
  rw [hbad]
  calc (4 ^ n - 1) * #bad ≤ (4 ^ n - 1) * ∑ u ∈ E, #(L u) :=
        Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ u ∈ E, (4 ^ n - 1) * #(L u) := by rw [mul_sum]
    _ = ∑ _u ∈ E, Nat.card {S : StabCode ι // S.numLogical = k} * (2 ^ (n - k) * (4 ^ k - 1)) :=
        sum_congr rfl hL
    _ = #E * (Nat.card {S : StabCode ι // S.numLogical = k} * (2 ^ (n - k) * (4 ^ k - 1))) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ (∑ j ∈ range d, n.choose j * 3 ^ j - 1) *
          (Nat.card {S : StabCode ι // S.numLogical = k} * (2 ^ (n - k) * (4 ^ k - 1))) :=
        Nat.mul_le_mul_right _ hE
    _ = _ := by ring

/-- **Random stabilizer codes meet the quantum Gilbert-Varshamov bound with high probability**:
the fraction of `[[n, k]]` stabilizer codes with distance less than `d` is at most
`2^(n-k) (B - 1) (4^k - 1) / (4^n - 1)` with `B = ∑_{j < d} (n choose j) 3^j` (Gottesman,
Section 7.1, eq. (7.6) and its proof, p. 110). -/
theorem card_not_distGE_div_le {k d : ℕ} (hk : k ≤ Fintype.card ι) :
    (Nat.card {S : StabCode ι // S.numLogical = k ∧ ¬ S.DistGE d} : ℝ) /
        Nat.card {S : StabCode ι // S.numLogical = k} ≤
      (2 : ℝ) ^ (Fintype.card ι - k) *
          ((∑ j ∈ range d, (Fintype.card ι).choose j * 3 ^ j - 1 : ℕ) : ℝ) *
          ((4 ^ k - 1 : ℕ) : ℝ) / ((4 ^ Fintype.card ι - 1 : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hn
  · -- no qubits: `k = 0` and the bound is `0 / 0`; there is nothing to prove unless bad codes
    -- exist, and every code on no qubits has every distance
    have hk0 : k = 0 := by omega
    have hempty : IsEmpty {S : StabCode ι // S.numLogical = k ∧ ¬ S.DistGE d} := by
      refine ⟨fun ⟨S, _, hS⟩ => hS ?_⟩
      rw [distGE_iff_symp]
      intro v _ _
      have : Subsingleton (Symp ι F2) := by
        have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h0
        infer_instance
      rw [Subsingleton.elim v 0]
      exact S.hat.zero_mem
    rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_div]
    positivity
  have hNpos : 0 < Nat.card {S : StabCode ι // S.numLogical = k} := by
    have hcard := card_numLogical_eq_mul_prod (ι := ι) hk
    refine Nat.pos_of_ne_zero fun h => ?_
    rw [h, zero_mul] at hcard
    refine (Nat.mul_pos (Nat.two_pow_pos _) (prod_pos fun i hi => ?_)).ne' hcard.symm
    rw [mem_range] at hi
    exact Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by norm_num))
  have h4 : 0 < 4 ^ Fintype.card ι - 1 :=
    Nat.sub_pos_of_lt (Nat.one_lt_pow hn.ne' (by norm_num))
  have hN : (0 : ℝ) < Nat.card {S : StabCode ι // S.numLogical = k} := by exact_mod_cast hNpos
  have h4R : (0 : ℝ) < ((4 ^ Fintype.card ι - 1 : ℕ) : ℝ) := by exact_mod_cast h4
  rw [div_le_div_iff₀ hN h4R]
  have h := card_sub_one_mul_card_not_distGE_le (d := d) hk
  have h' : (((4 ^ Fintype.card ι - 1) *
      Nat.card {S : StabCode ι // S.numLogical = k ∧ ¬ S.DistGE d} : ℕ) : ℝ) ≤
      ((Nat.card {S : StabCode ι // S.numLogical = k} * (2 ^ (Fintype.card ι - k) *
        (∑ j ∈ range d, (Fintype.card ι).choose j * 3 ^ j - 1) * (4 ^ k - 1)) : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast [Nat.cast_mul] at h'
  nlinarith [h']

/-- The fraction of `[[n, k]]` stabilizer codes with distance less than `d` is at most
`2^k B / 2^n` with `B = ∑_{j < d} (n choose j) 3^j`; this is less than `1` under the condition
(7.1) of the quantum Gilbert-Varshamov bound with strict inequality (Gottesman, Theorem 7.1). -/
theorem card_not_distGE_div_le' {k d : ℕ} (hk : k ≤ Fintype.card ι) :
    (Nat.card {S : StabCode ι // S.numLogical = k ∧ ¬ S.DistGE d} : ℝ) /
        Nat.card {S : StabCode ι // S.numLogical = k} ≤
      (2 : ℝ) ^ k * (∑ j ∈ range d, (Fintype.card ι).choose j * 3 ^ j : ℕ) /
        (2 : ℝ) ^ Fintype.card ι := by
  refine (card_not_distGE_div_le hk).trans ?_
  set n := Fintype.card ι
  set B := ∑ j ∈ range d, n.choose j * 3 ^ j
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · have hk0 : k = 0 := by omega
    subst hk0
    simp [h0]
  have h4 : 1 < 4 ^ n := Nat.one_lt_pow hn.ne' (by norm_num)
  have h4R : (0 : ℝ) < ((4 ^ n - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt h4
  have hB : ((B - 1 : ℕ) : ℝ) ≤ B := by exact_mod_cast Nat.sub_le B 1
  have hk4 : ((4 ^ k - 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ k - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
    push_cast
    exact le_rfl
  have hn4 : ((4 ^ n - 1 : ℕ) : ℝ) = (4 : ℝ) ^ n - 1 := by
    rw [Nat.cast_sub h4.le]
    push_cast
    ring
  have hpow : (2 : ℝ) ^ (n - k) * 2 ^ k = 2 ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  have h4n : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by
    rw [← mul_pow]
    norm_num
  have h4k : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by
    rw [← mul_pow]
    norm_num
  rw [div_le_div_iff₀ h4R (by positivity), hn4]
  have hBnn : (0 : ℝ) ≤ ((B - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hk4nn : (0 : ℝ) ≤ ((4 ^ k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2k : (2 : ℝ) ^ k ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hk
  have h2kpos : (0 : ℝ) < 2 ^ k := by positivity
  have h2nk : (0 : ℝ) ≤ 2 ^ (n - k) := by positivity
  -- `2^(n-k) (B - 1) (4^k - 1) 2^n ≤ 2^k B (4^n - 1)`
  calc (2 : ℝ) ^ (n - k) * ((B - 1 : ℕ) : ℝ) * ((4 ^ k - 1 : ℕ) : ℝ) * 2 ^ n
      ≤ (2 : ℝ) ^ (n - k) * B * ((4 : ℝ) ^ k - 1) * 2 ^ n := by gcongr
    _ ≤ (2 : ℝ) ^ k * B * ((4 : ℝ) ^ n - 1) := by
        rw [h4k, h4n, ← hpow]
        have hBR : (0 : ℝ) ≤ B := Nat.cast_nonneg _
        have hx : (1 : ℝ) ≤ 2 ^ (n - k) := one_le_pow₀ (by norm_num)
        nlinarith [mul_nonneg hBR h2kpos.le, mul_nonneg (mul_nonneg hBR h2kpos.le) h2nk,
          mul_nonneg hBR (sub_nonneg.2 hx), mul_nonneg (mul_nonneg hBR h2kpos.le)
            (sub_nonneg.2 hx)]

/-- **Entropy form**: if `d / n ≤ 3 / 4`, the fraction of `[[n, k]]` stabilizer codes with
distance less than `d` is at most `exp (k log 2 + n H_4(d / n) - n log 2)`, where
`H_4(x) = x log 3 + h(x)` is the quaternary entropy in natural units; it is exponentially small
in `n` when `k / n ≤ 1 - H_4(d / n) / log 2 - ε` (compare Gottesman, eq. (7.2)). -/
theorem card_not_distGE_div_le_exp {k d : ℕ} (hk : k ≤ Fintype.card ι)
    (hd : d * 4 + Fintype.card ι ≤ Fintype.card ι * 4) :
    (Nat.card {S : StabCode ι // S.numLogical = k ∧ ¬ S.DistGE d} : ℝ) /
        Nat.card {S : StabCode ι // S.numLogical = k} ≤
      Real.exp (k * Real.log 2 + Fintype.card ι * Real.qaryEntropy 4 (d / Fintype.card ι) -
        Fintype.card ι * Real.log 2) := by
  refine (card_not_distGE_div_le' hk).trans ?_
  set n := Fintype.card ι
  have hball := hammingBallCard_le_exp_qaryEntropy (q := 4) (n := n) (t := d) (by norm_num) hd
  have hB : ∑ j ∈ range d, n.choose j * 3 ^ j ≤ hammingBallCard 4 n d := by
    unfold hammingBallCard
    calc ∑ j ∈ range d, n.choose j * 3 ^ j ≤ ∑ j ∈ range (d + 1), n.choose j * 3 ^ j :=
          sum_le_sum_of_subset (range_subset_range.2 (Nat.le_succ d))
      _ = ∑ j ∈ range (d + 1), (4 - 1) ^ j * n.choose j :=
          sum_congr rfl fun j _ => by rw [mul_comm]
  have hBR : ((∑ j ∈ range d, n.choose j * 3 ^ j : ℕ) : ℝ) ≤
      Real.exp (n * Real.qaryEntropy 4 (d / n)) :=
    le_trans (by exact_mod_cast hB) hball
  rw [div_le_iff₀ (by positivity), Real.exp_sub, Real.exp_add, ← Real.log_pow,
    Real.exp_log (by positivity), ← Real.log_pow, Real.exp_log (by positivity),
    div_mul_cancel₀ _ (by positivity)]
  gcongr

end StabCode
