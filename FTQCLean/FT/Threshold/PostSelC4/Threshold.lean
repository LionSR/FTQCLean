/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Postselection.PostselectedClusters
import FTQCLean.FT.Threshold.PostSelC4.Recursion

/-!
# The threshold of the postselected `[[4, 2, 2]]` scheme at every level

Aliferis, Gottesman and Preskill (arXiv:quant-ph/0703264, "AGP-PS") prove a threshold for
postselected computation with the `[[4, 2, 2]]` code under locally correlated stochastic noise:
the probability that a level-`k` exRec is bad, conditioned on acceptance by every error detection,
is at most `ε⁽ᵏ⁾` of the recursion (AGP-PS eq. (55)), which tends to `0` below the threshold
(AGP-PS §12.1.3, Theorem 1; Gottesman L8920–8921, L13863). The bound at level `k ≥ 2` rests on a
step of the source that uses independence the bad locations of the reduced circuit do not have; the
repaired argument of `docs/paper-gaps/postselection_c4_counts.tex` uses it at level `0` only and
leads to the same recursion, started at `ρ = ε / (1 - ε)` in place of `ε`.

This file runs the repaired argument through the levels with the recursion
`PostSelC4.recErr` and the counts of `FTQCLean.FT.Threshold.PostSelC4.Count`:

* `PostSelC4.isBounded_errBound`: by induction on the level, the weights of the possible parts of
  a set `J` of requirements of level `k` sum to at most `∏ i ∈ J, ε⁽ᵏ⁾` (or `ε̃⁽ᵏ⁾`), started
  from the bad `0`-locations themselves.
* `PostSelC4.sum_accWeight_le_errBound`: with peeling
  (`AdvNoise.sum_accWeight_le`),
  `Pr(the requirements of J fail ∧ acceptance) ≤ (∏ i ∈ J, ε⁽ᵏ⁾) · Pr(acceptance)`.
* `PostSelC4.sum_accWeight_le_half_pow`: for `ε ≤ 47 / 50047 ≈ 9.39 × 10⁻⁴`, at level `k + 5`
  the bound is `((1/2)^k · 6.13 × 10⁻⁴) ^ |J|`. So the threshold is positive at every level:
  at least `47 / 50047`. AGP-PS report `1.04 × 10⁻³` and Gottesman "at least `10⁻³`"; neither is
  reached by these gadgets (`docs/paper-gaps/postselection_c4_counts.tex`).

The requirements of level `j` form a type `ι j`; a requirement is a bad exRec of level `j`, or a
bad untruncated one (`untrunc j i`), and those of level `0` are the faulty locations (`loc`). The
parts of a set `J` of requirements, `S j J`, are the sets of faulty `0`-locations that make them
fail, as in `PostselectedClusters.IsBounded`; their splitting along sealed clusters is `𝒦 j`.

**Scope restriction (hypotheses of the repaired argument):** the concatenated circuit, its exRecs
at each level and the event that they are bad are not constructed here.
`PostSelC4.isBounded_errBound`, `PostSelC4.sum_accWeight_le_errBound` and
`PostSelC4.sum_accWeight_le_half_pow` hold for every event `E` and all families of parts `S` and
clusters `𝒦` that satisfy the following hypotheses (the first two theorems take the last two),
which stand for the content of the gadgets, of the carving and of the cluster counting (AGP-PS
Lemmas 1, 2, 5, §§6, 10), at every level:

* `hiso`: removing the part of a fault path does not lower the probability of acceptance (the
  isolation of sealed clusters, AGP-PS eqs. (10)–(11), required here of the actual noise);
* `hc`: every part of level `j + 1` splits along a cluster of `𝒦 j`
  (`PostselectedClusters.IsCover`);
* `hcount`: the sum over clusters at level `j` is at most the product of the bounds of the next
  level (AGP-PS Lemmas 4–5 and §10, eqs. (14), (20)–(28), (40), with `(1 - ε)⁻¹` replaced by the
  smaller `1 + ε⁽ʲ⁾`).

See `docs/paper-gaps/postselection_c4_counts.tex`; the noise model is recorded in
`docs/paper-gaps/postselection_noise_model.tex`.

## Main definitions

* `PostSelC4.errBound`: `ε⁽ʲ⁾` or `ε̃⁽ʲ⁾` of the recursion with the counts of the gadgets.

## Main statements

* `PostSelC4.isBounded_errBound`, `PostSelC4.sum_accWeight_le_errBound`,
  `PostSelC4.sum_accWeight_le_half_pow`, `PostSelC4.tendsto_errBound`.

Source: P. Aliferis, D. Gottesman and J. Preskill, *Accuracy threshold for postselected quantum
computation*, arXiv:quant-ph/0703264, §§7–9, §12.1.3, eqs. (10)–(14), (40), (55), Theorem 1;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
L8920–8921, L13863.
-/

namespace PostSelC4

open Finset Filter Topology

/-- The bound of the recursion at level `j` on a requirement of kind `b`, started at `ρ`: `ε̃⁽ʲ⁾`
for a bad untruncated exRec (`b = true`), `ε⁽ʲ⁾` for a bad exRec (AGP-PS eq. (55)), with the
counts of the gadgets of `FTQCLean.FT.Threshold.PostSelC4.Count`. -/
noncomputable def errBound (ρ : ℝ) (j : ℕ) (b : Bool) : ℝ :=
  bif b then (recErr (malCount false allNotions) (malCount false correctness)
    (malCount true allNotions) (malCount true correctness) ρ j).2
  else (recErr (malCount false allNotions) (malCount false correctness)
    (malCount true allNotions) (malCount true correctness) ρ j).1

theorem errBound_eq (ρ : ℝ) (j : ℕ) (b : Bool) :
    errBound ρ j b = bif b then (ourErr ρ j).2 else (ourErr ρ j).1 := by
  rw [errBound, malCount_false_allNotions, malCount_false_correctness, malCount_true_allNotions,
    malCount_true_correctness, ourErr]

theorem errBound_zero (ρ : ℝ) (b : Bool) : errBound ρ 0 b = ρ := by
  cases b <;> rfl

/-- At level `k + 5` the bounds are at most `(1/2)^k · 6.13 × 10⁻⁴` for `0 ≤ ρ ≤ 9.4 × 10⁻⁴`. -/
theorem errBound_add_five_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 47 / 50000) (k : ℕ) (b : Bool) :
    0 ≤ errBound ρ (k + 5) b ∧ errBound ρ (k + 5) b ≤ (1 / 2) ^ k * (613 / 1000000) := by
  obtain ⟨h1, h2, h3, h4⟩ := recErr_le hρ0 hρ k
  rw [errBound_eq]
  cases b
  exacts [⟨h3, h1⟩, ⟨h4, h2⟩]

theorem errBound_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 47 / 50000) (j : ℕ) (b : Bool) :
    0 ≤ errBound ρ j b := by
  match j with
  | 0 => exact (errBound_zero ρ b).symm ▸ hρ0
  | 1 =>
    obtain ⟨-, -, h3, h4⟩ := ourErr_one hρ0 hρ
    rw [errBound_eq]
    cases b
    exacts [h3, h4]
  | 2 =>
    obtain ⟨-, -, h3, h4⟩ := ourErr_two hρ0 hρ
    rw [errBound_eq]
    cases b
    exacts [h3, h4]
  | 3 =>
    obtain ⟨-, -, h3, h4⟩ := ourErr_three hρ0 hρ
    rw [errBound_eq]
    cases b
    exacts [h3, h4]
  | 4 =>
    obtain ⟨-, -, h3, h4⟩ := ourErr_four hρ0 hρ
    rw [errBound_eq]
    cases b
    exacts [h3, h4]
  | k + 5 => exact (errBound_add_five_le hρ0 hρ k b).1

/-- **The bounds of the recursion tend to `0`** for `0 ≤ ρ ≤ 9.4 × 10⁻⁴`. -/
theorem tendsto_errBound {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 47 / 50000) (b : Bool) :
    Tendsto (fun k => errBound ρ k b) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 5]
  have hlim : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k * (613 / 1000000)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_const (613 / 1000000 : ℝ)
  exact squeeze_zero (fun k => (errBound_add_five_le hρ0 hρ k b).1)
    (fun k => (errBound_add_five_le hρ0 hρ k b).2) hlim

/-- `ε ≤ 47 / 50047` gives `ε / (1 - ε) ≤ 47 / 50000`. -/
theorem div_one_sub_le {ε : ℝ} (hε : ε ≤ 47 / 50047) :
    ε / (1 - ε) ≤ 47 / 50000 ∧ ε < 1 := by
  have h1 : 0 < 1 - ε := by linarith
  refine ⟨?_, by linarith⟩
  rw [div_le_iff₀ h1]
  linarith

variable {Loc : Type*} [DecidableEq Loc] {ι : ℕ → Type*}

/-- **The bound on the parts at every level**: if the parts of level `0` are the faulty locations
themselves, every part of level `j + 1` splits along a cluster (`hc`), and the sums over clusters
are bounded by the recursion (`hcount`), then the weights `ρ ^ |p|` of the parts of a set `J` of
requirements of level `k` sum to at most `∏ i ∈ J, ε⁽ᵏ⁾` (or `ε̃⁽ᵏ⁾`), for `0 ≤ ρ ≤ 9.4 × 10⁻⁴`.
The hypotheses `hc` and `hcount` are those of the module docstring. -/
theorem isBounded_errBound {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 47 / 50000)
    (S : (j : ℕ) → Finset (ι j) → Finset (Finset Loc)) (untrunc : (j : ℕ) → ι j → Bool)
    (loc : ι 0 ↪ Loc) (hS0 : ∀ J, S 0 J = {J.map loc})
    (𝒦 : (j : ℕ) → Finset (ι (j + 1)) → Finset (Finset (ι j) × Finset (ι j)))
    (hc : ∀ j, PostselectedClusters.IsCover (S j) (S (j + 1)) (𝒦 j))
    (hcount : ∀ j J', ∑ KC ∈ 𝒦 j J', (∏ i ∈ KC.2, errBound ρ j (untrunc j i)) *
      ∏ i ∈ KC.1, (1 + errBound ρ j (untrunc j i)) ≤
        ∏ i ∈ J', errBound ρ (j + 1) (untrunc (j + 1) i))
    (k : ℕ) : PostselectedClusters.IsBounded (S k) ρ fun i => errBound ρ k (untrunc k i) := by
  induction k with
  | zero =>
    intro J
    simp [hS0, errBound_zero]
  | succ k ih =>
    exact ih.of_isCover hρ0 (fun i => errBound_nonneg hρ0 hρ k _) (hc k) (hcount k)

variable {Out : Type*} [Fintype Out] [Fintype Loc] {N : NoisyCircuit Loc Out} {I : Type*}
  [Fintype I] {ε : ℝ}

/-- **The threshold of the postselected `[[4, 2, 2]]` scheme, every level** (AGP-PS Theorem 1
and eq. (55), repaired). When the bad locations are independent with probability
`0 < ε ≤ 47 / 50047`, as under locally correlated stochastic noise, let every fault path `B` of
the event `E` (that the requirements of `J` fail) have a part `part B` among the parts of the set
`J` of requirements of level `k`. Then
`Pr(E ∧ acceptance) ≤ (∏ i ∈ J, ε⁽ᵏ⁾) · Pr(acceptance)`, with the recursion started at
`ρ = ε / (1 - ε)`. The hypotheses `hiso`, `hc` and `hcount` are those of the module docstring. -/
theorem sum_accWeight_le_errBound {ν : AdvNoise N I}
    (hpath : ∀ Φ, ν.pathWeight Φ = faultWeight (fun _ => ε) Φ) (h0 : 0 < ε)
    (hε : ε ≤ 47 / 50047) (acc : Finset Out)
    (S : (j : ℕ) → Finset (ι j) → Finset (Finset Loc)) (untrunc : (j : ℕ) → ι j → Bool)
    (loc : ι 0 ↪ Loc) (hS0 : ∀ J, S 0 J = {J.map loc})
    (𝒦 : (j : ℕ) → Finset (ι (j + 1)) → Finset (Finset (ι j) × Finset (ι j)))
    (hc : ∀ j, PostselectedClusters.IsCover (S j) (S (j + 1)) (𝒦 j))
    (hcount : ∀ j J', ∑ KC ∈ 𝒦 j J', (∏ i ∈ KC.2, errBound (ε / (1 - ε)) j (untrunc j i)) *
      ∏ i ∈ KC.1, (1 + errBound (ε / (1 - ε)) j (untrunc j i)) ≤
        ∏ i ∈ J', errBound (ε / (1 - ε)) (j + 1) (untrunc (j + 1) i))
    (k : ℕ) (J : Finset (ι k)) (E : Finset (Finset Loc)) (part : Finset Loc → Finset Loc)
    (hpart : ∀ B ∈ E, part B ⊆ B ∧ part B ∈ S k J)
    (hiso : ∀ B ∈ E, ν.accWeight acc B / ν.pathWeight B ≤
      ν.accWeight acc (B \ part B) / ν.pathWeight (B \ part B)) :
    ∑ B ∈ E, ν.accWeight acc B ≤
      (∏ i ∈ J, errBound (ε / (1 - ε)) k (untrunc k i)) * ∑ x ∈ acc, ν.out x := by
  obtain ⟨hρ, h1⟩ := div_one_sub_le hε
  have hρ0 : 0 ≤ ε / (1 - ε) := div_nonneg h0.le (sub_pos.mpr h1).le
  exact (AdvNoise.sum_accWeight_le hpath h0 h1 acc E (S k J) part hpart hiso).trans
    (mul_le_mul_of_nonneg_right
      (isBounded_errBound hρ0 hρ S untrunc loc hS0 𝒦 hc hcount k J)
      (sum_nonneg fun x _ => ν.isProbDist_out.nonneg x))

/-- **The threshold with explicit values**: under the hypotheses of
`PostSelC4.sum_accWeight_le_errBound`, at level `k + 5`
`Pr(E ∧ acceptance) ≤ ((1/2)^k · 6.13 × 10⁻⁴) ^ |J| · Pr(acceptance)`. The bound halves with
each level, so `ε ≤ 47 / 50047 ≈ 9.39 × 10⁻⁴` is below the threshold. -/
theorem sum_accWeight_le_half_pow {ν : AdvNoise N I}
    (hpath : ∀ Φ, ν.pathWeight Φ = faultWeight (fun _ => ε) Φ) (h0 : 0 < ε)
    (hε : ε ≤ 47 / 50047) (acc : Finset Out)
    (S : (j : ℕ) → Finset (ι j) → Finset (Finset Loc)) (untrunc : (j : ℕ) → ι j → Bool)
    (loc : ι 0 ↪ Loc) (hS0 : ∀ J, S 0 J = {J.map loc})
    (𝒦 : (j : ℕ) → Finset (ι (j + 1)) → Finset (Finset (ι j) × Finset (ι j)))
    (hc : ∀ j, PostselectedClusters.IsCover (S j) (S (j + 1)) (𝒦 j))
    (hcount : ∀ j J', ∑ KC ∈ 𝒦 j J', (∏ i ∈ KC.2, errBound (ε / (1 - ε)) j (untrunc j i)) *
      ∏ i ∈ KC.1, (1 + errBound (ε / (1 - ε)) j (untrunc j i)) ≤
        ∏ i ∈ J', errBound (ε / (1 - ε)) (j + 1) (untrunc (j + 1) i))
    (k : ℕ) (J : Finset (ι (k + 5))) (E : Finset (Finset Loc)) (part : Finset Loc → Finset Loc)
    (hpart : ∀ B ∈ E, part B ⊆ B ∧ part B ∈ S (k + 5) J)
    (hiso : ∀ B ∈ E, ν.accWeight acc B / ν.pathWeight B ≤
      ν.accWeight acc (B \ part B) / ν.pathWeight (B \ part B)) :
    ∑ B ∈ E, ν.accWeight acc B ≤
      ((1 / 2) ^ k * (613 / 1000000)) ^ J.card * ∑ x ∈ acc, ν.out x := by
  obtain ⟨hρ, h1⟩ := div_one_sub_le hε
  have hρ0 : 0 ≤ ε / (1 - ε) := div_nonneg h0.le (sub_pos.mpr h1).le
  refine (sum_accWeight_le_errBound hpath h0 hε acc S untrunc loc hS0 𝒦 hc hcount (k + 5) J E part
    hpart hiso).trans (mul_le_mul_of_nonneg_right ?_
      (sum_nonneg fun x _ => ν.isProbDist_out.nonneg x))
  rw [← prod_const]
  exact prod_le_prod₀ (fun i _ => (errBound_add_five_le hρ0 hρ k _).1)
    fun i _ => (errBound_add_five_le hρ0 hρ k _).2

end PostSelC4
