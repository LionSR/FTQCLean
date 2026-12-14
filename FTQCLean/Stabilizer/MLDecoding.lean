/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Decoding
import FTQCLean.Stabilizer.CSS
import FTQCLean.Stabilizer.Frame
import FTQCLean.Stabilizer.Hilbert.Sectors
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Maximum-likelihood decoding of stabilizer codes; CSS decoding from classical decoders

A Pauli channel on `n` qubits applies the Pauli operator `P` with probability `p_P`; phases do not
matter, so the channel is a function on the symplectic space `P̂_n = Symp ι F2`. A decoder assigns
to each syndrome `s` a correction `Q_s`; the decoding of the error `P` succeeds when `P` and the
correction `Q_s` of its syndrome lie in the same coset of the stabilizer `Ŝ`, since only then the
error followed by the correction acts trivially on the code. Gottesman's Proposition 3.13
computes the probabilities

* `p_s = ∑_{P̂ ∈ C_s} p_P` of the syndrome `s` (eq. (3.22)), where `C_s` is the coset of `N̂(S)`
  of syndrome `s`;
* `p_{s,OK} = ∑_{P̂ ∈ Q̂_s Ŝ} p_P` of the syndrome `s` together with successful decoding
  (eq. (3.23));
* `p_OK = ∑_s p_{s,OK}` of successful decoding (eq. (3.24)).

Since `p_OK` is a sum of independent contributions of the syndromes, it is maximized by choosing,
for each syndrome, the most likely coset of `Ŝ` inside `C_s`: this is the maximum-likelihood
(degenerate) decoder. It is at least as good as every other decoder, in particular as the
minimum-weight decoder of `StabCode.Frame.IsMinWeight`, which in turn corrects every error of
weight at most `t` for a code of distance `2 t + 1`. Since `C_s` is the union of `|N̂ / Ŝ| = 4 ^ k`
cosets of `Ŝ`, the most likely of them carries at least the fraction `4 ^ (-k)` of `p_s`.

The first part of the file works in an arbitrary finite abelian group `V` with subgroups
`S ≤ N` and a syndrome map `σ` whose fibres are the cosets of `N`; the second part specializes to
stabilizer codes, with `V = Symp ι F2`, `S = Ŝ`, `N = N̂(S)`, and to the correction tables of
`StabCode.Frame`.

The last part treats the error correction of a CSS code with check matrices `HX`, `HZ` by two
classical decoders (Section 5.1.4): the bit-flip syndrome of the CSS code is the syndrome
`HZ *ᵥ e` of the classical code `ker HZ` for the bit flips `e`, and the phase-flip syndrome is
the syndrome `HX *ᵥ f` of `ker HX` for the phase flips `f`. A recovery `X^{δX} Z^{δZ}` built from
classical decoders `δX`, `δZ` undoes the error up to the stabilizer whenever each classical
decoder recovers its part of the error up to `C_X`, respectively `C_Z`; with minimum-weight
decoders and classical distances at least `2 t + 1`, it corrects `t` bit flips together with
`t` phase flips.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 3.4.3, Proposition 3.13 and the discussion following it (maximum-likelihood decoding;
the comparison with minimum-weight decoding), and Section 5.1.4 (error correction for a CSS
code).

## Main definitions

* `CosetDecoding.synProb`, `CosetDecoding.cosetProb`, `CosetDecoding.synSuccProb`,
  `CosetDecoding.succProb`: the probabilities `p_s`, `p(v + S)`, `p_{s,OK}` and `p_OK`.
* `CosetDecoding.IsMaxLikelihood`: the decoder picks, for every syndrome, a most likely coset.
* `CosetDecoding.IsMinWeightDecoder`: the decoder picks, for every syndrome, a correction of
  least weight.
* `StabCode.sympSyndrome`, `StabCode.Frame.sympDecoder`, `StabCode.Frame.succProb`: the
  syndrome of a class, the decoder of a frame and its probability of success.
* `CSSCode.classicalRecovery δX δZ s`: the recovery `X^{δX} Z^{δZ}` assembled from two classical
  decoders (Section 5.1.4).

## Main statements

* `CosetDecoding.synSuccProb_eq_cosetProb`: eq. (3.23).
* `CosetDecoding.succProb_eq_sum_synSuccProb`: eq. (3.24).
* `CosetDecoding.sum_synProb`: the syndrome probabilities (3.22) add up to the total mass.
* `CosetDecoding.succProb_sub_succProb`: changing the decoder at one syndrome changes `p_OK` only
  through `p_{s,OK}`.
* `CosetDecoding.exists_isMaxLikelihood`, `CosetDecoding.succProb_le_of_isMaxLikelihood`: the
  maximum-likelihood decoder exists and maximizes `p_OK`.
* `CosetDecoding.sum_le_succProb_of_isMinWeightDecoder`: bounded-distance decoding.
* `CosetDecoding.sum_mul_card_le_of_isMaxLikelihood`: `p_OK ≥ |S| / |N|` times the total mass.
* `StabCode.succProb_frame_le_of_isMaxLikelihood`: maximum-likelihood decoding is at least as
  good as the decoding table of any frame, in particular the minimum-weight one.
* `StabCode.Frame.sum_le_succProb`: a least-weight table of a distance-`2 t + 1` code succeeds
  with probability at least that of the errors of weight at most `t`.
* `StabCode.sum_le_four_pow_mul_succProb`: `p_OK ≥ 4 ^ (-k)` for the maximum-likelihood decoder.
* `StabCode.Frame.logicalAction_toSymp_eq_zero_iff`: decoding succeeds exactly when error and
  correction lie in the same coset of `Ŝ`.
* `CSSCode.classicalRecovery_syndrome`: the two classical syndromes inside the CSS syndrome.
* `CSSCode.toSymp_inv_classicalRecovery_mul_mem_hat`,
  `CSSCode.exists_classicalRecovery_mulVec_eq_smul`: correctness of the recovery whenever each
  classical decoder succeeds (Section 5.1.4).
* `CSSCode.toSymp_classicalRecovery_eq`, `CSSCode.toSymp_classicalRecovery_minWeightDecoder`:
  exact recovery from classical syndrome decoders; `t` bit flips and `t` phase flips.
-/

open Finset

namespace CosetDecoding

variable {V Syn : Type*} [AddCommGroup V] [Fintype V]

/-! ### Probabilities of syndromes and of successful decoding -/

open Classical in
/-- The probability `p_s` of observing the syndrome `s`: the total probability of the errors
with that syndrome (Gottesman, Proposition 3.13 (a), eq. (3.22)). -/
noncomputable def synProb (σ : V → Syn) (p : V → ℝ) (s : Syn) : ℝ :=
  ∑ e, if σ e = s then p e else 0

open Classical in
/-- The probability of the coset `v + S`: the total probability of the errors `e` with
`e - v ∈ S`. -/
noncomputable def cosetProb (S : AddSubgroup V) (p : V → ℝ) (v : V) : ℝ :=
  ∑ e, if e - v ∈ S then p e else 0

open Classical in
/-- The probability `p_{s,OK}` that the syndrome is `s` and that the correction `Q s` lies in the
coset of the actual error (Gottesman, Proposition 3.13 (b)). -/
noncomputable def synSuccProb (S : AddSubgroup V) (σ : V → Syn) (p : V → ℝ) (Q : Syn → V)
    (s : Syn) : ℝ :=
  ∑ e, if σ e = s ∧ e - Q s ∈ S then p e else 0

open Classical in
/-- The probability `p_OK` that decoding with the table `Q` succeeds: the error `e` and the
correction `Q (σ e)` of its syndrome lie in the same coset of `S`
(Gottesman, Proposition 3.13 (c)). -/
noncomputable def succProb (S : AddSubgroup V) (σ : V → Syn) (p : V → ℝ) (Q : Syn → V) : ℝ :=
  ∑ e, if e - Q (σ e) ∈ S then p e else 0

variable {S N : AddSubgroup V} {σ : V → Syn} {p : V → ℝ}

theorem cosetProb_nonneg (hp : ∀ e, 0 ≤ p e) (v : V) : 0 ≤ cosetProb S p v := by
  classical
  unfold cosetProb
  exact sum_nonneg fun e _ => by split_ifs <;> simp [hp e]

omit [AddCommGroup V] in
theorem synProb_nonneg (hp : ∀ e, 0 ≤ p e) (s : Syn) : 0 ≤ synProb σ p s := by
  classical
  unfold synProb
  exact sum_nonneg fun e _ => by split_ifs <;> simp [hp e]

theorem synSuccProb_nonneg (hp : ∀ e, 0 ≤ p e) (Q : Syn → V) (s : Syn) :
    0 ≤ synSuccProb S σ p Q s := by
  classical
  unfold synSuccProb
  exact sum_nonneg fun e _ => by split_ifs <;> simp [hp e]

theorem succProb_nonneg (hp : ∀ e, 0 ≤ p e) (Q : Syn → V) : 0 ≤ succProb S σ p Q := by
  classical
  unfold succProb
  exact sum_nonneg fun e _ => by split_ifs <;> simp [hp e]

/-- The probability of successful decoding is at most the total mass of the channel. -/
theorem succProb_le_sum (hp : ∀ e, 0 ≤ p e) (Q : Syn → V) : succProb S σ p Q ≤ ∑ e, p e := by
  classical
  unfold succProb
  exact sum_le_sum fun e _ => by split_ifs <;> simp [hp e]

/-- The probability of a coset depends only on the coset: it does not matter which element of
the coset `Q_s S` the decoder chooses (Gottesman, Section 3.4.3, after Proposition 3.13). -/
theorem cosetProb_congr {v w : V} (h : v - w ∈ S) : cosetProb S p v = cosetProb S p w := by
  classical
  unfold cosetProb
  refine sum_congr rfl fun e _ => ?_
  have hiff : e - v ∈ S ↔ e - w ∈ S := by
    constructor
    · intro he
      have : e - w = (e - v) + (v - w) := by abel
      rw [this]
      exact S.add_mem he h
    · intro he
      have : e - v = (e - w) - (v - w) := by abel
      rw [this]
      exact S.sub_mem he h
  simp only [hiff]

/-- The probability of a coset of `S` as a sum over `S`. -/
theorem cosetProb_eq_sum_subtype (v : V) [Fintype S] :
    cosetProb S p v = ∑ m : S, p (v + m) := by
  classical
  unfold cosetProb
  rw [← Equiv.sum_comp (Equiv.addLeft v)]
  simp only [Equiv.coe_addLeft, add_sub_cancel_left]
  rw [← sum_filter]
  refine sum_subtype _ (fun m => by simp) (fun m => p (v + m))

/-- The syndrome probability of `σ v` as a sum over `N`, when the fibres of `σ` are the cosets of
`N`. -/
theorem synProb_eq_sum_subtype (hσ : ∀ u v, σ u = σ v ↔ u - v ∈ N) (v : V) [Fintype N] :
    synProb σ p (σ v) = ∑ n : N, p (v + n) := by
  classical
  unfold synProb
  rw [← Equiv.sum_comp (Equiv.addLeft v)]
  simp only [Equiv.coe_addLeft, hσ, add_sub_cancel_left]
  rw [← sum_filter]
  refine sum_subtype _ (fun m => by simp) (fun m => p (v + m))

omit [AddCommGroup V] in
/-- The syndrome probabilities add up to the total mass of the channel
(Gottesman, Proposition 3.13 (a)). -/
theorem sum_synProb [Fintype Syn] : ∑ s, synProb σ p s = ∑ e, p e := by
  classical
  unfold synProb
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_ite_eq]
  simp

/-- When the correction `Q s` has the syndrome `s`, the probability `p_{s,OK}` is the probability
of the coset `Q s + S` (Gottesman, Proposition 3.13 (b), eq. (3.23)): an error in that coset has
the syndrome `s`, because `S ≤ N`. -/
theorem synSuccProb_eq_cosetProb (hσ : ∀ u v, σ u = σ v ↔ u - v ∈ N) (hSN : S ≤ N)
    {Q : Syn → V} {s : Syn} (hQ : σ (Q s) = s) :
    synSuccProb S σ p Q s = cosetProb S p (Q s) := by
  classical
  unfold synSuccProb cosetProb
  refine sum_congr rfl fun e _ => ?_
  have hiff : σ e = s ∧ e - Q s ∈ S ↔ e - Q s ∈ S := by
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rw [← hQ]
    exact (hσ _ _).2 (hSN h)
  simp only [hiff]

/-- A correction with the wrong syndrome never succeeds. -/
theorem synSuccProb_eq_zero (hσ : ∀ u v, σ u = σ v ↔ u - v ∈ N) (hSN : S ≤ N)
    {Q : Syn → V} {s : Syn} (hQ : σ (Q s) ≠ s) : synSuccProb S σ p Q s = 0 := by
  classical
  unfold synSuccProb
  refine sum_eq_zero fun e _ => ite_eq_right_iff.2 fun h => ?_
  obtain ⟨rfl, he⟩ := h
  exact absurd ((hσ _ _).2 (hSN he)).symm hQ

/-- The probability of a syndrome that never occurs is zero. -/
theorem synSuccProb_eq_zero_of_forall_ne {Q : Syn → V} {s : Syn} (hs : ∀ v, σ v ≠ s) :
    synSuccProb S σ p Q s = 0 := by
  classical
  unfold synSuccProb
  exact sum_eq_zero fun e _ => ite_eq_right_iff.2 fun h => absurd h.1 (hs e)

omit [AddCommGroup V] in
/-- The probability of a syndrome that never occurs is zero. -/
theorem synProb_eq_zero_of_forall_ne {s : Syn} (hs : ∀ v, σ v ≠ s) : synProb σ p s = 0 := by
  classical
  unfold synProb
  exact sum_eq_zero fun e _ => ite_eq_right_iff.2 fun h => absurd h (hs e)

/-- `p_{s,OK} ≤ p_s`. -/
theorem synSuccProb_le_synProb (hp : ∀ e, 0 ≤ p e) (Q : Syn → V) (s : Syn) :
    synSuccProb S σ p Q s ≤ synProb σ p s := by
  classical
  unfold synSuccProb synProb
  refine sum_le_sum fun e _ => ?_
  by_cases h1 : σ e = s
  · by_cases h2 : e - Q s ∈ S
    · simp [h1, h2]
    · simp [h1, h2, hp e]
  · simp [h1]

/-- The probability of successful decoding is the sum over the syndromes of the probabilities of
successful decoding with that syndrome (Gottesman, Proposition 3.13 (c), eq. (3.24)). -/
theorem succProb_eq_sum_synSuccProb [Fintype Syn] (Q : Syn → V) :
    succProb S σ p Q = ∑ s, synSuccProb S σ p Q s := by
  classical
  unfold succProb synSuccProb
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  have h : ∀ s, (if σ e = s ∧ e - Q s ∈ S then p e else 0) =
      if σ e = s then (if e - Q (σ e) ∈ S then p e else 0) else 0 := by
    intro s
    by_cases hs : σ e = s
    · subst hs; simp
    · simp [hs]
  simp only [h, sum_ite_eq, mem_univ, ite_true]

/-- There is no interaction between different syndromes: if two decoders agree away from the
syndrome `s`, their probabilities of success differ by the difference of their contributions
at `s` (Gottesman, Section 3.4.3, after Proposition 3.13). -/
theorem succProb_sub_succProb [Finite Syn] {Q Q' : Syn → V} {s : Syn}
    (h : ∀ s', s' ≠ s → Q' s' = Q s') :
    succProb S σ p Q' - succProb S σ p Q = synSuccProb S σ p Q' s - synSuccProb S σ p Q s := by
  have := Fintype.ofFinite Syn
  rw [succProb_eq_sum_synSuccProb, succProb_eq_sum_synSuccProb, ← sum_sub_distrib,
    sum_eq_single s]
  · intro s' _ hs'
    rw [sub_eq_zero]
    unfold synSuccProb
    rw [h s' hs']
  · intro hs
    exact absurd (mem_univ s) hs

/-! ### Maximum-likelihood decoding -/

/-- The decoder `Q` is a maximum-likelihood decoder: for each syndrome `s` that occurs, `Q s` has
syndrome `s` and its coset `Q s + S` is a most likely coset of `S` among those of syndrome `s`
(Gottesman, Section 3.4.3, after Proposition 3.13). -/
def IsMaxLikelihood (S : AddSubgroup V) (σ : V → Syn) (p : V → ℝ) (Q : Syn → V) : Prop :=
  ∀ v, σ (Q (σ v)) = σ v ∧ ∀ w, σ w = σ v → cosetProb S p w ≤ cosetProb S p (Q (σ v))

/-- A maximum-likelihood decoder exists. -/
theorem exists_isMaxLikelihood (S : AddSubgroup V) (σ : V → Syn) (p : V → ℝ) :
    ∃ Q : Syn → V, IsMaxLikelihood S σ p Q := by
  classical
  have key : ∀ s : Syn, ∃ q : V, (∃ v, σ v = s) →
      σ q = s ∧ ∀ w, σ w = s → cosetProb S p w ≤ cosetProb S p q := by
    intro s
    by_cases hs : ∃ v, σ v = s
    · obtain ⟨v, hv⟩ := hs
      obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image (univ.filter fun w => σ w = s)
        (cosetProb S p) ⟨v, by simp [hv]⟩
      refine ⟨q, fun _ => ⟨(mem_filter.1 hq).2, fun w hw => hmax w (by simp [hw])⟩⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose Q hQ using key
  exact ⟨Q, fun v => hQ (σ v) ⟨v, rfl⟩⟩

/-- The maximum-likelihood decoder maximizes the probability of successful decoding among all
decoders, in particular it is at least as good as every minimum-weight decoder (Gottesman,
Section 3.4.3, after Proposition 3.13). -/
theorem succProb_le_of_isMaxLikelihood [Finite Syn] (hσ : ∀ u v, σ u = σ v ↔ u - v ∈ N)
    (hSN : S ≤ N) (hp : ∀ e, 0 ≤ p e) {Q : Syn → V} (hQ : IsMaxLikelihood S σ p Q)
    (Q' : Syn → V) : succProb S σ p Q' ≤ succProb S σ p Q := by
  have := Fintype.ofFinite Syn
  rw [succProb_eq_sum_synSuccProb, succProb_eq_sum_synSuccProb]
  refine sum_le_sum fun s _ => ?_
  by_cases hs : ∃ v, σ v = s
  · obtain ⟨v, rfl⟩ := hs
    obtain ⟨hQs, hmax⟩ := hQ v
    rw [synSuccProb_eq_cosetProb hσ hSN hQs]
    by_cases hQ's : σ (Q' (σ v)) = σ v
    · rw [synSuccProb_eq_cosetProb hσ hSN hQ's]
      exact hmax _ hQ's
    · rw [synSuccProb_eq_zero hσ hSN hQ's]
      exact cosetProb_nonneg hp _
  · push Not at hs
    rw [synSuccProb_eq_zero_of_forall_ne hs, synSuccProb_eq_zero_of_forall_ne hs]

/-- Among maximum-likelihood decoders, the probability of successful decoding is the same. -/
theorem succProb_eq_of_isMaxLikelihood [Finite Syn] (hσ : ∀ u v, σ u = σ v ↔ u - v ∈ N)
    (hSN : S ≤ N) (hp : ∀ e, 0 ≤ p e) {Q Q' : Syn → V} (hQ : IsMaxLikelihood S σ p Q)
    (hQ' : IsMaxLikelihood S σ p Q') : succProb S σ p Q' = succProb S σ p Q :=
  le_antisymm (succProb_le_of_isMaxLikelihood hσ hSN hp hQ Q')
    (succProb_le_of_isMaxLikelihood hσ hSN hp hQ' Q)

/-- The most likely coset of syndrome `s` carries at least the fraction `|S| / |N|` of the
probability `p_s` of the syndrome: the coset of `N` of syndrome `s` is the union of `|N| / |S|`
cosets of `S`. -/
theorem synProb_mul_card_le_of_isMaxLikelihood (hσ : ∀ u v, σ u = σ v ↔ u - v ∈ N)
    (hSN : S ≤ N) (hp : ∀ e, 0 ≤ p e) {Q : Syn → V} (hQ : IsMaxLikelihood S σ p Q) (s : Syn) :
    synProb σ p s * Nat.card S ≤ Nat.card N * synSuccProb S σ p Q s := by
  classical
  by_cases hs : ∃ v, σ v = s
  · obtain ⟨v, rfl⟩ := hs
    obtain ⟨hQs, hmax⟩ := hQ v
    rw [synSuccProb_eq_cosetProb hσ hSN hQs, synProb_eq_sum_subtype hσ v,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    -- `∑_{n ∈ N} cosetProb (v + n) = |S| * ∑_{n ∈ N} p (v + n)`
    have hsum : ∑ n : N, cosetProb S p (v + n) = (Fintype.card S : ℝ) * ∑ n : N, p (v + n) := by
      simp only [cosetProb_eq_sum_subtype]
      rw [sum_comm]
      have hshift : ∀ m : S, ∑ n : N, p (v + n + m) = ∑ n : N, p (v + n) := by
        intro m
        let mN : N := ⟨m, hSN m.property⟩
        refine Fintype.sum_equiv (Equiv.addRight mN) _ _ fun n => ?_
        simp [mN, add_assoc]
      simp only [hshift, sum_const, card_univ, nsmul_eq_mul]
    have hle : ∑ n : N, cosetProb S p (v + n) ≤ ∑ _n : N, cosetProb S p (Q (σ v)) :=
      sum_le_sum fun n _ => hmax _ ((hσ _ _).2 (by simp))
    rw [sum_const, card_univ, nsmul_eq_mul, hsum] at hle
    linarith
  · push Not at hs
    rw [synProb_eq_zero_of_forall_ne hs, zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (synSuccProb_nonneg hp Q s)

/-- The maximum-likelihood decoder succeeds with probability at least `|S| / |N|` times the total
mass of the channel. For a stabilizer code this is `4 ^ (-k)`
(`StabCode.sum_le_four_pow_mul_succProb`). -/
theorem sum_mul_card_le_of_isMaxLikelihood [Finite Syn] (hσ : ∀ u v, σ u = σ v ↔ u - v ∈ N)
    (hSN : S ≤ N) (hp : ∀ e, 0 ≤ p e) {Q : Syn → V} (hQ : IsMaxLikelihood S σ p Q) :
    (∑ e, p e) * Nat.card S ≤ Nat.card N * succProb S σ p Q := by
  have := Fintype.ofFinite Syn
  rw [← sum_synProb (σ := σ), succProb_eq_sum_synSuccProb, sum_mul, mul_sum]
  exact sum_le_sum fun s _ => synProb_mul_card_le_of_isMaxLikelihood hσ hSN hp hQ s

/-! ### Minimum-weight decoding -/

/-- The decoder `Q` is a minimum-weight decoder for the weight function `wt`: for each error `e`,
the correction of its syndrome has that syndrome and weight at most that of `e`. -/
def IsMinWeightDecoder (σ : V → Syn) (wt : V → ℕ) (Q : Syn → V) : Prop :=
  ∀ e, σ (Q (σ e)) = σ e ∧ wt (Q (σ e)) ≤ wt e

/-- Bounded-distance decoding: if the elements of `N` of weight at most `2 t` lie in `S` and the
weight is subadditive, a minimum-weight decoder succeeds on every error of weight at most `t`, so
its probability of success is at least the probability of those errors. -/
theorem sum_le_succProb_of_isMinWeightDecoder (hσ : ∀ u v, σ u = σ v ↔ u - v ∈ N)
    (hp : ∀ e, 0 ≤ p e) {wt : V → ℕ} (hwt : ∀ u v, wt (u - v) ≤ wt u + wt v) {t : ℕ}
    (hd : ∀ v ∈ N, wt v < 2 * t + 1 → v ∈ S) {Q : Syn → V} (hQ : IsMinWeightDecoder σ wt Q) :
    (∑ e with wt e ≤ t, p e) ≤ succProb S σ p Q := by
  classical
  rw [sum_filter]
  unfold succProb
  refine sum_le_sum fun e _ => ?_
  by_cases he : wt e ≤ t
  · have hN : e - Q (σ e) ∈ N := (hσ _ _).1 (hQ e).1.symm
    have hw : wt (e - Q (σ e)) < 2 * t + 1 := by
      have h1 := hwt e (Q (σ e))
      have h2 := (hQ e).2
      omega
    simp [he, hd _ hN hw]
  · simp only [he, ite_false]
    split_ifs <;> simp [hp e]

omit [Fintype V] in
/-- A minimum-weight decoder exists for every weight function. -/
theorem exists_isMinWeightDecoder [Finite V] (σ : V → Syn) (wt : V → ℕ) :
    ∃ Q : Syn → V, IsMinWeightDecoder σ wt Q := by
  classical
  have := Fintype.ofFinite V
  have key : ∀ s : Syn, ∃ q : V, (∃ v, σ v = s) → σ q = s ∧ ∀ w, σ w = s → wt q ≤ wt w := by
    intro s
    by_cases hs : ∃ v, σ v = s
    · obtain ⟨v, hv⟩ := hs
      obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image (univ.filter fun w => σ w = s) wt
        ⟨v, by simp [hv]⟩
      exact ⟨q, fun _ => ⟨(mem_filter.1 hq).2, fun w hw => hmin w (by simp [hw])⟩⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose Q hQ using key
  exact ⟨Q, fun e => ⟨(hQ (σ e) ⟨e, rfl⟩).1, (hQ (σ e) ⟨e, rfl⟩).2 e rfl⟩⟩

end CosetDecoding

/-! ### Stabilizer codes -/

namespace StabCode

open Pauli CosetDecoding

variable {ι κ lam : Type*} [Fintype ι] {S : StabCode ι}

/-- The syndrome of a class `v` of the Pauli group without phases with respect to the family `M`:
the syndrome of any operator of class `v`. -/
def sympSyndrome (M : κ → Pauli ι) (v : Symp ι F2) : κ → F2 :=
  Pauli.syndrome M (GenPauli.ofSymp v)

theorem sympSyndrome_toSymp (M : κ → Pauli ι) (P : Pauli ι) :
    sympSyndrome M P.toSymp = Pauli.syndrome M P :=
  syndrome_congr M (GenPauli.toSymp_ofSymp _)

/-- For generators of `S`, two classes have the same syndrome exactly when they lie in the same
coset of `N̂(S)` (Gottesman, Proposition 3.8): the fibres of the syndrome are the cosets `C_s` of
Proposition 3.13. -/
theorem IsGeneratedBy.sympSyndrome_eq_iff {M : κ → Pauli ι} (hM : S.IsGeneratedBy M)
    (u v : Symp ι F2) :
    sympSyndrome M u = sympSyndrome M v ↔ u - v ∈ (Symp.dual S.hat).toAddSubgroup := by
  rw [sympSyndrome, sympSyndrome, hM.syndrome_eq_iff, mem_normalizer_iff_toSymp,
    GenPauli.toSymp_mul, GenPauli.toSymp_inv, GenPauli.toSymp_ofSymp, GenPauli.toSymp_ofSymp,
    neg_add_eq_sub, Submodule.mem_toAddSubgroup, ← neg_sub, Submodule.neg_mem_iff]

/-- The classes of the stabilizer lie in the classes of the normalizer. -/
theorem hat_toAddSubgroup_le (S : StabCode ι) :
    S.hat.toAddSubgroup ≤ (Symp.dual S.hat).toAddSubgroup :=
  fun _ hv => S.hat_le_dual hv

/-- The number of classes of the stabilizer is `2 ^ r`. -/
theorem natCard_hat (S : StabCode ι) : Nat.card S.hat.toAddSubgroup = 2 ^ S.rank := by
  change Nat.card S.hat = 2 ^ S.rank
  rw [Module.natCard_eq_pow_finrank (K := F2), Nat.card_zmod, rank]

/-- The number of classes of the normalizer is `2 ^ (n + k)` (Gottesman, Proposition 3.9). -/
theorem natCard_dual_hat (S : StabCode ι) :
    Nat.card (Symp.dual S.hat).toAddSubgroup = 2 ^ (Fintype.card ι + S.numLogical) := by
  change Nat.card (Symp.dual S.hat) = _
  rw [Module.natCard_eq_pow_finrank (K := F2), Nat.card_zmod, finrank_dual_hat]

/-- For a maximum-likelihood decoder of a stabilizer code with `k` encoded qubits, the
probability of successful decoding is at least `4 ^ (-k)` times the total mass of the channel:
the coset `C_s` of each syndrome is the union of `4 ^ k` cosets of `Ŝ`, and the decoder picks the
most likely one (Gottesman, Section 3.4.3). -/
theorem sum_le_four_pow_mul_succProb [DecidableEq ι] [Finite κ] {M : κ → Pauli ι}
    (hM : S.IsGeneratedBy M) {p : Symp ι F2 → ℝ} (hp : ∀ v, 0 ≤ p v) {Q : (κ → F2) → Symp ι F2}
    (hQ : IsMaxLikelihood S.hat.toAddSubgroup (sympSyndrome M) p Q) :
    ∑ v, p v ≤ 4 ^ S.numLogical * succProb S.hat.toAddSubgroup (sympSyndrome M) p Q := by
  have h := sum_mul_card_le_of_isMaxLikelihood (hM.sympSyndrome_eq_iff) S.hat_toAddSubgroup_le
    hp hQ
  rw [natCard_hat, natCard_dual_hat] at h
  have hn : Fintype.card ι + S.numLogical = S.rank + 2 * S.numLogical := by
    have := S.rank_add_numLogical
    omega
  rw [hn, pow_add, pow_mul] at h
  have hpos : (0 : ℝ) < 2 ^ S.rank := by positivity
  push_cast at h
  nlinarith

namespace Frame

variable [Fintype lam] (F : S.Frame lam κ)

/-- The correction table of a frame, as a decoder of classes: it assigns to the syndrome `s` the
class of `dec s` (Gottesman, Section 3.4.3). -/
def sympDecoder (s : κ → F2) : Symp ι F2 :=
  (F.dec s).toSymp

theorem sympSyndrome_sympDecoder (s : κ → F2) : sympSyndrome F.gen (F.sympDecoder s) = s := by
  rw [sympDecoder, sympSyndrome_toSymp, F.syndrome_dec]

/-- The correction table of a frame decodes the error `E` successfully, that is the error
followed by the correction performs the identity on the encoded qubits up to a phase, exactly
when `E` and the correction lie in the same coset of `Ŝ` (Gottesman, Section 3.4.3, before
Proposition 3.13). -/
theorem logicalAction_toSymp_eq_zero_iff [DecidableEq lam] (E : Pauli ι) :
    (F.logicalAction E 0).toSymp = 0 ↔ E.toSymp - (F.dec (F.syndrome E)).toSymp ∈ S.hat := by
  have hval : (F.transition E 0 : Pauli ι) = (F.dec (F.syndrome E))⁻¹ * E := by
    simp [transition, F.dec_zero]
  have hS := toSymp_mem_hat (F.toHom_logicalHom_inv_mul_mem (F.transition E 0))
  rw [GenPauli.toSymp_mul, GenPauli.toSymp_inv, hval, GenPauli.toSymp_mul,
    GenPauli.toSymp_inv] at hS
  rw [logicalAction, ← F.toSymp_toHom_mem_hat_iff]
  set a := (F.toHom (F.logicalHom (F.transition E 0))).toSymp
  set d := (F.dec (F.syndrome E)).toSymp
  constructor
  · intro ha
    have : E.toSymp - d = a + (-a + (-d + E.toSymp)) := by abel
    rw [this]
    exact add_mem ha hS
  · intro hE
    have : a = (E.toSymp - d) - (-a + (-d + E.toSymp)) := by abel
    rw [this]
    exact sub_mem hE hS

/-- The probability that the correction table of the frame decodes successfully, the `p_OK` of
Gottesman's Proposition 3.13 for the decoder `Q_s = dec s`. -/
noncomputable def succProb [DecidableEq ι] (p : Symp ι F2 → ℝ) : ℝ :=
  CosetDecoding.succProb S.hat.toAddSubgroup (sympSyndrome F.gen) p F.sympDecoder

open Classical in
/-- The probability of successful decoding of a frame is the probability of the errors after
which the correction performs the identity on the encoded qubits up to a phase. -/
theorem succProb_eq_sum_logicalAction [DecidableEq ι] [DecidableEq lam] (p : Symp ι F2 → ℝ) :
    F.succProb p =
      ∑ v, if (F.logicalAction (GenPauli.ofSymp v) 0).toSymp = 0 then p v else 0 := by
  unfold succProb CosetDecoding.succProb
  refine sum_congr rfl fun v _ => ?_
  have h := F.logicalAction_toSymp_eq_zero_iff (GenPauli.ofSymp v)
  rw [GenPauli.toSymp_ofSymp] at h
  simp only [Submodule.mem_toAddSubgroup, sympDecoder, sympSyndrome, Frame.syndrome, h]

/-- A table of least weight of a code of distance at least `2 t + 1` decodes every error of
weight at most `t`, so it succeeds with at least the probability of those errors
(Gottesman, Section 3.4.3, with Theorem 3.5). -/
theorem sum_le_succProb [DecidableEq ι] (h : F.IsMinWeight) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) {p : Symp ι F2 → ℝ} (hp : ∀ v, 0 ≤ p v) :
    (∑ v with Symp.weight v ≤ t, p v) ≤ F.succProb p := by
  classical
  rw [succProb_eq_sum_logicalAction, sum_filter]
  refine sum_le_sum fun v _ => ?_
  by_cases hv : Symp.weight v ≤ t
  · have hw : (GenPauli.ofSymp v : Pauli ι).weight ≤ t := by
      rwa [GenPauli.weight_def, GenPauli.toSymp_ofSymp]
    simp [hv, F.logicalAction_toSymp_eq_zero h hd hw]
  · simp only [hv, ite_false]
    split_ifs <;> simp [hp v]

end Frame

/-- Maximum-likelihood decoding is at least as good as decoding with the correction table of any
frame with the same generators, in particular with a table of least weight
(Gottesman, Section 3.4.3: "the maximum likelihood decoder should be contrasted with the decoder
that optimizes the distance"). -/
theorem succProb_frame_le_of_isMaxLikelihood [DecidableEq ι] [Finite κ] [Fintype lam]
    (F : S.Frame lam κ) {p : Symp ι F2 → ℝ} (hp : ∀ v, 0 ≤ p v) {Q : (κ → F2) → Symp ι F2}
    (hQ : IsMaxLikelihood S.hat.toAddSubgroup (sympSyndrome F.gen) p Q) :
    F.succProb p ≤ succProb S.hat.toAddSubgroup (sympSyndrome F.gen) p Q :=
  succProb_le_of_isMaxLikelihood (F.isBasis.isGeneratedBy.sympSyndrome_eq_iff)
    S.hat_toAddSubgroup_le hp hQ _

/-- The maximum-likelihood decoder of a code of distance at least `2 t + 1` succeeds with at least
the probability of the errors of weight at most `t`. -/
theorem sum_le_succProb_of_isMaxLikelihood [DecidableEq ι] [Finite κ] {M : κ → Pauli ι}
    (hM : S.IsBasis M) {t : ℕ} (hd : S.DistGE (2 * t + 1)) {p : Symp ι F2 → ℝ}
    (hp : ∀ v, 0 ≤ p v) {Q : (κ → F2) → Symp ι F2}
    (hQ : IsMaxLikelihood S.hat.toAddSubgroup (sympSyndrome M) p Q) :
    (∑ v with Symp.weight v ≤ t, p v) ≤ succProb S.hat.toAddSubgroup (sympSyndrome M) p Q := by
  classical
  obtain ⟨F, -, hgen, hmin⟩ := exists_frame hM (Classical.choice S.exists_logicalFrame)
  subst hgen
  exact (F.sum_le_succProb hmin hd hp).trans (succProb_frame_le_of_isMaxLikelihood F hp hQ)

end StabCode

/-! ### Recovery for a CSS code from two classical decoders -/

namespace StabCode

open Pauli Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : StabCode ι}

/-- An operator which is an element of the stabilizer up to a phase acts on the code space as a
phase (Gottesman, Section 3.4.2). -/
theorem exists_mulVec_eq_smul_of_toSymp_mem_hat {P : Pauli ι} (h : P.toSymp ∈ S.hat) :
    ∃ a : ZMod 4, ∀ ψ ∈ S.codeSpace, toMatrix P *ᵥ ψ = Complex.I ^ a.val • ψ := by
  obtain ⟨a, ha⟩ := toSymp_mem_hat_iff.1 h
  refine ⟨-a, fun ψ hψ => ?_⟩
  have hPa : P = scalar (-a) * (scalar a * P) := by
    rw [← mul_assoc, ← GenPauli.scalar_add, neg_add_cancel, GenPauli.scalar_zero, one_mul]
  rw [hPa, map_mul, toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec,
    hψ _ ha]

end StabCode

namespace CSSCode

open Pauli Matrix

variable {ι ρX ρZ : Type*} [Fintype ι]

/-- The recovery operation of a CSS code assembled from two classical syndrome decoders
(Gottesman, Section 5.1.4): from the measured syndrome `s` of the check operators
`checkGenerators HX HZ`, the decoder `δX` of the code `ker HZ` estimates the bit flips from the
`Z`-check bits `s (inr j)`, the decoder `δZ` of the code `ker HX` estimates the phase flips from
the `X`-check bits `s (inl i)`, and the recovery is `X^{δX} Z^{δZ}`. -/
def classicalRecovery (δX : (ρZ → F2) → ι → F2) (δZ : (ρX → F2) → ι → F2)
    (s : ρX ⊕ ρZ → F2) : Pauli ι :=
  ofX (δX fun j => s (Sum.inr j)) * ofZ (δZ fun i => s (Sum.inl i))

/-- The recovery computed from the syndrome of `E` applies `δX` to the classical syndrome
`HZ *ᵥ E.x` of the bit flips of `E` and `δZ` to the classical syndrome `HX *ᵥ E.z` of its phase
flips: the bit-flip syndrome of the CSS code is the syndrome of the classical code for the same
bit flips, and likewise for phase flips (Gottesman, Section 5.1.4). -/
theorem classicalRecovery_syndrome (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2)
    (δX : (ρZ → F2) → ι → F2) (δZ : (ρX → F2) → ι → F2) (E : Pauli ι) :
    classicalRecovery δX δZ (Pauli.syndrome (checkGenerators HX HZ) E) =
      ofX (δX (HZ *ᵥ E.x)) * ofZ (δZ (HX *ᵥ E.z)) := by
  rw [classicalRecovery, syndrome_checkGenerators]
  rfl

theorem toSymp_ofX_mul_ofZ (a b : ι → F2) :
    ((ofX a : Pauli ι) * ofZ b).toSymp = Symp.mk a b := by
  rw [GenPauli.toSymp_mul, GenPauli.toSymp_ofX, GenPauli.toSymp_ofZ, Symp.mk_add, add_zero,
    zero_add]

/-- **CSS error correction from two classical decoders** (Gottesman, Section 5.1.4). If the
classical decoder `δX` of the bit flips recovers the `X` part of the error `E` up to an element
of `C_X` and the decoder `δZ` of the phase flips recovers its `Z` part up to an element of
`C_Z`, then the recovery computed from the syndrome undoes `E` up to an element of the
stabilizer and a phase. Correction only up to the stabilizer is the degenerate form of
success. -/
theorem toSymp_inv_classicalRecovery_mul_mem_hat [Fintype ρX] [Fintype ρZ] {HX : Matrix ρX ι F2}
    {HZ : Matrix ρZ ι F2} (h : HX * HZᵀ = 0) {δX : (ρZ → F2) → ι → F2}
    {δZ : (ρX → F2) → ι → F2} {E : Pauli ι}
    (hX : δX (HZ *ᵥ E.x) - E.x ∈ LinearCode.ofGenerator HX)
    (hZ : δZ (HX *ᵥ E.z) - E.z ∈ LinearCode.ofGenerator HZ) :
    ((classicalRecovery δX δZ (Pauli.syndrome (checkGenerators HX HZ) E))⁻¹ * E).toSymp ∈
      (ofCheck HX HZ h).toStabCode.hat := by
  rw [classicalRecovery_syndrome, GenPauli.toSymp_mul, GenPauli.toSymp_inv, toSymp_ofX_mul_ofZ,
    mem_hat_toStabCode, ofCheck_C_X, ofCheck_C_Z, map_add, map_add, map_neg, map_neg,
    Symp.x_mk, Symp.z_mk, GenPauli.x_toSymp, GenPauli.z_toSymp, neg_add_eq_sub, neg_add_eq_sub]
  refine ⟨?_, ?_⟩
  · rw [← neg_sub]; exact neg_mem hX
  · rw [← neg_sub]; exact neg_mem hZ

/-- With classical decoders that return the error exactly (syndrome decoders for sets `𝓔X` and
`𝓔Z` of bit-flip and phase-flip patterns), the recovery equals the error up to a phase whenever
`E.x ∈ 𝓔X` and `E.z ∈ 𝓔Z`: the CSS code corrects `X` errors and `Z` errors independently
(Gottesman, Section 5.1.4). -/
theorem toSymp_classicalRecovery_eq {HX : Matrix ρX ι F2} {HZ : Matrix ρZ ι F2}
    {𝓔X 𝓔Z : Set (ι → F2)} {δX : (ρZ → F2) → ι → F2} {δZ : (ρX → F2) → ι → F2}
    (hδX : LinearCode.IsSyndromeDecoder HZ 𝓔X δX) (hδZ : LinearCode.IsSyndromeDecoder HX 𝓔Z δZ)
    {E : Pauli ι} (hEX : E.x ∈ 𝓔X) (hEZ : E.z ∈ 𝓔Z) :
    (classicalRecovery δX δZ (Pauli.syndrome (checkGenerators HX HZ) E)).toSymp = E.toSymp := by
  rw [classicalRecovery_syndrome, toSymp_ofX_mul_ofZ, hδX E.x hEX, hδZ E.z hEZ]
  rfl

/-- The recovery built from two classical decoders that recover the bit flips and the phase flips
of `E` up to `C_X` and `C_Z` restores every state of the code space up to a global phase
(Gottesman, Section 5.1.4). -/
theorem exists_classicalRecovery_mulVec_eq_smul [DecidableEq ι] [Fintype ρX] [Fintype ρZ]
    {HX : Matrix ρX ι F2}
    {HZ : Matrix ρZ ι F2} (h : HX * HZᵀ = 0) {δX : (ρZ → F2) → ι → F2}
    {δZ : (ρX → F2) → ι → F2} {E : Pauli ι}
    (hX : δX (HZ *ᵥ E.x) - E.x ∈ LinearCode.ofGenerator HX)
    (hZ : δZ (HX *ᵥ E.z) - E.z ∈ LinearCode.ofGenerator HZ) :
    ∃ a : ZMod 4, ∀ ψ ∈ (ofCheck HX HZ h).toStabCode.codeSpace,
      toMatrix (classicalRecovery δX δZ (Pauli.syndrome (checkGenerators HX HZ) E))⁻¹ *ᵥ
        (toMatrix E *ᵥ ψ) = Complex.I ^ a.val • ψ := by
  obtain ⟨a, ha⟩ := StabCode.exists_mulVec_eq_smul_of_toSymp_mem_hat
    (toSymp_inv_classicalRecovery_mul_mem_hat h hX hZ)
  exact ⟨a, fun ψ hψ => by rw [Matrix.mulVec_mulVec, ← map_mul, ha ψ hψ]⟩

private theorem hammingNorm_x_le_weight' (P : Pauli ι) : hammingNorm P.x ≤ P.weight := by
  refine Finset.card_le_card fun i hi => ?_
  rw [Finset.mem_filter] at hi
  exact GenPauli.mem_support.2 (Or.inl hi.2)

private theorem hammingNorm_z_le_weight' (P : Pauli ι) : hammingNorm P.z ≤ P.weight := by
  refine Finset.card_le_card fun i hi => ?_
  rw [Finset.mem_filter] at hi
  exact GenPauli.mem_support.2 (Or.inr hi.2)

/-- **CSS codes correct `t` bit flips and `t` phase flips with classical minimum-weight
decoding** (Gottesman, Section 5.1.4 with Theorem 5.1). If the classical codes `ker HZ` and
`ker HX` both have distance at least `2 t + 1`, the recovery built from their minimum-weight
decoders equals, up to a phase, every error with at most `t` bit flips and at most `t` phase
flips; in particular every error of weight at most `t`. -/
theorem toSymp_classicalRecovery_minWeightDecoder {HX : Matrix ρX ι F2} {HZ : Matrix ρZ ι F2}
    {t : ℕ}
    (hdX : ((2 * t + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (LinearCode.ofCheck HZ : Set (ι → F2)))
    (hdZ : ((2 * t + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (LinearCode.ofCheck HX : Set (ι → F2)))
    {E : Pauli ι} (hE : hammingNorm E.x ≤ t ∧ hammingNorm E.z ≤ t) :
    (classicalRecovery (LinearCode.minWeightDecoder HZ) (LinearCode.minWeightDecoder HX)
      (Pauli.syndrome (checkGenerators HX HZ) E)).toSymp = E.toSymp :=
  toSymp_classicalRecovery_eq (LinearCode.isSyndromeDecoder_minWeightDecoder HZ hdX)
    (LinearCode.isSyndromeDecoder_minWeightDecoder HX hdZ) hE.1 hE.2

/-- The minimum-weight recovery of `toSymp_classicalRecovery_minWeightDecoder` corrects every
error of weight at most `t`. -/
theorem toSymp_classicalRecovery_minWeightDecoder_of_weight_le {HX : Matrix ρX ι F2}
    {HZ : Matrix ρZ ι F2} {t : ℕ}
    (hdX : ((2 * t + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (LinearCode.ofCheck HZ : Set (ι → F2)))
    (hdZ : ((2 * t + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (LinearCode.ofCheck HX : Set (ι → F2)))
    {E : Pauli ι} (hE : E.weight ≤ t) :
    (classicalRecovery (LinearCode.minWeightDecoder HZ) (LinearCode.minWeightDecoder HX)
      (Pauli.syndrome (checkGenerators HX HZ) E)).toSymp = E.toSymp :=
  toSymp_classicalRecovery_minWeightDecoder hdX hdZ
    ⟨(hammingNorm_x_le_weight' E).trans hE, (hammingNorm_z_le_weight' E).trans hE⟩

end CSSCode
