/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.NonMarkovian
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Ancilla factories and Markovian noise

Two short topics of Gottesman's Chapter 16 ("Other things you should know about fault
tolerance", only titled in the 2026 draft).

**Ancilla factories (Section 16.1).** A factory prepares an ancilla, verifies it, and either
rejects it or delivers it. An attempt (`AncillaFactory.IsFactory`) rejects with probability at
most `1 - a` and delivers a bad ancilla with probability at most `ε` times its acceptance
probability (the output error rate of a verified ancilla is `ε`). With `r` independent attempts
(the product measure `AncillaFactory.runWeight`, which factorizes over the attempts,
`AncillaFactory.sum_runWeight_forall`), repeat-until-success
* fails with probability at most `(1 - a) ^ r` (`AncillaFactory.prob_not_succeeds_le`,
  `AncillaFactory.prob_succeeds_ge`), at most `δ` for `r ≥ log (1 / δ) / a`
  (`AncillaFactory.prob_not_succeeds_le_of_le`);
* uses `∑_{j < r} ∏_{i < j} P(reject i) ≤ 1 / a` attempts on average
  (`AncillaFactory.expected_attemptsUsed`, `AncillaFactory.expected_attemptsUsed_le`);
* delivers a bad ancilla with probability at most `ε` (`AncillaFactory.prob_deliversBad_le`,
  `AncillaFactory.prob_deliversBad_le'`): post-selection does not amplify the output error.

To supply one ancilla per time step, `m` copies work in parallel; a step *starves* when none of
them delivers. The probability that one of `T` steps starves is at most `T (1 - a) ^ m`
(`AncillaFactory.prob_exists_starves_le`), at most `δ` for `m ≥ log (T / δ) / a`
(`AncillaFactory.prob_exists_starves_le_of_le`). A buffer of capacity `C` stays bounded
(`AncillaFactory.buffer_le`) and every step at which some copy delivers is supplied
(`AncillaFactory.supplied_of_pos`); a factory of latency `L` restarted at every step has
`min (t + 1) L` runs in flight (`AncillaFactory.card_inFlight`), so the pipelined supply costs `L`
copies per stream.

**Markovian noise (Section 16.3).** For local Markovian noise each location `l` performs a noisy
operation `U l + D l` deviating from the ideal one by `D l`, in any normed algebra (operators, or
superoperators with a norm in which the operations are contractions). The fault-path expansion
`MarkovianNoise.markovWeight` (deviation `D` on the fault path, ideal `U` elsewhere) sums to the
noisy evolution (`MarkovianNoise.sum_markovWeight`), and its superset sums are bounded:
the weights are locally bounded in the sense of `IsLocallyBounded` (Section 15.2 of the library)
with rate `‖D l‖` (`MarkovianNoise.isLocallyBounded_markovWeight`). Stochastic noise of rate `p`
has `‖D‖ ≤ 2 p` (`MarkovianNoise.norm_stochastic_deviation_le`). So the threshold theorem for
locally bounded weights covers local stochastic noise, coherent local noise and general local
Markovian noise with one definition.

Sources: E. Knill, *Quantum computing with realistically noisy devices*, Nature 434, 39 (2005)
and *Scalable quantum computing in the presence of large detected-error rates*, Phys. Rev. A
71, 042322 (2005) (ancilla factories); A. M. Steane, *Overhead and noise threshold of
fault-tolerant quantum error correction*, Phys. Rev. A 68, 042322 (2003); D. Aharonov, A. Kitaev
and J. Preskill, *Fault-tolerant quantum computation with long-range correlated noise*, Phys.
Rev. Lett. 96, 050504 (2006); B. M. Terhal and G. Burkard, Phys. Rev. A 71, 012336 (2005);
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Sections 16.1
and 16.3 (titled only) and Section 15.2.

## Main definitions

* `AncillaFactory.runWeight`, `AncillaFactory.IsFactory`, `AncillaFactory.attemptsUsed`,
  `AncillaFactory.Succeeds`, `AncillaFactory.DeliversBad`.
* `AncillaFactory.Starves`, `AncillaFactory.deliveryWeight`, `AncillaFactory.buffer`.
* `MarkovianNoise.markovWeight`.

## Not formalized

Concentration bounds for the buffer occupancy (beyond the union bound), the specific factories of
Steane and Knill (see `FTQCLean.FT.Threshold.SteaneFactory*` and
`FTQCLean.Codes.Quantum.MagicFactories` for concrete ones), and the fault-tolerance definitions
for non-Markovian noise beyond Section 15.8 of the library.
-/

open Finset

namespace AncillaFactory

/-! ## Independent attempts -/

section Attempts

variable {Ω : Type*} [Fintype Ω] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The probability of the run `ω` of independent attempts indexed by `κ`, the attempt `i` having
outcome `ω i` with probability `p i (ω i)`. -/
def runWeight (p : κ → Ω → ℝ) (ω : κ → Ω) : ℝ := ∏ i, p i (ω i)

omit [Fintype Ω] [DecidableEq κ] in
theorem runWeight_nonneg {p : κ → Ω → ℝ} (hp : ∀ i o, 0 ≤ p i o) (ω : κ → Ω) :
    0 ≤ runWeight p ω :=
  prod_nonneg fun i _ => hp i (ω i)

/-- **Independent events factorize**: the probability that the outcome of every attempt `i`
satisfies `E i` is the product of the probabilities. -/
theorem sum_runWeight_forall (p : κ → Ω → ℝ) (E : κ → Ω → Prop)
    [∀ i, DecidablePred (E i)] :
    ∑ ω with ∀ i, E i (ω i), runWeight p ω = ∏ i, ∑ o with E i o, p i o := by
  rw [sum_filter]
  simp_rw [sum_filter]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun ω _ => ?_
  rw [runWeight]
  split_ifs with h
  · exact prod_congr rfl fun i _ => (ite_eq_left (h i)).symm
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

/-- The factorization for an event given by any predicate equivalent to a conjunction over the
attempts. -/
theorem sum_runWeight_of_iff (p : κ → Ω → ℝ) (E : κ → Ω → Prop) [∀ i, DecidablePred (E i)]
    (P : (κ → Ω) → Prop) [DecidablePred P] (hP : ∀ ω, P ω ↔ ∀ i, E i (ω i)) :
    ∑ ω with P ω, runWeight p ω = ∏ i, ∑ o with E i o, p i o := by
  rw [← sum_runWeight_forall p E]
  exact sum_congr (filter_congr fun ω _ => hP ω) fun _ _ => rfl

/-- The weights of the runs sum to `1`. -/
theorem sum_runWeight {p : κ → Ω → ℝ} (hp1 : ∀ i, ∑ o, p i o = 1) :
    ∑ ω, runWeight p ω = 1 := by
  unfold runWeight
  rw [← Fintype.prod_sum]
  simp [hp1]

end Attempts

/-! ## Repeat until success -/

section RepeatUntilSuccess

variable {r : ℕ}

/-- The outcome of one attempt of a factory: `none` when the verification rejects, `some true`
for an accepted good ancilla, `some false` for an accepted bad ancilla. -/
abbrev Outcome := Option Bool

/-- The number of attempts made by the repeat-until-success protocol: attempt `j` is made
when all the earlier attempts were rejected. -/
def attemptsUsed (ω : Fin r → Outcome) : ℕ :=
  (univ.filter fun j : Fin r => ∀ i < j, ω i = none).card

/-- The protocol delivers an ancilla: some attempt is accepted. -/
def Succeeds (ω : Fin r → Outcome) : Prop := ∃ i, ω i ≠ none

/-- The protocol delivers a bad ancilla: the first accepted attempt produced a bad one. -/
def DeliversBad (ω : Fin r → Outcome) : Prop :=
  ∃ j, (∀ i < j, ω i = none) ∧ ω j = some false

instance (ω : Fin r → Outcome) : Decidable (Succeeds ω) := by
  unfold Succeeds; infer_instance

instance (ω : Fin r → Outcome) : Decidable (DeliversBad ω) := by
  unfold DeliversBad; infer_instance

/-- A factory attempt: rejection with probability at most `1 - a`, and among the accepted
outputs a bad one with probability at most `ε` times the acceptance probability. -/
structure IsFactory (q : Outcome → ℝ) (a ε : ℝ) : Prop where
  nonneg : ∀ o, 0 ≤ q o
  sum_eq_one : ∑ o, q o = 1
  reject_le : q none ≤ 1 - a
  bad_le : q (some false) ≤ ε * (q (some true) + q (some false))

variable {p : Fin r → Outcome → ℝ} {a ε : ℝ}

/-- **All attempts fail with probability at most `(1 - a) ^ r`.** -/
theorem prob_not_succeeds_le (hp : ∀ i, IsFactory (p i) a ε) :
    ∑ ω with ¬ Succeeds ω, runWeight p ω ≤ (1 - a) ^ r := by
  rw [sum_runWeight_of_iff p (fun _ o => o = none) _ fun ω => by simp [Succeeds]]
  calc ∏ i : Fin r, ∑ o with o = none, p i o = ∏ i : Fin r, p i none := by
        refine prod_congr rfl fun i _ => ?_
        rw [sum_filter, Fintype.sum_eq_single none (fun o ho => by rw [ite_eq_right ho])]
        simp
    _ ≤ ∏ _i : Fin r, (1 - a) :=
        Finset.prod_le_prod₀ (fun i _ => (hp i).nonneg none) fun i _ => (hp i).reject_le
    _ = (1 - a) ^ r := by simp

/-- **Repeat until success**: with `r` independent attempts, each accepted with probability at
least `a`, the factory delivers an ancilla with probability at least `1 - (1 - a) ^ r`. -/
theorem prob_succeeds_ge (hp : ∀ i, IsFactory (p i) a ε) :
    1 - (1 - a) ^ r ≤ ∑ ω with Succeeds ω, runWeight p ω := by
  have htot := sum_runWeight (p := p) fun i => (hp i).sum_eq_one
  rw [← sum_filter_add_sum_filter_not univ Succeeds] at htot
  linarith [prob_not_succeeds_le hp]

/-- The probability that all the attempts before `j` are rejected. -/
theorem prob_rejected_before (hp1 : ∀ i, ∑ o, p i o = 1) (j : Fin r) :
    ∑ ω with ∀ i < j, ω i = none, runWeight p ω = ∏ i with i < j, p i none := by
  rw [sum_runWeight_of_iff p (fun i o => i < j → o = none) _ fun ω => Iff.rfl, prod_filter]
  refine prod_congr rfl fun i _ => ?_
  by_cases hij : i < j
  · simp only [hij, true_imp_iff, ite_true]
    rw [sum_filter, Fintype.sum_eq_single none (fun o ho => by rw [ite_eq_right ho])]
    simp
  · simp [hij, hp1 i]

/-- **The expected number of attempts** of the repeat-until-success protocol is
`∑_{j < r} ∏_{i < j} P(attempt i rejected)`. -/
theorem expected_attemptsUsed (hp1 : ∀ i, ∑ o, p i o = 1) :
    ∑ ω, runWeight p ω * attemptsUsed ω = ∑ j : Fin r, ∏ i with i < j, p i none := by
  have hcount : ∀ ω : Fin r → Outcome, (attemptsUsed ω : ℝ) =
      ∑ j : Fin r, if ∀ i < j, ω i = none then (1 : ℝ) else 0 := by
    intro ω
    rw [attemptsUsed, card_filter]
    push_cast
    rfl
  simp only [hcount, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter, prob_rejected_before hp1 j]

/-- **The expected number of attempts is at most `1 / a`**: a factory accepting with probability
at least `a > 0` is used `1 / a` times on average to deliver one ancilla. -/
theorem expected_attemptsUsed_le (hp : ∀ i, IsFactory (p i) a ε) (ha : 0 < a) :
    ∑ ω, runWeight p ω * attemptsUsed ω ≤ 1 / a := by
  rw [expected_attemptsUsed fun i => (hp i).sum_eq_one]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp only [univ_eq_empty, sum_empty]
    positivity
  have ha1 : a ≤ 1 := by
    have h0 := (hp ⟨0, hr⟩).nonneg none
    have := (hp ⟨0, hr⟩).reject_le
    linarith
  have hterm : ∀ j : Fin r, ∏ i with i < j, p i none ≤ (1 - a) ^ (j : ℕ) := by
    intro j
    have hcard : (univ.filter fun i : Fin r => i < j) = Iio j := by ext; simp
    calc ∏ i with i < j, p i none ≤ ∏ _i ∈ univ.filter fun i : Fin r => i < j, (1 - a) :=
          Finset.prod_le_prod₀ (fun i _ => (hp i).nonneg none) fun i _ => (hp i).reject_le
      _ = (1 - a) ^ (j : ℕ) := by rw [prod_const, hcard, Fin.card_Iio]
  calc ∑ j : Fin r, ∏ i with i < j, p i none ≤ ∑ j : Fin r, (1 - a) ^ (j : ℕ) :=
        sum_le_sum fun j _ => hterm j
    _ = ∑ k ∈ range r, (1 - a) ^ k := Fin.sum_univ_eq_sum_range (fun k => (1 - a) ^ k) r
    _ = (1 - (1 - a) ^ r) / a := by
        rw [geom_sum_eq (by linarith), show (1 - a) - 1 = -a by ring, div_neg, ← neg_div,
          neg_sub]
    _ ≤ 1 / a := by
        gcongr
        have : 0 ≤ (1 - a) ^ r := pow_nonneg (by linarith) r
        linarith

/-- The first accepted attempt is unique: the indicator of "the first accepted attempt is `j`
with outcome `o`" summed over `j` is the indicator of delivering `o`. -/
theorem deliversBad_iff_unique (ω : Fin r → Outcome) :
    (if DeliversBad ω then (1 : ℝ) else 0) =
      ∑ j, if (∀ i < j, ω i = none) ∧ ω j = some false then 1 else 0 := by
  by_cases h : DeliversBad ω
  · obtain ⟨j, hj, hjb⟩ := h
    rw [ite_eq_left ⟨j, hj, hjb⟩, sum_eq_single j]
    · rw [ite_eq_left ⟨hj, hjb⟩]
    · intro k _ hkj
      rw [ite_eq_right]
      rintro ⟨hk, hkb⟩
      rcases lt_or_gt_of_ne hkj with hlt | hlt
      · rw [hj k hlt] at hkb; exact Option.some_ne_none _ hkb.symm
      · rw [hk j hlt] at hjb; exact Option.some_ne_none _ hjb.symm
    · intro hj'; exact absurd (mem_univ j) hj'
  · rw [ite_eq_right h]
    refine (sum_eq_zero fun j _ => ?_).symm
    rw [ite_eq_right]
    exact fun hj => h ⟨j, hj.1, hj.2⟩

/-- **The delivered ancilla is bad with probability at most `ε`.** If, at every attempt, a bad
ancilla is accepted with probability at most `ε` times the acceptance probability (the output
error of a verified ancilla is at most `ε`), then the ancilla delivered by the repeat-until-success
protocol is bad with probability at most `ε` times the probability of success, hence at most
`ε`. -/
theorem prob_deliversBad_le (hp : ∀ i, IsFactory (p i) a ε) :
    ∑ ω with DeliversBad ω, runWeight p ω ≤ ε * ∑ ω with Succeeds ω, runWeight p ω := by
  have hp1 : ∀ i, ∑ o, p i o = 1 := fun i => (hp i).sum_eq_one
  -- the probability that the first acceptance is at `j` with outcome `o`
  have hfirst : ∀ (j : Fin r) (o : Bool),
      ∑ ω with (∀ i < j, ω i = none) ∧ ω j = some o, runWeight p ω =
        (∏ i with i < j, p i none) * p j (some o) := by
    intro j o
    have h := sum_runWeight_of_iff p (fun i x => (i < j → x = none) ∧ (i = j → x = some o))
      (fun ω => (∀ i < j, ω i = none) ∧ ω j = some o) fun ω => by
        constructor
        · rintro ⟨h1, h2⟩ i; exact ⟨h1 i, fun hij => hij ▸ h2⟩
        · intro hω; exact ⟨fun i hi => (hω i).1 hi, (hω j).2 rfl⟩
    have hg : ∀ i, (∑ x with (i < j → x = none) ∧ (i = j → x = some o), p i x) =
        if i < j then p i none else if i = j then p i (some o) else 1 := by
      intro i
      by_cases hi : i < j
      · rw [ite_eq_left hi, sum_filter, Fintype.sum_eq_single none]
        · simp [hi, ne_of_lt hi]
        · intro x hx; rw [ite_eq_right]; exact fun h => hx (h.1 hi)
      · rw [ite_eq_right hi]
        by_cases hij : i = j
        · subst hij
          rw [ite_eq_left rfl, sum_filter, Fintype.sum_eq_single (some o)]
          · simp
          · intro x hx; rw [ite_eq_right]; exact fun h => hx (h.2 rfl)
        · rw [ite_eq_right hij]
          simp [hi, hij, hp1 i]
    rw [h, prod_congr rfl fun i _ => hg i, prod_ite]
    congr 1
    rw [prod_eq_single j]
    · simp
    · intro i _ hij; rw [ite_eq_right hij]
    · intro hj; simp at hj
  -- the probability of success, decomposed by the first acceptance
  have hsucc : ∑ ω with Succeeds ω, runWeight p ω =
      ∑ j, (∏ i with i < j, p i none) * (p j (some true) + p j (some false)) := by
    have hind : ∀ ω : Fin r → Outcome, (if Succeeds ω then (1 : ℝ) else 0) =
        ∑ j, ∑ o : Bool, if (∀ i < j, ω i = none) ∧ ω j = some o then 1 else 0 := by
      intro ω
      by_cases h : Succeeds ω
      · obtain ⟨j, hj, hmin⟩ : ∃ j, ω j ≠ none ∧ ∀ i < j, ω i = none := by
          classical
          let s := univ.filter fun i => ω i ≠ none
          have hs : s.Nonempty := by
            obtain ⟨i, hi⟩ := h; exact ⟨i, by simp [s, hi]⟩
          refine ⟨s.min' hs, (mem_filter.1 (s.min'_mem hs)).2, fun i hi => ?_⟩
          by_contra hne
          exact absurd (s.min'_le i (by simp [s, hne])) (not_le.2 hi)
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hj
        rw [ite_eq_left h, sum_eq_single j, sum_eq_single b]
        · rw [ite_eq_left ⟨hmin, hb⟩]
        · intro o _ hob; rw [ite_eq_right]; intro h'
          rw [hb] at h'; exact hob (Option.some_injective _ h'.2).symm
        · intro h'; exact absurd (mem_univ b) h'
        · intro k _ hkj
          refine sum_eq_zero fun o _ => ?_
          rw [ite_eq_right]
          rintro ⟨hk, hko⟩
          rcases lt_or_gt_of_ne hkj with hlt | hlt
          · rw [hmin k hlt] at hko; exact Option.some_ne_none _ hko.symm
          · exact hj (hk j hlt)
        · intro h'; exact absurd (mem_univ j) h'
      · rw [ite_eq_right h]
        simp only [Succeeds, not_exists, not_not] at h
        refine (sum_eq_zero fun j _ => sum_eq_zero fun o _ => ?_).symm
        rw [ite_eq_right]
        exact fun h' => Option.some_ne_none _ (h'.2.symm.trans (h j))
    calc ∑ ω with Succeeds ω, runWeight p ω
        = ∑ ω, runWeight p ω * (if Succeeds ω then 1 else 0) := by
          rw [sum_filter]; simp
      _ = ∑ j, ∑ o : Bool, ∑ ω with (∀ i < j, ω i = none) ∧ ω j = some o, runWeight p ω := by
          simp only [hind, mul_sum, sum_filter, mul_ite, mul_one, mul_zero]
          rw [sum_comm]
          refine sum_congr rfl fun j _ => ?_
          rw [sum_comm]
      _ = ∑ j, (∏ i with i < j, p i none) * (p j (some true) + p j (some false)) := by
          refine sum_congr rfl fun j _ => ?_
          rw [Fintype.sum_bool, hfirst, hfirst, mul_add]
  have hbad : ∑ ω with DeliversBad ω, runWeight p ω =
      ∑ j, (∏ i with i < j, p i none) * p j (some false) := by
    calc ∑ ω with DeliversBad ω, runWeight p ω
        = ∑ ω, runWeight p ω * (if DeliversBad ω then 1 else 0) := by
          rw [sum_filter]; simp
      _ = ∑ j, ∑ ω with (∀ i < j, ω i = none) ∧ ω j = some false, runWeight p ω := by
          simp only [deliversBad_iff_unique, mul_sum, sum_filter, mul_ite, mul_one, mul_zero]
          rw [sum_comm]
      _ = _ := sum_congr rfl fun j _ => hfirst j false
  rw [hbad, hsucc, mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hprod : 0 ≤ ∏ i with i < j, p i none := prod_nonneg fun i _ => (hp i).nonneg none
  calc (∏ i with i < j, p i none) * p j (some false)
      ≤ (∏ i with i < j, p i none) * (ε * (p j (some true) + p j (some false))) :=
        mul_le_mul_of_nonneg_left (hp j).bad_le hprod
    _ = ε * ((∏ i with i < j, p i none) * (p j (some true) + p j (some false))) := by ring

/-- The delivered ancilla is bad with probability at most `ε`. -/
theorem prob_deliversBad_le' (hp : ∀ i, IsFactory (p i) a ε) (hε : 0 ≤ ε) :
    ∑ ω with DeliversBad ω, runWeight p ω ≤ ε := by
  refine (prob_deliversBad_le hp).trans ?_
  have h1 : ∑ ω with Succeeds ω, runWeight p ω ≤ 1 := by
    rw [← sum_runWeight (p := p) fun i => (hp i).sum_eq_one]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun ω _ _ => runWeight_nonneg (fun i => (hp i).nonneg) ω
  calc ε * ∑ ω with Succeeds ω, runWeight p ω ≤ ε * 1 := mul_le_mul_of_nonneg_left h1 hε
    _ = ε := mul_one ε

/-- **How many attempts.** If `r ≥ log (1 / δ) / a`, the protocol fails with probability at most
`δ`. -/
theorem prob_not_succeeds_le_of_le (hp : ∀ i, IsFactory (p i) a ε) (ha1 : a ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hr : Real.log (1 / δ) ≤ a * r) :
    ∑ ω with ¬ Succeeds ω, runWeight p ω ≤ δ := by
  refine (prob_not_succeeds_le hp).trans ?_
  calc (1 - a) ^ r ≤ Real.exp (-a) ^ r :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-a)]) r
    _ = Real.exp (-(a * r)) := by rw [← Real.exp_natCast_mul]; ring_nf
    _ ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.2 (by linarith)
    _ = δ := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]

end RepeatUntilSuccess

/-! ## Supplying one ancilla per time step -/

section Supply

variable {T m : ℕ}

/-- `m` copies of a factory work in parallel at each of `T` time steps; `ω (t, k)` records
whether copy `k` delivers an accepted ancilla at step `t`. The step `t` *starves* when no copy
delivers. -/
def Starves (ω : Fin T × Fin m → Bool) (t : Fin T) : Prop := ∀ k, ω (t, k) = false

instance (ω : Fin T × Fin m → Bool) (t : Fin T) : Decidable (Starves ω t) := by
  unfold Starves; infer_instance

/-- The probability of the delivery pattern `ω` when copy `k` at step `t` delivers with
probability `a t k`, independently. -/
def deliveryWeight (a : Fin T × Fin m → ℝ) (ω : Fin T × Fin m → Bool) : ℝ :=
  runWeight (fun x b => if b then a x else 1 - a x) ω

theorem deliveryWeight_nonneg {a : Fin T × Fin m → ℝ} (ha0 : ∀ x, 0 ≤ a x)
    (ha1 : ∀ x, a x ≤ 1) (ω : Fin T × Fin m → Bool) : 0 ≤ deliveryWeight a ω :=
  runWeight_nonneg (fun x b => by split_ifs <;> linarith [ha0 x, ha1 x]) ω

/-- The probability that the step `t` starves is `∏ k, (1 - a (t, k))`. -/
theorem prob_starves (a : Fin T × Fin m → ℝ) (t : Fin T) :
    ∑ ω with Starves ω t, deliveryWeight a ω = ∏ k, (1 - a (t, k)) := by
  unfold deliveryWeight
  rw [sum_runWeight_of_iff _ (fun x o => x.1 = t → o = false) _ fun ω => by
    unfold Starves
    constructor
    · rintro h ⟨t', k⟩ rfl
      exact h k
    · intro h k
      exact h (t, k) rfl]
  have hx : ∀ x : Fin T × Fin m, (∑ o with x.1 = t → o = false,
      (if o then a x else 1 - a x)) = if x.1 = t then 1 - a x else 1 := by
    intro x
    by_cases h : x.1 = t
    · rw [ite_eq_left h, sum_filter, Fintype.sum_bool]; simp [h]
    · rw [ite_eq_right h, sum_filter, Fintype.sum_bool]; simp [h]
  rw [prod_congr rfl fun x _ => hx x, Fintype.prod_prod_type, prod_eq_single t]
  · simp
  · intro t' _ ht'; simp [ht']
  · intro h; exact absurd (mem_univ t) h

/-- **Union bound for a supply of ancillas.** If every copy delivers with probability at least
`a`, independently, the probability that some step among `T` starves is at most
`T (1 - a) ^ m`. -/
theorem prob_exists_starves_le {a : Fin T × Fin m → ℝ} {a₀ : ℝ} (ha0 : ∀ x, 0 ≤ a x)
    (ha1 : ∀ x, a x ≤ 1) (ha : ∀ x, a₀ ≤ a x) :
    ∑ ω with ∃ t, Starves ω t, deliveryWeight a ω ≤ T * (1 - a₀) ^ m := by
  have hle : ∀ ω : Fin T × Fin m → Bool, (if ∃ t, Starves ω t then deliveryWeight a ω else 0) ≤
      ∑ t, if Starves ω t then deliveryWeight a ω else 0 := by
    intro ω
    by_cases h : ∃ t, Starves ω t
    · obtain ⟨t, ht⟩ := h
      rw [ite_eq_left ⟨t, ht⟩]
      calc deliveryWeight a ω = if Starves ω t then deliveryWeight a ω else 0 := by
            rw [ite_eq_left ht]
        _ ≤ ∑ t, if Starves ω t then deliveryWeight a ω else 0 :=
          single_le_sum (f := fun t => if Starves ω t then deliveryWeight a ω else 0)
            (fun t _ => by split_ifs; exacts [deliveryWeight_nonneg ha0 ha1 ω, le_rfl])
            (mem_univ t)
    · rw [ite_eq_right h]
      exact sum_nonneg fun t _ => by split_ifs; exacts [deliveryWeight_nonneg ha0 ha1 ω, le_rfl]
  calc ∑ ω with ∃ t, Starves ω t, deliveryWeight a ω
      ≤ ∑ ω, ∑ t, if Starves ω t then deliveryWeight a ω else 0 := by
        rw [sum_filter]; exact sum_le_sum fun ω _ => hle ω
    _ = ∑ t, ∑ ω with Starves ω t, deliveryWeight a ω := by
        rw [sum_comm]; simp only [sum_filter]
    _ = ∑ t : Fin T, ∏ k, (1 - a (t, k)) := sum_congr rfl fun t _ => prob_starves a t
    _ ≤ ∑ _t : Fin T, (1 - a₀) ^ m := by
        refine sum_le_sum fun t _ => ?_
        calc ∏ k, (1 - a (t, k)) ≤ ∏ _k : Fin m, (1 - a₀) :=
              Finset.prod_le_prod₀ (fun k _ => by linarith [ha1 (t, k)])
                fun k _ => by linarith [ha (t, k)]
          _ = (1 - a₀) ^ m := by simp
    _ = T * (1 - a₀) ^ m := by simp

/-- **How many factories.** With `m ≥ log (T / δ) / a₀` copies working in parallel, no step
among `T` starves, except with probability at most `δ`: a supply of one ancilla per time step
costs `O (log (T / δ) / a₀)` factories, each used `O (1)` times. -/
theorem prob_exists_starves_le_of_le {a : Fin T × Fin m → ℝ} {a₀ : ℝ} (ha0 : ∀ x, 0 ≤ a x)
    (ha1 : ∀ x, a x ≤ 1) (ha : ∀ x, a₀ ≤ a x) (ha₀ : a₀ ≤ 1) (hT : 0 < T) {δ : ℝ} (hδ : 0 < δ)
    (hm : Real.log (T / δ) ≤ a₀ * m) :
    ∑ ω with ∃ t, Starves ω t, deliveryWeight a ω ≤ δ := by
  refine (prob_exists_starves_le ha0 ha1 ha).trans ?_
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hpow : (1 - a₀) ^ m ≤ Real.exp (-(a₀ * m)) := by
    calc (1 - a₀) ^ m ≤ Real.exp (-a₀) ^ m :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-a₀)]) m
      _ = Real.exp (-(a₀ * m)) := by rw [← Real.exp_natCast_mul]; ring_nf
  calc (T : ℝ) * (1 - a₀) ^ m ≤ T * Real.exp (-(a₀ * m)) := by gcongr
    _ ≤ T * Real.exp (-Real.log (T / δ)) := by gcongr
    _ = δ := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]
        field_simp

/-- **A bounded buffer.** Ancillas produced at a step are stored in a buffer of capacity `C`
(the excess is discarded) and one ancilla is consumed per step. Starting from `b₀`, the buffer
after step `t` with production `N t` is `min C (b + N t) - 1`, or empty if the step starves. -/
def bufferStep (C : ℕ) (b n : ℕ) : ℕ := min C (b + n) - 1

/-- The buffer contents along a production sequence. -/
def buffer (C b₀ : ℕ) (N : ℕ → ℕ) : ℕ → ℕ
  | 0 => b₀
  | t + 1 => bufferStep C (buffer C b₀ N t) (N t)

/-- The buffer never holds more than `C` ancillas after the first step. -/
theorem buffer_le (C b₀ : ℕ) (N : ℕ → ℕ) (t : ℕ) : buffer C b₀ N (t + 1) ≤ C := by
  simp only [buffer, bufferStep]
  omega

/-- A step is supplied (does not starve) when the buffer or the production is nonempty; in
particular every step at which some factory delivers is supplied, whatever the buffer. -/
theorem supplied_of_pos {C : ℕ} (hC : 0 < C) {b n : ℕ} (hn : 0 < n) : 0 < min C (b + n) := by
  omega

/-- **Pipelining.** A factory with latency `L` (a run started at step `s` occupies the steps
`s, …, s + L - 1`), started anew at every step, has exactly `min (t + 1) L` runs in flight at step
`t`, and from step `L - 1` on exactly `L`: one run completes at every step, and the space
overhead of a pipelined supply is `L` copies of the factory per stream. -/
theorem card_inFlight (L t : ℕ) :
    ((range (t + 1)).filter fun s => t < s + L).card = min (t + 1) L := by
  have h : ((range (t + 1)).filter fun s => t < s + L) =
      Finset.Ico (t + 1 - min (t + 1) L) (t + 1) := by
    ext s
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [h, Nat.card_Ico]
  omega

end Supply

end AncillaFactory

/-! ## Markovian noise as a special case of locally bounded noise (Section 16.3) -/

namespace MarkovianNoise

open FaultPathExpansion

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {Loc : Type*} [Fintype Loc]
  [DecidableEq Loc]

/-- The fault-path expansion of local Markovian noise: each location `l` performs the noisy
operation `U l + D l`, where `U l` is the ideal operation and `D l` the deviation; the fault path
`Φ` contributes the evolution `M` with `D` on the locations of `Φ` and `U` elsewhere. -/
def markovWeight (M : MultilinearMap (RingHom.id ℂ) (fun _ : Loc => A) A) (U D : Loc → A)
    (Φ : Finset Loc) : A :=
  M (Φ.piecewise D U)

/-- The fault paths sum to the noisy evolution. -/
theorem sum_markovWeight (M : MultilinearMap (RingHom.id ℂ) (fun _ : Loc => A) A) (U D : Loc → A) :
    ∑ Φ, markovWeight M U D Φ = M (D + U) := by
  have h := sum_piecewise_subset_disjoint M D U (P := ∅) (Q := ∅) (disjoint_empty_left _)
  simp only [empty_subset, disjoint_empty_right, and_self, filter_true, notMem_empty,
    ite_false] at h
  rw [show (D + U) = fun j => D j + U j from rfl, ← h]
  rfl

/-- The superset sums of the Markovian fault-path expansion: `D` on `S`, the noisy operation
`U + D` elsewhere. -/
theorem sum_superset_markovWeight (M : MultilinearMap (RingHom.id ℂ) (fun _ : Loc => A) A)
    (U D : Loc → A)
    (S : Finset Loc) :
    ∑ Φ with S ⊆ Φ, markovWeight M U D Φ = M fun j => if j ∈ S then D j else D j + U j := by
  have h := sum_piecewise_subset_disjoint M D U (P := S) (Q := ∅) (disjoint_empty_right _)
  simp only [disjoint_empty_right, and_true, notMem_empty, ite_false] at h
  exact h

/-- **Local Markovian noise is locally bounded** (Aharonov, Kitaev and Preskill 2006; Gottesman,
Section 16.3). If the evolution `M` is contractive in each location (for instance the ordered
product of the location operations in a normed algebra, `norm_mkPiAlgebraFin_le`) and every noisy
location operation `U l + D l` is a contraction, the fault-path weights are locally bounded, in
the sense of `IsLocallyBounded`, with rate `‖D l‖` at the location `l`: the threshold theorem for
locally bounded weights applies to arbitrary local Markovian noise, coherent or stochastic. -/
theorem isLocallyBounded_markovWeight (M : MultilinearMap (RingHom.id ℂ) (fun _ : Loc => A) A)
    (hM : ∀ y, ‖M y‖ ≤ ∏ j, ‖y j‖) (U D : Loc → A) (hN : ∀ l, ‖D l + U l‖ ≤ 1) :
    IsLocallyBounded (markovWeight M U D) fun l => ‖D l‖ := by
  intro S
  rw [sum_superset_markovWeight]
  refine (hM _).trans ?_
  calc ∏ j, ‖if j ∈ S then D j else D j + U j‖ ≤ ∏ j, (if j ∈ S then ‖D j‖ else 1) := by
        refine prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
        split_ifs
        · exact le_rfl
        · exact hN j
    _ = ∏ j ∈ S, ‖D j‖ := by rw [prod_ite_mem, univ_inter]

/-- The ordered product of `n` factors in a normed algebra is contractive in each factor. -/
theorem norm_mkPiAlgebraFin_le [NormOneClass A] {n : ℕ} (y : Fin n → A) :
    ‖MultilinearMap.mkPiAlgebraFin ℂ n A y‖ ≤ ∏ j, ‖y j‖ := by
  rw [MultilinearMap.mkPiAlgebraFin_apply]
  refine (List.norm_prod_le _).trans (le_of_eq ?_)
  rw [List.map_ofFn, List.prod_ofFn]
  rfl

/-- **Stochastic Markovian noise.** A location that performs its ideal operation `U` with
probability `1 - p` and a faulty contraction `F` with probability `p` deviates from the ideal by
at most `2 p`: local stochastic noise of rate `p` is locally bounded with rate `2 p`. -/
theorem norm_stochastic_deviation_le {U F : A} (hU : ‖U‖ ≤ 1) (hF : ‖F‖ ≤ 1) {p : ℝ}
    (hp : 0 ≤ p) : ‖((1 - p : ℝ) : ℂ) • U + (p : ℂ) • F - U‖ ≤ 2 * p := by
  have : ((1 - p : ℝ) : ℂ) • U + (p : ℂ) • F - U = (p : ℂ) • (F - U) := by
    rw [smul_sub]
    push_cast
    rw [sub_smul, one_smul]
    abel
  rw [this, norm_smul, Complex.norm_real, Real.norm_of_nonneg hp]
  calc p * ‖F - U‖ ≤ p * (‖F‖ + ‖U‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) hp
    _ ≤ p * (1 + 1) := by gcongr
    _ = 2 * p := by ring

end MarkovianNoise
