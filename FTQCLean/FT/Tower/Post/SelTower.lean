/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Post.Threshold

/-!
# Level reduction with postselected preparations at every level

## Design

**The level `k` model with selection.** Fix gadgets for a code correcting `t` errors whose
preparations (and the verified ancillas inside error correction) are made by `m + 1` ordered
attempts with an acceptance rule, and a circuit `C₀`. Write `Cₖ` for the ordinary circuit
`compile^[k] C₀`. The level `k` model with selection has a set of locations `Xₖ` and a projection
`πₖ : Xₖ → Loc Cₖ`, defined by recursion on `k`: `X₀ = Loc C₀`, `π₀ = id`, and `Xₖ₊₁` consists,
for every `x ∈ Xₖ`, of the locations of the rectangle of `πₖ x` in `Cₖ₊₁` together with `m` spare
attempts at each of its selected slots; a location of `Xₖ₊₁` projects to the location of `Cₖ₊₁`
it is a copy of. So the spare attempts of level `k` are compiled at level `k + 1`, with their own
spare attempts. A realization is a Pauli fault `F` on `Xₖ`; its outcome distribution is that of
`Cₖ` with the effective fault `Tₖ F`, defined from the top level down: at a site of level `j` the
used attempt is the first one whose record, decoded through the levels below `j`, is accepted,
the last one if none is (Gottesman, Section 14.5.2; Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §7, "a verified ancilla is always available"). The model with selection at
the outermost level only, `Gadgets.selModelE C m sel acc ecAcc` of
`FTQCLean.FT.Tower.Post.SelectEC`, is the case `k = 1` over an ordinary circuit `C`.

**Acceptance at all levels.** The run accepts when every site of every level has an accepted used
attempt. In the conditional form of Aliferis–Gottesman–Preskill (§8.3) the outcome distribution
is conditioned on that event. Conditioning in stages, first on the acceptance at the sites of one
level and then on that of the next, is conditioning on the conjunction (Bayes' rule;
`condAccept_condAccept`).

**The composition theorem.** The intended generic statement is: for a postselected certificate
for `t` errors with `t ≤ m` (`Gadgets.CertificatePE t`), every `k`, and `0 ≤ q`,
`LevelReduces I Mₖ₊₁ Mₖ q (C((m + 1) A, t + 1) q ^ (t + 1))`, where `Mₖ` is the level `k`
model and `A` is the bound on extended rectangles. With it, the abstract tower theorem
(`tvDist_le_thresholdRate_pow`, Gottesman eqs. (14.55)–(14.57)) gives the accuracy
`|C₀| q₀ (p / q₀) ^ ((t + 1) ^ k)` of the level `k` for `p ≤ q₀ = c ^ (-1 / t)`.

**The one-level theorem does not iterate as a black box.** The simulation of
`CertificatePE.levelReduces_selModelE` produces a fault `F₀` of the ordinary circuit `C`. To be
a realization of the level `k` model over `C`, a preparation at which `F₀` is rejected must come
from rejected faults on all `m + 1` attempts of that site, since a fault-free attempt is
accepted. The smallest case: one preparation location, `m + 1 = 3` attempts, and noise whose
simulating fault is rejected at that location with probability `q'`. The three attempt
locations then fail together with probability `q'`, while local stochastic noise of rate `r`
allows at most `r ^ 3`; so `r ≥ q' ^ (1 / 3)`, and one level maps `q` to a rate of order `q`,
not `q ^ (t + 1)`. The reduction `Mₖ₊₁ → Mₖ` must therefore assign to every attempt of level `k`
the fault simulated from the rectangles of that attempt alone, including the discarded attempts,
which are not part of `Cₖ₊₁`, and must show that the acceptance of the decoded record of a good
attempt is the acceptance of its simulated fault. Both are statements about compiled attempts in
isolation; the frame theorem of the certificate interface (`Gadgets.hframe_of_isFTPostE`) is a
statement about the whole compiled circuit `G.compile C`. For the attempts of preparations both
are proved in `FTQCLean.FT.Tower.Post.AttemptFrame` (`Gadgets.CertificatePE.frame_attempt`,
`Gadgets.CertificatePE.accRec_decode_attempt`); the level `k` model and its one-level reductions
are the open part.

**Nondeterministic acceptance.** For Pauli faults and verification detectors that are parities
of the record vanishing on the ideal records, acceptance is a function of the fault. For general
fault operations it is random given the fault path, and Aliferis–Gottesman–Preskill (§8.3) bound
the conditional probability of a fault path by Bayes' rule,
`P(S ⊆ Φ | accept) ≤ P(S ⊆ Φ) / P(accept)`, with `P(accept) ≥ 1 − C ε`. In the hidden-variable
form of adversarial noise this is a reweighting: a realization accepts with probability
`a(i) ∈ [0, 1]`, and conditioning multiplies the weight of the hidden value `i` by
`a(i) / P(accept) ≤ 1 / P(accept)`. The result is again adversarial local stochastic noise, with
the rates divided by `P(accept)` (`AdvNoise.cond`). If faults outside a set `S` of locations
never cause rejection, `P(accept) ≥ 1 − ∑_{l ∈ S} rate l`
(`one_sub_sum_rate_le_acceptMass`), so the conditioned rate is at most `q / (1 − |S| q)`
(`levelReduces_cond`). For the whole circuit `S` contains every location that can cause a
rejection, and `|S|` grows with the level: for independent noise with a rejection probability
of at least `ρ q` per site, `P(accept) ≤ (1 − ρ q) ^ #sites`, which tends to `0`. So conditioning
on acceptance everywhere gives no threshold, and acceptance must enter per site, by repeat until
success with a bounded number of attempts, as in `Gadgets.selModelE`.

## What is proved here

Conditioning of a noisy circuit with an acceptance flag, generically for every noisy circuit and
every adversarial local stochastic noise.

Source: Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7 and §8.3; Gottesman, *Surviving as
a Quantum Computer in a Classical World*, Section 14.5.2, eqs. (14.33) and (14.55)–(14.57).

## Main definitions

* `FTQCLean.Tower.Post.condModel`: a noisy circuit with an acceptance flag, conditioned on
  acceptance.
* `AdvNoise.cond`: adversarial noise conditioned on acceptance.
* `FTQCLean.Tower.Post.andFlag`: the conjunction of two acceptance flags.

## Main statements

* `AdvNoise.cond_out`, `AdvNoise.cond_rate`: the
  conditioned noise has the conditioned outcome distribution and the rates divided by the
  probability of acceptance.
* `AdvNoise.cond_pathWeight_le`: the weight of a fault path is multiplied by
  at most `1 / P(accept)`.
* `FTQCLean.Tower.Post.one_sub_sum_rate_le_acceptMass`: `P(accept) ≥ 1 − ∑_{l ∈ S} rate l`.
* `FTQCLean.Tower.Post.levelReduces_cond`: level reduction of flagged circuits followed by
  conditioning.
* `FTQCLean.Tower.Post.condAccept_condAccept`: conditioning in stages is conditioning on the
  conjunction.
-/

open Finset

namespace FTQCLean.Tower.Post

section Flag

variable {O : Type*} [Fintype O]

theorem acceptMass_nonneg {μ : O × Bool → ℝ} (hμ : IsProbDist μ) : 0 ≤ acceptMass μ :=
  sum_nonneg fun _ _ => hμ.nonneg _

theorem acceptMass_le_one {μ : O × Bool → ℝ} (hμ : IsProbDist μ) : acceptMass μ ≤ 1 := by
  have h := acceptMass_add_reject hμ
  have : 0 ≤ ∑ x, μ (x, false) := sum_nonneg fun _ _ => hμ.nonneg _
  linarith

/-- A distribution that never rejects accepts with probability one. -/
theorem acceptMass_eq_one {μ : O × Bool → ℝ} (hμ : IsProbDist μ) (h : ∀ x, μ (x, false) = 0) :
    acceptMass μ = 1 := by
  have := acceptMass_add_reject hμ
  simp only [h, sum_const_zero, add_zero] at this
  exact this

/-- The conditioned distribution is a probability distribution. -/
theorem isProbDist_condAccept {μ : O × Bool → ℝ} (hμ : IsProbDist μ) (hP : 0 < acceptMass μ) :
    IsProbDist (condAccept μ) where
  nonneg x := div_nonneg (hμ.nonneg _) hP.le
  sum_eq_one := by
    simp only [condAccept]
    rw [← sum_div]
    exact div_self hP.ne'

/-- An accepted outcome has at most the probability of acceptance. -/
theorem le_acceptMass {μ : O × Bool → ℝ} (hμ : IsProbDist μ) (x : O) : μ (x, true) ≤ acceptMass μ :=
  single_le_sum (f := fun y => μ (y, true)) (fun _ _ => hμ.nonneg _) (mem_univ x)

/-- **The conjunction of two acceptance flags**: the outcome `(x, b₁, b₂)` is sent to
`(x, b₁ ∧ b₂)`. -/
def andFlag (μ : (O × Bool) × Bool → ℝ) : O × Bool → ℝ
  | (x, true) => μ ((x, true), true)
  | (x, false) => μ ((x, true), false) + μ ((x, false), true) + μ ((x, false), false)

/-- **Conditioning in stages is conditioning on the conjunction** (Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §8.3, Bayes' rule): conditioning on the second flag and then on the first is
conditioning on both. -/
theorem condAccept_condAccept (μ : (O × Bool) × Bool → ℝ) (hμ : acceptMass μ ≠ 0) :
    condAccept (condAccept μ) = condAccept (andFlag μ) := by
  funext x
  have hμ' : ∑ y, μ (y, true) ≠ 0 := hμ
  simp only [condAccept, acceptMass, andFlag]
  rw [← sum_div, div_div_div_cancel_right₀ hμ']

end Flag

section Model

variable {Loc : Type*} {O : Type*} [Fintype O]

/-- **A noisy circuit with an acceptance flag, conditioned on acceptance** (Aliferis–Gottesman–
Preskill, quant-ph/0504218v3, §8.3): the outcome distribution of a realization that accepts with
positive probability is conditioned on acceptance; the ideal circuit always accepts. A
realization that never accepts is given the ideal distribution; it gets weight zero in
`AdvNoise.cond`. -/
noncomputable def condModel (N : NoisyCircuit Loc (O × Bool))
    (hN : ∀ x, N.ideal (x, false) = 0) : NoisyCircuit Loc O where
  Real := N.Real
  out r x := if 0 < acceptMass (N.out r) then condAccept (N.out r) x else N.ideal (x, true)
  ideal x := N.ideal (x, true)
  isProbDist_out r := by
    split_ifs with h
    · exact isProbDist_condAccept (N.isProbDist_out r) h
    · exact ⟨fun _ => N.isProbDist_ideal.nonneg _,
        acceptMass_eq_one N.isProbDist_ideal hN⟩
  isProbDist_ideal := ⟨fun _ => N.isProbDist_ideal.nonneg _,
    acceptMass_eq_one N.isProbDist_ideal hN⟩
  out_empty r := by
    funext x
    have h1 : acceptMass (N.out r) = 1 := by
      rw [N.out_empty r]
      exact acceptMass_eq_one N.isProbDist_ideal hN
    simp only [h1, zero_lt_one, ↓reduceIte, condAccept, div_one]
    rw [N.out_empty r]

end Model

end FTQCLean.Tower.Post

open FTQCLean.Tower.Post

section Noise

variable {Loc : Type*} [DecidableEq Loc] {O : Type*} [Fintype O] {I : Type*} [Fintype I]
  {N : NoisyCircuit Loc (O × Bool)}

namespace AdvNoise

/-- The probability of acceptance under the noise `ν` is the mixture of the probabilities of
acceptance of its realizations. -/
theorem acceptMass_out (ν : AdvNoise N I) :
    acceptMass ν.out = ∑ i, ν.w i * acceptMass (N.out (ν.real i)) := by
  simp only [acceptMass, AdvNoise.out, mul_sum]
  exact sum_comm

variable (hN : ∀ x, N.ideal (x, false) = 0)

/-- **Adversarial noise conditioned on acceptance** (Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §8.3, Bayes' rule): the weight of the hidden value `i` is multiplied by
`a(i) / P(accept)`, where `a(i)` is the probability of acceptance of its realization, and the
rates are divided by `P(accept)`. -/
noncomputable def cond (ν : AdvNoise N I) (hP : 0 < acceptMass ν.out) :
    AdvNoise (condModel N hN) I where
  w i := ν.w i * acceptMass (N.out (ν.real i)) / acceptMass ν.out
  w_nonneg i := div_nonneg (mul_nonneg (ν.w_nonneg i)
    (acceptMass_nonneg (N.isProbDist_out _))) hP.le
  w_sum := by
    rw [← sum_div, ← AdvNoise.acceptMass_out]
    exact div_self hP.ne'
  path := ν.path
  real := ν.real
  rate l := ν.rate l / acceptMass ν.out
  sum_superset_le S := by
    set P := acceptMass ν.out
    have hP1 : P ≤ 1 := acceptMass_le_one ν.isProbDist_out
    rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [filter_true_of_mem fun i _ => empty_subset (ν.path i), prod_empty, ← sum_div,
        ← AdvNoise.acceptMass_out]
      exact (div_self hP.ne').le
    have h1 : ∑ i with S ⊆ ν.path i, ν.w i * acceptMass (N.out (ν.real i)) / P ≤
        (∏ l ∈ S, ν.rate l) / P := by
      rw [← sum_div]
      refine div_le_div_of_nonneg_right ?_ hP.le
      refine (sum_le_sum fun i _ => ?_).trans (ν.sum_superset_le S)
      exact mul_le_of_le_one_right (ν.w_nonneg i) (acceptMass_le_one (N.isProbDist_out _))
    have h0 : 0 ≤ ∏ l ∈ S, ν.rate l :=
      (sum_nonneg fun i _ => ν.w_nonneg i).trans (ν.sum_superset_le S)
    refine h1.trans ?_
    rw [prod_div_distrib, prod_const]
    refine div_le_div_of_nonneg_left h0 (pow_pos hP _) ?_
    exact pow_le_of_le_one hP.le hP1 (card_pos.2 hS).ne'

variable {hN}

theorem cond_rate (ν : AdvNoise N I) (hP : 0 < acceptMass ν.out) (l : Loc) :
    (ν.cond hN hP).rate l = ν.rate l / acceptMass ν.out := rfl

theorem cond_path (ν : AdvNoise N I) (hP : 0 < acceptMass ν.out) :
    (ν.cond hN hP).path = ν.path := rfl

/-- **The conditioned noise has the conditioned outcome distribution.** -/
theorem cond_out (ν : AdvNoise N I) (hP : 0 < acceptMass ν.out) :
    (ν.cond hN hP).out = condAccept ν.out := by
  funext x
  have hterm : ∀ i, (ν.cond hN hP).w i * (condModel N hN).out ((ν.cond hN hP).real i) x =
      ν.w i * N.out (ν.real i) (x, true) / acceptMass ν.out := by
    intro i
    change ν.w i * acceptMass (N.out (ν.real i)) / acceptMass ν.out *
        (if 0 < acceptMass (N.out (ν.real i)) then condAccept (N.out (ν.real i)) x
          else N.ideal (x, true)) = _
    split_ifs with ha
    · rw [condAccept]
      field_simp
    · have ha0 : acceptMass (N.out (ν.real i)) = 0 :=
        le_antisymm (not_lt.1 ha) (acceptMass_nonneg (N.isProbDist_out _))
      have hx : N.out (ν.real i) (x, true) = 0 :=
        le_antisymm (ha0 ▸ le_acceptMass (N.isProbDist_out _) x)
          ((N.isProbDist_out _).nonneg _)
      rw [ha0, hx]
      simp
  rw [AdvNoise.out, sum_congr rfl fun i _ => hterm i, ← sum_div, condAccept, AdvNoise.out]

/-- **Conditioning multiplies the weight of a fault path by at most `1 / P(accept)`**
(Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §8.3). -/
theorem cond_pathWeight_le (ν : AdvNoise N I) (hP : 0 < acceptMass ν.out) (Φ : Finset Loc) :
    (ν.cond hN hP).pathWeight Φ ≤ ν.pathWeight Φ / acceptMass ν.out := by
  simp only [AdvNoise.pathWeight]
  rw [sum_div]
  refine sum_le_sum fun i _ => div_le_div_of_nonneg_right ?_ hP.le
  exact mul_le_of_le_one_right (ν.w_nonneg i) (acceptMass_le_one (N.isProbDist_out _))

end AdvNoise

end Noise

namespace FTQCLean.Tower.Post

section Noise

variable {Loc : Type*} [DecidableEq Loc] {O : Type*} [Fintype O] {I : Type*} [Fintype I]
  {N : NoisyCircuit Loc (O × Bool)}

/-- **The probability of acceptance** (Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §8.3,
`P_accept ≥ 1 − C ε`): if every realization whose fault path avoids `S` accepts with probability
one, acceptance has probability at least `1 − ∑_{l ∈ S} rate l`. -/
theorem one_sub_sum_rate_le_acceptMass (S : Finset Loc)
    (hacc : ∀ {Φ : Finset Loc} (r : N.Real Φ), Disjoint Φ S → acceptMass (N.out r) = 1)
    (ν : AdvNoise N I) : 1 - ∑ l ∈ S, ν.rate l ≤ acceptMass ν.out := by
  have key : ∀ i, ν.w i ≤ ν.w i * acceptMass (N.out (ν.real i)) +
      ∑ l ∈ S, if l ∈ ν.path i then ν.w i else 0 := by
    intro i
    have hs : 0 ≤ ∑ l ∈ S, if l ∈ ν.path i then ν.w i else 0 :=
      sum_nonneg fun l _ => by split_ifs <;> simp [ν.w_nonneg i]
    by_cases hd : Disjoint (ν.path i) S
    · rw [hacc (ν.real i) hd, mul_one]
      linarith
    · obtain ⟨l, hlΦ, hlS⟩ := not_disjoint_iff.1 hd
      have h1 : ν.w i ≤ ∑ l ∈ S, if l ∈ ν.path i then ν.w i else 0 := by
        refine le_trans (le_of_eq (by simp [hlΦ] : ν.w i = if l ∈ ν.path i then ν.w i else 0))
          (single_le_sum
          (f := fun l => if l ∈ ν.path i then ν.w i else 0) (fun l _ => ?_) hlS)
        split_ifs <;> simp [ν.w_nonneg i]
      have h2 : 0 ≤ ν.w i * acceptMass (N.out (ν.real i)) :=
        mul_nonneg (ν.w_nonneg i) (acceptMass_nonneg (N.isProbDist_out _))
      linarith
  have hrate : ∀ l ∈ S, ∑ i, (if l ∈ ν.path i then ν.w i else 0) ≤ ν.rate l := by
    intro l _
    have h := ν.sum_superset_le {l}
    simp only [singleton_subset_iff, prod_singleton] at h
    rwa [← sum_filter]
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => key i
  rw [ν.w_sum, sum_add_distrib, ← AdvNoise.acceptMass_out, sum_comm] at hsum
  linarith [sum_le_sum hrate]

variable {Loc₁ : Type*} [DecidableEq Loc₁] {N₁ : NoisyCircuit Loc₁ (O × Bool)}

/-- **Level reduction followed by conditioning on acceptance** (Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §8.3, with Gottesman, Theorem 14.6): if noise of rate `q` on the flagged
circuit `N₁` is simulated by noise of rate `q'` on the flagged circuit `N`, and faults outside
`S` never cause rejection in `N`, then the outcome distribution of `N₁` conditioned on acceptance
is that of noise of rate `q' / (1 − |S| q')` on `N` conditioned on acceptance. -/
theorem levelReduces_cond (hN : ∀ x, N.ideal (x, false) = 0) {q q' : ℝ}
    (h : LevelReduces I N₁ N q q') (hq' : 0 ≤ q')
    (S : Finset Loc)
    (hacc : ∀ {Φ : Finset Loc} (r : N.Real Φ), Disjoint Φ S → acceptMass (N.out r) = 1)
    (hS : #S * q' < 1) (ν : AdvNoise N₁ I) (hν : ∀ l, ν.rate l ≤ q) :
    ∃ ν' : AdvNoise (condModel N hN) I, ν'.out = condAccept ν.out ∧
      ∀ L, ν'.rate L ≤ q' / (1 - #S * q') := by
  obtain ⟨ν₀, hout, hrate⟩ := h ν hν
  have hP : 1 - #S * q' ≤ acceptMass ν₀.out := by
    refine le_trans ?_ (one_sub_sum_rate_le_acceptMass S hacc ν₀)
    have : ∑ l ∈ S, ν₀.rate l ≤ #S * q' := by
      refine (sum_le_sum fun l _ => hrate l).trans ?_
      rw [sum_const, nsmul_eq_mul]
    linarith
  have hP0 : 0 < acceptMass ν₀.out := lt_of_lt_of_le (by linarith) hP
  refine ⟨ν₀.cond hN hP0, by rw [AdvNoise.cond_out, hout], fun L => ?_⟩
  rw [AdvNoise.cond_rate]
  calc ν₀.rate L / acceptMass ν₀.out ≤ q' / acceptMass ν₀.out :=
        div_le_div_of_nonneg_right (hrate L) hP0.le
    _ ≤ q' / (1 - #S * q') := div_le_div_of_nonneg_left hq' (by linarith) hP

end Noise

end FTQCLean.Tower.Post
