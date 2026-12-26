/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.PostselectionLimits
import FTQCLean.FT.Threshold.PostselectionRetry
import FTQCLean.FT.Threshold.PostselectionGap

/-!
# Solution: postselection under local stochastic noise

Aliferis, Gottesman and Preskill, *Accuracy threshold for postselected quantum computation*,
quant-ph/0703264, prove their threshold for independent noise and remark (abstract and
Section 4.2) that their argument "applies to independent stochastic noise but not to
strongly-correlated adversarial noise": a postselected computation is vulnerable to correlated
noise. The statements below settle the question for local stochastic noise (`IsLocalStochastic`,
Gottesman, Definition 14.1: the probability that all of a set `S` of locations is faulty is at
most `∏ l ∈ S, p l`).

1. **Global postselection fails.** A run is described by its fault path `Φ : Finset Loc` and two
   arbitrary predicates `accept Φ` and `bad Φ`. If some accepted bad path `B` has at least two
   faults and the set `R` of locations whose single faults are rejected has `p (1 - p) #R ≥ 1`,
   some local stochastic law of rate `p` accepts with probability `p ^ #B > 0` and every
   accepted run is bad.
2. **The converse.** If every rejected path has a fault in `R` and every accepted bad path
   contains a member of `𝒮`, every local stochastic law accepts with probability at least
   `1 - ∑ l ∈ R, p l` and is accepted and bad with probability at most
   `∑ S ∈ 𝒮, ∏ l ∈ S, p l`.
3. **Local retry is safe.** Slots that retry on their own until their own check accepts
   (`FTQCLean.RetrySlots`) deliver a fault set that is again local stochastic, with rate
   `p̄ / (1 - q)`, whatever the number of attempts, if every rejection has a physical witness of
   budget at most `q < 1` in its own attempt.
4. **Complementary-gap postselection.** For a decoder on a binary distance problem
   (`DistProblem`, a detector error model), keeping a run only when the decoder's correction is
   lighter by a margin `g` than every correction of another logical class
   (`DistProblem.GapAccepts`) suppresses accepted logical failures by `√p ^ g`, and a
   minimum-weight decoder rejects with probability at most `B / √p ^ (g - 1)`.

The definitions are in `FTQCLean.FT.Noise.LocalStochastic` (`IsLocalStochastic`),
`FTQCLean.FT.Threshold.CorrelatedFactory` (`FTQCLean.FaultRecordLaw`, imported through the
retry definitions), `FTQCLean.FT.Threshold.PostselectionRetryDefs` (`FTQCLean.RetrySlots`),
`FTQCLean.FT.Counting.Peierls` (`DistProblem`, `Decoder`, `F2.indicator`, imported through the
gap definitions) and `FTQCLean.FT.Threshold.PostselectionGapDefs` (`DistProblem.anchor`,
`DistProblem.GapAccepts`). The older modules `LocalStochastic`, `CorrelatedFactory` and
`Peierls` also hold proofs; none of them imports the proofs of the statements below.

Each statement is copied from `Challenge.lean` and proved by the theorem of the library in
`FTQCLean.FT.Threshold.PostselectionLimits`, `FTQCLean.FT.Threshold.PostselectionRetry` or
`FTQCLean.FT.Threshold.PostselectionGap`.
-/

open Finset Matrix

namespace FTQCComparator

/-- **Global postselection under local stochastic noise can make every accepted run bad**
(Aliferis-Gottesman-Preskill, quant-ph/0703264, abstract and Section 4.2). If a fault path `B`
with at least two faults is accepted with a wrong output, every single fault at a location of
`R` is rejected, `0 < p < 1` and `p (1 - p) #R ≥ 1`, then some local stochastic law `w` of rate
`p` accepts with probability exactly `p ^ #B`, and the accepted runs that are not bad have
probability `0`. -/
theorem global_postselection_nogo_of_card {Loc : Type*} [Fintype Loc] [DecidableEq Loc]
    (accept bad : Finset Loc → Prop) [DecidablePred accept] [DecidablePred bad]
    {B R : Finset Loc} (hB : accept B ∧ bad B) (hB2 : 2 ≤ #B)
    (hrej : ∀ l ∈ R, ¬ accept {l}) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hR : 1 ≤ p * (1 - p) * #R) :
    ∃ w : Finset Loc → ℝ, IsLocalStochastic w (fun _ => p) ∧
      ∑ Φ with accept Φ, w Φ = p ^ #B ∧ ∑ Φ with accept Φ ∧ ¬ bad Φ, w Φ = 0 :=
  FTQCLean.Postselection.globalPostselection_nogo_of_card accept bad hB hB2 hrej hp0 hp1 hR

/-- **Global postselection is safe when rejections are cheap** (the converse). Under any local
stochastic law `w` with rates `p`: if every rejected fault path has a fault in `R`, the run is
accepted with probability at least `1 - ∑ l ∈ R, p l`; if every accepted bad path contains a
member of `𝒮`, it is accepted and bad with probability at most `∑ S ∈ 𝒮, ∏ l ∈ S, p l`. -/
theorem global_postselection_upper {Loc : Type*} [Fintype Loc] [DecidableEq Loc]
    {w : Finset Loc → ℝ} {p : Loc → ℝ} (h : IsLocalStochastic w p)
    (accept bad : Finset Loc → Prop) [DecidablePred accept] [DecidablePred bad]
    (R : Finset Loc) (𝒮 : Finset (Finset Loc))
    (hrej : ∀ Φ, ¬ accept Φ → ∃ l ∈ R, l ∈ Φ)
    (hbad : ∀ Φ, accept Φ → bad Φ → ∃ S ∈ 𝒮, S ⊆ Φ) :
    1 - ∑ l ∈ R, p l ≤ ∑ Φ with accept Φ, w Φ ∧
      ∑ Φ with accept Φ ∧ bad Φ, w Φ ≤ ∑ S ∈ 𝒮, ∏ l ∈ S, p l :=
  FTQCLean.Postselection.globalPostselection_upper h accept bad R 𝒮 hrej hbad

/-- **Local retry keeps the delivered faults local stochastic** (Aliferis-Gottesman-Preskill,
quant-ph/0703264, Section 4.2, for postselection done locally). Let `a` be one joint law of the
physical faults and of an arbitrary record, local stochastic in the faults, for all slots and
attempts at once. If every rejection on a branch of positive probability has a witness in its
own attempt (`c.Certifies a`), every rejection budget is at most `q < 1`, and every physical
location of every attempt has rate at most `pb`, then the delivered fault set is local
stochastic with rate `pb / (1 - q)`, for every number `m + 1` of attempts. -/
theorem local_retry_delivered_isLocalStochastic {Loc Ω X K : Type*} {m : ℕ}
    (c : FTQCLean.RetrySlots Loc Ω X K m) [Fintype X] [Fintype Loc] [DecidableEq Loc]
    [Fintype Ω] [DecidableEq X] (a : FTQCLean.FaultRecordLaw Loc Ω) (hc : c.Certifies a)
    {pb q : ℝ} (hpb0 : 0 ≤ pb) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hpb : ∀ v j, a.rates (c.emb v j) ≤ pb)
    (hq : ∀ i j, a.budget (c.rejectWitness i j) ≤ q) :
    IsLocalStochastic (fun D => ∑ o, c.deliveredJoint a D o) (fun _ => pb / (1 - q)) :=
  c.isLocalStochastic_delivered a hc hpb0 hq0 hq1 hpb hq

open scoped Classical in
/-- **Accepted logical failures of gap postselection are suppressed by `√p ^ g`.** For a
consistent decoder on a distance problem of distance at least `d ≥ 1` whose adjacency graph has
degree at most `Δ ≥ 1`, under local stochastic noise of rate `p` with `2 e Δ √p < 1`, the
probability that the decoder output passes the gap test with margin `g` and is a logical
failure is at most `√p ^ g * (|Λ| / (e Δ)) (2 e Δ √p) ^ d / (1 - 2 e Δ √p)`, with
`Λ = P.anchor` the faults that flip an observable. -/
theorem gap_postselection_accepted_failure_le {Con Obs ι : Type*} [Fintype Con] [Fintype Obs]
    [Fintype ι] [DecidableEq ι] {P : DistProblem Con Obs ι}
    {dec : Decoder P} (hcons : dec.IsConsistent) {Δ d g : ℕ}
    (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hd : P.DistGE d) (hd1 : 1 ≤ d) {w : Finset ι → ℝ} {p : ℝ}
    (h : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p < 1) :
    ∑ Φ with P.GapAccepts g (dec.decode (P.H *ᵥ F2.indicator Φ)) ∧
        P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0, w Φ ≤
      Real.sqrt p ^ g * ((#P.anchor : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p)) :=
  Decoder.prob_gapAccepted_fail_le hcons hΔ hΔ1 hd hd1 h hp0 hr

open scoped Classical in
/-- **Gap postselection rejects rarely.** For a minimum-weight decoder, in the setting of
`gap_postselection_accepted_failure_le`, the probability that the gap test with margin `g`
fails satisfies `√p ^ g * Pr(reject) ≤ √p * (|Λ| / (e Δ)) (2 e Δ √p) ^ d / (1 - 2 e Δ √p)`,
that is `Pr(reject) ≤ B / √p ^ (g - 1)` for `p > 0`. -/
theorem gap_postselection_rejection_le {Con Obs ι : Type*} [Fintype Con] [Fintype Obs]
    [Fintype ι] [DecidableEq ι] {P : DistProblem Con Obs ι}
    {dec : Decoder P} (hmin : dec.IsMinWeight) {Δ d g : ℕ}
    (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hd : P.DistGE d) (hd1 : 1 ≤ d) {w : Finset ι → ℝ} {p : ℝ}
    (h : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p < 1) :
    Real.sqrt p ^ g *
        ∑ Φ with ¬ P.GapAccepts g (dec.decode (P.H *ᵥ F2.indicator Φ)), w Φ ≤
      Real.sqrt p * ((#P.anchor : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p)) :=
  Decoder.prob_not_gapAccepts_le hmin hΔ hΔ1 hd hd1 h hp0 hr

end FTQCComparator
