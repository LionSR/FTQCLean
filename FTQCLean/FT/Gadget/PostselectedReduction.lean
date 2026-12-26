/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.PostselectedPrep

/-!
# Rectangles with a postselected preparation, conditioned on acceptance

A preparation verified by postselection (Trivedi, NAT3045 (2026), Part 3, §2.2–2.3) discards the
runs that fail the verification. In the exRec of such a preparation (the preparation followed by
error correction, Part 3, §1.3) the output is therefore meaningful only *conditioned on
acceptance*: the accepted output has trace the probability of acceptance, which must be
renormalized. This file proves, once and generically, what renormalization does to the
correctness of rectangles and to the probability of failure.

* **Correct rectangles, renormalized** (`FT.IsFTPrepPost.rec_correct_normalized`): in a good
  exRec, the accepted output after error correction, divided by the probability of acceptance,
  decodes to the ideal state.
* **The probability of acceptance** of a Kraus family is a probability
  (`FT.acceptProb_nonneg`, and `FT.acceptProb_le_one` for a trace-preserving family on a unit
  input).
* **Mixtures over fault configurations** (`FT.IsFTPrepPost.mixture_sub`): for a mixture `μ` of
  fault configurations of the exRec, the normalized decoded accepted output differs from the
  ideal state only through the bad configurations, each weighted by its own accepted output:
  `ρ_acc − |ψ⟩⟨ψ| = (∑_ω μ_ω a_ω)⁻¹ ∑_{ω bad} μ_ω (D_ω − a_ω |ψ⟩⟨ψ|)`, with `a_ω` the probability
  of acceptance of the configuration `ω` and `D_ω` its decoded accepted output
  (`FT.normalized_sum_smul_sub`, for any module).
* **The renormalized probability of failure** (`FT.condProb_le`, `FT.one_sub_le_acceptance`,
  `FT.condProb_le_of_accept`): if the configurations of a set `G` are accepted with
  probability one and the others have total weight at most `c p`, the probability of acceptance
  is at least `1 − c p`, and the probability of a bad configuration conditioned on acceptance
  is at most `P(bad) / (1 − c p)`: postselection raises the probability of failure by at most the
  factor `(1 − c p)⁻¹`.

**Scope restriction:** the statements concern one exRec with a mixture of fault configurations
given by explicit weights; inserting postselected exRecs into the level reduction of whole
circuits (`LevelReduction`, a fixed set of locations, with repeat-until-success) is not treated.

Source: R. Trivedi, NAT3045 lecture notes (2026), Part 3, §1.3 (exRecs and level reduction) and
§2.2–2.3 (verification and postselection of cat states and encoded states).

## Main statements

* `FT.IsFTPrepPost.rec_correct_normalized`
* `FT.acceptProb_nonneg`, `FT.acceptProb_le_one`
* `FT.normalized_sum_smul_sub`, `FT.IsFTPrepPost.mixture_sub`
* `FT.condProb_le`, `FT.one_sub_le_acceptance`, `FT.condProb_le_of_accept`
-/

open Matrix Finset

open scoped ComplexOrder

namespace FT

variable {Y Λ' K' B B₂ β' : Type*}

section Acceptance

variable [Fintype Y] [Fintype B]

/-- **The probability of acceptance is nonnegative.** -/
theorem acceptProb_nonneg (W : B → Matrix Y Unit ℂ) (acc : B → Prop) [DecidablePred acc] :
    0 ≤ acceptProb W acc :=
  Finset.sum_nonneg fun _ _ => dotProduct_star_self_nonneg _

/-- **The probability of acceptance is at most one** for a trace-preserving Kraus family of a
preparation, `∑_c W_c† W_c = 1`: it is part of the total weight `∑_c ‖W_c |1⟩‖² = 1`. -/
theorem acceptProb_le_one (W : B → Matrix Y Unit ℂ) (hW : ∑ c, (W c)ᴴ * W c = 1)
    (acc : B → Prop) [DecidablePred acc] : acceptProb W acc ≤ 1 := by
  have htot : ∑ c, star (W c *ᵥ fun _ => 1) ⬝ᵥ (W c *ᵥ fun _ => 1) = 1 := by
    have h : ∀ c, star (W c *ᵥ fun _ => 1) ⬝ᵥ (W c *ᵥ fun _ => 1) =
        (((W c)ᴴ * W c) *ᵥ fun _ => 1) () := by
      intro c
      rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec]
      simp [mulVec, dotProduct, vecMul]
    rw [Finset.sum_congr rfl fun c _ => h c, ← Finset.sum_apply, ← Matrix.sum_mulVec, hW,
      one_mulVec]
  unfold acceptProb
  calc ∑ c : {c // acc c}, star (W c *ᵥ fun _ => 1) ⬝ᵥ (W c *ᵥ fun _ => 1)
      = ∑ c ∈ univ.filter acc, star (W c *ᵥ fun _ => 1) ⬝ᵥ (W c *ᵥ fun _ => 1) :=
        (Finset.sum_subtype (p := acc) (univ.filter acc) (fun _ => by simp)
          fun c => star (W c *ᵥ fun _ => 1) ⬝ᵥ (W c *ᵥ fun _ => 1)).symm
    _ ≤ ∑ c, star (W c *ᵥ fun _ => 1) ⬝ᵥ (W c *ᵥ fun _ => 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => dotProduct_star_self_nonneg _
    _ = 1 := htot

end Acceptance

section Rectangles

variable [Fintype Y] [Fintype Λ'] [Fintype K'] [Fintype B] [Fintype B₂] [Fintype β']
  [DecidableEq Y]

omit [Fintype Λ'] in
/-- **A good exRec of a postselected preparation, renormalized** (Trivedi, NAT3045 (2026),
Part 3, §1.3 and §2.3). With `s` faults in the preparation and `σ` in the following error
correction, `s + ∑ σ ≤ t`, and a nonzero probability of acceptance `a`, the accepted output after
error correction divided by `a` decodes to the ideal state: conditioned on acceptance, the
rectangle is correct. -/
theorem IsFTPrepPost.rec_correct_normalized {t : ℕ} {Out : CodeReg Y Λ' K' β'} {ψ : Λ' → ℂ}
    {P : Gadget ℕ Unit Y B} {acc : B → Prop} [DecidablePred acc] {E : Gadget (β' → ℕ) Y Y B₂}
    (hP : IsFTPrepPost t Out ψ P acc) (hE : IsFTEC t Out E) {s : ℕ} {σ : β' → ℕ}
    (hgood : s + ∑ b, σ b ≤ t) {W : B → Matrix Y Unit ℂ} (hW : W ∈ P s)
    {W₂ : B₂ → Matrix Y Y ℂ} (hW₂ : W₂ ∈ E σ) (hp : acceptProb W acc ≠ 0) :
    (acceptProb W acc)⁻¹ •
        decodeOut Out.dec (kcomp W₂ fun c : {c // acc c} => W c) (fun _ => 1) (fun _ => 1) =
      vecMulVec ψ (star ψ) := by
  rw [hP.rec_correct hE hgood hW hW₂, smul_smul, inv_mul_cancel₀ hp, one_smul]

/-- **Normalized mixtures** (Trivedi, NAT3045 (2026), Part 3, §1.3: only bad exRecs can fail).
Let `D ω` be the accepted output of the configuration `ω`, of weight `a ω`, and let every
configuration outside `bad` have output `a ω • ρ`. Then the mixture with weights `μ`, normalized
by its probability of acceptance `∑ μ a`, differs from `ρ` only through the bad configurations. -/
theorem normalized_sum_smul_sub {Ω M : Type*} [Fintype Ω] [AddCommGroup M]
    [Module ℂ M] (μ a : Ω → ℂ) (D : Ω → M) (ρ : M) (bad : Finset Ω)
    (hgood : ∀ ω ∉ bad, D ω = a ω • ρ) (hA : ∑ ω, μ ω * a ω ≠ 0) :
    (∑ ω, μ ω * a ω)⁻¹ • ∑ ω, μ ω • D ω - ρ =
      (∑ ω, μ ω * a ω)⁻¹ • ∑ ω ∈ bad, μ ω • (D ω - a ω • ρ) := by
  classical
  have hsplit : ∑ ω, μ ω • D ω = (∑ ω, μ ω * a ω) • ρ + ∑ ω ∈ bad, μ ω • (D ω - a ω • ρ) := by
    have h : ∀ ω, μ ω • D ω = (μ ω * a ω) • ρ + if ω ∈ bad then μ ω • (D ω - a ω • ρ) else 0 := by
      intro ω
      split_ifs with hω
      · rw [smul_sub, smul_smul, add_sub_cancel]
      · rw [hgood ω hω, smul_smul, add_zero]
    rw [Finset.sum_congr rfl fun ω _ => h ω, Finset.sum_add_distrib, ← Finset.sum_smul,
      Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsplit, smul_add, smul_smul, inv_mul_cancel₀ hA, one_smul, add_sub_cancel_left]

omit [Fintype Λ'] in
/-- **The accepted output of an exRec with a postselected preparation, renormalized**
(Trivedi, NAT3045 (2026), Part 3, §1.3 and §2.3). Let `μ` weigh fault configurations `ω` of the
exRec, with `s ω` faults in the preparation (Kraus family `W ω`) and `σ ω` in the error
correction (Kraus family `W₂ ω`), and let every configuration outside `bad` be good,
`s ω + ∑ σ ω ≤ t`. Conditioned on acceptance, the decoded output of the exRec differs from the
ideal state only through the bad configurations, each counted with its accepted output: only bad
exRecs can fail, and postselection renormalizes by the total probability of acceptance. -/
theorem IsFTPrepPost.mixture_sub {Ω : Type*} [Fintype Ω] {t : ℕ}
    {Out : CodeReg Y Λ' K' β'} {ψ : Λ' → ℂ} {P : Gadget ℕ Unit Y B} {acc : B → Prop}
    [DecidablePred acc] {E : Gadget (β' → ℕ) Y Y B₂} (hP : IsFTPrepPost t Out ψ P acc)
    (hE : IsFTEC t Out E) (μ : Ω → ℂ) (s : Ω → ℕ) (σ : Ω → β' → ℕ)
    (W : Ω → B → Matrix Y Unit ℂ) (W₂ : Ω → B₂ → Matrix Y Y ℂ) (bad : Finset Ω)
    (hgood : ∀ ω ∉ bad, s ω + ∑ b, σ ω b ≤ t) (hW : ∀ ω ∉ bad, W ω ∈ P (s ω))
    (hW₂ : ∀ ω ∉ bad, W₂ ω ∈ E (σ ω)) (hA : ∑ ω, μ ω * acceptProb (W ω) acc ≠ 0) :
    (∑ ω, μ ω * acceptProb (W ω) acc)⁻¹ • ∑ ω, μ ω •
        decodeOut Out.dec (kcomp (W₂ ω) fun c : {c // acc c} => W ω c) (fun _ => 1)
          (fun _ => 1) - vecMulVec ψ (star ψ) =
      (∑ ω, μ ω * acceptProb (W ω) acc)⁻¹ • ∑ ω ∈ bad, μ ω •
        (decodeOut Out.dec (kcomp (W₂ ω) fun c : {c // acc c} => W ω c) (fun _ => 1)
          (fun _ => 1) - acceptProb (W ω) acc • vecMulVec ψ (star ψ)) :=
  normalized_sum_smul_sub μ (fun ω => acceptProb (W ω) acc) _ _ bad
    (fun ω hω => hP.rec_correct hE (hgood ω hω) (hW ω hω) (hW₂ ω hω)) hA

end Rectangles

section Probability

variable {Ω : Type*} [Fintype Ω]

/-- **Conditioning on acceptance raises probabilities by at most `(1 − c p)⁻¹`** (Trivedi,
NAT3045 (2026), Part 3, §2.2–2.3). Let the configuration `ω` have weight `μ ω ≥ 0` and
probability of acceptance `a ω ≤ 1`, and let the total probability of acceptance be at
least `1 − c p > 0`. Then the probability of `bad` conditioned on acceptance,
`∑_{bad} μ a / ∑ μ a`, is at most `P(bad) / (1 − c p)`. -/
theorem condProb_le (μ a : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (ha1 : ∀ ω, a ω ≤ 1) (bad : Finset Ω) {c p : ℝ} (hpos : 0 < 1 - c * p)
    (hacc : 1 - c * p ≤ ∑ ω, μ ω * a ω) :
    (∑ ω ∈ bad, μ ω * a ω) / (∑ ω, μ ω * a ω) ≤ (∑ ω ∈ bad, μ ω) / (1 - c * p) :=
  div_le_div₀ (Finset.sum_nonneg fun ω _ => hμ ω)
    (Finset.sum_le_sum fun ω _ => mul_le_of_le_one_right (hμ ω) (ha1 ω)) hpos hacc

/-- **A lower bound on the probability of acceptance** (Trivedi, NAT3045 (2026), Part 3, §2.2:
without faults the cat state passes the verification). If the weights `μ ≥ 0` sum to one, the
configurations of `G` are accepted with probability one, every probability of acceptance is
nonnegative, and the configurations outside `G` have total weight at most `c p`, then the
probability of acceptance is at least `1 − c p`. -/
theorem one_sub_le_acceptance [DecidableEq Ω] (μ a : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (ha0 : ∀ ω, 0 ≤ a ω)
    (hsum : ∑ ω, μ ω = 1) (G : Finset Ω) (hG : ∀ ω ∈ G, a ω = 1) {c p : ℝ}
    (hrest : ∑ ω ∈ Gᶜ, μ ω ≤ c * p) : 1 - c * p ≤ ∑ ω, μ ω * a ω := by
  have h1 : ∑ ω ∈ G, μ ω = 1 - ∑ ω ∈ Gᶜ, μ ω := by
    rw [← hsum, ← Finset.sum_add_sum_compl G μ, add_sub_cancel_right]
  have h2 : ∑ ω ∈ G, μ ω = ∑ ω ∈ G, μ ω * a ω :=
    Finset.sum_congr rfl fun ω hω => by rw [hG ω hω, mul_one]
  have h3 : ∑ ω ∈ G, μ ω * a ω ≤ ∑ ω, μ ω * a ω :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G)
      fun ω _ _ => mul_nonneg (hμ ω) (ha0 ω)
  linarith

/-- **The probability of failure of a postselected exRec, conditioned on acceptance** (Trivedi,
NAT3045 (2026), Part 3, §1.3 and §2.2–2.3). Let the configurations of `G` (for instance those
without faults in the preparation) be accepted with probability one and the others have total
weight at most `c p < 1`. Then the probability of a bad configuration conditioned on acceptance
is at most `P(bad) / (1 − c p)`. -/
theorem condProb_le_of_accept [DecidableEq Ω] (μ a : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (ha0 : ∀ ω, 0 ≤ a ω)
    (ha1 : ∀ ω, a ω ≤ 1) (hsum : ∑ ω, μ ω = 1) (G : Finset Ω) (hG : ∀ ω ∈ G, a ω = 1)
    {c p : ℝ} (hrest : ∑ ω ∈ Gᶜ, μ ω ≤ c * p) (hpos : 0 < 1 - c * p) (bad : Finset Ω) :
    (∑ ω ∈ bad, μ ω * a ω) / (∑ ω, μ ω * a ω) ≤ (∑ ω ∈ bad, μ ω) / (1 - c * p) :=
  condProb_le μ a hμ ha1 bad hpos (one_sub_le_acceptance μ a hμ ha0 hsum G hG hrest)

end Probability

end FT
