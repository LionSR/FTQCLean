/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.PostselectedPrep

/-!
# Rectangles of postselected preparations, conditioned on acceptance

A postselected preparation (`FT.IsFTPrepPost`) discards the runs whose verification fails, so the
rectangle it starts (the preparation followed by error correction) outputs a state of trace the
probability of acceptance. Trivedi's notes (NAT3045 (2026), Part 3, §2.2–2.3) use such gadgets
inside the level reduction of §1.3: conditioned on acceptance, a good rectangle is correct, and
the conditional probability of a bad rectangle is controlled once the acceptance probability is
close to one. This file proves these two statements once, for any register, any postselected
preparation and any error-correction gadget.

**Correctness, renormalized.** For one fault path, decoding the accepted output of a good
rectangle and dividing by the probability of acceptance gives the ideal state
(`FT.IsFTPrepPost.rec_correct_normalized`).

**Fault paths and the conditional bound.** Let the fault paths `ω` of one attempt have
probabilities `w ω`, Kraus families `W ω` of the preparation with `s ω` faults and `W₂ ω` of the
error correction with `σ ω` faults, and let `G` be a set of good paths (`s ω + ∑ σ ω ≤ t`).
With `a ω` the probability of acceptance of `W ω` and `P_acc = ∑ w ω a ω`:

* the decoded accepted output of the mixture is `(∑_{ω ∈ G} w ω a ω) |ψ⟩⟨ψ|` plus the decoded
  accepted outputs of the bad paths (`FT.decodeOut_postselected_mixture`);
* if the preparation is trace preserving (so `a ω ≤ 1`) and `P_acc ≥ 1 − c p`, then conditioned
  on acceptance the output is `(1 − ε) |ψ⟩⟨ψ|` plus the renormalized bad part, with
  `ε ≤ P(bad) / (1 − c p)` (`FT.postselected_rectangle_conditioned`); the bound on the weight is
  `FT.condFail_le` and the lower bound on `P_acc`, when every path outside a set of probability
  at most `c p` is accepted with certainty, is `FT.one_sub_le_acceptance`.

**Scope restriction:** the statements concern one attempt of the preparation with a fixed
probability distribution on its fault paths; the adversarial local stochastic noise of
`LevelReduction` and the repetition of a rejected preparation until acceptance are not modelled.

Source: R. Trivedi, NAT3045 lecture notes (2026), Part 3, §1.3 (good and bad exRecs, level
reduction) and §2.2–2.3 (verified cat states and preparation with postselection); D. Gottesman,
*Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026), Section 12.1.3.

## Main definitions

* `FT.acceptProbReal`: the probability of acceptance of a Kraus family of a preparation, as a
  real number.

## Main statements

* `FT.acceptProb_eq_ofReal`, `FT.acceptProbReal_nonneg`, `FT.acceptProbReal_le_one`.
* `FT.IsFTPrepPost.rec_correct_normalized`: the renormalized correct rectangle.
* `FT.decodeOut_postselected_mixture`: good and bad fault paths of the accepted output.
* `FT.condFail_le`, `FT.one_sub_le_acceptance`: the conditional bound.
* `FT.postselected_rectangle_conditioned`: the rectangle conditioned on acceptance.
-/

open Matrix Finset

namespace FT

variable {Y Λ' K' B B₂ β' Ω : Type*}

/-! ### The probability of acceptance -/

section Accept

variable [Fintype Y] [Fintype B]

/-- `v† v` is the real number `∑ ‖v x‖²`. -/
theorem star_dotProduct_self_eq_ofReal (v : Y → ℂ) :
    star v ⬝ᵥ v = ((∑ x, ‖v x‖ ^ 2 : ℝ) : ℂ) := by
  rw [dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

/-- The probability of acceptance `∑_{acc c} ‖W_c |1⟩‖²` of a Kraus family of a preparation, as
a real number (Trivedi, NAT3045 (2026), Part 3, §2.3). -/
noncomputable def acceptProbReal (W : B → Matrix Y Unit ℂ) (acc : B → Prop)
    [DecidablePred acc] : ℝ :=
  ∑ c : {c // acc c}, ∑ x, ‖(W c *ᵥ fun _ => 1) x‖ ^ 2

theorem acceptProb_eq_ofReal (W : B → Matrix Y Unit ℂ) (acc : B → Prop) [DecidablePred acc] :
    acceptProb W acc = (acceptProbReal W acc : ℂ) := by
  rw [acceptProb, acceptProbReal, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun c _ => star_dotProduct_self_eq_ofReal _

theorem acceptProbReal_nonneg (W : B → Matrix Y Unit ℂ) (acc : B → Prop) [DecidablePred acc] :
    0 ≤ acceptProbReal W acc :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- The total weight of a trace-preserving Kraus family on `u` is `u† u`. -/
theorem sum_star_mulVec_dotProduct_of_tp {X : Type*} [Fintype X] [DecidableEq X]
    (W : B → Matrix Y X ℂ) (hW : ∑ c, (W c)ᴴ * W c = 1) (u : X → ℂ) :
    ∑ c, star (W c *ᵥ u) ⬝ᵥ (W c *ᵥ u) = star u ⬝ᵥ u := by
  calc ∑ c, star (W c *ᵥ u) ⬝ᵥ (W c *ᵥ u) = star u ⬝ᵥ ((∑ c, (W c)ᴴ * W c) *ᵥ u) := by
        rw [Matrix.sum_mulVec, dotProduct_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec]
    _ = star u ⬝ᵥ u := by rw [hW, one_mulVec]

/-- **The probability of acceptance of a trace-preserving preparation is at most one**
(Trivedi, NAT3045 (2026), Part 3, §2.3). -/
theorem acceptProbReal_le_one (W : B → Matrix Y Unit ℂ) (hW : ∑ c, (W c)ᴴ * W c = 1)
    (acc : B → Prop) [DecidablePred acc] : acceptProbReal W acc ≤ 1 := by
  set f : B → ℝ := fun c => ∑ x, ‖(W c *ᵥ fun _ => 1) x‖ ^ 2
  have htot : ∑ c, f c = 1 := by
    have h := sum_star_mulVec_dotProduct_of_tp W hW (fun _ => 1)
    simp only [star_dotProduct_self_eq_ofReal, ← Complex.ofReal_sum] at h
    have h1 : ((∑ x : Unit, ‖(1 : ℂ)‖ ^ 2 : ℝ) : ℂ) = 1 := by simp
    exact_mod_cast h.trans h1
  have hsub : acceptProbReal W acc = ∑ c ∈ univ.filter acc, f c :=
    (Finset.sum_subtype (univ.filter acc) (fun c => by simp) f).symm
  rw [hsub, ← htot]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _

end Accept

/-! ### The conditional bound -/

/-- **The conditional probability of a bad event given acceptance** (Trivedi, NAT3045 (2026),
Part 3, §1.3 and §2.3). Let the paths `ω` have weights `w ω ≥ 0` and acceptance probabilities
`0 ≤ a ω ≤ 1`, with total acceptance `∑ w ω a ω ≥ 1 − c p > 0`. Then the weight of the bad paths
among the accepted ones is at most the probability of the bad paths divided by `1 − c p`. -/
theorem condFail_le [Fintype Ω] (w a : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (ha0 : ∀ ω, 0 ≤ a ω)
    (ha1 : ∀ ω, a ω ≤ 1) (Bad : Finset Ω) {c p : ℝ} (hcp : c * p < 1)
    (hacc : 1 - c * p ≤ ∑ ω, w ω * a ω) :
    (∑ ω ∈ Bad, w ω * a ω) / (∑ ω, w ω * a ω) ≤ (∑ ω ∈ Bad, w ω) / (1 - c * p) :=
  div_le_div₀ (sum_nonneg fun ω _ => hw ω)
    (sum_le_sum fun ω _ => mul_le_of_le_one_right (hw ω) (ha1 ω)) (by linarith) hacc

/-- **A lower bound on the probability of acceptance** (Trivedi, NAT3045 (2026), Part 3, §2.2:
a fault-free verification always accepts). If the weights `w` sum to one, the paths outside `A`
have probability at most `c p`, and the paths of `A` are accepted with certainty, then the
probability of acceptance is at least `1 − c p`. -/
theorem one_sub_le_acceptance [Fintype Ω] (w a : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (ha0 : ∀ ω, 0 ≤ a ω) (hsum : ∑ ω, w ω = 1) (A : Finset Ω) (hA : ∀ ω ∈ A, a ω = 1) {c p : ℝ}
    (hout : ∑ ω ∈ Aᶜ, w ω ≤ c * p) : 1 - c * p ≤ ∑ ω, w ω * a ω := by
  have h1 : ∑ ω ∈ A, w ω * a ω = ∑ ω ∈ A, w ω :=
    sum_congr rfl fun ω hω => by rw [hA ω hω, mul_one]
  have h2 : ∑ ω ∈ A, w ω + ∑ ω ∈ Aᶜ, w ω = 1 := by rw [sum_add_sum_compl, hsum]
  have h3 : 0 ≤ ∑ ω ∈ Aᶜ, w ω * a ω := sum_nonneg fun ω _ => mul_nonneg (hw ω) (ha0 ω)
  rw [← sum_add_sum_compl A]
  linarith

/-! ### Rectangles of postselected preparations -/

section Rectangle

variable [Fintype Y] [Fintype K'] [Fintype B] [Fintype B₂] [Fintype β'] [DecidableEq Y]

omit [Fintype K'] in
/-- **A good rectangle of a postselected preparation, renormalized** (Trivedi, NAT3045 (2026),
Part 3, §1.3 and §2.3). With `s + ∑ σ ≤ t` faults in the preparation and the following error
correction, and a nonzero probability of acceptance, decoding the accepted output and dividing
by the probability of acceptance gives the ideal state. -/
theorem IsFTPrepPost.rec_correct_normalized [Fintype K'] {t : ℕ} {Out : CodeReg Y Λ' K' β'}
    {ψ : Λ' → ℂ} {P : Gadget ℕ Unit Y B} {acc : B → Prop} [DecidablePred acc]
    {E : Gadget (β' → ℕ) Y Y B₂} (hP : IsFTPrepPost t Out ψ P acc) (hE : IsFTEC t Out E)
    {s : ℕ} {σ : β' → ℕ} (hgood : s + ∑ b, σ b ≤ t) {W : B → Matrix Y Unit ℂ} (hW : W ∈ P s)
    {W₂ : B₂ → Matrix Y Y ℂ} (hW₂ : W₂ ∈ E σ) (hp : acceptProb W acc ≠ 0) :
    (acceptProb W acc)⁻¹ •
        decodeOut Out.dec (kcomp W₂ fun c : {c // acc c} => W c) (fun _ => 1) (fun _ => 1) =
      vecMulVec ψ (star ψ) := by
  rw [hP.rec_correct hE hgood hW hW₂, smul_smul, inv_mul_cancel₀ hp, one_smul]

variable [Fintype Ω]

/-- **The accepted output of a mixture of fault paths** (Trivedi, NAT3045 (2026), Part 3, §1.3
and §2.3). For fault paths `ω` with weights `w ω`, preparation families `W ω ∈ P (s ω)` and
error-correction families `W₂ ω ∈ E (σ ω)`, and a set `G` of good paths
(`s ω + ∑ σ ω ≤ t`), the weighted decoded accepted output is the ideal state times the accepted
weight `∑_{ω ∈ G} w ω a ω` of the good paths, plus the decoded accepted outputs of the bad
paths. -/
theorem decodeOut_postselected_mixture {t : ℕ} {Out : CodeReg Y Λ' K' β'} {ψ : Λ' → ℂ}
    {P : Gadget ℕ Unit Y B} {acc : B → Prop} [DecidablePred acc] {E : Gadget (β' → ℕ) Y Y B₂}
    (hP : IsFTPrepPost t Out ψ P acc) (hE : IsFTEC t Out E) (s : Ω → ℕ) (σ : Ω → β' → ℕ)
    (W : Ω → B → Matrix Y Unit ℂ) (hW : ∀ ω, W ω ∈ P (s ω)) (W₂ : Ω → B₂ → Matrix Y Y ℂ)
    (hW₂ : ∀ ω, W₂ ω ∈ E (σ ω)) (w : Ω → ℂ) (G : Finset Ω)
    (hG : ∀ ω ∈ G, s ω + ∑ b, σ ω b ≤ t) :
    ∑ ω, w ω • decodeOut Out.dec (kcomp (W₂ ω) fun c : {c // acc c} => W ω c)
        (fun _ => 1) (fun _ => 1) =
      (∑ ω ∈ G, w ω * acceptProb (W ω) acc) • vecMulVec ψ (star ψ) +
        ∑ ω ∈ Gᶜ, w ω • decodeOut Out.dec (kcomp (W₂ ω) fun c : {c // acc c} => W ω c)
          (fun _ => 1) (fun _ => 1) := by
  rw [← sum_add_sum_compl G, Finset.sum_smul]
  congr 1
  refine sum_congr rfl fun ω hω => ?_
  rw [hP.rec_correct hE (hG ω hω) (hW ω) (hW₂ ω), smul_smul]

/-- **The rectangle of a postselected preparation, conditioned on acceptance** (Trivedi, NAT3045
(2026), Part 3, §1.3 and §2.2–2.3). Let the fault paths `ω` of one attempt have probabilities
`w ω ≥ 0`, trace-preserving preparation families `W ω ∈ P (s ω)` and error-correction families
`W₂ ω ∈ E (σ ω)`, and let `G` be a set of good paths (`s ω + ∑ σ ω ≤ t`). If the probability
of acceptance `P_acc = ∑ w ω a ω` is at least `1 − c p > 0`, then the decoded accepted output
divided by `P_acc` is `(1 − ε) |ψ⟩⟨ψ|` plus the renormalized decoded output of the bad paths,
with `0 ≤ ε ≤ P(bad) / (1 − c p)`. -/
theorem postselected_rectangle_conditioned {t : ℕ} {Out : CodeReg Y Λ' K' β'} {ψ : Λ' → ℂ}
    {P : Gadget ℕ Unit Y B} {acc : B → Prop} [DecidablePred acc] {E : Gadget (β' → ℕ) Y Y B₂}
    (hP : IsFTPrepPost t Out ψ P acc) (hE : IsFTEC t Out E) (s : Ω → ℕ) (σ : Ω → β' → ℕ)
    (W : Ω → B → Matrix Y Unit ℂ) (hW : ∀ ω, W ω ∈ P (s ω))
    (hTP : ∀ ω, ∑ c, (W ω c)ᴴ * W ω c = 1) (W₂ : Ω → B₂ → Matrix Y Y ℂ)
    (hW₂ : ∀ ω, W₂ ω ∈ E (σ ω)) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (G : Finset Ω)
    (hG : ∀ ω ∈ G, s ω + ∑ b, σ ω b ≤ t) {c p : ℝ} (hcp : c * p < 1)
    (hacc : 1 - c * p ≤ ∑ ω, w ω * acceptProbReal (W ω) acc) :
    ∃ ε : ℝ, 0 ≤ ε ∧ ε ≤ (∑ ω ∈ Gᶜ, w ω) / (1 - c * p) ∧
      ((∑ ω, w ω * acceptProbReal (W ω) acc : ℝ) : ℂ)⁻¹ •
          ∑ ω, (w ω : ℂ) • decodeOut Out.dec (kcomp (W₂ ω) fun c : {c // acc c} => W ω c)
            (fun _ => 1) (fun _ => 1) =
        ((1 - ε : ℝ) : ℂ) • vecMulVec ψ (star ψ) +
          ((∑ ω, w ω * acceptProbReal (W ω) acc : ℝ) : ℂ)⁻¹ •
            ∑ ω ∈ Gᶜ, (w ω : ℂ) • decodeOut Out.dec
              (kcomp (W₂ ω) fun c : {c // acc c} => W ω c) (fun _ => 1) (fun _ => 1) := by
  set a : Ω → ℝ := fun ω => acceptProbReal (W ω) acc
  set Pacc : ℝ := ∑ ω, w ω * a ω
  have hPpos : 0 < Pacc := lt_of_lt_of_le (by linarith) hacc
  refine ⟨(∑ ω ∈ Gᶜ, w ω * a ω) / Pacc, div_nonneg (sum_nonneg fun ω _ =>
    mul_nonneg (hw ω) (acceptProbReal_nonneg _ _)) hPpos.le,
    condFail_le w a hw (fun ω => acceptProbReal_nonneg _ _)
      (fun ω => acceptProbReal_le_one _ (hTP ω) _) Gᶜ hcp hacc, ?_⟩
  rw [decodeOut_postselected_mixture hP hE s σ W hW W₂ hW₂ (fun ω => (w ω : ℂ)) G hG, smul_add,
    smul_smul]
  congr 1
  have hsplit : ∑ ω ∈ G, w ω * a ω = Pacc - ∑ ω ∈ Gᶜ, w ω * a ω := by
    rw [eq_sub_iff_add_eq, sum_add_sum_compl]
  have hG' : (∑ ω ∈ G, (w ω : ℂ) * acceptProb (W ω) acc) = ((∑ ω ∈ G, w ω * a ω : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact sum_congr rfl fun ω _ => by rw [acceptProb_eq_ofReal, Complex.ofReal_mul]
  rw [hG', hsplit, one_sub_div hPpos.ne', ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    inv_mul_eq_div]
