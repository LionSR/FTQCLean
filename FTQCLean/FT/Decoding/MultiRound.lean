/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.Greedy

/-!
# Repeated noisy syndrome rounds with a residual error

A minimal model of the repeated rounds of syndrome extraction and correction behind the
single-shot statements of arXiv:2308.08648, SI §II (Theorem `thm:single-shot-thresh` and the
theorem "qLDPC codes permitting local greedy decoders are single-shot decodable"), and of
arXiv:2407.18490, App. D.

Errors live in an additive group `G`, syndromes in `R`, and `σ : G →+ R` is the syndrome map.
In round `r` a data error `E r` is added to the residual error left by the previous rounds, the
syndrome is read with a syndrome error `u r`, and the decoder's correction `dec (σ X + u r)` is
applied (`FTQC.MultiRound.residual`). The residual is measured by a weight `rw : G → ℕ` that is
subadditive against the error weight, `rw (x + y) ≤ rw x + wt y`; the reduced weights
`FTQC.Greedy.reducedWeight` and `FTQC.Greedy.checkReducedWeight` are such weights
(`reducedWeight_add_le`, `checkReducedWeight_add_le`).

* `IsRoundContracting rw σ swt dec A q f`: one round maps a residual-plus-new-error of weight
  `a ≤ A`, read with a syndrome error of weight `b ≤ q`, to a residual of weight at most `f a b`.
* `residual_le`: if `f` is monotone, `W + p ≤ A` and `f (W + p) q ≤ W`, then with data errors of
  weight at most `p` and syndrome errors of weight at most `q` in every round, the residual stays
  of weight at most `W` in every round.
* `checkReducedWeight_residual_le_of_isSound`: for a `(t, f)`-sound check matrix with metachecks
  exact below `d_SS`, the single-shot decoder of App. D of arXiv:2407.18490 keeps the residual of
  reduced weight at most `f (2 q)` in every round, whatever the data errors, as long as
  `2 q < min t d_SS`.
* `reducedWeight_residual_eq_zero_of_isLocalGreedyDecoder`: with perfect syndromes an
  `(s, c)`-local greedy decoder (the small-set-flip decoder of expander codes is one) keeps the
  residual in the stabilizer group in every round in which the new error has weight at most `s`.

**Scope restriction (adversarial noise):** the source theorems are stated for local stochastic
syndrome-data noise and give a sustainable threshold, with failure probability exponentially
small after any constant number of rounds. The model here is adversarial: the data error and the
syndrome error of every round are bounded in weight, and the conclusion is a deterministic bound
on the residual. The contraction of one round for expander codes under syndrome noise
(small-set-flip with noisy syndromes, Fawzi, Grospellier and Leverrier) is not formalized; it
enters as the hypothesis `IsRoundContracting` or through soundness (`IsSound`). See
`docs/paper-gaps/xu24_hgp_homomorphic_gadgets.tex`.
-/

open Finset Matrix

namespace FTQC.MultiRound

section Generic

variable {G R : Type*} [AddCommGroup G] [AddCommGroup R]

/-- The **residual error after `r` rounds** (arXiv:2308.08648, SI §II, the faulty syndrome
extraction and correction cycles of Theorem `thm:single-shot-thresh`): starting from `R₀`, round
`r` adds the data error `E r`, reads the syndrome with the syndrome error `u r` and applies the
decoder's correction. -/
def residual (σ : G →+ R) (dec : R → G) (E : ℕ → G) (u : ℕ → R) (R₀ : G) : ℕ → G
  | 0 => R₀
  | r + 1 =>
    residual σ dec E u R₀ r + E r + dec (σ (residual σ dec E u R₀ r + E r) + u r)

/-- A decoder **contracts in one round** (arXiv:2308.08648, SI §II; arXiv:2407.18490, App. D,
Def. Single-shot state preparation): an error `X` of weight `rw X ≤ A`, read with a syndrome
error `u` of weight at most `q`, leaves a residual of weight at most `f (rw X) (swt u)`. -/
def IsRoundContracting (rw : G → ℕ) (σ : G →+ R) (swt : R → ℕ) (dec : R → G) (A q : ℕ)
    (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ X u, rw X ≤ A → swt u ≤ q → rw (X + dec (σ X + u)) ≤ f (rw X) (swt u)

/-- **The residual stays bounded over all rounds** (arXiv:2308.08648, SI §II, Theorem
`thm:single-shot-thresh`, adversarial form). If one round contracts with a monotone `f`, every
data error has weight at most `p`, every syndrome error weight at most `q`, the initial residual
weight at most `W`, `W + p ≤ A` and `f (W + p) q ≤ W`, then the residual has weight at most `W`
after every round.

**Scope restriction (adversarial noise):** the source's statement is for local stochastic noise;
see the module docstring and `docs/paper-gaps/xu24_hgp_homomorphic_gadgets.tex`. -/
theorem residual_le {rw wt : G → ℕ} (hrw : ∀ x y, rw (x + y) ≤ rw x + wt y) {σ : G →+ R}
    {swt : R → ℕ} {dec : R → G} {A q p W : ℕ} {f : ℕ → ℕ → ℕ}
    (hdec : IsRoundContracting rw σ swt dec A q f)
    (hf : ∀ a a' b b', a ≤ a' → b ≤ b' → f a b ≤ f a' b') {E : ℕ → G} {u : ℕ → R} {R₀ : G}
    (hE : ∀ r, wt (E r) ≤ p) (hu : ∀ r, swt (u r) ≤ q) (h0 : rw R₀ ≤ W) (hA : W + p ≤ A)
    (hW : f (W + p) q ≤ W) : ∀ r, rw (residual σ dec E u R₀ r) ≤ W := by
  intro r
  induction r with
  | zero => exact h0
  | succ r ih =>
    have hX : rw (residual σ dec E u R₀ r + E r) ≤ W + p :=
      (hrw _ _).trans (add_le_add ih (hE r))
    exact (hdec _ _ (hX.trans hA) (hu r)).trans ((hf _ _ _ _ hX (hu r)).trans hW)

end Generic

/-! ### Reduced weights are subadditive against the error weight -/

section Reduced

variable {G : Type*} [AddCommGroup G]

/-- Adding an error of weight `wt y` raises the reduced weight by at most `wt y`
(arXiv:2308.08648, SI, Def. Reduced Weight). -/
theorem reducedWeight_add_le (S : AddSubgroup G) {wt : G → ℕ}
    (wt_add : ∀ x y, wt (x + y) ≤ wt x + wt y) (x y : G) :
    Greedy.reducedWeight S wt (x + y) ≤ Greedy.reducedWeight S wt x + wt y := by
  obtain ⟨s, hs, h⟩ := Greedy.exists_reducedWeight_eq S wt x
  have h1 := Greedy.reducedWeight_le S wt (x + y) hs
  have h2 := wt_add (x + s) y
  rw [show x + y + s = x + s + y by abel] at h1
  omega

/-- An error in the stabilizer group has reduced weight zero. -/
theorem reducedWeight_eq_zero_of_mem (S : AddSubgroup G) {wt : G → ℕ} (wt_zero : wt 0 = 0)
    {x : G} (hx : x ∈ S) : Greedy.reducedWeight S wt x = 0 := by
  have := Greedy.reducedWeight_le S wt x (S.neg_mem hx)
  rw [add_neg_cancel, wt_zero] at this
  omega

variable {ι ρ : Type*} [Fintype ι]

/-- Adding an error raises the reduced weight with respect to a check matrix by at most its
weight (arXiv:2407.18490, App. D, Def. Reduced weight). -/
theorem checkReducedWeight_add_le (H : Matrix ρ ι F2) (x y : ι → F2) :
    Greedy.checkReducedWeight H (x + y) ≤ Greedy.checkReducedWeight H x + hammingNorm y := by
  obtain ⟨x', hx', hw⟩ : Greedy.checkReducedWeight H x ∈
      {w | ∃ e' : ι → F2, H *ᵥ e' = H *ᵥ x ∧ hammingNorm e' = w} :=
    Nat.sInf_mem ⟨_, x, rfl, rfl⟩
  have h1 : Greedy.checkReducedWeight H (x + y) ≤ hammingNorm (x' + y) :=
    Greedy.checkReducedWeight_le (by rw [Matrix.mulVec_add, Matrix.mulVec_add, hx'])
  have h2 := hammingNorm_add_le x' y
  omega

end Reduced

/-! ### Single-shot decoding from soundness -/

section Soundness

variable {ι ρ μ : Type*} [Fintype ι] [Fintype ρ]

/-- A single-shot preparation protocol contracts in one round, to `f (2 |u|)` whatever the
input error (arXiv:2407.18490, App. D, Def. Single-shot state preparation). -/
theorem isRoundContracting_of_isSingleShotPrep {H : Matrix ρ ι F2}
    {dec : (ρ → F2) → ι → F2} {q₀ q : ℕ} {f : ℕ → ℕ} (h : Greedy.IsSingleShotPrep H dec q₀ f)
    (hq : 2 * q < q₀) (A : ℕ) :
    IsRoundContracting (Greedy.checkReducedWeight H) H.mulVecLin.toAddMonoidHom hammingNorm dec
      A q (fun _ b => f (2 * b)) :=
  fun X u _ hu => h X u (by omega)

/-- **Repeated single-shot rounds from soundness** (arXiv:2407.18490, App. D, Lemma
(soundness_imply_singleshot), iterated over rounds; arXiv:2308.08648, SI §II). Let `H` be
`(t, f)`-sound with `f` monotone and metachecks `M` exact below `d_SS`. With the single-shot
decoder `singleShotDecode H M`, any data errors, and syndrome errors of weight at most `q` with
`2 q < min t d_SS`, the residual after every round `r ≥ 1` has reduced weight at most `f (2 q)`.

**Scope restriction (adversarial noise):** the source's single-shot threshold is stated for
local stochastic noise; here the syndrome errors are bounded in weight. See
`docs/paper-gaps/xu24_hgp_homomorphic_gadgets.tex`. -/
theorem checkReducedWeight_residual_le_of_isSound {H : Matrix ρ ι F2} {M : Matrix μ ρ F2}
    {t dSS q : ℕ} {f : ℕ → ℕ} (hM : IsMetacheck M H) (hex : IsExactBelow M H dSS)
    (hsound : IsSound H t f) (hf : Monotone f) (hq : 2 * q < min t dSS) (E : ℕ → ι → F2)
    (u : ℕ → ρ → F2) (hu : ∀ r, hammingNorm (u r) ≤ q) (R₀ : ι → F2) (r : ℕ) :
    Greedy.checkReducedWeight H
        (residual H.mulVecLin.toAddMonoidHom (singleShotDecode H M) E u R₀ (r + 1)) ≤
      f (2 * q) := by
  set X := residual H.mulVecLin.toAddMonoidHom (singleShotDecode H M) E u R₀ r + E r
  have hc := isRoundContracting_of_isSingleShotPrep
    (Greedy.isSingleShotPrep_of_isSound hM hex hsound hf) hq (Greedy.checkReducedWeight H X)
  have h := hc X (u r) le_rfl (hu r)
  have hr := hu r
  exact h.trans (hf (by omega))

end Soundness

/-! ### Perfect syndromes and local greedy decoders -/

section Greedy

variable {G R : Type*} [AddCommGroup G] [AddCommGroup R]

/-- With perfect syndromes an `(s, c)`-local greedy decoder returns every error of reduced
weight at most `s` to the stabilizer group (arXiv:2308.08648, SI, Def. Local Greedy Decoder): one
round contracts to zero. -/
theorem isRoundContracting_of_isLocalGreedyDecoder {S : AddSubgroup G} {σ : G →+ R}
    {swt : R → ℕ} {wt : G → ℕ} (wt_zero : wt 0 = 0) (swt_eq_zero : ∀ v, swt v = 0 → v = 0)
    {s c : ℕ} {dec : R → List G} (hdec : Greedy.IsLocalGreedyDecoder S σ swt wt s c dec) :
    IsRoundContracting (Greedy.reducedWeight S wt) σ swt (fun v => (dec v).sum) s 0
      (fun _ _ => 0) := by
  intro X v hX hv
  rw [swt_eq_zero v (by omega), add_zero]
  exact (reducedWeight_eq_zero_of_mem S wt_zero ((hdec X).2 hX)).le

/-- **Repeated rounds with a local greedy decoder** (arXiv:2308.08648, SI, theorem "qLDPC codes
permitting local greedy decoders are single-shot decodable", with perfect syndromes and in
adversarial form). If the code has an `(s, c)`-local greedy decoder (for instance the
small-set-flip decoder of a quantum expander code), the syndromes are read without error, the
initial residual lies in the stabilizer group, and every data error has weight at most `s`, then
the residual lies in the stabilizer group, up to reduced weight zero, after every round.

**Scope restriction (adversarial noise, perfect syndromes):** the source treats noisy syndromes
and local stochastic noise; see `docs/paper-gaps/xu24_hgp_homomorphic_gadgets.tex`. -/
theorem reducedWeight_residual_eq_zero_of_isLocalGreedyDecoder {S : AddSubgroup G} {σ : G →+ R}
    {swt : R → ℕ} {wt : G → ℕ} (wt_zero : wt 0 = 0) (wt_add : ∀ x y, wt (x + y) ≤ wt x + wt y)
    (swt_zero : swt 0 = 0) (swt_eq_zero : ∀ v, swt v = 0 → v = 0) {s c : ℕ}
    {dec : R → List G} (hdec : Greedy.IsLocalGreedyDecoder S σ swt wt s c dec)
    {E : ℕ → G} (hE : ∀ r, wt (E r) ≤ s)
    {R₀ : G} (h0 : R₀ ∈ S) (r : ℕ) :
    Greedy.reducedWeight S wt (residual σ (fun v => (dec v).sum) E 0 R₀ r) = 0 := by
  have h := residual_le (reducedWeight_add_le S wt_add)
    (isRoundContracting_of_isLocalGreedyDecoder wt_zero swt_eq_zero hdec)
    (fun _ _ _ _ _ _ => le_rfl) hE (u := 0) (fun _ => by rw [Pi.zero_apply, swt_zero])
    (reducedWeight_eq_zero_of_mem S wt_zero h0).le (by omega) le_rfl r
  omega

end Greedy

end FTQC.MultiRound
