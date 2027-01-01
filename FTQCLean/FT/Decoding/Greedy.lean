/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.Homological
import Mathlib.Algebra.Order.Field.Basic

/-!
# Local greedy decoders, confinement, and single-shot state preparation

Two sufficient conditions for single-shot behaviour of quantum low-density parity-check codes.

## Local greedy decoders give linear confinement (arXiv:2308.08648, SI §II)

Errors live in an additive group `G` with a weight `wt : G → ℕ` (the size of the support of a
Pauli operator, with phases dropped) that is subadditive, symmetric and vanishes at `0`;
the stabilizers form a subgroup `S`; the syndrome map is an additive map `σ : G →+ R` and
syndromes are weighed by `swt : R → ℕ`.

* `reducedWeight S wt x = min_{s ∈ S} wt (x + s)` (SI, Def. Reduced Weight).
* `IsLinearConfined S σ swt wt γ α`: every error `E` with `|E|_R ≤ γ` has
  `α |E|_R ≤ |σ(E)|` (SI, Def. Confinement).
* `IsGreedyRun`, `IsLocalGreedyDecoder`: an `(s, c)`-local greedy decoder applies corrections of
  weight at most `c`, each strictly decreasing the syndrome weight, and succeeds on every error of
  reduced weight at most `s` (SI, Def. Local Greedy Decoder).
* `reducedWeight_le_mul_of_isLocalGreedyDecoder`, `isLinearConfined_of_isLocalGreedyDecoder`:
  an `(s, c)`-local greedy decoder gives `|E|_R ≤ c |σ(E)|`, that is `(s, 1/c)`-linear
  confinement (SI, Lemma "Local greedy decoders imply confinement").

**Local fix (syndrome weight in confinement):** the source's Def. Confinement writes
`|σ(E)|_R ≥ α |E|_R`, applying the reduced weight to a syndrome; its proof of the greedy lemma
uses the plain syndrome weight `|σ(E)|`, which is what is formalized. Documented in
`docs/paper-gaps/xu24_hgp_homomorphic_gadgets.tex`.

## Soundness gives single-shot state preparation (arXiv:2407.18490, App. D)

* `checkReducedWeight H e = min {|e*| : H e* = H e}` (App. D, Def. Reduced weight).
* `IsSingleShotPrep H dec q f`: one round of measurement with the decoder `dec` leaves, for every
  error `E₀` and every syndrome error `s_e` with `2 |s_e| < q`, a residual error of reduced
  weight at most `f (2 |s_e|)` (App. D, Def. Single-shot state preparation, with `q` the paper's
  bound doubled so that it stays a natural number).
* `isSingleShotPrep_of_isSound`: a `(t, f)`-sound check matrix `H` with metachecks `M` exact below
  the single-shot distance `d_SS` admits the two-stage protocol `singleShotDecode H M` as a
  `(min t d_SS, f)` single-shot preparation protocol; in the paper's normalization
  `q = ½ min {t, d_SS}` (App. D, Lemma "Soundness is sufficient for single-shot state
  preparation").

**Local fix (typos in App. D):** the proof of the lemma writes `|H_Z E|` where the measured checks
are `H_X`, writes `|E|^r` for the reduced weight `|E|_{H_X}`, and the lemma's statement names
`|1⟩_L` where the mirrored case prepares `|+⟩_L`; the soundness function is used only through its
monotonicity. Documented in `docs/paper-gaps/xu24_hgp_homomorphic_gadgets.tex`.
-/

open Finset Matrix

namespace FTQC.Greedy

/-! ### Reduced weight and linear confinement -/

section Confinement

variable {G R : Type*} [AddCommGroup G] [AddCommGroup R]

/-- The **reduced weight** `|x|_R = min_{s ∈ S} |x s|` of an error modulo the stabilizers
(arXiv:2308.08648, SI, Def. Reduced Weight). -/
noncomputable def reducedWeight (S : AddSubgroup G) (wt : G → ℕ) (x : G) : ℕ :=
  ⨅ s : S, wt (x + s)

theorem reducedWeight_le (S : AddSubgroup G) (wt : G → ℕ) (x : G) {s : G} (hs : s ∈ S) :
    reducedWeight S wt x ≤ wt (x + s) :=
  ciInf_le (OrderBot.bddBelow _) (⟨s, hs⟩ : S)

theorem reducedWeight_le_self (S : AddSubgroup G) (wt : G → ℕ) (x : G) :
    reducedWeight S wt x ≤ wt x := by
  simpa using reducedWeight_le S wt x S.zero_mem

/-- The reduced weight is attained. -/
theorem exists_reducedWeight_eq (S : AddSubgroup G) (wt : G → ℕ) (x : G) :
    ∃ s ∈ S, wt (x + s) = reducedWeight S wt x := by
  obtain ⟨⟨s, hs⟩, h⟩ := Nat.sInf_mem (Set.range_nonempty fun s : S => wt (x + s))
  exact ⟨s, hs, h⟩

/-- A code has **`(γ, α)`-linear confinement** if every error `E` of reduced weight at most `γ`
has `α |E|_R ≤ |σ(E)|` (arXiv:2308.08648, SI, Def. Confinement; the syndrome is weighed by
`swt`, see the module docstring). -/
def IsLinearConfined (S : AddSubgroup G) (σ : G →+ R) (swt : R → ℕ) (wt : G → ℕ) (γ : ℕ)
    (α : ℝ) : Prop :=
  ∀ E : G, reducedWeight S wt E ≤ γ → α * reducedWeight S wt E ≤ swt (σ E)

/-- A **greedy run** on the error `E`: a list of corrections `C₁, …, C_t`, each of weight at most
`c`, such that adding `C_i` to the current state `E + C₁ + ⋯ + C_{i-1}` strictly decreases the
syndrome weight (arXiv:2308.08648, SI, Def. Local Greedy Decoder). -/
structure IsGreedyRun (σ : G →+ R) (swt : R → ℕ) (wt : G → ℕ) (c : ℕ) (E : G) (Cs : List G) :
    Prop where
  wt_le : ∀ C ∈ Cs, wt C ≤ c
  decrease : ∀ i < Cs.length,
    swt (σ (E + (Cs.take (i + 1)).sum)) < swt (σ (E + (Cs.take i).sum))

/-- An **`(s, c)`-local greedy decoder** (arXiv:2308.08648, SI, Def. Local Greedy Decoder): from
the syndrome of `E` it produces a greedy run on `E` with corrections of weight at most `c`, and
whenever `|E|_R ≤ s` the total correction returns `E` to the stabilizer group. -/
def IsLocalGreedyDecoder (S : AddSubgroup G) (σ : G →+ R) (swt : R → ℕ) (wt : G → ℕ) (s c : ℕ)
    (dec : R → List G) : Prop :=
  ∀ E : G, IsGreedyRun σ swt wt c E (dec (σ E)) ∧
    (reducedWeight S wt E ≤ s → E + (dec (σ E)).sum ∈ S)

/-- Along a greedy run the syndrome weight drops by at least one per step; in particular the
number of steps is at most the initial syndrome weight. -/
theorem IsGreedyRun.length_le {σ : G →+ R} {swt : R → ℕ} {wt : G → ℕ} {c : ℕ} {E : G}
    {Cs : List G} (h : IsGreedyRun σ swt wt c E Cs) : Cs.length ≤ swt (σ E) := by
  have key : ∀ i ≤ Cs.length, swt (σ (E + (Cs.take i).sum)) + i ≤ swt (σ E) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have := h.decrease i (by omega)
      have := ih (by omega)
      omega
  have := key Cs.length le_rfl
  omega

/-- A sum of corrections of weight at most `c` has weight at most `c` times their number. -/
theorem wt_sum_le {wt : G → ℕ} (wt_zero : wt 0 = 0) (wt_add : ∀ x y, wt (x + y) ≤ wt x + wt y)
    {c : ℕ} {Cs : List G} (hC : ∀ C ∈ Cs, wt C ≤ c) : wt Cs.sum ≤ c * Cs.length := by
  induction Cs with
  | nil => simp [wt_zero]
  | cons C Cs ih =>
    rw [List.sum_cons, List.length_cons]
    have h1 := hC C List.mem_cons_self
    have h2 := ih fun C' hC' => hC C' (List.mem_cons_of_mem _ hC')
    have := wt_add C Cs.sum
    nlinarith

/-- **Local greedy decoders bound the reduced weight by the syndrome weight**
(arXiv:2308.08648, SI, proof of Lemma "Local greedy decoders imply confinement"): if `dec` is an
`(s, c)`-local greedy decoder, every error with `|E|_R ≤ s` has `|E|_R ≤ c |σ(E)|`. -/
theorem reducedWeight_le_mul_of_isLocalGreedyDecoder {S : AddSubgroup G} {σ : G →+ R}
    {swt : R → ℕ} {wt : G → ℕ} (wt_zero : wt 0 = 0)
    (wt_add : ∀ x y, wt (x + y) ≤ wt x + wt y) (wt_neg : ∀ x, wt (-x) = wt x) {s c : ℕ}
    {dec : R → List G} (hdec : IsLocalGreedyDecoder S σ swt wt s c dec) {E : G}
    (hE : reducedWeight S wt E ≤ s) : reducedWeight S wt E ≤ c * swt (σ E) := by
  obtain ⟨hrun, hsucc⟩ := hdec E
  have hS := hsucc hE
  have h1 := reducedWeight_le S wt E (S.neg_mem hS)
  rw [neg_add, ← add_assoc, add_neg_cancel, zero_add, wt_neg] at h1
  have h2 := wt_sum_le wt_zero wt_add hrun.wt_le
  have h3 := Nat.mul_le_mul_left c hrun.length_le
  omega

/-- **Local greedy decoders imply confinement** (arXiv:2308.08648, SI, Lemma "Local greedy
decoders imply confinement"): an `(s, c)`-local greedy decoder with `c > 0` gives
`(s, 1/c)`-linear confinement. -/
theorem isLinearConfined_of_isLocalGreedyDecoder {S : AddSubgroup G} {σ : G →+ R}
    {swt : R → ℕ} {wt : G → ℕ} (wt_zero : wt 0 = 0)
    (wt_add : ∀ x y, wt (x + y) ≤ wt x + wt y) (wt_neg : ∀ x, wt (-x) = wt x) {s c : ℕ}
    (hc : 0 < c) {dec : R → List G} (hdec : IsLocalGreedyDecoder S σ swt wt s c dec) :
    IsLinearConfined S σ swt wt s (1 / c) := by
  intro E hE
  have h := reducedWeight_le_mul_of_isLocalGreedyDecoder wt_zero wt_add wt_neg hdec hE
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  rw [one_div, inv_mul_le_iff₀ hc']
  exact_mod_cast h

end Confinement

/-! ### Soundness gives single-shot state preparation -/

section SingleShotPrep

variable {ι ρ μ : Type*} [Fintype ι] [Fintype ρ]

/-- The **reduced weight with respect to a check matrix**, `|e|_H = min {|e*| : H e* = H e}`
(arXiv:2407.18490, App. D, Def. Reduced weight). -/
noncomputable def checkReducedWeight (H : Matrix ρ ι F2) (e : ι → F2) : ℕ :=
  sInf {w | ∃ e' : ι → F2, H *ᵥ e' = H *ᵥ e ∧ hammingNorm e' = w}

omit [Fintype ρ] in
theorem checkReducedWeight_le {H : Matrix ρ ι F2} {e e' : ι → F2} (h : H *ᵥ e' = H *ᵥ e) :
    checkReducedWeight H e ≤ hammingNorm e' :=
  Nat.sInf_le ⟨e', h, rfl⟩

/-- A check matrix is `(t, f)`-sound in the sense of `IsSound` exactly when every error whose
syndrome has weight less than `t` has `|e|_H ≤ f (|H e|)` (arXiv:2407.18490, App. D,
Def. Soundness, eq. (soundness_eq)). -/
theorem isSound_iff_checkReducedWeight_le (H : Matrix ρ ι F2) (t : ℕ) (f : ℕ → ℕ) :
    IsSound H t f ↔ ∀ e : ι → F2, hammingNorm (H *ᵥ e) < t →
      checkReducedWeight H e ≤ f (hammingNorm (H *ᵥ e)) := by
  constructor
  · intro h e he
    obtain ⟨e', he', hw⟩ := h e he
    exact (checkReducedWeight_le he').trans hw
  · intro h e he
    obtain ⟨e', he', hw⟩ : checkReducedWeight H e ∈
        {w | ∃ e' : ι → F2, H *ᵥ e' = H *ᵥ e ∧ hammingNorm e' = w} :=
      Nat.sInf_mem ⟨_, e, rfl, rfl⟩
    exact ⟨e', he', hw ▸ h e he⟩

/-- A one-round preparation protocol with decoder `dec` (measured syndrome ↦ correction) is
**`(q, f)` single-shot** (arXiv:2407.18490, App. D, Def. Single-shot state preparation): for every
error `E₀` present before the round and every syndrome error `s_e` with `2 |s_e| < q`, the
residual error `E₀ + dec (H E₀ + s_e)` has reduced weight at most `f (2 |s_e|)` with respect to
the measured checks `H`. The bound `q` is twice the paper's `q`. -/
def IsSingleShotPrep (H : Matrix ρ ι F2) (dec : (ρ → F2) → ι → F2) (q : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ (e : ι → F2) (u : ρ → F2), 2 * hammingNorm u < q →
    checkReducedWeight H (e + dec (H *ᵥ e + u)) ≤ f (2 * hammingNorm u)

/-- **Soundness is sufficient for single-shot state preparation** (arXiv:2407.18490, App. D,
Lemma (soundness_imply_singleshot)). If `H` is `(t, f)`-sound with `f` monotone, and its
metachecks `M` are exact below the single-shot distance `d_SS` (every vector of weight less than
`d_SS` passing the metachecks is a syndrome), then the two-stage protocol `singleShotDecode H M`
(repair the syndrome by a minimum-weight vector with the observed metasyndrome, then match the
repaired syndrome) is a `(min t d_SS, f)` single-shot preparation protocol; in the paper's
normalization, `q = ½ min {t, d_SS}`. -/
theorem isSingleShotPrep_of_isSound {H : Matrix ρ ι F2} {M : Matrix μ ρ F2} {t dSS : ℕ}
    {f : ℕ → ℕ} (hM : IsMetacheck M H) (hex : IsExactBelow M H dSS) (hsound : IsSound H t f)
    (hf : Monotone f) : IsSingleShotPrep H (singleShotDecode H M) (min t dSS) f := by
  intro e u hu
  have hut : 2 * hammingNorm u < t := lt_of_lt_of_le hu (min_le_left _ _)
  have huw : 2 * hammingNorm u < dSS := lt_of_lt_of_le hu (min_le_right _ _)
  obtain ⟨_, hwt⟩ := singleShot_residual_syndrome hM hex e u huw
  have h := (isSound_iff_checkReducedWeight_le H t f).1 hsound
    (e + singleShotDecode H M (H *ᵥ e + u)) (by omega)
  exact h.trans (hf hwt)

/-- In the protocol of `isSingleShotPrep_of_isSound` no logical failure is declared: the repaired
syndrome is a syndrome of `H`, matched exactly by the correction (arXiv:2407.18490, App. D, first
step of the proof of Lemma (soundness_imply_singleshot)). -/
theorem singleShotDecode_matches_of_isExactBelow {H : Matrix ρ ι F2} {M : Matrix μ ρ F2}
    {dSS : ℕ} (hM : IsMetacheck M H) (hex : IsExactBelow M H dSS) (e : ι → F2) (u : ρ → F2)
    (hu : 2 * hammingNorm u < dSS) :
    H *ᵥ singleShotDecode H M (H *ᵥ e + u) = singleShotRepair M (H *ᵥ e + u) :=
  (singleShot_residual_syndrome hM hex e u hu).1

end SingleShotPrep

end FTQC.Greedy
