/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.InfoTheoretic
import FTQCLean.Stabilizer.PrimePower

/-!
# Quantum secret sharing

A *quantum secret sharing scheme* (Cleve-Gottesman-Lo 1999) encodes a quantum secret, a state of
the logical system `k`, into `n` shares, the sites of a register, by an encoder `U` of a quantum
code `Q`. A set `A` of shares is *authorized* if a quantum channel acting on the shares of `A`
alone restores every encoded state, and *unauthorized* if the reduced state on `A` does not depend
on the secret. A `((t, n))` *threshold scheme* is one in which every set of at least `t` shares is
authorized and every set of fewer than `t` shares is unauthorized.

Because the encoding is an isometry (a *pure-state* scheme), the two notions are complementary:
by the information-theoretic form of the error-correction conditions
(`QCode.exists_recovery_traceOut_iff`, Gottesman Section 9.3), the shares of `A` can recover the
secret exactly when the shares outside `A` learn nothing about it. With no-cloning this gives the
structure theory of Cleve-Gottesman-Lo and Gottesman: authorized sets are closed under supersets,
no two disjoint sets are both authorized, no set is both authorized and unauthorized, a threshold
scheme is exactly a code of distance at least `max t (n - t + 1)`, and a pure-state
`((t, n))` threshold scheme for a secret of dimension at least two has exactly `n = 2 t - 1`
shares.

Polynomial codes over `GF(q)` (quantum Reed-Solomon codes, Gottesman Definition 8.9) with
parameters `(2 t - 1, t, 1)` have distance `t`, and therefore are `((t, 2 t - 1))` threshold
schemes sharing one `q`-dimensional secret. The smallest example, the `((2, 3))` scheme on three
qutrits of Cleve-Gottesman-Lo,
`|0⟩ ↦ |000⟩ + |111⟩ + |222⟩`, `|1⟩ ↦ |012⟩ + |120⟩ + |201⟩`, `|2⟩ ↦ |021⟩ + |102⟩ + |210⟩`,
uses the node `0`, which the polynomial codes of the library exclude, and is verified directly:
every single share is in the maximally mixed state whatever the secret, and any two shares
recover it.

Sources:
* R. Cleve, D. Gottesman, H.-K. Lo, *How to share a quantum secret*, Phys. Rev. Lett. 83, 648
  (1999): the definition of threshold schemes, the no-cloning bound `n ≤ 2 t - 1`, the qutrit
  `((2, 3))` scheme, and the polynomial-code construction.
* D. Gottesman, *Theory of quantum secret sharing*, Phys. Rev. A 61, 042311 (2000): for pure-state
  schemes a set is authorized exactly when its complement is unauthorized.
* C. Crépeau, D. Gottesman, A. Smith, *Secure multi-party quantum computation*, STOC 2002:
  verifiable quantum secret sharing with polynomial codes requires and achieves `n > 4 t`.
* Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 21.3 (title only),
  Section 9.3 (complementary channels), Section 8.3 (polynomial codes).

## Main definitions

* `QCode.CanRecover U A`: the shares of `A` can restore every state encoded by `U`.
* `QCode.LearnsNothing Q A`: the reduced state on the shares of `A` is the same for every
  normalized codeword.
* `QCode.IsThresholdScheme U t`: the `((t, n))` threshold property.
* `QutritSharing.encoder`: the `((2, 3))` qutrit scheme.

## Main statements

* `QCode.canRecover_iff_learnsNothing_compl`, `QCode.learnsNothing_iff_canRecover_compl`:
  **authorized ⇔ complement unauthorized** for pure-state schemes (Gottesman 2000).
* `QCode.CanRecover.mono`, `QCode.LearnsNothing.anti`: monotonicity of the access structure.
* `QCode.not_learnsNothing_of_canRecover`, `QCode.not_canRecover_of_disjoint`: no set is both
  authorized and unauthorized, and two disjoint sets are never both authorized (no-cloning).
* `QCode.isThresholdScheme_iff_distGE`: threshold schemes are the codes of distance at least
  `t` and at least `n + 1 - t`.
* `QCode.IsThresholdScheme.card_lt`, `QCode.IsThresholdScheme.le_card`,
  `QCode.IsThresholdScheme.card_add_one_eq`: **`n < 2 t`** (Cleve-Gottesman-Lo), `t ≤ n`, and
  in fact `n + 1 = 2 t` for a pure-state threshold scheme.
* `FieldStabCode.isThresholdScheme_polynomialCode`, `FieldStabCode.exists_isThresholdScheme`:
  polynomial codes give `((t, 2 t - 1))` threshold schemes.
* `QCode.four_mul_add_one_le_card_of_corrects`: **`n > 4 t`** for verifiable quantum secret
  sharing: a code correcting `t` arbitrary share errors has at least `4 t + 1` shares
  (Crépeau-Gottesman-Smith 2002); `QCode.learnsNothing_of_corrects`,
  `QCode.canRecover_of_corrects`: its access structure.
* `FieldStabCode.corrects_polynomialCode_iff`, `FieldStabCode.exists_corrects_polynomialCode_iff`:
  polynomial codes correct `t` errors exactly when `2 t + 1 ≤ k₁ ≤ n - 2 t`, possible exactly
  when `n ≥ 4 t + 1`.
* `QutritSharing.expectation_place`, `QutritSharing.regionMatrix_eq`: each share of the qutrit
  scheme is maximally mixed; `QutritSharing.canRecover_pair`: any two shares recover the
  secret; `QutritSharing.isThresholdScheme`: it is a `((2, 3))` threshold scheme.
-/

open Matrix KrausFamily

namespace QCode

section Access

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {Q : QCode (∀ i, X i)} {k : Type} [Fintype k] [DecidableEq k]

/-- **Authorized sets** (Cleve-Gottesman-Lo 1999): the shares of `A` can reconstruct the secret
encoded by `U`, that is, some quantum channel acting on the shares of `A` alone restores every
encoded state after the other shares have been discarded. -/
def CanRecover (U : Encoder Q k) (A : Finset ι) : Prop :=
  ∃ D : KrausFamily (∀ i : {i // i ∉ Aᶜ}, X i) k, D.IsTP ∧
    ∀ ρ, D.map ((traceOut Aᶜ).map (U.toMatrix * ρ * U.toMatrixᴴ)) = ρ

/-- **Unauthorized sets** (Cleve-Gottesman-Lo 1999): the shares of `A` learn nothing about the
secret, that is, the reduced state on `A` is the same for all normalized codewords. Without
normalization: the partial trace of `|ψ⟩⟨ψ|` over the shares outside `A` is `⟨ψ, ψ⟩` times a
fixed operator. -/
def LearnsNothing (Q : QCode (∀ i, X i)) (A : Finset ι) : Prop :=
  ∃ ρ₀ : Matrix (∀ i : {i // i ∈ A}, X i) (∀ i : {i // i ∈ A}, X i) ℂ, ∀ ψ ∈ Q,
    ManyBody.regionMatrix (vecMulVec ψ (star ψ)) A = (star ψ ⬝ᵥ ψ) • ρ₀

/-- A set is unauthorized exactly when the code detects every operator acting on it
(Gottesman, Proposition 2.12). -/
theorem learnsNothing_iff_detects {A : Finset ι} :
    LearnsNothing Q A ↔ Detects Q (ManyBody.supportedOperators X A) :=
  detects_supportedOperators_iff_regionMatrix.symm

/-- A set is authorized exactly when the code detects every operator acting on its complement
(Gottesman, Theorem 9.5 for erasures). -/
theorem canRecover_iff_detects [Nonempty k] (U : Encoder Q k) (A : Finset ι) :
    CanRecover U A ↔ Detects Q (ManyBody.supportedOperators X Aᶜ) :=
  exists_recovery_traceOut_iff_detects U Aᶜ

/-- **Pure-state schemes: authorized ⇔ complement unauthorized** (Gottesman, *Theory of quantum
secret sharing*, 2000, Theorem 1; Cleve-Gottesman-Lo 1999): the shares of `A` can recover the
secret exactly when the shares outside `A` learn nothing about it. -/
theorem canRecover_iff_learnsNothing_compl [Nonempty k] (U : Encoder Q k) (A : Finset ι) :
    CanRecover U A ↔ LearnsNothing Q Aᶜ := by
  rw [canRecover_iff_detects, learnsNothing_iff_detects]

/-- The shares of `A` learn nothing exactly when the remaining shares can recover the secret. -/
theorem learnsNothing_iff_canRecover_compl [Nonempty k] (U : Encoder Q k) (A : Finset ι) :
    LearnsNothing Q A ↔ CanRecover U Aᶜ := by
  rw [canRecover_iff_learnsNothing_compl, compl_compl]

omit [∀ i, DecidableEq (X i)] in
/-- Subsets of unauthorized sets are unauthorized. -/
theorem LearnsNothing.anti {A B : Finset ι} (h : LearnsNothing Q A) (hBA : B ⊆ A) :
    LearnsNothing Q B := by
  classical
  rw [learnsNothing_iff_detects] at h ⊢
  exact h.mono (SetLike.coe_subset_coe.mpr (ManyBody.supportedOperators_mono hBA))

/-- Supersets of authorized sets are authorized. -/
theorem CanRecover.mono [Nonempty k] {U : Encoder Q k} {A B : Finset ι} (h : CanRecover U A)
    (hAB : A ⊆ B) : CanRecover U B := by
  rw [canRecover_iff_learnsNothing_compl] at h ⊢
  exact h.anti (Finset.compl_subset_compl.mpr hAB)

omit [∀ i, DecidableEq (X i)] in
/-- The empty set of shares learns nothing. -/
theorem learnsNothing_empty (Q : QCode (∀ i, X i)) : LearnsNothing Q ∅ := by
  classical
  exact learnsNothing_iff_detects.mpr (distGE_one Q ∅ (by simp))

/-- All the shares together recover the secret. -/
theorem canRecover_univ [Nonempty k] (U : Encoder Q k) : CanRecover U Finset.univ := by
  rw [canRecover_iff_learnsNothing_compl, Finset.compl_univ]
  exact learnsNothing_empty Q

/-- **No set of shares is both authorized and unauthorized** for a secret of dimension at least
two: otherwise both the set and its complement could recover the secret (no-cloning). -/
theorem not_learnsNothing_of_canRecover [Nonempty k] (U : Encoder Q k)
    (hk : 2 ≤ Fintype.card k) {A : Finset ι} (h : CanRecover U A) : ¬ LearnsNothing Q A := by
  intro h'
  rw [canRecover_iff_detects] at h
  rw [learnsNothing_iff_detects] at h'
  have := finrank_le_one_of_detects_compl h' h
  rw [U.finrank_eq] at this
  omega

/-- **No-cloning for secret sharing** (Cleve-Gottesman-Lo 1999): two disjoint sets of shares
cannot both recover a secret of dimension at least two. -/
theorem not_canRecover_of_disjoint [Nonempty k] (U : Encoder Q k) (hk : 2 ≤ Fintype.card k)
    {A B : Finset ι} (hAB : Disjoint A B) (hA : CanRecover U A) : ¬ CanRecover U B := by
  intro hB
  have hc : CanRecover U Aᶜ := hB.mono (Finset.subset_compl_iff_disjoint_left.mpr hAB)
  rw [← learnsNothing_iff_canRecover_compl] at hc
  exact not_learnsNothing_of_canRecover U hk hA hc

/-- No set of shares can recover a secret of dimension at least two if its complement can. -/
theorem not_canRecover_compl [Nonempty k] (U : Encoder Q k) (hk : 2 ≤ Fintype.card k)
    {A : Finset ι} (hA : CanRecover U A) : ¬ CanRecover U Aᶜ :=
  not_canRecover_of_disjoint U hk disjoint_compl_right hA

end Access

section Threshold

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {Q : QCode (∀ i, X i)} {k : Type} [Fintype k] [DecidableEq k]

/-- A **`((t, n))` threshold scheme** (Cleve-Gottesman-Lo 1999), `n` being the number of sites:
every set of at least `t` shares can recover the secret, and every set of fewer than `t` shares
learns nothing about it. -/
structure IsThresholdScheme (U : Encoder Q k) (t : ℕ) : Prop where
  /-- Every set of at least `t` shares is authorized. -/
  canRecover : ∀ A : Finset ι, t ≤ A.card → CanRecover U A
  /-- Every set of fewer than `t` shares is unauthorized. -/
  learnsNothing : ∀ A : Finset ι, A.card < t → LearnsNothing Q A

/-- **Threshold schemes are codes of large distance**: an encoder gives a `((t, n))` threshold
scheme exactly when the code has distance at least `t` (fewer than `t` shares learn nothing) and
at least `n + 1 - t` (the erasure of the at most `n - t` shares outside an authorized set is
correctable). -/
theorem isThresholdScheme_iff_distGE [Nonempty k] (U : Encoder Q k) (t : ℕ) :
    IsThresholdScheme U t ↔ DistGE Q t ∧ DistGE Q (Fintype.card ι + 1 - t) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun S hS ↦ learnsNothing_iff_detects.mp (h₂ S hS), fun S hS ↦ ?_⟩
    have hA := h₁ Sᶜ (by rw [Finset.card_compl]; omega)
    rwa [canRecover_iff_detects, compl_compl] at hA
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun A hA ↦ ?_, fun A hA ↦ learnsNothing_iff_detects.mpr (h₁ A hA)⟩
    rw [canRecover_iff_detects]
    have := A.card_le_univ
    exact h₂ Aᶜ (by rw [Finset.card_compl]; omega)

/-- **The no-cloning bound** (Cleve-Gottesman-Lo 1999): a `((t, n))` threshold scheme sharing a
secret of dimension at least two has `n < 2 t`, since otherwise two disjoint sets of `t` shares
would both recover the secret. -/
theorem IsThresholdScheme.card_lt [Nonempty k] {U : Encoder Q k} {t : ℕ}
    (h : IsThresholdScheme U t) (hk : 2 ≤ Fintype.card k) : Fintype.card ι < 2 * t :=
  card_lt_of_threshold (by rwa [U.finrank_eq]) fun A hA ↦
    (canRecover_iff_detects U A).mp (h.canRecover A hA.ge)

/-- A threshold scheme sharing a secret of dimension at least two has a threshold of at most the
number of shares: otherwise even all the shares together would learn nothing. -/
theorem IsThresholdScheme.le_card [Nonempty k] {U : Encoder Q k} {t : ℕ}
    (h : IsThresholdScheme U t) (hk : 2 ≤ Fintype.card k) : t ≤ Fintype.card ι := by
  by_contra hlt
  have hU := h.learnsNothing Finset.univ (by rw [Finset.card_univ]; omega)
  exact not_learnsNothing_of_canRecover U hk (canRecover_univ U) hU

/-- **Pure-state threshold schemes have `n = 2 t - 1` shares** (Gottesman 2000, Cleve-Gottesman-Lo
1999): besides `n < 2 t`, if `n + 1 < 2 t` then a set of `t - 1` shares, which learns nothing,
would have a complement of fewer than `t` shares that both recovers the secret (complementarity)
and learns nothing about it. -/
theorem IsThresholdScheme.card_add_one_eq [Nonempty k] {U : Encoder Q k} {t : ℕ}
    (h : IsThresholdScheme U t) (hk : 2 ≤ Fintype.card k) : Fintype.card ι + 1 = 2 * t := by
  have h₁ := h.card_lt hk
  have h₂ := h.le_card hk
  by_contra hne
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
    (n := t - 1) (by rw [Finset.card_univ]; omega)
  have hrec : CanRecover U Aᶜ :=
    (learnsNothing_iff_canRecover_compl U A).mp (h.learnsNothing A (by omega))
  have hno : LearnsNothing Q Aᶜ := h.learnsNothing Aᶜ (by rw [Finset.card_compl]; omega)
  exact not_learnsNothing_of_canRecover U hk hrec hno

/-- In a threshold scheme every set of shares is either authorized or unauthorized, and the
complement of an authorized set is unauthorized. -/
theorem IsThresholdScheme.learnsNothing_compl [Nonempty k] {U : Encoder Q k} {t : ℕ}
    (h : IsThresholdScheme U t) {A : Finset ι} (hA : t ≤ A.card) : LearnsNothing Q Aᶜ :=
  (canRecover_iff_learnsNothing_compl U A).mp (h.canRecover A hA)

end Threshold

end QCode

/-! ### Polynomial codes as threshold schemes -/

namespace FieldStabCode

open QCode

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod p) F] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Polynomial codes are threshold schemes** (Cleve-Gottesman-Lo 1999): over `GF(q)`, with
`n = 2 t - 1` distinct nonzero nodes `α`, the polynomial code with parameters `(n, t, 1)`
(Gottesman, Definition 8.9) shares one `q`-dimensional secret as a `((t, 2 t - 1))` threshold
scheme. Its distance is `min (n - t + 1) t = t` (Theorem 8.8), so any `t - 1` shares learn
nothing and the erasure of any `t - 1` shares is correctable. -/
theorem isThresholdScheme_polynomialCode {α : ι → F} (hinj : Function.Injective α)
    (h0 : ∀ i, α i ≠ 0) {t : ℕ} (ht : 1 ≤ t) (hn : Fintype.card ι + 1 = 2 * t) {k : Type}
    [Fintype k] [DecidableEq k] [Nonempty k]
    (U : Encoder (polynomialCode (p := p) α h0 t 1 ht).codeSpace k) :
    IsThresholdScheme (X := fun _ : ι ↦ F) U t := by
  have hP := (hasParams_codeSpace_polynomialCode (p := p) (h0 := h0) (hk := ht) hinj
    (by omega)).distGE
  rw [show min (Fintype.card ι - t + 1) (t - 1 + 1) = t by omega] at hP
  rw [isThresholdScheme_iff_distGE, show Fintype.card ι + 1 - t = t by omega]
  exact ⟨hP, hP⟩

/-- The polynomial threshold scheme shares one `q`-dimensional secret. -/
theorem finrank_polynomialCode_threshold {α : ι → F} (hinj : Function.Injective α)
    (h0 : ∀ i, α i ≠ 0) {t : ℕ} (ht : 1 ≤ t) (hn : t ≤ Fintype.card ι) :
    Module.finrank ℂ (polynomialCode (p := p) α h0 t 1 ht).codeSpace = Fintype.card F := by
  rw [finrank_codeSpace_polynomialCode hinj hn, pow_one]

/-- **Existence of `((t, 2 t - 1))` threshold schemes** (Cleve-Gottesman-Lo 1999): whenever the
field `GF(q)` has `2 t - 1` distinct nonzero elements, some encoder of a `q`-dimensional secret
into `2 t - 1` shares of dimension `q` is a `((t, 2 t - 1))` threshold scheme. -/
theorem exists_isThresholdScheme {α : ι → F} (hinj : Function.Injective α) (h0 : ∀ i, α i ≠ 0)
    {t : ℕ} (ht : 1 ≤ t) (hn : Fintype.card ι + 1 = 2 * t) :
    ∃ U : Encoder (polynomialCode (p := p) α h0 t 1 ht).codeSpace
        (Fin (Module.finrank ℂ (polynomialCode (p := p) α h0 t 1 ht).codeSpace)),
      IsThresholdScheme (X := fun _ : ι ↦ F) U t ∧
        Module.finrank ℂ (polynomialCode (p := p) α h0 t 1 ht).codeSpace = Fintype.card F := by
  obtain ⟨V, hV, hQV⟩ := Submodule.exists_isometry_range_eq
    (polynomialCode (p := p) α h0 t 1 ht).codeSpace
  have hF := finrank_polynomialCode_threshold (p := p) hinj h0 ht (by omega)
  have : Nonempty (Fin (Module.finrank ℂ (polynomialCode (p := p) α h0 t 1 ht).codeSpace)) :=
    ⟨⟨0, by rw [hF]; exact Fintype.card_pos⟩⟩
  exact ⟨⟨V, hV, hQV⟩, isThresholdScheme_polynomialCode hinj h0 ht hn _, hF⟩

end FieldStabCode

/-! ### Verifiable quantum secret sharing: `n > 4 t`

In verifiable quantum secret sharing and secure multiparty quantum computation
(Crépeau-Gottesman-Smith 2002) up to `t` of the `n` players may be cheaters, who can replace
their shares arbitrarily; the honest players must still be able to reconstruct the secret, so the
sharing code must correct every error on `t` sites. Such a code has distance at least `2 t + 1`,
and the no-cloning (Singleton) bound `n > 2 (d - 1)` then forces `n > 4 t`. Polynomial codes
achieve this: the code with parameters `(n, k₁, 1)` corrects `t` errors exactly when
`2 t + 1 ≤ k₁ ≤ n - 2 t`, which is possible exactly when `n ≥ 4 t + 1`. -/

namespace QCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {Q : QCode (∀ i, X i)} {k : Type} [Fintype k] [DecidableEq k]

/-- **The `n > 4 t` bound** (Crépeau-Gottesman-Smith 2002): a code of dimension at least two
that corrects every error on `t` sites has at least `4 t + 1` sites. -/
theorem four_mul_add_one_le_card_of_corrects (hK : 2 ≤ Module.finrank ℂ Q) {t : ℕ}
    (h : Corrects Q (ManyBody.weightAtMostOperators X t : Set (Matrix (∀ i, X i) (∀ i, X i) ℂ))) :
    4 * t + 1 ≤ Fintype.card ι := by
  have hd : DistGE Q (2 * t + 1) := distGE_iff_corrects_siteErrors.mpr h
  have := two_mul_add_one_le_card_of_distGE (δ := 2 * t) hK hd
  omega

/-- In a sharing scheme correcting `t` arbitrary errors, every set of at most `2 t` shares learns
nothing about the secret. -/
theorem learnsNothing_of_corrects {t : ℕ}
    (h : Corrects Q (ManyBody.weightAtMostOperators X t : Set (Matrix (∀ i, X i) (∀ i, X i) ℂ)))
    {A : Finset ι}
    (hA : A.card ≤ 2 * t) : LearnsNothing Q A :=
  learnsNothing_iff_detects.mpr (distGE_iff_corrects_siteErrors.mpr h A (by omega))

/-- In a sharing scheme correcting `t` arbitrary errors, every set of all but at most `2 t`
shares can recover the secret. -/
theorem canRecover_of_corrects [Nonempty k] (U : Encoder Q k) {t : ℕ}
    (h : Corrects Q (ManyBody.weightAtMostOperators X t : Set (Matrix (∀ i, X i) (∀ i, X i) ℂ)))
    {A : Finset ι}
    (hA : Fintype.card ι ≤ A.card + 2 * t) : CanRecover U A := by
  rw [canRecover_iff_learnsNothing_compl]
  exact learnsNothing_of_corrects h (by rw [Finset.card_compl]; omega)

end QCode

namespace FieldStabCode

open QCode

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod p) F] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Polynomial codes correcting `t` errors**: the polynomial code with parameters
`(n, k₁, 1)` corrects every error on `t` sites exactly when `2 t + 1 ≤ k₁` (the distance `k₁` of
`C₂`) and `k₁ + 2 t ≤ n` (the distance `n - k₁ + 1` of the Reed-Solomon code `C₁`). -/
theorem corrects_polynomialCode_iff {α : ι → F} (hinj : Function.Injective α)
    (h0 : ∀ i, α i ≠ 0) {k₁ : ℕ} (hk : 1 ≤ k₁) (hn : k₁ ≤ Fintype.card ι) {t : ℕ} :
    Corrects (polynomialCode (p := p) α h0 k₁ 1 hk).codeSpace
        (ManyBody.weightAtMostOperators (fun _ : ι ↦ F) t : Set (Matrix (ι → F) (ι → F) ℂ)) ↔
      2 * t + 1 ≤ k₁ ∧ k₁ + 2 * t ≤ Fintype.card ι := by
  rw [← distGE_iff_corrects_siteErrors, ← QCode.le_distance_iff, distance_codeSpace,
    distance_polynomialCode hinj le_rfl hn, Nat.cast_le, le_min_iff]
  omega

/-- **Polynomial verifiable secret sharing exists exactly when `n > 4 t`**: some polynomial code
with parameters `(n, k₁, 1)` corrects every error on `t` sites if and only if `4 t + 1 ≤ n`; the
choice `k₁ = 2 t + 1` works (Crépeau-Gottesman-Smith 2002). -/
theorem exists_corrects_polynomialCode_iff {α : ι → F} (hinj : Function.Injective α)
    (h0 : ∀ i, α i ≠ 0) {t : ℕ} :
    (∃ (k₁ : ℕ) (hk : 1 ≤ k₁), k₁ ≤ Fintype.card ι ∧
        Corrects (polynomialCode (p := p) α h0 k₁ 1 hk).codeSpace
          (ManyBody.weightAtMostOperators (fun _ : ι ↦ F) t : Set (Matrix (ι → F) (ι → F) ℂ))) ↔
      4 * t + 1 ≤ Fintype.card ι := by
  constructor
  · rintro ⟨k₁, hk, hn, h⟩
    have := (corrects_polynomialCode_iff (p := p) hinj h0 hk hn).mp h
    omega
  · intro hn
    exact ⟨2 * t + 1, by omega, by omega,
      (corrects_polynomialCode_iff (p := p) hinj h0 (by omega) (by omega)).mpr (by omega)⟩

end FieldStabCode

/-! ### The `((2, 3))` qutrit scheme -/

namespace QutritSharing

open QCode

/-- The configuration `(a, a + s, a + 2 s)` of the three qutrit shares: the evaluations of the
line `a + s x` at `x = 0, 1, 2`. The codeword encoding `|s⟩` is the uniform superposition over
`a` of these configurations (Cleve-Gottesman-Lo 1999, eq. (1)). -/
def line (a s : ZMod 3) : Fin 3 → ZMod 3 := fun i ↦ a + (i.val : ZMod 3) * s

/-- Different lines give different configurations. -/
theorem line_eq_line_iff {a s b t : ZMod 3} : line a s = line b t ↔ a = b ∧ s = t := by
  refine ⟨?_, fun h ↦ by rw [h.1, h.2]⟩
  revert a s b t
  decide

/-- **Two points determine a line**: two lines that agree at the two shares other than `j` are
equal. -/
theorem eq_of_agree_off {j : Fin 3} {a s b t : ZMod 3}
    (h : ∀ v, v ≠ j → line a s v = line b t v) : a = b ∧ s = t := by
  revert j a s b t
  decide

/-- The coefficient `1 / √3` of the codewords. -/
noncomputable def c : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)⁻¹

theorem star_c : star c = c := by
  simp [c]

theorem c_mul_c : c * c = 1 / 3 := by
  rw [c, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  push_cast
  ring

/-- The encoder of the `((2, 3))` qutrit scheme:
`|s⟩ ↦ (|line 0 s⟩ + |line 1 s⟩ + |line 2 s⟩) / √3`, that is, `|0⟩ ↦ |000⟩ + |111⟩ + |222⟩`,
`|1⟩ ↦ |012⟩ + |120⟩ + |201⟩`, `|2⟩ ↦ |021⟩ + |102⟩ + |210⟩` up to normalization. -/
noncomputable def encoderMatrix : Matrix (Fin 3 → ZMod 3) (ZMod 3) ℂ :=
  of fun σ s ↦ ∑ a : ZMod 3, if σ = line a s then c else 0

theorem encoderMatrix_apply (σ : Fin 3 → ZMod 3) (s : ZMod 3) :
    encoderMatrix σ s = ∑ a : ZMod 3, if σ = line a s then c else 0 :=
  rfl

/-- The encoder has real entries. -/
theorem star_encoderMatrix (σ : Fin 3 → ZMod 3) (s : ZMod 3) :
    star (encoderMatrix σ s) = encoderMatrix σ s := by
  simp only [encoderMatrix_apply, star_sum, apply_ite star, star_c, star_zero]

/-- Pairing a column of the encoder with a vector sums the vector over the lines of slope
`s`. -/
theorem sum_encoderMatrix_mul (s : ZMod 3) (f : (Fin 3 → ZMod 3) → ℂ) :
    ∑ σ, encoderMatrix σ s * f σ = c * ∑ a, f (line a s) := by
  simp only [encoderMatrix_apply, Finset.sum_mul, ite_mul, zero_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The compression of an operator `M` to the code: `(Uᴴ M U)_{s t}` is `1/3` of the sum of the
entries of `M` between the configurations of the lines with slopes `s` and `t`. -/
theorem conjTranspose_mul_mul_apply (M : Matrix (Fin 3 → ZMod 3) (Fin 3 → ZMod 3) ℂ)
    (s t : ZMod 3) :
    (encoderMatrixᴴ * M * encoderMatrix) s t =
      (1 / 3 : ℂ) * ∑ a : ZMod 3, ∑ b : ZMod 3, M (line a s) (line b t) := by
  simp only [Matrix.mul_apply, conjTranspose_apply, star_encoderMatrix]
  calc ∑ τ, (∑ σ, encoderMatrix σ s * M σ τ) * encoderMatrix τ t
      = ∑ τ, encoderMatrix τ t * (∑ σ, encoderMatrix σ s * M σ τ) :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ = c * ∑ b, c * ∑ a, M (line a s) (line b t) := by
        rw [sum_encoderMatrix_mul t]
        simp only [sum_encoderMatrix_mul s]
    _ = (1 / 3 : ℂ) * ∑ a, ∑ b, M (line a s) (line b t) := by
        rw [← Finset.mul_sum, ← mul_assoc, c_mul_c, Finset.sum_comm]

/-- The encoder is an isometry. -/
theorem isometry : encoderMatrixᴴ * encoderMatrix = 1 := by
  ext s t
  have h := conjTranspose_mul_mul_apply 1 s t
  rw [Matrix.mul_one] at h
  rw [h]
  simp only [Matrix.one_apply, line_eq_line_iff]
  by_cases hst : s = t
  · subst hst
    simp only [and_true, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    norm_num
  · simp [hst]

/-- The code of the `((2, 3))` qutrit scheme, the span of the three codewords. -/
noncomputable def code : QCode (Fin 3 → ZMod 3) :=
  LinearMap.range encoderMatrix.mulVecLin

/-- The encoder of the `((2, 3))` qutrit scheme. -/
noncomputable def encoder : Encoder code (ZMod 3) :=
  Encoder.ofIsometry encoderMatrix isometry

/-- The code space is three-dimensional: the secret is a qutrit. -/
theorem finrank_code : Module.finrank ℂ code = 3 := by
  rw [encoder.finrank_eq, ZMod.card]

/-- For an operator `E` acting on the share `j` alone, the entries of `E` between two lines
vanish unless the lines coincide (two points determine a line). -/
theorem apply_line_line_eq_zero {j : Fin 3} {E : Matrix (Fin 3 → ZMod 3) (Fin 3 → ZMod 3) ℂ}
    (hE : ManyBody.IsSupportedOn E {j}) {a s b t : ZMod 3} (h : ¬ (a = b ∧ s = t)) :
    E (line a s) (line b t) = 0 := by
  obtain ⟨v, hv, hne⟩ : ∃ v, v ≠ j ∧ line a s v ≠ line b t v := by
    by_contra hcon
    push Not at hcon
    exact h (eq_of_agree_off hcon)
  exact hE.apply_eq_zero (by simpa using hv) hne

/-- For an operator `E` acting on the share `j` alone, the diagonal entry at a line depends only
on the value of the line at `j`. -/
theorem apply_line_line_self {j : Fin 3} {E : Matrix (Fin 3 → ZMod 3) (Fin 3 → ZMod 3) ℂ}
    (hE : ManyBody.IsSupportedOn E {j}) (a s : ZMod 3) :
    E (line a s) (line a s) =
      E (line (a + (j.val : ZMod 3) * s) 0) (line (a + (j.val : ZMod 3) * s) 0) := by
  refine hE.apply_eq (fun v hv ↦ ?_) (fun v hv ↦ ?_) fun v _ ↦ by simp
  all_goals
    rw [Finset.mem_singleton] at hv
    subst hv
    simp [line]

/-- **Every operator on one share is detected**, with the constant
`(1/3) ∑_x E(|xxx⟩, |xxx⟩)`: the compression `Uᴴ E U` is a scalar matrix. -/
theorem conjTranspose_mul_mul_eq {j : Fin 3} {E : Matrix (Fin 3 → ZMod 3) (Fin 3 → ZMod 3) ℂ}
    (hE : ManyBody.IsSupportedOn E {j}) :
    encoderMatrixᴴ * E * encoderMatrix =
      ((1 / 3 : ℂ) * ∑ x : ZMod 3, E (line x 0) (line x 0)) • 1 := by
  ext s t
  rw [conjTranspose_mul_mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hst : s = t
  · subst hst
    simp only [↓reduceIte, mul_one]
    congr 1
    have hdiag : ∀ a, ∑ b : ZMod 3, E (line a s) (line b s) = E (line a s) (line a s) := by
      intro a
      refine Finset.sum_eq_single a (fun b _ hb ↦ apply_line_line_eq_zero hE ?_) (by simp)
      exact fun h ↦ hb h.1.symm
    rw [Finset.sum_congr rfl fun a _ ↦ (hdiag a).trans (apply_line_line_self hE a s)]
    exact Fintype.sum_equiv (Equiv.addRight ((j.val : ZMod 3) * s)) _ _ fun a ↦ rfl
  · simp only [hst, ↓reduceIte, mul_zero]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_)
    exact apply_line_line_eq_zero hE fun h ↦ hst h.2

/-- **Every single share learns nothing**: the code detects every operator acting on one share. -/
theorem detects_single (j : Fin 3) :
    Detects code (ManyBody.supportedOperators (fun _ : Fin 3 ↦ ZMod 3) {j}) := by
  intro E hE
  rw [SetLike.mem_coe, ManyBody.mem_supportedOperators_iff] at hE
  exact encoder.mem_detectable_iff.mpr ⟨_, conjTranspose_mul_mul_eq hE⟩

/-- Expectation values of operators on one share, for every codeword `ψ`:
`⟨ψ, E ψ⟩ = (1/3) (∑_x E(|xxx⟩, |xxx⟩)) ⟨ψ, ψ⟩`. -/
theorem star_dotProduct_mulVec {j : Fin 3} {E : Matrix (Fin 3 → ZMod 3) (Fin 3 → ZMod 3) ℂ}
    (hE : ManyBody.IsSupportedOn E {j}) {ψ : (Fin 3 → ZMod 3) → ℂ} (hψ : ψ ∈ code) :
    star ψ ⬝ᵥ (E *ᵥ ψ) = ((1 / 3 : ℂ) * ∑ x : ZMod 3, E (line x 0) (line x 0)) *
      (star ψ ⬝ᵥ ψ) := by
  obtain ⟨φ, rfl⟩ := encoder.exists_eq_mulVec hψ
  change star (encoderMatrix *ᵥ φ) ⬝ᵥ (E *ᵥ (encoderMatrix *ᵥ φ)) = _ *
    (star (encoderMatrix *ᵥ φ) ⬝ᵥ (encoderMatrix *ᵥ φ))
  rw [Matrix.star_mulVec_dotProduct_mulVec_of_isometry isometry, Matrix.star_mulVec,
    Matrix.mulVec_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    conjTranspose_mul_mul_eq hE, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul]

/-- The share `j` as a one-site set has a single site. -/
instance (j : Fin 3) : Unique {i // i ∈ ({j} : Finset (Fin 3))} :=
  ⟨⟨⟨j, Finset.mem_singleton_self j⟩⟩, fun ⟨_, hi⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hi)⟩

/-- **Each share is maximally mixed**: for every codeword `ψ` and every operator `K` on the share
`j`, the expectation of `K ⊗ 1` is that of `K` in the maximally mixed state,
`⟨ψ, (K ⊗ 1) ψ⟩ = (tr K / 3) ⟨ψ, ψ⟩`. -/
theorem expectation_place (j : Fin 3)
    (K : Matrix ({i // i ∈ ({j} : Finset (Fin 3))} → ZMod 3)
      ({i // i ∈ ({j} : Finset (Fin 3))} → ZMod 3) ℂ)
    {ψ : (Fin 3 → ZMod 3) → ℂ} (hψ : ψ ∈ code) :
    star ψ ⬝ᵥ (ManyBody.place {j} K *ᵥ ψ) = (K.trace / 3) * (star ψ ⬝ᵥ ψ) := by
  rw [star_dotProduct_mulVec (ManyBody.place_mem_supportedOperators K) hψ]
  congr 1
  simp only [ManyBody.place_apply, implies_true, ↓reduceIte]
  rw [trace, ← Fintype.sum_equiv (Equiv.funUnique {i // i ∈ ({j} : Finset (Fin 3))}
    (ZMod 3)).symm (fun x ↦ K (fun _ ↦ x) (fun _ ↦ x)) _ (fun x ↦ rfl)]
  simp only [line, mul_zero, add_zero]
  ring

/-- **The reduced state of one share is maximally mixed**, whatever the secret: for every
codeword `ψ`, the partial trace of `|ψ⟩⟨ψ|` over the other two shares is `(⟨ψ, ψ⟩ / 3) 1`. -/
theorem regionMatrix_eq (j : Fin 3) {ψ : (Fin 3 → ZMod 3) → ℂ} (hψ : ψ ∈ code) :
    ManyBody.regionMatrix (vecMulVec ψ (star ψ)) {j} = ((star ψ ⬝ᵥ ψ) / 3) • 1 := by
  ext a b
  have h := expectation_place j (Matrix.single b a 1) hψ
  rw [QCode.star_dotProduct_mulVec_eq_trace, ManyBody.trace_place_mul, trace_single_mul,
    one_smul] at h
  rw [h, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    simp only [trace_single_eq_same, ↓reduceIte]
    ring
  · simp only [trace_single_eq_of_ne _ _ _ (Ne.symm hab), hab, ↓reduceIte]
    ring

/-- Each share learns nothing about the secret. -/
theorem learnsNothing_single (j : Fin 3) : LearnsNothing code {j} :=
  learnsNothing_iff_detects.mpr (detects_single j)

/-- **Any two shares recover the secret**: the shares other than `j` restore every encoded state
by a quantum channel acting on them alone. -/
theorem canRecover_pair (j : Fin 3) : CanRecover encoder {j}ᶜ :=
  (learnsNothing_iff_canRecover_compl encoder {j}).mp (learnsNothing_single j)

/-- **The qutrit scheme is a `((2, 3))` threshold scheme** (Cleve-Gottesman-Lo 1999). -/
theorem isThresholdScheme : IsThresholdScheme encoder 2 := by
  refine ⟨fun A hA ↦ ?_, fun A hA ↦ ?_⟩
  · obtain ⟨j, hj⟩ : ∃ j, Aᶜ ⊆ {j} := by
      have hc : Aᶜ.card ≤ 1 := by
        rw [Finset.card_compl, Fintype.card_fin]
        omega
      rcases Finset.card_le_one_iff_subset_singleton.mp hc with ⟨j, hj⟩
      exact ⟨j, hj⟩
    exact (canRecover_pair j).mono (by simpa using Finset.compl_subset_compl.mpr hj)
  · rcases Nat.lt_succ_iff.mp hA |>.lt_or_eq with h0 | h1
    · obtain rfl : A = ∅ := Finset.card_eq_zero.mp (by omega)
      exact learnsNothing_empty code
    · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1
      exact learnsNothing_single j

end QutritSharing
