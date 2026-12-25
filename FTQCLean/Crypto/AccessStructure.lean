/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Crypto.SecretSharing
import FTQCLean.Stabilizer.PrimePowerCodes

/-!
# General quantum access structures, concatenation of schemes, and mixed-state schemes

An *access structure* on the players `P` says which sets of players are *authorized*. A
quantum secret-sharing scheme is an encoder of the secret into a register together with an
assignment of the share at every site to a player, or to nobody: such a share is discarded,
and the scheme is then a *mixed-state* scheme (Gottesman 2000, Theorem 3: every mixed-state
scheme arises from a pure-state scheme by discarding shares). Several shares may go to the same
player. The scheme *realizes* `Γ` (`QCode.Realizes`) when every set of `Γ` can recover the
secret from its shares and every other set learns nothing about it, in the sense of
`QCode.CanRecover` and `QCode.LearnsNothing` (`FTQCLean.Crypto.SecretSharing`).

**Necessity** (Gottesman 2000, Theorem 8): the access structure realized by a scheme sharing a
secret of dimension at least two is monotone and has no two disjoint authorized sets
(no-cloning), and for a pure-state scheme it is self-dual.

**Concatenation** (Gottesman 2000, Theorem 7). Replacing every share `i` of a top scheme by
its encoding in a block scheme, a different one for every share, gives a scheme for the
*composed* access structure: `B` is authorized when the shares `i` whose block scheme
authorizes `B` form an authorized set of the top scheme. The proof here goes through the
detection form of the two notions (Gottesman, Theorem 9.5 and Proposition 2.12): the compression
of a product operator by `⨂ i, V i` is the product of the compressions, and a block that
detects its part of the operator contributes a scalar (`QCode.detects_sigmaConcat`). This
gives the authorized and the unauthorized half separately, for any schemes, without first
reducing to pure maximal schemes as in Gottesman's proof.

**Sufficiency** (Gottesman 2000, Theorem 8; Smith 2000). Every monotone access structure
without two disjoint authorized sets is realized, and every monotone self-dual one by a
pure-state scheme, with shares over `GF(q)` for any `q ≥ 2 ^ (n + 1)`. The construction is
Gottesman's: by induction on the players, the restriction of `Γ` to all players but `x` is
realized, the discarded shares of that scheme are handed to `x` (*purification*, which gives
a pure scheme for a self-dual structure containing `Γ`), and a `((r, 2 r - 1))` polynomial
threshold scheme, `r` the number of authorized sets, is concatenated with a `((|A|, |A|))`
scheme for every authorized set `A` on its first `r` shares and with the purified scheme on
its remaining `r - 1` shares. As Gottesman remarks, the share sizes are far from optimal.

**Mixed threshold schemes.** Discarding `2 t - 1 - n` shares of a `((t, 2 t - 1))` polynomial
scheme gives a `((t, n))` scheme for every `n ≤ 2 t - 1`; conversely `n < 2 t` is forced by
no-cloning. For `n < 2 t - 1` the authorized and unauthorized sets are not complementary: some
set and its complement both learn nothing, so the scheme must discard a share. The qutrit
`((2, 3))` scheme with one share discarded is a concrete instance.

## Sources

* D. Gottesman, *Theory of quantum secret sharing*, Phys. Rev. A 61, 042311 (2000),
  arXiv:quant-ph/9910067: Corollary 2, Theorems 3, 7 and 8 and the construction of Section III.
* A. Smith, *Quantum secret sharing for general access structures*, arXiv:quant-ph/0001087
  (2000): the same characterization by monotone span programs.
* R. Cleve, D. Gottesman, H.-K. Lo, *How to share a quantum secret*, Phys. Rev. Lett. 83, 648
  (1999): threshold schemes, the polynomial construction, the qutrit `((2, 3))` scheme.
* Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
  Section 21.3 (title only), Section 9.1 (concatenated codes), Section 8.3 (polynomial codes).

## Main definitions

* `QCode.sigmaConcat`, `Encoder.sigmaConcat`: concatenation with a different block code for
  every site, on the sites `Σ i, J i`.
* `AccessStructure P`, `AccessStructure.IsQuantum`, `AccessStructure.IsSelfDual`,
  `AccessStructure.purify`, `AccessStructure.compose`.
* `QCode.heldBy`, `QCode.Realizes`, `QCode.reassign`.
* `SharingScheme F k P`: a scheme with shares over `F`; `SharingScheme.compose`.

## Main statements

* `QCode.canRecover_sigmaConcat`, `QCode.learnsNothing_sigmaConcat`,
  `QCode.Realizes.sigmaConcat`, `SharingScheme.realizes_compose`: **Theorem 7**.
* `QCode.Realizes.isQuantum`: **necessity** of monotonicity and no-cloning;
  `QCode.Realizes.isSelfDual`: pure-state schemes realize self-dual structures;
  `QCode.Realizes.iff`: a scheme realizes at most one access structure.
* `QCode.Realizes.reassign`, `AccessStructure.isSelfDual_purify`: **purification**
  (Theorem 3).
* `SharingScheme.exists_scheme_realizes`, `SharingScheme.exists_pure_scheme_of_isSelfDual`:
  **sufficiency**; `SharingScheme.isQuantum_iff_exists`,
  `SharingScheme.isSelfDual_iff_exists_pure`: the two characterizations (Theorem 8).
* `SharingScheme.exists_scheme_threshold_card`: mixed `((t, n))` schemes for `n ≤ 2 t - 1`;
  `QCode.Realizes.card_lt_two_mul`, `AccessStructure.isQuantum_threshold_iff`: `n < 2 t` is
  necessary; `QCode.Realizes.exists_learnsNothing_and_compl`,
  `QCode.Realizes.exists_eq_none_of_threshold`, `QutritSharing.learnsNothing_discardTwo`:
  mixed schemes are not complementary.
* `AccessStructure.IsQuantum.compose`: composition preserves quantum access structures.
-/

open Matrix

/-! ### Concatenation with a different block code for every site -/

namespace Matrix

variable {ι : Type*} [Fintype ι] {J : ι → Type*} [∀ i, Fintype (J i)]

/-- A product operator over the sites `Σ i, J i` is the product over the blocks `i` of the
product operators of the blocks. -/
theorem piKron_sigma {Y Z : ∀ i, J i → Type*}
    (M : ∀ p : Σ i, J i, Matrix (Y p.1 p.2) (Z p.1 p.2) ℂ) :
    piKronecker M = (piKronecker fun i ↦ piKronecker fun j ↦ M ⟨i, j⟩).submatrix (Equiv.piCurry Y)
      (Equiv.piCurry Z) := by
  ext x y
  simp [Fintype.prod_sigma, Equiv.piCurry, Sigma.curry]

/-- The block encoders `V i` applied to the sites `i`, `⨂ i, V i`: site `i`, with basis type
`X i`, is expanded into the block of sites `J i` with basis types `Y i j`, and the result
lives on the sites `Σ i, J i`. -/
def sigmaKron {X : ι → Type*} {Y : ∀ i, J i → Type*} (V : ∀ i, Matrix (∀ j, Y i j) (X i) ℂ) :
    Matrix (∀ p : Σ i, J i, Y p.1 p.2) (∀ i, X i) ℂ :=
  (piKronecker V).submatrix (Equiv.piCurry Y) id

variable [DecidableEq ι] [∀ i, DecidableEq (J i)] {X : ι → Type*} {Y : ∀ i, J i → Type*}
  [∀ i j, Fintype (Y i j)]

/-- The tensor product of isometries is an isometry. -/
theorem sigmaKron_isometry [∀ i, DecidableEq (X i)] {V : ∀ i, Matrix (∀ j, Y i j) (X i) ℂ}
    (hV : ∀ i, (V i)ᴴ * V i = 1) : (sigmaKron V)ᴴ * sigmaKron V = 1 := by
  rw [sigmaKron, conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_piKronecker,
    piKronecker_mul]
  simp only [hV, piKronecker_one, submatrix_id_id]

/-- The compression of a product of block operators by `⨂ i, V i` is the product of the
compressions. -/
theorem conjTranspose_sigmaKron_mul_mul (V : ∀ i, Matrix (∀ j, Y i j) (X i) ℂ)
    (A : ∀ i, Matrix (∀ j, Y i j) (∀ j, Y i j) ℂ) :
    (sigmaKron V)ᴴ * (piKronecker A).submatrix (Equiv.piCurry Y) (Equiv.piCurry Y) * sigmaKron V =
      piKronecker fun i ↦ (V i)ᴴ * A i * V i := by
  rw [sigmaKron, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    conjTranspose_piKronecker, piKronecker_mul, piKronecker_mul, submatrix_id_id]

end Matrix

namespace QCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  {Y : ∀ i, J i → Type} [∀ i j, Fintype (Y i j)] [∀ i j, DecidableEq (Y i j)]
  {Q : QCode (∀ i, X i)} {R : ∀ i, QCode (∀ j, Y i j)} {k : Type} [Fintype k] [DecidableEq k]

/-- The concatenation of the top code `Q` on the sites `ι` with a different block code for every
site: the image of `Q` under `⨂ i, V i`, a code on the sites `Σ i, J i`
(Gottesman, *Theory of quantum secret sharing*, Theorem 7: "a different scheme for each
share"). -/
def sigmaConcat (Q : QCode (∀ i, X i)) (V : ∀ i, Matrix (∀ j, Y i j) (X i) ℂ) :
    QCode (∀ p : Σ i, J i, Y p.1 p.2) :=
  Q.map (sigmaKron V).mulVecLin

/-- The encoder of the concatenated code: the top encoder followed by the block encoders. -/
def _root_.Encoder.sigmaConcat (U : Encoder Q k) (V : ∀ i, Encoder (R i) (X i)) :
    Encoder (sigmaConcat Q fun i ↦ (V i).toMatrix) k where
  toMatrix := sigmaKron (fun i ↦ (V i).toMatrix) * U.toMatrix
  isometry := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ U.toMatrix,
      sigmaKron_isometry fun i ↦ (V i).isometry, Matrix.one_mul, U.isometry]
  range_eq := by
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp, U.range_eq]
    rfl

/-- The sites of the block `i` that belong to a set `S` of sites of a concatenated code. -/
def blockSites (S : Finset (Σ i, J i)) (i : ι) : Finset (J i) :=
  Finset.univ.filter fun j ↦ ⟨i, j⟩ ∈ S

omit [Fintype ι] in
@[simp]
theorem mem_blockSites {S : Finset (Σ i, J i)} {i : ι} {j : J i} :
    j ∈ blockSites S i ↔ (⟨i, j⟩ : Σ i, J i) ∈ S := by
  simp [blockSites]

theorem blockSites_compl (S : Finset (Σ i, J i)) (i : ι) :
    blockSites Sᶜ i = (blockSites S i)ᶜ := by
  ext j
  simp

/-- **Detection by a concatenated code.** If the top code detects every operator supported on
the sites `W`, and for every site `i` outside `W` the block code of `i` detects every operator
supported on the part of `S` in the block `i`, then the concatenated code detects every operator
supported on `S`. -/
theorem detects_sigmaConcat (V : ∀ i, Encoder (R i) (X i)) {W : Finset ι}
    {S : Finset (Σ i, J i)} (hW : Detects Q (ManyBody.supportedOperators X W))
    (hS : ∀ i ∉ W, Detects (R i) (ManyBody.supportedOperators (Y i) (blockSites S i))) :
    Detects (sigmaConcat Q fun i ↦ (V i).toMatrix)
      (ManyBody.supportedOperators (fun p : Σ i, J i ↦ Y p.1 p.2) S) := by
  intro E hE
  obtain ⟨K, rfl⟩ := ManyBody.mem_supportedOperators_iff_exists_eq_place.mp hE
  refine mem_detectable_map_of (sigmaKron_isometry fun i ↦ (V i).isometry) ?_
  rw [place_eq_sum_piKronecker]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦
    Submodule.smul_mem _ _ ?_
  rw [piKron_sigma, conjTranspose_sigmaKron_mul_mul]
  refine hW (isSupportedOn_piKronecker _ fun i hi ↦ ?_)
  refine (V i).mem_detectable_iff.mp (hS i hi (isSupportedOn_piKronecker _ fun j hj ↦ ⟨1, ?_⟩))
  rw [mem_blockSites] at hj
  simp [hj]

/-- **Authorized sets of a concatenated scheme** (Gottesman 2000, Theorem 7): if the blocks `i`
of a set `W` that is authorized for the top scheme are each authorized for their block scheme,
then the set is authorized for the concatenated scheme. -/
theorem canRecover_sigmaConcat [Nonempty k] [∀ i, Nonempty (X i)] (U : Encoder Q k)
    (V : ∀ i, Encoder (R i) (X i)) {T : Finset (Σ i, J i)} {W : Finset ι}
    (hW : CanRecover U W) (hT : ∀ i ∈ W, CanRecover (V i) (blockSites T i)) :
    CanRecover (U.sigmaConcat V) T := by
  rw [canRecover_iff_detects] at hW ⊢
  refine detects_sigmaConcat V hW fun i hi ↦ ?_
  have h := hT i (by simpa using hi)
  rwa [canRecover_iff_detects, ← blockSites_compl] at h

omit [∀ i j, DecidableEq (Y i j)] in
/-- **Unauthorized sets of a concatenated scheme** (Gottesman 2000, Theorem 7): if a set learns
nothing in every block outside a set `W` that is unauthorized for the top scheme, then it
learns nothing from the concatenated scheme. -/
theorem learnsNothing_sigmaConcat (V : ∀ i, Encoder (R i) (X i)) {T : Finset (Σ i, J i)}
    {W : Finset ι} (hW : LearnsNothing Q W)
    (hT : ∀ i ∉ W, LearnsNothing (R i) (blockSites T i)) :
    LearnsNothing (sigmaConcat Q fun i ↦ (V i).toMatrix) T := by
  classical
  rw [learnsNothing_iff_detects] at hW ⊢
  exact detects_sigmaConcat V hW fun i hi ↦ learnsNothing_iff_detects.mp (hT i hi)

end QCode

/-! ### Access structures -/

/-- An access structure on the players `P`: the predicate "the set `B` of players is
authorized". -/
abbrev AccessStructure (P : Type) := Finset P → Prop

namespace AccessStructure

variable {P : Type}

/-- A **quantum access structure** (Gottesman 2000, Theorem 8): it is monotone, and no two
authorized sets are disjoint (the no-cloning condition). -/
structure IsQuantum (Γ : AccessStructure P) : Prop where
  /-- Supersets of authorized sets are authorized. -/
  mono : ∀ ⦃A B⦄, Γ A → A ⊆ B → Γ B
  /-- Two authorized sets always share a player. -/
  not_disjoint : ∀ ⦃A B⦄, Γ A → Γ B → ¬ Disjoint A B

variable [Fintype P] [DecidableEq P]

/-- A **self-dual** (maximal) access structure: a set is authorized exactly when its complement
is not. -/
def IsSelfDual (Γ : AccessStructure P) : Prop :=
  ∀ A, Γ Aᶜ ↔ ¬ Γ A

/-- A monotone self-dual access structure is a quantum access structure. -/
theorem IsSelfDual.isQuantum {Γ : AccessStructure P} (hΓ : IsSelfDual Γ)
    (hmono : ∀ ⦃A B⦄, Γ A → A ⊆ B → Γ B) : IsQuantum Γ :=
  ⟨hmono, fun A _ hA hB hAB ↦ (hΓ A).mp (hmono hB (Finset.subset_compl_iff_disjoint_left.mpr
    hAB)) hA⟩

/-- The **purification** of an access structure at the player `x`: the access structure of a
scheme after the discarded shares are handed to `x`. A set containing `x` is authorized when
its complement is not authorized for `Γ`; a set not containing `x` is authorized when it is
authorized for `Γ`. -/
def purify (Γ : AccessStructure P) (x : P) : AccessStructure P :=
  fun B ↦ if x ∈ B then ¬ Γ Bᶜ else Γ B

/-- The purification of any access structure is self-dual. -/
theorem isSelfDual_purify (Γ : AccessStructure P) (x : P) : IsSelfDual (purify Γ x) := by
  intro A
  by_cases hx : x ∈ A
  · have hx' : x ∉ Aᶜ := by simpa using hx
    simp [purify, hx, hx']
  · have hx' : x ∈ Aᶜ := by simpa using hx
    simp [purify, hx, hx']

open Classical in
/-- The **composition** of access structures (Gottesman 2000, Theorem 7): the set `B` is
authorized when the sites `i` whose block structure `Γi i` authorizes `B` form an authorized set
of the top structure `Γ₀`. -/
noncomputable def compose {ι : Type} [Fintype ι] (Γ₀ : AccessStructure ι)
    (Γi : ι → AccessStructure P) : AccessStructure P :=
  fun B ↦ Γ₀ (Finset.univ.filter fun i ↦ Γi i B)

omit [Fintype P] [DecidableEq P] in
/-- **Composition preserves quantum access structures**: if the top structure and every block
structure are monotone with no two disjoint authorized sets, so is their composition. -/
theorem IsQuantum.compose {ι : Type} [Fintype ι] {Γ₀ : AccessStructure ι}
    {Γi : ι → AccessStructure P} (h₀ : Γ₀.IsQuantum) (hi : ∀ i, (Γi i).IsQuantum) :
    (AccessStructure.compose Γ₀ Γi).IsQuantum := by
  classical
  refine ⟨fun A B hA hAB ↦ h₀.mono hA fun i hiA ↦ ?_, fun A B hA hB hAB ↦ ?_⟩
  · rw [Finset.mem_filter] at hiA ⊢
    exact ⟨hiA.1, (hi i).mono hiA.2 hAB⟩
  · obtain ⟨i, hiA, hiB⟩ := Finset.not_disjoint_iff.mp (h₀.not_disjoint hA hB)
    exact (hi i).not_disjoint (Finset.mem_filter.mp hiA).2 (Finset.mem_filter.mp hiB).2 hAB

omit [DecidableEq P] in
/-- **The `((t, n))` threshold structure is a quantum access structure exactly when
`n < 2 t`** (Cleve-Gottesman-Lo 1999): otherwise two disjoint sets of `t` players would both be
authorized. -/
theorem isQuantum_threshold_iff (t : ℕ) :
    IsQuantum (fun B : Finset P ↦ t ≤ B.card) ↔ Fintype.card P < 2 * t := by
  classical
  constructor
  · intro h
    by_contra hlt
    obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset P)) (n := t)
      (by rw [Finset.card_univ]; omega)
    refine h.not_disjoint (A := A) (B := Aᶜ) (by simp [hA]) ?_ disjoint_compl_right
    rw [Finset.card_compl]
    omega
  · intro h
    refine ⟨fun A B hA hAB ↦ hA.trans (Finset.card_le_card hAB), fun A B hA hB hAB ↦ ?_⟩
    have := Finset.card_union_of_disjoint hAB
    have := (A ∪ B).card_le_univ
    omega

end AccessStructure

namespace QCode

open AccessStructure

section Players

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {Q : QCode (∀ i, X i)} {k : Type} [Fintype k] [DecidableEq k]
  {P : Type} [DecidableEq P]

/-- The shares held by the set `B` of players when the share at the site `i` is handed to the
player `π i`; a site with `π i = none` is discarded. -/
def heldBy (π : ι → Option P) (B : Finset P) : Finset ι :=
  Finset.univ.filter fun i ↦ ∃ p ∈ B, π i = some p

omit [DecidableEq ι] in
@[simp]
theorem mem_heldBy {π : ι → Option P} {B : Finset P} {i : ι} :
    i ∈ heldBy π B ↔ ∃ p ∈ B, π i = some p := by
  simp [heldBy]

omit [DecidableEq ι] in
theorem heldBy_mono {π : ι → Option P} {B C : Finset P} (h : B ⊆ C) :
    heldBy π B ⊆ heldBy π C := by
  intro i
  simp only [mem_heldBy]
  rintro ⟨p, hp, hi⟩
  exact ⟨p, h hp, hi⟩

omit [DecidableEq ι] in
theorem disjoint_heldBy {π : ι → Option P} {B C : Finset P} (h : Disjoint B C) :
    Disjoint (heldBy π B) (heldBy π C) := by
  refine Finset.disjoint_left.mpr fun i hB hC ↦ ?_
  obtain ⟨p, hp, hi⟩ := mem_heldBy.mp hB
  obtain ⟨q, hq, hi'⟩ := mem_heldBy.mp hC
  rw [hi, Option.some.injEq] at hi'
  exact Finset.disjoint_left.mp h hp (hi' ▸ hq)

/-- When every site is its own player, a set of players holds itself. -/
@[simp]
theorem heldBy_some (W : Finset ι) : heldBy (some : ι → Option ι) W = W := by
  ext i
  simp

/-- When no share is discarded, the complement of a set of players holds the complement of its
shares. -/
theorem heldBy_compl [Fintype P] {π : ι → Option P} (hπ : ∀ i, π i ≠ none) (B : Finset P) :
    heldBy π Bᶜ = (heldBy π B)ᶜ := by
  ext i
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp (hπ i)
  simp [hp]

/-- The scheme given by the encoder `U` and the assignment `π` of shares to players
**realizes** the access structure `Γ` (Cleve-Gottesman-Lo 1999, Gottesman 2000): every
authorized set of players can recover the secret from its shares, and every other set of
players learns nothing about it. Shares at the sites with `π i = none` are discarded, so the
scheme is in general a *mixed-state* scheme; it is a *pure-state* scheme when no share is
discarded. -/
structure Realizes (U : Encoder Q k) (π : ι → Option P) (Γ : AccessStructure P) : Prop where
  /-- Authorized sets recover the secret. -/
  canRecover : ∀ B, Γ B → CanRecover U (heldBy π B)
  /-- Unauthorized sets learn nothing. -/
  learnsNothing : ∀ B, ¬ Γ B → LearnsNothing Q (heldBy π B)

variable {U : Encoder Q k} {π : ι → Option P} {Γ Γ' : AccessStructure P}

/-- Realization depends only on which sets are authorized. -/
theorem Realizes.congr (h : Realizes U π Γ) (hΓ : ∀ B, Γ B ↔ Γ' B) : Realizes U π Γ' :=
  ⟨fun B hB ↦ h.canRecover B ((hΓ B).mpr hB),
    fun B hB ↦ h.learnsNothing B fun h' ↦ hB ((hΓ B).mp h')⟩

/-- A scheme sharing a secret of dimension at least two realizes at most one access
structure. -/
theorem Realizes.iff (h : Realizes U π Γ) (h' : Realizes U π Γ') (hk : 2 ≤ Fintype.card k)
    (B : Finset P) : Γ B ↔ Γ' B := by
  have : Nonempty k := Fintype.card_pos_iff.mp (by omega)
  refine ⟨fun hB ↦ ?_, fun hB ↦ ?_⟩
  · by_contra hB'
    exact not_learnsNothing_of_canRecover U hk (h.canRecover B hB) (h'.learnsNothing B hB')
  · by_contra hB'
    exact not_learnsNothing_of_canRecover U hk (h'.canRecover B hB) (h.learnsNothing B hB')

/-- **Necessity** (Gottesman 2000, Theorem 8; Cleve-Gottesman-Lo 1999): the access structure
realized by a scheme sharing a secret of dimension at least two is monotone, and no two of its
authorized sets are disjoint (no-cloning). This holds for mixed-state schemes as well. -/
theorem Realizes.isQuantum (h : Realizes U π Γ) (hk : 2 ≤ Fintype.card k) : IsQuantum Γ := by
  have : Nonempty k := Fintype.card_pos_iff.mp (by omega)
  refine ⟨fun A B hA hAB ↦ ?_, fun A B hA hB hAB ↦ ?_⟩
  · by_contra hB
    exact not_learnsNothing_of_canRecover U hk ((h.canRecover A hA).mono (heldBy_mono hAB))
      (h.learnsNothing B hB)
  · exact not_canRecover_of_disjoint U hk (disjoint_heldBy hAB) (h.canRecover A hA)
      (h.canRecover B hB)

/-- **Pure-state schemes realize self-dual structures** (Gottesman 2000, Corollary 2): when no
share is discarded, a set of players is authorized exactly when its complement is not. -/
theorem Realizes.isSelfDual [Fintype P] (h : Realizes U π Γ) (hk : 2 ≤ Fintype.card k)
    (hπ : ∀ i, π i ≠ none) : IsSelfDual Γ := by
  have : Nonempty k := Fintype.card_pos_iff.mp (by omega)
  intro B
  refine ⟨fun hB hB' ↦ (h.isQuantum hk).not_disjoint hB' hB disjoint_compl_right, fun hB ↦ ?_⟩
  by_contra hB'
  have h₁ := h.learnsNothing B hB
  rw [learnsNothing_iff_canRecover_compl U, ← heldBy_compl hπ] at h₁
  exact not_learnsNothing_of_canRecover U hk h₁ (h.learnsNothing Bᶜ hB')

/-- Hand every discarded share to the player `x`. -/
def reassign (π : ι → Option P) (x : P) : ι → Option P :=
  fun i ↦ some ((π i).getD x)

omit [DecidableEq ι] in
theorem heldBy_reassign_of_notMem {x : P} {B : Finset P} (hx : x ∉ B) :
    heldBy (reassign π x) B = heldBy π B := by
  ext i
  rcases hi : π i with _ | q
  · simp [reassign, hi, hx]
  · simp [reassign, hi]

theorem heldBy_reassign_of_mem [Fintype P] {x : P} {B : Finset P} (hx : x ∈ B) :
    heldBy (reassign π x) B = (heldBy π Bᶜ)ᶜ := by
  ext i
  rcases hi : π i with _ | q
  · simp [reassign, hi, hx]
  · simp [reassign, hi]

/-- **Purification** (Gottesman 2000, Theorem 3): a mixed-state scheme becomes a pure-state
scheme when its discarded shares are handed to a new player `x`, and the access structure of
the pure scheme is the purification of the old one: a set containing `x` is authorized exactly
when its complement was unauthorized. -/
theorem Realizes.reassign [Fintype P] [Nonempty k] (h : Realizes U π Γ) (x : P) :
    Realizes U (reassign π x) (purify Γ x) := by
  refine ⟨fun B hB ↦ ?_, fun B hB ↦ ?_⟩
  · by_cases hx : x ∈ B
    · simp only [purify, hx, ↓reduceIte] at hB
      rw [heldBy_reassign_of_mem hx, ← learnsNothing_iff_canRecover_compl]
      exact h.learnsNothing _ hB
    · simp only [purify, hx, ↓reduceIte] at hB
      rw [heldBy_reassign_of_notMem hx]
      exact h.canRecover B hB
  · by_cases hx : x ∈ B
    · simp only [purify, hx, ↓reduceIte, not_not] at hB
      rw [heldBy_reassign_of_mem hx, ← canRecover_iff_learnsNothing_compl U]
      exact h.canRecover _ hB
    · simp only [purify, hx, ↓reduceIte] at hB
      rw [heldBy_reassign_of_notMem hx]
      exact h.learnsNothing B hB

end Players

section Compose

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  {Y : ∀ i, J i → Type} [∀ i j, Fintype (Y i j)] [∀ i j, DecidableEq (Y i j)]
  {Q : QCode (∀ i, X i)} {R : ∀ i, QCode (∀ j, Y i j)} {k : Type} [Fintype k] [DecidableEq k]
  {P : Type} [DecidableEq P]

theorem blockSites_heldBy (πi : ∀ i, J i → Option P) (B : Finset P) (i : ι) :
    blockSites (heldBy (fun q : Σ i, J i ↦ πi q.1 q.2) B) i = heldBy (πi i) B := by
  ext j
  simp

/-- **Concatenation of secret-sharing schemes** (Gottesman 2000, Theorem 7): if the top scheme
`U`, with every site its own player, realizes `Γ₀`, and the block scheme `V i` with the
assignment `πi i` of its shares realizes `Γi i`, then the concatenated scheme realizes the
composed access structure. The block schemes may differ and may discard shares, and a player
may receive shares from several blocks. -/
theorem Realizes.sigmaConcat [Nonempty k] [∀ i, Nonempty (X i)] {U : Encoder Q k}
    {V : ∀ i, Encoder (R i) (X i)} {Γ₀ : AccessStructure ι} (hU : Realizes U some Γ₀)
    {πi : ∀ i, J i → Option P} {Γi : ι → AccessStructure P}
    (hV : ∀ i, Realizes (V i) (πi i) (Γi i)) :
    Realizes (U.sigmaConcat V) (fun q ↦ πi q.1 q.2) (compose Γ₀ Γi) := by
  classical
  refine ⟨fun B hB ↦ ?_, fun B hB ↦ ?_⟩
  · have h := hU.canRecover _ hB
    rw [heldBy_some] at h
    refine canRecover_sigmaConcat U V h fun i hi ↦ ?_
    rw [blockSites_heldBy]
    exact (hV i).canRecover B (Finset.mem_filter.mp hi).2
  · have h := hU.learnsNothing _ hB
    rw [heldBy_some] at h
    refine learnsNothing_sigmaConcat V h fun i hi ↦ ?_
    rw [blockSites_heldBy]
    exact (hV i).learnsNothing B fun h' ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)

end Compose

end QCode

/-! ### Threshold structures realized by mixed-state schemes -/

namespace QCode

open AccessStructure

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {Q : QCode (∀ i, X i)} {k : Type} [Fintype k] [DecidableEq k]
  {P : Type} [Fintype P] [DecidableEq P] {U : Encoder Q k} {π : ι → Option P} {t : ℕ}

/-- **The no-cloning bound for mixed threshold schemes**: a scheme, pure or mixed, realizing the
`((t, n))` threshold structure on `n ≥ t` players for a secret of dimension at least two has
`n < 2 t`. -/
theorem Realizes.card_lt_two_mul (h : Realizes U π fun B ↦ t ≤ B.card)
    (hk : 2 ≤ Fintype.card k) (ht : t ≤ Fintype.card P) : Fintype.card P < 2 * t := by
  by_contra hlt
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset P)) (n := t)
    (by rw [Finset.card_univ]; exact ht)
  refine (h.isQuantum hk).not_disjoint (A := A) (B := Aᶜ) (by simp [hA]) ?_ disjoint_compl_right
  rw [Finset.card_compl]
  omega

/-- **Authorized and unauthorized sets of mixed schemes need not be complementary**: when
`n + 1 < 2 t`, in every scheme realizing the `((t, n))` threshold structure some set of players
and its complement both learn nothing about the secret. -/
theorem Realizes.exists_learnsNothing_and_compl (h : Realizes U π fun B ↦ t ≤ B.card)
    (ht : 1 ≤ t) (hn : Fintype.card P + 1 < 2 * t) :
    ∃ B : Finset P, LearnsNothing Q (heldBy π B) ∧ LearnsNothing Q (heldBy π Bᶜ) := by
  obtain ⟨B, -, hB⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset P))
    (n := min (t - 1) (Fintype.card P)) (by rw [Finset.card_univ]; omega)
  refine ⟨B, h.learnsNothing B (by omega), h.learnsNothing Bᶜ ?_⟩
  rw [Finset.card_compl]
  omega

/-- **Threshold schemes with `n < 2 t - 1` are mixed** (Gottesman 2000): a scheme realizing the
`((t, n))` threshold structure with `n + 1 < 2 t` for a secret of dimension at least two discards
some share; only `n = 2 t - 1` allows a pure-state scheme. -/
theorem Realizes.exists_eq_none_of_threshold (h : Realizes U π fun B ↦ t ≤ B.card)
    (hk : 2 ≤ Fintype.card k) (ht : 1 ≤ t) (hn : Fintype.card P + 1 < 2 * t) :
    ∃ i, π i = none := by
  by_contra hπ
  push Not at hπ
  have hsd := h.isSelfDual hk hπ
  obtain ⟨B, -, hB⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset P))
    (n := min (t - 1) (Fintype.card P)) (by rw [Finset.card_univ]; omega)
  have h₁ : ¬ t ≤ B.card := by omega
  have h₂ : ¬ t ≤ Bᶜ.card := by rw [Finset.card_compl]; omega
  exact h₂ ((hsd B).mpr h₁)

end QCode

/-! ### Schemes with shares over a finite field, and the general construction -/

/-- A secret-sharing scheme among the players `P`, for a secret with basis `k`, whose shares are
`F`-dimensional systems: an encoder into the register of the sites `Site`, and the assignment of
the share at every site to a player (`none`: the share is discarded). -/
structure SharingScheme (F k P : Type) [Fintype F] [DecidableEq F] [Fintype k]
    [DecidableEq k] where
  /-- The sites of the register. -/
  Site : Type
  [fintypeSite : Fintype Site]
  [decEqSite : DecidableEq Site]
  /-- The code. -/
  code : QCode (Site → F)
  /-- The encoder of the secret. -/
  encoder : Encoder code k
  /-- The player receiving the share at each site; `none` for a discarded share. -/
  assign : Site → Option P

attribute [instance] SharingScheme.fintypeSite SharingScheme.decEqSite

namespace SharingScheme

open AccessStructure QCode

variable {F k P : Type} [Fintype F] [DecidableEq F] [Fintype k] [DecidableEq k] [DecidableEq P]

/-- The scheme realizes the access structure `Γ`. -/
def Realizes (S : SharingScheme F k P) (Γ : AccessStructure P) : Prop :=
  QCode.Realizes (X := fun _ : S.Site ↦ F) S.encoder S.assign Γ

theorem Realizes.congr {S : SharingScheme F k P} {Γ Γ' : AccessStructure P} (h : S.Realizes Γ)
    (hΓ : ∀ B, Γ B ↔ Γ' B) : S.Realizes Γ' :=
  QCode.Realizes.congr h hΓ

/-- The concatenation of the top encoder `U`, on the sites `O`, with the scheme `inner o` for the
share at each site `o`. -/
def compose {O : Type} [Fintype O] [DecidableEq O] {Q : QCode (O → F)} (U : Encoder Q k)
    (inner : O → SharingScheme F F P) : SharingScheme F k P where
  Site := Σ o, (inner o).Site
  code := QCode.sigmaConcat (Y := fun _ _ ↦ F) Q fun o ↦ (inner o).encoder.toMatrix
  encoder := U.sigmaConcat fun o ↦ (inner o).encoder
  assign q := (inner q.1).assign q.2

/-- **Concatenated schemes realize composed access structures** (Gottesman 2000, Theorem 7). -/
theorem realizes_compose [Nonempty k] [Nonempty F] {O : Type} [Fintype O] [DecidableEq O]
    {Q : QCode (O → F)} {U : Encoder Q k} {Γ₀ : AccessStructure O}
    (hU : QCode.Realizes (X := fun _ : O ↦ F) U some Γ₀) {inner : O → SharingScheme F F P}
    {Γo : O → AccessStructure P} (h : ∀ o, (inner o).Realizes (Γo o)) :
    (compose U inner).Realizes (AccessStructure.compose Γ₀ Γo) :=
  QCode.Realizes.sigmaConcat (Y := fun _ _ ↦ F) hU h

end SharingScheme

namespace SharingScheme

open AccessStructure QCode FieldStabCode

section Field

variable {P : Type} [DecidableEq P] in
/-- The shares held by `B` when the sites `A ⊕ Fin m` go to the players of `A` and the sites of
`Fin m` are discarded are as many as the players of `A` in `B`. -/
theorem card_heldBy_sumElim (A : Finset P) (m : ℕ) (B : Finset P) :
    (heldBy (Sum.elim (fun a : {x // x ∈ A} ↦ some a.val) fun _ : Fin m ↦ none) B).card =
      (A ∩ B).card := by
  rw [heldBy, Finset.card_filter, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Option.some.injEq, exists_eq_right', reduceCtorEq,
    and_false, exists_false, ↓reduceIte, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_coe_sort A (fun x ↦ if x ∈ B then 1 else 0), ← Finset.card_filter,
    Finset.filter_mem_eq_inter]

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (p : ℕ) [Fact p.Prime]
  [Algebra (ZMod p) F] {P : Type} [DecidableEq P]

include p

/-- **Pure threshold schemes over `GF(q)`** (Cleve-Gottesman-Lo 1999): on any set `O` of
`2 t - 1 < q` sites, a polynomial code gives a `((t, 2 t - 1))` threshold scheme sharing one
`q`-dimensional secret, with logical basis `GF(q)`. -/
theorem exists_encoder_isThresholdScheme {O : Type} [Fintype O] [DecidableEq O] {t : ℕ}
    (ht : Fintype.card O + 1 = 2 * t) (hF : Fintype.card O < Fintype.card F) :
    ∃ (Q : QCode (O → F)) (U : Encoder Q F), IsThresholdScheme (X := fun _ : O ↦ F) U t := by
  have ht1 : 1 ≤ t := by omega
  obtain ⟨e⟩ : Nonempty (O ↪ Fˣ) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_units]; omega)
  have hinj : Function.Injective fun o ↦ (e o : F) := fun a b h ↦ e.injective (Units.ext h)
  have h0 : ∀ o, (e o : F) ≠ 0 := fun o ↦ (e o).ne_zero
  obtain ⟨V, hV, hQV⟩ := QCode.exists_isometry_range_eq_of_card (k := F)
    (polynomialCode (p := p) (fun o ↦ (e o : F)) h0 t 1 ht1).codeSpace
    (finrank_polynomialCode_threshold hinj h0 ht1 (by omega))
  exact ⟨_, ⟨V, hV, hQV⟩, isThresholdScheme_polynomialCode hinj h0 ht1 ht _⟩

/-- **Threshold schemes among a set of players**: for a set `A` of players and `m` discarded
shares with `|A| + m = 2 t - 1 < q`, discarding `m` shares of a `((t, 2 t - 1))` polynomial scheme
gives a scheme in which a set `B` of players is authorized exactly when it contains at least `t`
players of `A`. -/
theorem exists_scheme_threshold (A : Finset P) {t m : ℕ} (ht : A.card + m + 1 = 2 * t)
    (hF : A.card + m < Fintype.card F) :
    ∃ S : SharingScheme F F P, (∀ i q, S.assign i = some q → q ∈ A) ∧
      S.Realizes fun B ↦ t ≤ (A ∩ B).card := by
  obtain ⟨Q, U, hU⟩ := exists_encoder_isThresholdScheme (F := F) p
    (O := {x // x ∈ A} ⊕ Fin m) (t := t)
    (by simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]; omega)
    (by simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]; omega)
  refine ⟨⟨{x // x ∈ A} ⊕ Fin m, Q, U, Sum.elim (fun a ↦ some a.val) fun _ ↦ none⟩, ?_, ?_, ?_⟩
  · rintro (a | j) q h
    · simp only [Sum.elim_inl, Option.some.injEq] at h
      exact h ▸ a.property
    · simp at h
  · intro B hB
    exact hU.canRecover _ (by rw [card_heldBy_sumElim]; exact hB)
  · intro B hB
    exact hU.learnsNothing _ (by rw [card_heldBy_sumElim]; omega)

/-- **Mixed `((t, n))` threshold schemes exist for all `n ≤ 2 t - 1`** (Cleve-Gottesman-Lo 1999,
Gottesman 2000): discarding `2 t - 1 - n` shares of the `((t, 2 t - 1))` polynomial scheme
over `GF(q)`, `q ≥ 2 t`, leaves a scheme in which every `t` of the `n` players can recover the
secret and fewer learn nothing. -/
theorem exists_scheme_threshold_card [Fintype P] {t : ℕ} (hn : Fintype.card P < 2 * t)
    (hF : 2 * t ≤ Fintype.card F) :
    ∃ S : SharingScheme F F P, S.Realizes fun B ↦ t ≤ B.card := by
  obtain ⟨S, -, hS⟩ := exists_scheme_threshold (F := F) p (Finset.univ : Finset P)
    (t := t) (m := 2 * t - 1 - Fintype.card P) (by rw [Finset.card_univ]; omega)
    (by rw [Finset.card_univ]; omega)
  exact ⟨S, hS.congr fun B ↦ by rw [Finset.univ_inter]⟩

/-- A scheme in which no player receives anything realizes the empty access structure. -/
theorem exists_scheme_bot :
    ∃ S : SharingScheme F F P, (∀ i, S.assign i = none) ∧ S.Realizes fun _ ↦ False := by
  obtain ⟨Q, U, -⟩ := exists_encoder_isThresholdScheme (F := F) p (O := Fin 1) (t := 1) (by simp)
    (by rw [Fintype.card_fin]; exact Fintype.one_lt_card)
  refine ⟨⟨Fin 1, Q, U, fun _ ↦ none⟩, fun _ ↦ rfl, fun _ h ↦ h.elim, fun B _ ↦ ?_⟩
  have : heldBy (fun _ : Fin 1 ↦ (none : Option P)) B = ∅ := by
    ext i
    simp
  change LearnsNothing Q (heldBy (fun _ : Fin 1 ↦ (none : Option P)) B)
  rw [this]
  exact learnsNothing_empty Q

/-- **The general construction** (Gottesman 2000, Theorem 8), by induction on the set `N` of
players that matter. Discarding the player `x`, the induction hypothesis realizes the
restriction of `Γ` to the other players; handing the discarded shares to `x` gives a pure
scheme for a self-dual structure containing `Γ`. Then a `((r, 2 r - 1))` polynomial scheme, `r`
being the number of authorized sets, is concatenated with a `((|A|, |A|))` scheme for every
authorized set `A` on its first `r` shares and with the purified scheme on its last `r - 1`
shares. -/
theorem exists_scheme_realizes_of_support [Finite P] (N : Finset P) :
    ∀ Γ : AccessStructure P, Γ.IsQuantum → (∀ B, Γ B → Γ (B ∩ N)) →
      2 ^ (N.card + 1) ≤ Fintype.card F →
      ∃ S : SharingScheme F F P, (∀ i q, S.assign i = some q → q ∈ N) ∧ S.Realizes Γ := by
  classical
  have := Fintype.ofFinite P
  induction N using Finset.induction_on with
  | empty =>
    intro Γ hΓ hN _
    obtain ⟨S, hS, hR⟩ := exists_scheme_bot p (F := F) (P := P)
    refine ⟨S, fun i q h ↦ by simp [hS i] at h, hR.congr fun B ↦ ?_⟩
    simp only [false_iff]
    intro hB
    have h₀ := hN B hB
    rw [Finset.inter_empty] at h₀
    exact hΓ.not_disjoint h₀ h₀ (Finset.disjoint_empty_left _)
  | insert x N' hx IH =>
    intro Γ hΓ hN hF
    have hcardN : (insert x N').card = N'.card + 1 := Finset.card_insert_of_notMem hx
    -- the restriction of `Γ` to `N'`
    let Γ' : AccessStructure P := fun B ↦ Γ (B ∩ N')
    have hΓ' : Γ'.IsQuantum :=
      ⟨fun A B hA hAB ↦ hΓ.mono hA (Finset.inter_subset_inter_right hAB),
        fun A B hA hB hAB ↦ hΓ.not_disjoint hA hB
          (hAB.mono Finset.inter_subset_left Finset.inter_subset_left)⟩
    obtain ⟨S₁, hS₁, hR₁⟩ := IH Γ' hΓ' (fun B hB ↦ by simpa [Γ', Finset.inter_assoc] using hB)
      (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hF)
    -- purification: the discarded shares go to `x`
    let S₂ : SharingScheme F F P := { S₁ with assign := reassign S₁.assign x }
    have hR₂ : S₂.Realizes (purify Γ' x) := QCode.Realizes.reassign hR₁ x
    have hS₂ : ∀ i q, S₂.assign i = some q → q ∈ insert x N' := by
      intro i q h
      change reassign S₁.assign x i = some q at h
      rcases hi : S₁.assign i with _ | q'
      · simp [reassign, hi] at h
        simp [h]
      · simp only [reassign, hi, Option.getD_some, Option.some.injEq] at h
        exact Finset.mem_insert_of_mem (h ▸ hS₁ i q' hi)
    have hle : ∀ B, Γ B → purify Γ' x B := by
      intro B hB
      by_cases hxB : x ∈ B
      · simp only [purify, hxB, ↓reduceIte]
        exact fun h ↦ hΓ.not_disjoint hB h
          (Finset.disjoint_of_subset_right Finset.inter_subset_left disjoint_compl_right)
      · simp only [purify, hxB, ↓reduceIte, Γ']
        have h₁ := hN B hB
        rwa [Finset.inter_insert_of_notMem hxB] at h₁
    -- the authorized subsets of `N`
    set 𝒜 := (insert x N').powerset.filter Γ with h𝒜
    by_cases h𝒜e : 𝒜 = ∅
    · obtain ⟨S, hS, hR⟩ := exists_scheme_bot p (F := F) (P := P)
      refine ⟨S, fun i q h ↦ by simp [hS i] at h, hR.congr fun B ↦ ?_⟩
      simp only [false_iff]
      intro hB
      have hmem : B ∩ insert x N' ∈ 𝒜 :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hN B hB⟩
      rw [h𝒜e] at hmem
      exact Finset.notMem_empty _ hmem
    set r := 𝒜.card with hr
    have hr1 : 1 ≤ r := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp h𝒜e)
    have hr2 : r ≤ 2 ^ (insert x N').card :=
      (Finset.card_filter_le _ _).trans (Finset.card_powerset _).le
    have hpow : 2 ^ ((insert x N').card + 1) = 2 * 2 ^ (insert x N').card := by
      rw [pow_succ, mul_comm]
    have hlt : (insert x N').card < 2 ^ (insert x N').card := Nat.lt_two_pow_self
    -- the outer `((r, 2 r - 1))` scheme
    obtain ⟨Q, U, hU⟩ := exists_encoder_isThresholdScheme (F := F) p
      (O := {A // A ∈ 𝒜} ⊕ Fin (r - 1))
      (t := r) (by simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]; omega)
      (by simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]; omega)
    have hUr : QCode.Realizes (X := fun _ ↦ F) U some fun W ↦ r ≤ W.card :=
      ⟨fun W hW ↦ hU.canRecover _ (by rwa [heldBy_some]),
        fun W hW ↦ hU.learnsNothing _ (by rw [heldBy_some]; omega)⟩
    -- the inner `((|A|, |A|))` schemes
    have hA : ∀ a : {A // A ∈ 𝒜}, ∃ S : SharingScheme F F P,
        (∀ i q, S.assign i = some q → q ∈ insert x N') ∧ S.Realizes fun B ↦ a.val ⊆ B := by
      intro a
      obtain ⟨haN, haΓ⟩ := Finset.mem_filter.mp a.property
      have haN' := Finset.mem_powerset.mp haN
      have hpos : 1 ≤ a.val.card := by
        by_contra h0
        have he : a.val = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [he] at haΓ
        exact hΓ.not_disjoint haΓ haΓ (Finset.disjoint_empty_left _)
      have hcard := Finset.card_le_card haN'
      obtain ⟨S, hS, hR⟩ := exists_scheme_threshold (F := F) p a.val (t := a.val.card)
        (m := a.val.card - 1) (by omega) (by omega)
      refine ⟨S, fun i q h ↦ haN' (hS i q h), hR.congr fun B ↦ ?_⟩
      constructor
      · intro h
        rw [← Finset.eq_of_subset_of_card_le Finset.inter_subset_left h]
        exact Finset.inter_subset_right
      · intro h
        rw [Finset.inter_eq_left.mpr h]
    choose SA hSA_assign hSA using hA
    let inner : {A // A ∈ 𝒜} ⊕ Fin (r - 1) → SharingScheme F F P := Sum.elim SA fun _ ↦ S₂
    let Γo : {A // A ∈ 𝒜} ⊕ Fin (r - 1) → AccessStructure P :=
      Sum.elim (fun a B ↦ a.val ⊆ B) fun _ ↦ purify Γ' x
    have hinner : ∀ o, (inner o).Realizes (Γo o) := by
      rintro (a | j)
      exacts [hSA a, hR₂]
    refine ⟨compose U inner, ?_, (realizes_compose hUr hinner).congr fun B ↦ ?_⟩
    · rintro ⟨a | j, i⟩ q h
      exacts [hSA_assign a i q h, hS₂ i q h]
    · simp only [AccessStructure.compose]
      constructor
      · intro h
        by_contra hB
        have hsub : (Finset.univ.filter fun o ↦ Γo o B) ⊆
            Finset.univ.map Function.Embedding.inr := by
          intro o ho
          rcases o with a | j
          · exact absurd
              (hΓ.mono (Finset.mem_filter.mp a.property).2 (Finset.mem_filter.mp ho).2) hB
          · exact Finset.mem_map_of_mem _ (Finset.mem_univ j)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hc
        omega
      · intro hB
        let a₀ : {A // A ∈ 𝒜} :=
          ⟨B ∩ insert x N',
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hN B hB⟩⟩
        have hsub : insert (Sum.inl a₀) (Finset.univ.map Function.Embedding.inr) ⊆
            (Finset.univ.filter fun o ↦ Γo o B) := by
          intro o ho
          rw [Finset.mem_insert, Finset.mem_map] at ho
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases ho with rfl | ⟨j, -, rfl⟩
          · exact Finset.inter_subset_left
          · exact hle B hB
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, Finset.card_univ,
          Fintype.card_fin] at hc
        omega

/-- **Every quantum access structure is realized** (Gottesman 2000, Theorem 8; Smith 2000): a
monotone access structure on `n` players without two disjoint authorized sets is realized by a
(generally mixed-state) scheme sharing a `q`-dimensional secret in shares over `GF(q)`, for every
`q ≥ 2 ^ (n + 1)`. -/
theorem exists_scheme_realizes [Fintype P] {Γ : AccessStructure P} (hΓ : Γ.IsQuantum)
    (hF : 2 ^ (Fintype.card P + 1) ≤ Fintype.card F) :
    ∃ S : SharingScheme F F P, S.Realizes Γ := by
  obtain ⟨S, -, hS⟩ := exists_scheme_realizes_of_support p Finset.univ Γ hΓ
    (fun B hB ↦ by rwa [Finset.inter_univ]) (by rwa [Finset.card_univ])
  exact ⟨S, hS⟩

/-- **Every self-dual monotone access structure is realized by a pure-state scheme**
(Gottesman 2000, Theorem 8): no share is discarded. The scheme for the restriction to all
players but one, `x`, is purified by handing its discarded shares to `x`. -/
theorem exists_pure_scheme_of_isSelfDual [Fintype P] {Γ : AccessStructure P}
    (hmono : ∀ ⦃A B⦄, Γ A → A ⊆ B → Γ B) (hsd : IsSelfDual Γ)
    (hF : 2 ^ (Fintype.card P + 1) ≤ Fintype.card F) :
    ∃ S : SharingScheme F F P, (∀ i, S.assign i ≠ none) ∧ S.Realizes Γ := by
  classical
  obtain ⟨x⟩ : Nonempty P := by
    by_contra hP
    rw [not_nonempty_iff] at hP
    have h := hsd ∅
    rw [Finset.compl_empty, Finset.univ_eq_empty] at h
    exact (iff_not_self h).elim
  let Γ' : AccessStructure P := fun B ↦ Γ (B ∩ Finset.univ.erase x)
  have hq := hsd.isQuantum hmono
  have hΓ' : Γ'.IsQuantum :=
    ⟨fun A B hA hAB ↦ hq.mono hA (Finset.inter_subset_inter_right hAB),
      fun A B hA hB hAB ↦ hq.not_disjoint hA hB
        (hAB.mono Finset.inter_subset_left Finset.inter_subset_left)⟩
  have hcard : (Finset.univ.erase x).card + 1 = Fintype.card P := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
    have := Fintype.card_pos_iff.mpr ⟨x⟩
    omega
  obtain ⟨S₁, -, hR₁⟩ := exists_scheme_realizes_of_support p (Finset.univ.erase x) Γ' hΓ'
    (fun B hB ↦ by simpa [Γ', Finset.inter_assoc] using hB)
    (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hF)
  refine ⟨{ S₁ with assign := reassign S₁.assign x }, fun i ↦ by simp [reassign],
    (QCode.Realizes.reassign hR₁ x).congr fun B ↦ ?_⟩
  by_cases hxB : x ∈ B
  · have he : Bᶜ ∩ Finset.univ.erase x = Bᶜ := by
      ext y
      by_cases hy : y = x <;> simp [hy, hxB]
    simp only [purify, hxB, ↓reduceIte, Γ', he]
    rw [hsd B, not_not]
  · have he : B ∩ Finset.univ.erase x = B := by
      ext y
      by_cases hy : y = x <;> simp [hy, hxB]
    simp only [purify, hxB, ↓reduceIte, Γ', he]

end Field

variable {P : Type} [DecidableEq P]

/-- **Characterization of quantum access structures** (Gottesman 2000, Theorem 8; Smith 2000):
an access structure is realized by some quantum secret-sharing scheme exactly when it is
monotone and has no two disjoint authorized sets. Necessity is `QCode.Realizes.isQuantum` (for
schemes on any register); sufficiency uses shares over a prime field `GF(p)`,
`p ≥ 2 ^ (n + 1)`. -/
theorem isQuantum_iff_exists [Finite P] (Γ : AccessStructure P) :
    Γ.IsQuantum ↔ ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (S : SharingScheme F F P), S.Realizes Γ := by
  constructor
  · intro hΓ
    have := Fintype.ofFinite P
    obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (2 ^ (Fintype.card P + 1))
    have : Fact p.Prime := ⟨hpp⟩
    have : NeZero p := ⟨hpp.ne_zero⟩
    obtain ⟨S, hS⟩ := exists_scheme_realizes (F := ZMod p) p hΓ (by rwa [ZMod.card])
    exact ⟨ZMod p, inferInstance, inferInstance, inferInstance, S, hS⟩
  · rintro ⟨F, _, _, _, S, hS⟩
    exact QCode.Realizes.isQuantum hS Fintype.one_lt_card

/-- **Characterization of pure-state access structures** (Gottesman 2000, Corollary 2 and
Theorem 8): an access structure is realized by a pure-state scheme, one discarding no share,
exactly when it is monotone and self-dual. -/
theorem isSelfDual_iff_exists_pure [Fintype P] (Γ : AccessStructure P) :
    ((∀ ⦃A B⦄, Γ A → A ⊆ B → Γ B) ∧ IsSelfDual Γ) ↔
      ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
        (S : SharingScheme F F P), (∀ i, S.assign i ≠ none) ∧ S.Realizes Γ := by
  constructor
  · rintro ⟨hmono, hsd⟩
    obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (2 ^ (Fintype.card P + 1))
    have : Fact p.Prime := ⟨hpp⟩
    have : NeZero p := ⟨hpp.ne_zero⟩
    obtain ⟨S, hπ, hS⟩ := exists_pure_scheme_of_isSelfDual (F := ZMod p) p hmono hsd
      (by rwa [ZMod.card])
    exact ⟨ZMod p, inferInstance, inferInstance, inferInstance, S, hπ, hS⟩
  · rintro ⟨F, _, _, _, S, hπ, hS⟩
    exact ⟨(QCode.Realizes.isQuantum hS Fintype.one_lt_card).mono,
      QCode.Realizes.isSelfDual hS Fintype.one_lt_card hπ⟩

end SharingScheme

/-! ### A mixed-state qutrit scheme -/

namespace QutritSharing

open QCode

/-- Discard the share at site `2` of the qutrit `((2, 3))` scheme; the players are the sites. -/
def discardTwo : Fin 3 → Option (Fin 3) :=
  fun i ↦ if i = 2 then none else some i

/-- **Authorized and unauthorized sets of a mixed scheme are not complementary**
(Gottesman 2000): after the share of player `2` of the qutrit `((2, 3))` scheme is discarded,
player `0` learns nothing about the secret, and neither do the remaining players `1` and `2`,
who hold only the share of player `1`. In the pure scheme the complement `{1, 2}` of `{0}` is
authorized. -/
theorem learnsNothing_discardTwo :
    LearnsNothing code (heldBy discardTwo {0}) ∧ LearnsNothing code (heldBy discardTwo {0}ᶜ) ∧
      CanRecover encoder ({0} : Finset (Fin 3))ᶜ := by
  have h₀ : heldBy discardTwo ({0} : Finset (Fin 3)) = {0} := by decide
  have h₁ : heldBy discardTwo ({0} : Finset (Fin 3))ᶜ = {1} := by decide
  rw [h₀, h₁]
  exact ⟨learnsNothing_single 0, learnsNothing_single 1, canRecover_pair 0⟩

end QutritSharing
