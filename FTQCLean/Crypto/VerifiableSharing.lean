/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Crypto.AccessStructure

/-!
# Verifiable quantum secret sharing: doubly encoded polynomial sharings

In verifiable quantum secret sharing (VQSS) and secure multiparty quantum computation
(Crépeau-Gottesman-Smith 2002), `t` of the `n` players may cheat. The dealer shares the secret
with a polynomial code, and every share is shared again among all players with the same code;
player `j` holds the share `j` of every second-level sharing. The resulting *doubly encoded*
state is a codeword of the concatenation of the polynomial code with itself, with the sites
assigned to players column by column. After the verification phase the cheaters can have
corrupted at most their own columns and the second-level sharings of their own shares, that is,
at most `t` whole blocks and `t` columns (the sets `B` and `C` of the "2-good trees" of
Crépeau-Gottesman-Smith, Definition 1).

This file proves the coding-theoretic core of the protocol, for `n ≥ 4 t + 1` and the
polynomial code with parameters `(n, 2 t + 1, 1)` at both levels:

* **share-error correction**: the doubly encoded code corrects every error on at most `t`
  blocks together with the shares of at most `t` players (`QCode.corrects_doubled`); the proof
  uses `QCode.detects_sigmaConcat` with the top code detecting the blocks and the block code
  detecting the columns;
* **honest-dealer correctness**: a single decoding channel recovers every secret after any
  operation of the cheaters of that form (`QCode.exists_decoder_doubled`);
* **privacy and reconstruction**: at most `2 t` players learn nothing, and all but at most
  `2 t` players recover the secret (`QCode.learnsNothing_doubled`,
  `QCode.canRecover_doubled`); for `n = 4 t + 1` the doubly encoded sharing is a
  `((2 t + 1, 4 t + 1))` threshold scheme among the players.

The interactive verification of the dealer (the random transversal checks against ancilla
sharings of `|0⟩` and `|+⟩`) and the analysis of cheating dealers are not formalized. The
bound `n ≥ 4 t + 1` is necessary for any code correcting `t` errors
(`QCode.four_mul_add_one_le_card_of_corrects`).

## Sources

* C. Crépeau, D. Gottesman, A. Smith, *Secure multi-party quantum computation*, STOC 2002,
  arXiv:quant-ph/0206138: the VQSS protocol with doubly encoded polynomial sharings for
  `n > 4 t`.
* Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
  Section 21.3 (title only), Section 9.1 (concatenation), Section 8.3 (polynomial codes).

## Main definitions

* `QCode.doubled`, `Encoder.doubled`: the doubly encoded code and its encoder.
* `QCode.doubledAssign`: site `⟨i, j⟩` goes to player `j`.
* `QCode.rowsCols`, `QCode.cheaterErrors`: the sites of some blocks and columns, and the errors
  of `t` cheaters.

## Main statements

* `QCode.detects_doubled`, `QCode.corrects_doubled`, `QCode.exists_decoder_doubled`.
* `QCode.learnsNothing_doubled`, `QCode.canRecover_doubled`, `QCode.realizes_doubled`.
* `FieldStabCode.exists_vqss`, `FieldStabCode.realizes_doubled_polynomialCode`: the statements
  for polynomial codes over `GF(q)`.
-/

open Matrix

namespace QCode

open AccessStructure

section Doubled

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Type} [Fintype A] [DecidableEq A]
  {Q R : QCode (ι → A)} {k : Type} [Fintype k] [DecidableEq k]

/-- The **doubly encoded** code of verifiable quantum secret sharing (Crépeau-Gottesman-Smith
2002): every share `i` of the top sharing `Q` is shared again, among all `n` players, by the
block code with encoder `V`. The site `⟨i, j⟩` carries share `j` of the sharing of share `i`. -/
def doubled (Q : QCode (ι → A)) (V : Encoder R A) : QCode ((Σ _ : ι, ι) → A) :=
  sigmaConcat (X := fun _ : ι ↦ A) (J := fun _ ↦ ι) (Y := fun _ _ ↦ A) Q fun _ ↦ V.toMatrix

/-- The encoder of the doubly encoded code. -/
def _root_.Encoder.doubled (U : Encoder Q k) (V : Encoder R A) : Encoder (doubled Q V) k :=
  U.sigmaConcat (X := fun _ : ι ↦ A) (J := fun _ ↦ ι) (Y := fun _ _ ↦ A) fun _ ↦ V

/-- Player `j` holds the share `j` of the sharing of every share `i`: the site `⟨i, j⟩` goes
to player `j`. -/
def doubledAssign : (Σ _ : ι, ι) → Option ι :=
  fun q ↦ some q.2

/-- The sites of the blocks `Rw` (the re-sharings of the shares of `Rw`) together with the
sites held by the players of `C`. -/
def rowsCols (Rw C : Finset ι) : Finset (Σ _ : ι, ι) :=
  Finset.univ.filter fun q ↦ q.1 ∈ Rw ∨ q.2 ∈ C

theorem rowsCols_mono {Rw Rw' C C' : Finset ι} (hR : Rw ⊆ Rw') (hC : C ⊆ C') :
    rowsCols Rw C ⊆ rowsCols Rw' C' := by
  intro q
  simp only [rowsCols, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.imp (fun h ↦ hR h) fun h ↦ hC h

/-- The shares held by a set of players are the columns of these players. -/
theorem heldBy_doubledAssign (C : Finset ι) :
    heldBy (doubledAssign (ι := ι)) C = rowsCols ∅ C := by
  ext q
  simp [doubledAssign, rowsCols]

theorem blockSites_rowsCols {Rw : Finset ι} (C : Finset ι) {i : ι} (hi : i ∉ Rw) :
    blockSites (J := fun _ ↦ ι) (rowsCols Rw C) i = C := by
  ext j
  simp [rowsCols, hi]

/-- **Detection by the doubly encoded code**: an operator acting on fewer than `d₁` whole blocks
and on the shares of fewer than `d₂` players is detected, if the top code has distance at least
`d₁` and the block code distance at least `d₂`. -/
theorem detects_doubled {d₁ d₂ : ℕ} (hQ : DistGE (X := fun _ : ι ↦ A) Q d₁) (V : Encoder R A)
    (hR : DistGE (X := fun _ : ι ↦ A) R d₂) {Rw C : Finset ι} (hRw : Rw.card < d₁)
    (hC : C.card < d₂) :
    Detects (doubled Q V)
      (ManyBody.supportedOperators (fun _ : Σ _ : ι, ι ↦ A) (rowsCols Rw C)) := by
  refine detects_sigmaConcat (X := fun _ : ι ↦ A) (J := fun _ ↦ ι) (Y := fun _ _ ↦ A)
    (fun _ ↦ V) (hQ Rw hRw) fun i hi ↦ ?_
  rw [blockSites_rowsCols C hi]
  exact hR C hC

/-- The errors that `t` cheating players can cause after verifiable sharing: arbitrary
operators on at most `t` whole blocks (the re-sharings of the cheaters' own shares) and on the
shares held by at most `t` players. -/
def cheaterErrors (ι A : Type) [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] (t : ℕ) :
    Set (Matrix ((Σ _ : ι, ι) → A) ((Σ _ : ι, ι) → A) ℂ) :=
  {E | ∃ Rw C : Finset ι, Rw.card ≤ t ∧ C.card ≤ t ∧ ManyBody.IsSupportedOn E (rowsCols Rw C)}

/-- **Share-error correction of the doubly encoded code** (Crépeau-Gottesman-Smith 2002): if the
top code and the block code both correct `t` arbitrary errors (distance `2 t + 1`), then the
doubly encoded code corrects every error on at most `t` whole blocks together with the shares of
at most `t` players. -/
theorem corrects_doubled {t : ℕ} (hQ : DistGE (X := fun _ : ι ↦ A) Q (2 * t + 1))
    (V : Encoder R A) (hR : DistGE (X := fun _ : ι ↦ A) R (2 * t + 1)) :
    Corrects (doubled Q V) (cheaterErrors ι A t) := by
  rintro E ⟨Rw₁, C₁, hR₁, hC₁, hE⟩ F ⟨Rw₂, C₂, hR₂, hC₂, hF⟩
  have hsupp : ManyBody.IsSupportedOn (Eᴴ * F) (rowsCols (Rw₁ ∪ Rw₂) (C₁ ∪ C₂)) :=
    ((hE.mono (rowsCols_mono Finset.subset_union_left Finset.subset_union_left)).conjTranspose).mul
      (hF.mono (rowsCols_mono Finset.subset_union_right Finset.subset_union_right))
  refine detects_doubled hQ V hR ?_ ?_ hsupp
  · exact (Finset.card_union_le _ _).trans_lt (by omega)
  · exact (Finset.card_union_le _ _).trans_lt (by omega)

/-- **Privacy of the doubly encoded sharing**: fewer than `d` players learn nothing about the
secret when the block code has distance at least `d`. -/
theorem learnsNothing_doubled (V : Encoder R A) {d : ℕ}
    (hR : DistGE (X := fun _ : ι ↦ A) R d) {C : Finset ι} (hC : C.card < d) :
    LearnsNothing (doubled Q V) (heldBy doubledAssign C) := by
  refine learnsNothing_sigmaConcat (X := fun _ : ι ↦ A) (J := fun _ ↦ ι) (Y := fun _ _ ↦ A)
    (fun _ ↦ V) (W := ∅) (learnsNothing_empty Q) fun i _ ↦ ?_
  rw [heldBy_doubledAssign, blockSites_rowsCols C (Finset.notMem_empty i)]
  exact learnsNothing_iff_detects.mpr (hR C hC)

/-- **Reconstruction from the doubly encoded sharing**: all but fewer than `d` players can
recover the secret when the block code has distance at least `d`. -/
theorem canRecover_doubled [Nonempty k] [Nonempty A] (U : Encoder Q k) (V : Encoder R A) {d : ℕ}
    (hR : DistGE (X := fun _ : ι ↦ A) R d) {C : Finset ι} (hC : Cᶜ.card < d) :
    CanRecover (U.doubled V) (heldBy doubledAssign C) := by
  refine canRecover_sigmaConcat (X := fun _ : ι ↦ A) (J := fun _ ↦ ι) (Y := fun _ _ ↦ A) U
    (fun _ ↦ V) (W := Finset.univ) (canRecover_univ U) fun i _ ↦ ?_
  rw [heldBy_doubledAssign, blockSites_rowsCols C (Finset.notMem_empty i),
    canRecover_iff_learnsNothing_compl V]
  exact learnsNothing_iff_detects.mpr (hR Cᶜ hC)

/-- **The doubly encoded sharing is a threshold scheme among the players**: if the block code
has distance at least `d` on `2 d - 1` sites, then every `d` players can recover the secret and
fewer learn nothing. -/
theorem realizes_doubled [Nonempty k] [Nonempty A] (U : Encoder Q k) (V : Encoder R A) {d : ℕ}
    (hR : DistGE (X := fun _ : ι ↦ A) R d) (hn : Fintype.card ι + 1 = 2 * d) :
    Realizes (X := fun _ : Σ _ : ι, ι ↦ A) (U.doubled V) doubledAssign fun B ↦ d ≤ B.card :=
  ⟨fun _ hB ↦ canRecover_doubled U V hR (by rw [Finset.card_compl]; omega),
    fun _ hB ↦ learnsNothing_doubled V hR (by omega)⟩

/-- **Honest-dealer correctness** (Crépeau-Gottesman-Smith 2002): if both levels correct `t`
errors, a single decoding channel recovers every secret from its doubly encoded sharing after
any quantum operation whose Kraus operators act on at most `t` whole blocks and on the shares of
at most `t` players (or are linear combinations of such operators). -/
theorem exists_decoder_doubled [Nonempty k] (U : Encoder Q k) (V : Encoder R A) {t : ℕ}
    (hQ : DistGE (X := fun _ : ι ↦ A) Q (2 * t + 1))
    (hR : DistGE (X := fun _ : ι ↦ A) R (2 * t + 1)) :
    ∃ D : KrausFamily ((Σ _ : ι, ι) → A) k, D.IsTP ∧
      ∀ N : KrausFamily ((Σ _ : ι, ι) → A) ((Σ _ : ι, ι) → A), N.IsTP →
        (∀ i, N.op i ∈ Submodule.span ℂ (cheaterErrors ι A t)) →
        ∀ ρ : Matrix k k ℂ,
          D.map (N.map ((U.doubled V).toMatrix * ρ * (U.doubled V).toMatrixᴴ)) = ρ := by
  obtain ⟨D, hD⟩ := ((U.doubled V).isQECC_iff (𝓔 := cheaterErrors ι A t)).mpr
    (corrects_doubled hQ V hR)
  exact ⟨D, hD.isTP, fun N hN hmem ρ ↦ hD.map_map_eq (U.doubled V).isometry hN hmem ρ⟩

end Doubled

end QCode

/-! ### Doubly encoded polynomial sharings -/

namespace FieldStabCode

open QCode

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod p) F] {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → F}

/-- The polynomial code with parameters `(n, 2 t + 1, 1)` has distance at least `2 t + 1` when
`n ≥ 4 t + 1` (Crépeau-Gottesman-Smith 2002). -/
theorem distGE_polynomialCode_vqss (hinj : Function.Injective α) (h0 : ∀ i, α i ≠ 0) {t : ℕ}
    (hn : 4 * t + 1 ≤ Fintype.card ι) :
    QCode.DistGE (X := fun _ : ι ↦ F)
      (polynomialCode (p := p) α h0 (2 * t + 1) 1 (by omega)).codeSpace (2 * t + 1) :=
  distGE_iff_corrects_siteErrors.mpr
    ((corrects_polynomialCode_iff (k₁ := 2 * t + 1) hinj h0 (by omega) (by omega)).mpr
      ⟨le_rfl, by omega⟩)

/-- **Verifiable quantum secret sharing with polynomial codes** (Crépeau-Gottesman-Smith 2002):
for `n ≥ 4 t + 1` players and the polynomial code with parameters `(n, 2 t + 1, 1)` used at
both levels, the doubly encoded sharing of a `q`-dimensional secret

* corrects every error on at most `t` whole blocks together with the shares of at most `t`
  players, so that a single decoder restores the secret after the cheaters act;
* hides the secret from every set of at most `2 t` players;
* lets every set of all but at most `2 t` players recover the secret. -/
theorem exists_vqss (hinj : Function.Injective α) (h0 : ∀ i, α i ≠ 0) {t : ℕ}
    (hn : 4 * t + 1 ≤ Fintype.card ι) :
    ∃ (U V : Encoder (polynomialCode (p := p) α h0 (2 * t + 1) 1 (by omega)).codeSpace F),
      (∃ D : KrausFamily ((Σ _ : ι, ι) → F) F, D.IsTP ∧
        ∀ N : KrausFamily ((Σ _ : ι, ι) → F) ((Σ _ : ι, ι) → F), N.IsTP →
          (∀ i, N.op i ∈ Submodule.span ℂ (cheaterErrors ι F t)) →
          ∀ ρ : Matrix F F ℂ,
            D.map (N.map ((U.doubled V).toMatrix * ρ * (U.doubled V).toMatrixᴴ)) = ρ) ∧
      (∀ C : Finset ι, C.card ≤ 2 * t →
        LearnsNothing (doubled (polynomialCode (p := p) α h0 (2 * t + 1) 1 (by omega)).codeSpace V)
          (heldBy doubledAssign C)) ∧
      (∀ C : Finset ι, Fintype.card ι ≤ C.card + 2 * t →
        CanRecover (U.doubled V) (heldBy doubledAssign C)) := by
  obtain ⟨M, hM, hQM⟩ := QCode.exists_isometry_range_eq_of_card (k := F)
    (polynomialCode (p := p) α h0 (2 * t + 1) 1 (by omega)).codeSpace
    (finrank_polynomialCode_threshold hinj h0 (by omega) (by omega))
  let U : Encoder (polynomialCode (p := p) α h0 (2 * t + 1) 1 (by omega)).codeSpace F :=
    ⟨M, hM, hQM⟩
  have hd := distGE_polynomialCode_vqss (p := p) hinj h0 hn
  refine ⟨U, U, exists_decoder_doubled U U hd hd, fun C hC ↦ learnsNothing_doubled U hd
    (by omega), fun C hC ↦ canRecover_doubled U U hd ?_⟩
  rw [Finset.card_compl]
  omega

/-- With `n = 4 t + 1` players the doubly encoded polynomial sharing is a
`((2 t + 1, 4 t + 1))` threshold scheme among the players. -/
theorem realizes_doubled_polynomialCode (hinj : Function.Injective α) (h0 : ∀ i, α i ≠ 0)
    {t : ℕ} (hn : Fintype.card ι = 4 * t + 1) {k : Type} [Fintype k] [DecidableEq k]
    [Nonempty k] (U : Encoder (polynomialCode (p := p) α h0 (2 * t + 1) 1 (by omega)).codeSpace k)
    (V : Encoder (polynomialCode (p := p) α h0 (2 * t + 1) 1 (by omega)).codeSpace F) :
    Realizes (X := fun _ : Σ _ : ι, ι ↦ F) (U.doubled V) doubledAssign
      fun B ↦ 2 * t + 1 ≤ B.card :=
  realizes_doubled U V (distGE_polynomialCode_vqss (p := p) hinj h0 hn.ge) (by omega)

end FieldStabCode
