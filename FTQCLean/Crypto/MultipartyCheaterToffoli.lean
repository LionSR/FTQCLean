/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Crypto.MultipartyMagicTest
import FTQCLean.Crypto.VerifiableSharingGentle
import FTQCLean.Crypto.VerifiableSharingSchedule

/-!
# The Toffoli gadget against cheaters, and the verified cat state

Gottesman's book, Chapter 21 (secure multiparty quantum computation; the chapter text lists
section titles only), after Crépeau, Gottesman and Smith (2002) and Ben-Or, Crépeau, Gottesman,
Hassidim and Smith (2006). `PolynomialSharing.toffoli_mulVec_encoder_mixed` and
`PolynomialSharing.toffoli_mulVec_encoder_verified` prove the Toffoli gadget for honest players,
with the magic state tested by phase kickback from a cat state that is assumed correct. This file
handles **arbitrary cheaters** in the gadget and **verifies the cat state**.

## The gadget against `t` cheaters

Every player `i` holds its data triple and magic triple (`PolynomialSharing.SiteReg`). Its part
of the gadget with magic outcome `w` is `PolynomialSharing.gadgetSite`: Fourier gate on its
target share, subtraction and measurement of its magic shares (outcome `w`, then reset),
correction phase, inverse Fourier gate. The players' parts make up the gadget
(`PolynomialSharing.piKron_gadgetSite`, `PolynomialSharing.gadgetGlob_mulVec_vt`).

* `PolynomialSharing.sum_gadgetInv_mul_gadgetSite`: one player's family of operations, indexed
  by the outcome, is jointly left-invertible.
* `PolynomialSharing.exists_isSupportedOn_of_leftInverse` (**substitution**): with such a family,
  if every honest run with outcome words agreeing with `y` off the cheaters' set `T` gives a
  multiple of a fixed state `ψ₀`, then the honest players' operations alone (the cheaters doing
  nothing) give `E ψ₀` with `E` supported on `T`.
* `PolynomialSharing.piKron_gadgetSite_mulVec`: every honest run either gives the encoded Toffoli
  output or zero (`PolynomialSharing.injectPost_encoderMixed_eq_zero` for outcome words that
  share nothing).
* `PolynomialSharing.toffoli_mulVec_cheaters` (**main result**): for `k ≥ 2 t + 1`, `2 k ≤ n + 1`
  (so `n ≥ 4 t + 1`), at most `t` cheaters, the outcome `m` decoded from broadcast words in which
  the cheaters may lie about their own shares, and **any operator `X` of the cheaters on their
  registers**, the output is `E` applied to the encoded Toffoli output, with `E` supported on the
  cheaters' registers.
* `PolynomialSharing.exists_decoder_outEncoder`: a decoder of the cheaters' errors exists
  (Knill-Laflamme conditions of the encoded output, `PolynomialSharing.exists_outEncoder_conj_eq`).
* `PolynomialSharing.toffoli_decoded_cheaters`: it maps the output to a multiple of the Toffoli
  gate applied to the data (the encoded Toffoli on honest-reconstructed shares).
* `PolynomialSharing.toffoli_mulVec_cheaters_verified`: the same after the honest magic test of
  an arbitrary register (`PolynomialSharing.kickOut_accept`): verified magic state, cheaters and
  gadget in one statement.

## The verified cat state

* `PolynomialSharing.kickOutWith`: the kickback with an arbitrary control state;
  `PolynomialSharing.kickOutWith_catProj_accept`: after the cat test `Π_cat` the kickback is
  exactly the magic test, times the overlap with the cat state.
* `PolynomialSharing.traceDistance_catProj_le`: gentle measurement for the cat test.
* `PolynomialSharing.catProj_submatrix_eq`: **the cat test is the CSS consistency projector of
  the repetition code** `PolynomialSharing.repCode` (and its dual) with all sites honest, so
  `PolynomialSharing.average_catRounds` verifies the cat state by the two-basis checks of VQSS:
  acceptance implies passing the cat test except with weight `|F|^{-m} + |F|^{-k}` on average.
* `PolynomialSharing.cheaters_zmod7_hypotheses`: the hypotheses hold over `GF(7)` with `5` players
  and `t = 1`.

## Restrictions

* In `toffoli_mulVec_cheaters` the input is the honest encoding of the data and of the magic
  state (as certified by VQSS and the magic test), and the cheaters' operator acts after the
  honest players' operations. An operator of the cheaters on their own registers before the
  gadget commutes with the honest operations (disjoint supports) but this is not stated
  separately.
* The magic test and the cat verification are for honest players: the kickback outcome
  `∑ᵢ uᵢ` is an unprotected sum, which cheaters controlling some `uᵢ` can bias, and the cat
  verification takes all sites honest. A fault-tolerant (redundantly shared) measurement of the
  magic stabilizers is not formalized.
* Simulation-based security of the multiparty computation is not formalized.

## References

* C. Crépeau, D. Gottesman, A. Smith, *Secure multi-party quantum computation*, STOC 2002,
  arXiv:quant-ph/0206138.
* M. Ben-Or, C. Crépeau, D. Gottesman, A. Hassidim, A. Smith, *Secure multiparty quantum
  computation with (only) a strict honest majority*, FOCS 2006.
* Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Section 21.3
  (title only); Section 13.3 (magic states).
-/

open Matrix Finset
open scoped ComplexOrder Kronecker

namespace PolynomialSharing

/-! ### One player's operations in the Toffoli gadget -/

section Site

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- A player's register during the gadget: its three data shares and its three magic shares. -/
abbrev SiteReg (F : Type) : Type := (Fin 3 → F) × (Fin 3 → F)

/-- The single-site Fourier gate with coefficient `c` on the share of the target block. -/
noncomputable def fSite (χ : AddChar F ℂ) (c : F) : Matrix (Fin 3 → F) (Fin 3 → F) ℂ :=
  blockOp 2 (logicalFourier χ c)

/-- The single-site Fourier gates with coefficients `-c` and `c` are inverse up to `|F|`. -/
theorem fSite_neg_mul_fSite {χ : AddChar F ℂ} (hχ : χ ≠ 1) {c : F} (hc : c ≠ 0) :
    fSite χ (-c) * fSite χ c = (Fintype.card F : ℂ) • 1 := by
  have h := blockOp_logicalFourier_mul_cczPhase_mul hχ hc 0
  have hccz : cczPhase χ (0 : F) = 1 := by
    rw [cczPhase]
    simp
  have hperm : Qudit.permMatrix (toffoliPerm ((0 : F) / c)) = 1 := by
    ext y x
    rw [Qudit.permMatrix_apply, Matrix.one_apply]
    have hiff : y = toffoliPerm ((0 : F) / c) x ↔ y = x := by
      rw [eq_toffoliPerm_iff, zero_div, zero_mul, zero_mul, add_zero]
      constructor
      · rintro ⟨h0, h1, h2⟩
        funext i
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
      · rintro rfl
        exact ⟨rfl, rfl, rfl⟩
    simp only [hiff]
  rw [hccz, Matrix.mul_one, hperm] at h
  exact h

/-- The data operator `M` on a player's register, the identity on its magic shares. -/
noncomputable abbrev onData (M : Matrix (Fin 3 → F) (Fin 3 → F) ℂ) :
    Matrix (SiteReg F) (SiteReg F) ℂ :=
  M ⊗ₖ (1 : Matrix (Fin 3 → F) (Fin 3 → F) ℂ)

omit [Field F] in
theorem onData_mul (M N : Matrix (Fin 3 → F) (Fin 3 → F) ℂ) :
    onData M * onData N = onData (M * N) := by
  rw [onData, onData, onData, ← mul_kronecker_mul, Matrix.mul_one]

omit [Field F] [Fintype F] in
theorem onData_one : onData (1 : Matrix (Fin 3 → F) (Fin 3 → F) ℂ) = 1 := one_kronecker_one

/-- **The injection measurement of one player** with outcome `w`: the player subtracts its data
shares from its magic shares, measures them with outcome `w` and resets them to `0`. -/
def jSite (w : Fin 3 → F) : Matrix (SiteReg F) (SiteReg F) ℂ :=
  of fun p' p => if p'.1 = p.1 ∧ p'.2 = 0 ∧ p.2 = w + p.1 then 1 else 0

/-- The measurement outcomes form a complete measurement: `∑_w J_w† J_w = 1`. -/
theorem sum_conjTranspose_jSite_mul :
    ∑ w : Fin 3 → F, (jSite w)ᴴ * jSite w = (1 : Matrix (SiteReg F) (SiteReg F) ℂ) := by
  ext ⟨d', z'⟩ ⟨d, z⟩
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp only [Matrix.mul_apply, conjTranspose_apply, jSite, of_apply, apply_ite star, star_one,
    star_zero, ite_mul, one_mul, zero_mul]
  have hterm : ∀ w : Fin 3 → F, (∑ p : SiteReg F,
      if p.1 = d' ∧ p.2 = 0 ∧ z' = w + d' then
        (if p.1 = d ∧ p.2 = 0 ∧ z = w + d then (1 : ℂ) else 0) else 0) =
      if d' = d ∧ z' = w + d' ∧ z = w + d then 1 else 0 := fun w => by
    rw [Finset.sum_eq_single (d', 0)]
    · by_cases h : d' = d ∧ z' = w + d' ∧ z = w + d
      · simp [h.1, h.2.1, h.2.2]
      · rw [ite_eq_right h]
        split_ifs with h1 h2
        · exact absurd ⟨h2.1, h1.2.2, h2.2.2⟩ h
        · rfl
        · rfl
    · rintro ⟨a, b⟩ _ hab
      rw [ite_eq_right]
      rintro ⟨h1, h2, _⟩
      exact hab (Prod.ext h1 h2)
    · intro h
      exact absurd (mem_univ _) h
  simp only [hterm]
  by_cases hdz : (d', z') = (d, z)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hdz
    rw [ite_eq_left rfl]
    rw [Finset.sum_eq_single (z' - d')]
    · simp
    · intro w _ hw
      rw [ite_eq_right]
      rintro ⟨_, h, _⟩
      exact hw (by rw [h]; abel)
    · intro h
      exact absurd (mem_univ _) h
  · rw [ite_eq_right hdz]
    refine Finset.sum_eq_zero fun w _ => ite_eq_right ?_
    rintro ⟨h1, h2, h3⟩
    exact hdz (Prod.ext h1 (by rw [h2, h3, h1]))

/-- The correction phase of one player, acting on its data shares. -/
noncomputable def qSite (χ : AddChar F ℂ) (A : Fin 3 → Fin 3 → F) (β : Fin 3 → F) (ρ : F) :
    Matrix (SiteReg F) (SiteReg F) ℂ :=
  diagonal fun p => siteQuad χ A β ρ ρ p.1

/-- The inverse of the correction phase. -/
noncomputable def qSiteInv (χ : AddChar F ℂ) (A : Fin 3 → Fin 3 → F) (β : Fin 3 → F) (ρ : F) :
    Matrix (SiteReg F) (SiteReg F) ℂ :=
  diagonal fun p => (siteQuad χ A β ρ ρ p.1)⁻¹

theorem qSiteInv_mul_qSite (χ : AddChar F ℂ) (A : Fin 3 → Fin 3 → F) (β : Fin 3 → F) (ρ : F) :
    qSiteInv χ A β ρ * qSite χ A β ρ = 1 := by
  rw [qSiteInv, qSite, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext p
  exact inv_mul_cancel₀ (siteQuad_ne_zero χ A β ρ ρ p.1)

/-- **One player's part of the Toffoli gadget** with the magic outcome `w` (for the decoded
outcome `m`, its node weight `c` and recombination coefficient `ρ`): Fourier gate on its target
share, injection measurement with outcome `w`, correction phase, inverse Fourier gate. -/
noncomputable def gadgetSite (χ : AddChar F ℂ) (γ : F) (m : Fin 3 → F) (c ρ : F)
    (w : Fin 3 → F) : Matrix (SiteReg F) (SiteReg F) ℂ :=
  onData (fSite χ (-c)) * qSite χ (corrA γ m) (corrB γ m) ρ * jSite w * onData (fSite χ c)

/-- A left inverse of the family of one player's gadget operations. -/
noncomputable def gadgetInv (χ : AddChar F ℂ) (γ : F) (m : Fin 3 → F) (c ρ : F)
    (w : Fin 3 → F) : Matrix (SiteReg F) (SiteReg F) ℂ :=
  onData (((Fintype.card F : ℂ))⁻¹ • fSite χ (-c)) * (jSite w)ᴴ *
    qSiteInv χ (corrA γ m) (corrB γ m) ρ * onData (((Fintype.card F : ℂ))⁻¹ • fSite χ c)

/-- **The gadget operations of one player are jointly invertible**: `∑_w G_w⁻ G_w = 1`. Whatever
a player does to its own shares can be written as an operation after the honest gadget. -/
theorem sum_gadgetInv_mul_gadgetSite {χ : AddChar F ℂ} (hχ : χ ≠ 1) (γ : F) (m : Fin 3 → F)
    {c : F} (hc : c ≠ 0) (ρ : F) :
    ∑ w, gadgetInv χ γ m c ρ w * gadgetSite χ γ m c ρ w = 1 := by
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 : onData (((Fintype.card F : ℂ))⁻¹ • fSite χ c) * onData (fSite χ (-c)) = 1 := by
    rw [onData_mul, Matrix.smul_mul]
    have := fSite_neg_mul_fSite hχ (neg_ne_zero.2 hc)
    rw [neg_neg] at this
    rw [this, smul_smul, inv_mul_cancel₀ hq, one_smul, onData_one]
  have hstep : ∀ w, gadgetInv χ γ m c ρ w * gadgetSite χ γ m c ρ w =
      onData (((Fintype.card F : ℂ))⁻¹ • fSite χ (-c)) * ((jSite w)ᴴ * jSite w) *
        onData (fSite χ c) := fun w => by
    simp only [gadgetInv, gadgetSite, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (onData _) (onData (fSite χ (-c))), h1, Matrix.one_mul,
      ← Matrix.mul_assoc (qSiteInv _ _ _ _), qSiteInv_mul_qSite, Matrix.one_mul]
  simp only [hstep]
  rw [← Finset.sum_mul, ← Finset.mul_sum, sum_conjTranspose_jSite_mul, Matrix.mul_one,
    onData_mul, Matrix.smul_mul, fSite_neg_mul_fSite hχ hc, smul_smul, inv_mul_cancel₀ hq,
    one_smul, onData_one]

end Site

/-! ### Substituting a player's operation -/

section Substitution

variable {ι P W : Type} [Fintype ι] [DecidableEq ι] [Fintype P] [DecidableEq P] [Fintype W]

/-- **Cheaters' operations are honest operations followed by an error on their sites.** Let every
player `i` have a family `ℓ i w` of operations, indexed by a measurement outcome `w`, with a left
inverse `∑_w ρ i w ℓ i w = 1`. Suppose that whenever every player applies `ℓ i (w i)` with
outcomes `w` agreeing with `y` outside `T`, the state `Φ` is mapped to a multiple `c w` of a
fixed state `ψ₀`. Then if the players outside `T` apply `ℓ i (y i)` and the players in `T` do
nothing, the result is `E ψ₀` for an operator `E` supported on `T`. -/
theorem exists_isSupportedOn_of_leftInverse (ℓ ρ : ι → W → Matrix P P ℂ)
    (hinv : ∀ i, ∑ w, ρ i w * ℓ i w = 1) (T : Finset ι) (y : ι → W) (Φ ψ₀ : (ι → P) → ℂ)
    (c : (ι → W) → ℂ)
    (hideal : ∀ w : ι → W, (∀ i ∉ T, w i = y i) →
      piKronecker (fun i => ℓ i (w i)) *ᵥ Φ = c w • ψ₀) :
    ∃ E : Matrix (ι → P) (ι → P) ℂ, ManyBody.IsSupportedOn E T ∧
      (piKronecker fun i => if i ∈ T then 1 else ℓ i (y i)) *ᵥ Φ = E *ᵥ ψ₀ := by
  classical
  set G : ∀ i, W → Matrix P P ℂ := fun i w =>
    if i ∈ T then ρ i w * ℓ i w else if w = y i then ℓ i w else 0
  set R : (ι → W) → Matrix (ι → P) (ι → P) ℂ := fun w =>
    piKronecker fun i => if i ∈ T then ρ i (w i) else 1
  have hG : ∀ i, ∑ w, G i w = if i ∈ T then 1 else ℓ i (y i) := fun i => by
    by_cases hi : i ∈ T
    · simp only [G, hi, ite_true, hinv]
    · simp only [G, hi, ite_false]
      rw [Finset.sum_ite_eq']
      simp
  have hterm : ∀ w : ι → W, piKronecker (fun i => G i (w i)) =
      if ∀ i ∉ T, w i = y i then R w * piKronecker (fun i => ℓ i (w i)) else 0 := fun w => by
    by_cases hw : ∀ i ∉ T, w i = y i
    · rw [ite_eq_left hw, piKronecker_mul]
      congr 1
      funext i
      by_cases hi : i ∈ T
      · simp only [G, hi, ite_true]
      · simp only [G, hi, ite_false, hw i hi, ite_true, Matrix.one_mul]
    · rw [ite_eq_right hw]
      push Not at hw
      obtain ⟨i, hi, hwi⟩ := hw
      ext x x'
      rw [piKronecker_apply, Matrix.zero_apply]
      refine Finset.prod_eq_zero (mem_univ i) ?_
      simp only [G, hi, ite_false, hwi, Matrix.zero_apply]
  refine ⟨∑ w : ι → W, if ∀ i ∉ T, w i = y i then c w • R w else 0, ?_, ?_⟩
  · refine Finset.sum_induction _ (fun E : Matrix (ι → P) (ι → P) ℂ => ManyBody.IsSupportedOn E T)
      (fun _ _ h1 h2 => h1.add h2) (ManyBody.IsSupportedOn.zero T) fun w _ => ?_
    split_ifs
    · exact ((show ManyBody.IsSupportedOn (piKronecker fun i ↦ if i ∈ T then _ else 1) T from
        ManyBody.piKronecker_mem_supportedOperators fun _ hi ↦ ite_eq_right hi)).smul _
    · exact ManyBody.IsSupportedOn.zero T
  · have hL : (piKronecker fun i => if i ∈ T then 1 else ℓ i (y i)) =
        ∑ w : ι → W, piKronecker fun i => G i (w i) := by
      rw [sum_piKronecker]
      congr 1
      funext i
      exact (hG i).symm
    rw [hL, sum_mulVec, sum_mulVec]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hterm w]
    split_ifs with hw
    · rw [← mulVec_mulVec, hideal w hw, mulVec_smul, smul_mulVec]
    · rw [zero_mulVec, zero_mulVec]

end Substitution

/-! ### The gadget of all players -/

section Global

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι]
  [DecidableEq ι]

/-- The data and magic shares of all blocks, rearranged by players: player `i` holds the
shares `(d b i)_b` and `(z b i)_b`. -/
def toPlayers : (Fin 3 → ι → F) × (Fin 3 → ι → F) ≃ (ι → SiteReg F) :=
  (Equiv.prodCongr (Equiv.piComm fun _ _ => F) (Equiv.piComm fun _ _ => F)).trans
    (Equiv.arrowProdEquivProdArrow ι (fun _ => Fin 3 → F) fun _ => Fin 3 → F).symm

omit [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι] in
theorem toPlayers_apply (p : (Fin 3 → ι → F) × (Fin 3 → ι → F)) (i : ι) :
    toPlayers p i = (fun b => p.1 b i, fun b => p.2 b i) := rfl

/-- The tensor product `f ⊗ g` of two vectors. -/
def vt {X Y : Type} (f : X → ℂ) (g : Y → ℂ) : X × Y → ℂ := fun p => f p.1 * g p.2

theorem kronecker_mulVec_vt {X Y : Type} [Fintype X] [Fintype Y] (A : Matrix X X ℂ)
    (B : Matrix Y Y ℂ) (f : X → ℂ) (g : Y → ℂ) :
    (A ⊗ₖ B) *ᵥ vt f g = vt (A *ᵥ f) (B *ᵥ g) := by
  funext p
  simp only [mulVec, dotProduct, vt, kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- The state `|0⟩` of the reset magic shares. -/
def zeroVec {X : Type} [Zero X] [DecidableEq X] : X → ℂ := fun a => if a = 0 then 1 else 0

/-- The injection measurement of all players with the outcome words `y`. -/
def jGlob (y : Fin 3 → ι → F) :
    Matrix ((Fin 3 → ι → F) × (Fin 3 → ι → F)) ((Fin 3 → ι → F) × (Fin 3 → ι → F)) ℂ :=
  of fun p' p => if p'.1 = p.1 ∧ p'.2 = 0 ∧ p.2 = y + p.1 then 1 else 0

theorem jGlob_mulVec_vt (y : Fin 3 → ι → F) (f g : (Fin 3 → ι → F) → ℂ) :
    jGlob y *ᵥ vt f g = vt (injectPost f g y) zeroVec := by
  funext ⟨o, a⟩
  rw [mulVec, dotProduct, Finset.sum_eq_single (o, y + o)]
  · simp only [jGlob, of_apply, vt, zeroVec, injectPost_apply]
    by_cases ha : a = 0
    · simp [ha]
    · simp [ha]
  · rintro ⟨d, z⟩ _ hdz
    simp only [jGlob, of_apply]
    rw [ite_eq_right, zero_mul]
    rintro ⟨h1, _, h3⟩
    exact hdz (Prod.ext h1.symm (by rw [h3, h1]))
  · intro h
    exact absurd (mem_univ _) h

omit [Fintype F] [DecidableEq ι] in
/-- **The injection measurements of the players make up the global one.** -/
theorem piKron_jSite (y : Fin 3 → ι → F) :
    (piKronecker fun i => jSite (fun b => y b i)).submatrix toPlayers toPlayers = jGlob y := by
  ext p' p
  rw [submatrix_apply, piKronecker_apply]
  simp only [toPlayers_apply, jSite, jGlob, of_apply]
  rw [Finset.prod_ite_zero, Finset.prod_const_one]
  congr 1
  apply propext
  constructor
  · intro h
    refine ⟨funext fun b => funext fun i => congrFun (h i (mem_univ i)).1 b,
      funext fun b => funext fun i => congrFun (h i (mem_univ i)).2.1 b,
      funext fun b => funext fun i => congrFun (h i (mem_univ i)).2.2 b⟩
  · rintro ⟨h1, h2, h3⟩ i _
    exact ⟨funext fun b => by rw [h1], funext fun b => by rw [h2]; rfl,
      funext fun b => by rw [h3]; rfl⟩

omit [Fintype F] [DecidableEq ι] in
/-- **The players' correction phases make up the transversal correction.** -/
theorem piKron_qSite (χ : AddChar F ℂ) (A : Fin 3 → Fin 3 → F) (β : Fin 3 → F) (r : ι → F) :
    (piKronecker fun i => qSite χ A β (r i)).submatrix toPlayers toPlayers =
      transversalQuad χ r r A β ⊗ₖ (1 : Matrix (Fin 3 → ι → F) (Fin 3 → ι → F) ℂ) := by
  ext p' p
  rw [submatrix_apply, piKronecker_apply, kroneckerMap_apply, transversalQuad, diagonal_apply,
    Matrix.one_apply]
  simp only [qSite, diagonal_apply, toPlayers_apply]
  rw [Finset.prod_ite_zero]
  have hiff : (∀ i ∈ (univ : Finset ι), (fun b => p'.1 b i, fun b => p'.2 b i) =
      (fun b => p.1 b i, fun b => p.2 b i)) ↔ p'.1 = p.1 ∧ p'.2 = p.2 := by
    constructor
    · intro h
      exact ⟨funext fun b => funext fun i => congrFun (Prod.mk.inj (h i (mem_univ i))).1 b,
        funext fun b => funext fun i => congrFun (Prod.mk.inj (h i (mem_univ i))).2 b⟩
    · rintro ⟨h1, h2⟩ i _
      rw [h1, h2]
  by_cases h : p'.1 = p.1 ∧ p'.2 = p.2
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h.1, ite_eq_left h.2, mul_one]
  · rw [ite_eq_right fun h' => h (hiff.1 h')]
    by_cases h1 : p'.1 = p.1
    · rw [ite_eq_right fun h2 => h ⟨h1, h2⟩, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

omit [Fintype F] [DecidableEq ι] in
/-- **The players' Fourier gates make up the transversal Fourier gate on the target block.** -/
theorem piKron_fSite (χ : AddChar F ℂ) (c : ι → F) :
    (piKronecker fun i => onData (fSite χ (c i))).submatrix toPlayers toPlayers =
      blockOp 2 (transversalFourier χ c) ⊗ₖ
        (1 : Matrix (Fin 3 → ι → F) (Fin 3 → ι → F) ℂ) := by
  ext p' p
  rw [submatrix_apply, piKronecker_apply, kroneckerMap_apply, Matrix.one_apply]
  simp only [toPlayers_apply, onData, kroneckerMap_apply, fSite, blockOp, of_apply,
    logicalFourier, Matrix.one_apply, transversalFourier_apply]
  have hloc : ∀ i, ((if ∀ b, b ≠ 2 → p'.1 b i = p.1 b i then
        χ (c i * p.1 2 i * p'.1 2 i) else 0) *
      if (fun b => p'.2 b i) = (fun b => p.2 b i) then (1 : ℂ) else 0) =
      if (∀ b, b ≠ 2 → p'.1 b i = p.1 b i) ∧ (fun b => p'.2 b i) = (fun b => p.2 b i) then
        χ (c i * p.1 2 i * p'.1 2 i) else 0 := fun i => by
    split_ifs <;> simp_all
  simp only [hloc]
  rw [Finset.prod_ite_zero]
  have hiff : (∀ i ∈ (univ : Finset ι), (∀ b, b ≠ 2 → p'.1 b i = p.1 b i) ∧
      (fun b => p'.2 b i) = (fun b => p.2 b i)) ↔
      (∀ b, b ≠ 2 → p'.1 b = p.1 b) ∧ p'.2 = p.2 := by
    constructor
    · intro h
      exact ⟨fun b hb => funext fun i => (h i (mem_univ i)).1 b hb,
        funext fun b => funext fun i => congrFun (h i (mem_univ i)).2 b⟩
    · rintro ⟨h1, h2⟩ i _
      exact ⟨fun b hb => by rw [h1 b hb], by rw [h2]⟩
  by_cases h : (∀ b, b ≠ 2 → p'.1 b = p.1 b) ∧ p'.2 = p.2
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h.1, ite_eq_left h.2, mul_one]
  · rw [ite_eq_right fun h' => h (hiff.1 h')]
    by_cases h1 : ∀ b, b ≠ 2 → p'.1 b = p.1 b
    · rw [ite_eq_right fun h2 => h ⟨h1, h2⟩, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- **The gadget of all players** with outcome words `y` and decoded outcome `m`, on the data
and magic shares of the three blocks. -/
noncomputable def gadgetGlob (χ : AddChar F ℂ) (γ : F) (m : Fin 3 → F) (c r : ι → F)
    (y : Fin 3 → ι → F) :
    Matrix ((Fin 3 → ι → F) × (Fin 3 → ι → F)) ((Fin 3 → ι → F) × (Fin 3 → ι → F)) ℂ :=
  (blockOp 2 (transversalFourier χ fun i => -c i) ⊗ₖ
      (1 : Matrix (Fin 3 → ι → F) (Fin 3 → ι → F) ℂ)) *
    (transversalQuad χ r r (corrA γ m) (corrB γ m) ⊗ₖ
      (1 : Matrix (Fin 3 → ι → F) (Fin 3 → ι → F) ℂ)) *
    jGlob y *
    (blockOp 2 (transversalFourier χ c) ⊗ₖ (1 : Matrix (Fin 3 → ι → F) (Fin 3 → ι → F) ℂ))

/-- **The players' local operations make up the gadget.** -/
theorem piKron_gadgetSite (χ : AddChar F ℂ) (γ : F) (m : Fin 3 → F) (c r : ι → F)
    (y : Fin 3 → ι → F) :
    (piKronecker fun i => gadgetSite χ γ m (c i) (r i) (fun b => y b i)).submatrix toPlayers
      toPlayers = gadgetGlob χ γ m c r y := by
  simp only [gadgetSite]
  rw [← piKronecker_mul, ← piKronecker_mul, ← piKronecker_mul, ← submatrix_mul_equiv _ _ _
      toPlayers,
    ← submatrix_mul_equiv _ _ _ toPlayers, ← submatrix_mul_equiv _ _ _ toPlayers,
    piKron_fSite, piKron_qSite, piKron_jSite, piKron_fSite, gadgetGlob]

/-- **On product states the gadget is the honest Toffoli gadget**: with data `V` and magic
register `M`, it outputs the gadget of `PolynomialSharing.toffoli_mulVec_encoder_mixed` on the
data shares, and the reset state on the magic shares. -/
theorem gadgetGlob_mulVec_vt (χ : AddChar F ℂ) (γ : F) (m : Fin 3 → F) (c r : ι → F)
    (y : Fin 3 → ι → F) (V M : (Fin 3 → ι → F) → ℂ) :
    gadgetGlob χ γ m c r y *ᵥ vt V M =
      vt (blockOp 2 (transversalFourier χ fun i => -c i) *ᵥ
        (transversalQuad χ r r (corrA γ m) (corrB γ m) *ᵥ
          injectPost (blockOp 2 (transversalFourier χ c) *ᵥ V) M y)) zeroVec := by
  rw [gadgetGlob, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, kronecker_mulVec_vt,
    one_mulVec, jGlob_mulVec_vt, kronecker_mulVec_vt, one_mulVec, kronecker_mulVec_vt,
    one_mulVec]

end Global

/-! ### The Toffoli gadget against `t` cheaters -/

section Cheaters

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι]
  [DecidableEq ι] {α : ι → F}

/-- **Injection with a non-codeword outcome vanishes**: if the outcome word of some block is not
a share vector, the post-measurement state of two mixed-threshold encodings is zero. -/
theorem injectPost_encoderMixed_eq_zero {B : Type} [Fintype B] [DecidableEq B] {κ : B → ℕ}
    (hκ1 : ∀ b, 1 ≤ κ b) {y : B → ι → F} (hy : ∃ b, ∀ s, ¬ IsShare α (κ b) s (y b))
    (f g : (B → F) → ℂ) :
    injectPost (encoderMixed α κ *ᵥ f) (encoderMixed α κ *ᵥ g) y = 0 := by
  funext x
  rw [injectPost_apply, Pi.zero_apply]
  by_cases hx : ∃ s : B → F, ∀ b, IsShare α (κ b) (s b) (x b)
  · obtain ⟨s, hs⟩ := hx
    obtain ⟨b, hb⟩ := hy
    have hyx : ∀ s' : B → F, ¬ ∀ b, IsShare α (κ b) (s' b) ((y + x) b) := fun s' h => by
      have := (h b).sub (hs b)
      rw [Pi.add_apply, add_sub_cancel_right] at this
      exact hb _ this
    rw [encoderMixed_mulVec_of_forall_not hκ1 hyx, mul_zero]
  · push Not at hx
    have hx' : ∀ s : B → F, ¬ ∀ b, IsShare α (κ b) (s b) (x b) := fun s h => by
      obtain ⟨b, hb⟩ := hx s
      exact hb (h b)
    rw [encoderMixed_mulVec_of_forall_not hκ1 hx', zero_mul]

/-- The vector `f ⊗ g` in the players' order. -/
noncomputable abbrev playersVec (f g : (Fin 3 → ι → F) → ℂ) : (ι → SiteReg F) → ℂ :=
  vt f g ∘ toPlayers.symm

open Classical in
/-- **The honest gadget on every outcome word**, in the players' order. Let `w` be an outcome
word whose blocks can only share the decoded outcome `m` (as guaranteed by decoding against `t`
cheaters). If `w` shares `m`, the output is `|F|^n χ (γ m₀ m₁ m₂)` times the encoded Toffoli
gate on the data, with the reset magic shares; otherwise the output is zero. -/
theorem piKron_gadgetSite_mulVec (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0)
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) {k : ℕ} (hk : 1 ≤ k) (h2k : k + k ≤ Fintype.card ι + 1)
    {r : ι → F} (hr : IsRecombination α (Fintype.card ι) r) (γ : F) (m : Fin 3 → F)
    (w : ι → Fin 3 → F)
    (hdec : ∀ b s, IsShare α (toffoliThresholds (Fintype.card ι) k b) s (fun i => w i b) →
      s = m b) (v : (Fin 3 → F) → ℂ) :
    (piKronecker fun i => gadgetSite χ γ m (nodeWeight α (some i)) (r i) (w i)) *ᵥ
        playersVec (encoder α k *ᵥ v)
          (encoderMixed α (toffoliThresholds (Fintype.card ι) k) *ᵥ cczMagic χ γ) =
      (if ∀ b, IsShare α (toffoliThresholds (Fintype.card ι) k b) (m b) (fun i => w i b) then
          (Fintype.card F : ℂ) ^ Fintype.card ι * χ (γ * m 0 * m 1 * m 2) else 0) •
        playersVec (encoder α k *ᵥ (Qudit.permMatrix (toffoliPerm (γ / -nodeWeight α none)) *ᵥ
          v)) zeroVec := by
  set n := Fintype.card ι with hn
  set y : Fin 3 → ι → F := fun b i => w i b
  have hglob : (piKronecker fun i => gadgetSite χ γ m (nodeWeight α (some i)) (r i) (w i)) *ᵥ
      playersVec (encoder α k *ᵥ v)
        (encoderMixed α (toffoliThresholds n k) *ᵥ cczMagic χ γ) =
      (gadgetGlob χ γ m (fun i => nodeWeight α (some i)) r y *ᵥ
        vt (encoder α k *ᵥ v) (encoderMixed α (toffoliThresholds n k) *ᵥ cczMagic χ γ)) ∘
        toPlayers.symm := by
    rw [← piKron_gadgetSite, submatrix_mulVec_equiv]
    funext q
    simp only [Function.comp_apply]
    rfl
  rw [hglob, gadgetGlob_mulVec_vt]
  by_cases hs : ∀ b, IsShare α (toffoliThresholds n k b) (m b) (y b)
  · rw [toffoli_mulVec_encoder_mixed hα h0 hχ hk h2k hr γ hs v, ite_eq_left hs]
    funext q
    simp only [Function.comp_apply, vt, Pi.smul_apply, smul_eq_mul]
    ring
  · have hb : ∃ b, ∀ s, ¬ IsShare α (toffoliThresholds n k b) s (y b) := by
      push Not at hs
      obtain ⟨b, hb⟩ := hs
      exact ⟨b, fun s h => hb (hdec b s h ▸ h)⟩
    have hκ1 : ∀ b, 1 ≤ toffoliThresholds n k b := fun b => by
      fin_cases b <;> simp [toffoliThresholds] <;> omega
    have h1 := blockOp_transversalFourier_mul_encoderMixed (B := Fin 3) hα h0 hχ
      (κ := fun _ => k) (b₀ := 2) (k' := n + 1 - k) hk (by omega) (by omega) (lam := 1)
      one_ne_zero
    simp only [one_mul, encoderMixed_const, update_const_toffoliThresholds] at h1
    have hdata : blockOp (2 : Fin 3) (transversalFourier χ fun i => nodeWeight α (some i)) *ᵥ
        (encoder α k *ᵥ v) = encoderMixed α (toffoliThresholds n k) *ᵥ
          (((Fintype.card F : ℂ) ^ (k - 1)) •
            (blockOp 2 (logicalFourier χ (-nodeWeight α none)) *ᵥ v)) := by
      rw [mulVec_mulVec, h1, smul_mulVec, ← mulVec_mulVec, mulVec_smul]
    rw [hdata, injectPost_encoderMixed_eq_zero hκ1 hb, mulVec_zero, mulVec_zero,
      ite_eq_right hs, zero_smul]
    funext q
    simp [vt]

/-- **Secure evaluation of the Toffoli gate against `t` cheaters** (Crépeau-Gottesman-Smith
2002; Gottesman, Section 21.3). Take `n` players with distinct nonzero nodes, threshold
`k ≥ 2 t + 1` with `2 k ≤ n + 1` (so `n ≥ 4 t + 1`), the recombination vector `r` of threshold
`n`, data shared with threshold `k` and the `CCZ` magic state shared with the thresholds
`(k, k, n + 1 - k)`. Let `T` be the set of at most `t` cheaters. The honest players run the
gadget of `PolynomialSharing.toffoli_mulVec_encoder_mixed` (each with its own Fourier gates,
injection measurement with outcome `y`, and correction), where the outcome `m` is decoded from
the broadcast words `ybc`: the cheaters may broadcast anything for their own shares, and `m` is
any value whose share vectors agree with `ybc` outside at most `t` sites. The cheaters do
nothing during the gadget and then apply **any** operator `X` to their own registers (all
their data and magic shares). Then the result is `E` applied to the encoded Toffoli output
(with reset magic shares), for an operator `E` acting on the cheaters' registers only: the
honest players hold a correct encoding of the Toffoli gate up to errors on the cheaters' shares,
whatever the cheaters do. -/
theorem toffoli_mulVec_cheaters (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0)
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) {k t : ℕ} (htk : 2 * t + 1 ≤ k)
    (h2k : k + k ≤ Fintype.card ι + 1) {r : ι → F} (hr : IsRecombination α (Fintype.card ι) r)
    (γ : F) {T : Finset ι} (hT : T.card ≤ t) {y ybc : Fin 3 → ι → F}
    (hybc : ∀ b, ∀ i ∉ T, ybc b i = y b i) {m : Fin 3 → F}
    (hm : ∀ b, ∃ S : Finset ι, S.card ≤ t ∧ ∃ x,
      IsShare α (toffoliThresholds (Fintype.card ι) k b) (m b) x ∧ ∀ i ∉ S, ybc b i = x i)
    (X : Matrix (ι → SiteReg F) (ι → SiteReg F) ℂ) (hX : ManyBody.IsSupportedOn X T)
    (v : (Fin 3 → F) → ℂ) :
    ∃ E : Matrix (ι → SiteReg F) (ι → SiteReg F) ℂ, ManyBody.IsSupportedOn E T ∧
      X *ᵥ ((piKronecker fun i => if i ∈ T then 1 else
          gadgetSite χ γ m (nodeWeight α (some i)) (r i) (fun b => y b i)) *ᵥ
        playersVec (encoder α k *ᵥ v)
          (encoderMixed α (toffoliThresholds (Fintype.card ι) k) *ᵥ cczMagic χ γ)) =
      E *ᵥ playersVec
        (encoder α k *ᵥ (Qudit.permMatrix (toffoliPerm (γ / -nodeWeight α none)) *ᵥ v))
        zeroVec := by
  have hk : 1 ≤ k := by omega
  have hdec : ∀ w : ι → Fin 3 → F, (∀ i ∉ T, w i = fun b => y b i) →
      ∀ b s, IsShare α (toffoliThresholds (Fintype.card ι) k b) s (fun i => w i b) →
        s = m b := fun w hw b s hs => by
    obtain ⟨S, hS, x, hx, hxS⟩ := hm b
    have hκ : toffoliThresholds (Fintype.card ι) k b + 2 * t ≤ Fintype.card ι := by
      fin_cases b <;> simp [toffoliThresholds] <;> omega
    refine IsShare.eq_of_agree_off hα hκ hs hx hT hS (fun i hi => ?_) hxS
    rw [hybc b i hi, hw i hi]
  obtain ⟨E, hE, heq⟩ := exists_isSupportedOn_of_leftInverse
    (fun i w => gadgetSite χ γ m (nodeWeight α (some i)) (r i) w)
    (fun i w => gadgetInv χ γ m (nodeWeight α (some i)) (r i) w)
    (fun i => sum_gadgetInv_mul_gadgetSite hχ γ m (nodeWeight_ne_zero hα h0 (some i)) (r i))
    T (fun i b => y b i) _ _ _
    (fun w hw => piKron_gadgetSite_mulVec hα h0 hχ hk h2k hr γ m w (hdec w hw) v)
  exact ⟨X * E, hX.mul hE, by rw [heq, mulVec_mulVec]⟩

/-- The encoder of the gadget's output: the threshold-`k` encoding of the three data blocks, in
the players' order, with the reset magic shares. -/
noncomputable def outEncoder (α : ι → F) (k : ℕ) :
    Matrix (ι → SiteReg F) (Fin 3 → F) ℂ :=
  of fun q s => encoder α k (toPlayers.symm q).1 s * zeroVec (toPlayers.symm q).2

omit [DecidableEq ι] in
theorem outEncoder_mulVec (α : ι → F) (k : ℕ) (φ : (Fin 3 → F) → ℂ) :
    outEncoder α k *ᵥ φ = playersVec (encoder α k *ᵥ φ) zeroVec := by
  funext q
  simp only [outEncoder, mulVec, dotProduct, of_apply, Function.comp_apply, vt,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => by ring

/-! ### A decoder for the cheaters' errors -/

omit [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι] in
/-- Every secret has a share vector that vanishes on a given set of fewer than `k` players. -/
theorem exists_isShare_eq_zero (h0 : ∀ i, α i ≠ 0) {k : ℕ} {T : Finset ι} (hT : T.card < k)
    (s : F) : ∃ x : ι → F, IsShare α k s x ∧ ∀ i ∈ T, x i = 0 := by
  classical
  set g : Polynomial F := ∏ i ∈ T, (Polynomial.X - Polynomial.C (α i)) with hg
  have hg0 : g.eval 0 ≠ 0 := by
    rw [hg, Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by simpa using h0 i
  refine ⟨fun i => ((s / g.eval 0) • g).eval (α i), ⟨(s / g.eval 0) • g,
    Submodule.smul_mem _ _ (Polynomial.mem_degreeLT.2 ?_), ?_, fun i => rfl⟩, fun i hi => ?_⟩
  · rw [hg, Polynomial.degree_prod]
    simpa using hT
  · rw [Polynomial.eval_smul, smul_eq_mul, div_mul_cancel₀ _ hg0]
  · have h : g.eval (α i) = 0 := by
      rw [hg, Polynomial.eval_prod]
      exact Finset.prod_eq_zero hi (by simp)
    simp only [Polynomial.eval_smul, h, smul_zero]

omit [DecidableEq ι] in
open Classical in
theorem outEncoder_apply (hα : Function.Injective α) {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ Fintype.card ι) (q : ι → SiteReg F) (s : Fin 3 → F) :
    outEncoder α k q s = if IsShareVec α k s (fun b i => (q i).1 b) ∧
      ∀ i, (q i).2 = 0 then 1 else 0 := by
  have h1 : (toPlayers.symm q).1 = fun b i => (q i).1 b := rfl
  have h2 : (toPlayers.symm q).2 = 0 ↔ ∀ i, (q i).2 = 0 :=
    ⟨fun h i => funext fun b => congrFun (congrFun h b) i,
      fun h => funext fun b => funext fun i => congrFun (h i) b⟩
  rw [outEncoder, of_apply, h1, zeroVec]
  by_cases hs : IsShareVec α k s (fun b i => (q i).1 b)
  · rw [encoder_apply_of_isShareVec hα hkn hs, one_mul]
    simp only [h2, hs, true_and]
  · rw [encoder_apply_of_not_isShareVec hk hs, zero_mul]
    simp only [hs, false_and, ite_false]

/-- **The Knill-Laflamme condition for the cheaters' errors.** -/
theorem exists_outEncoder_conj_eq (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0) {k t : ℕ}
    (htk : 2 * t + 1 ≤ k) (h2k : k + k ≤ Fintype.card ι + 1) {T : Finset ι} (hT : T.card ≤ t)
    {M : Matrix (ι → SiteReg F) (ι → SiteReg F) ℂ} (hM : ManyBody.IsSupportedOn M T) :
    ∃ c : ℂ, (outEncoder α k)ᴴ * M * outEncoder α k = c • 1 := by
  classical
  have hk : 1 ≤ k := by omega
  have hkn : k ≤ Fintype.card ι := by omega
  set W := outEncoder α k
  have hentry : ∀ s s', (Wᴴ * M * W) s s' = ∑ q', ∑ q, star (W q s) * M q q' * W q' s' := by
    intro s s'
    simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
  refine ⟨(Wᴴ * M * W) 0 0, ?_⟩
  ext s s'
  rw [Matrix.smul_apply, smul_eq_mul]
  by_cases hss : s = s'
  · subst hss
    rw [one_apply_eq, mul_one, hentry, hentry]
    -- translate by a share vector of `s` that vanishes on the cheaters' sites
    choose x hx hxT using fun b => exists_isShare_eq_zero h0 (show T.card < k by omega) (s b)
    set δ : ι → SiteReg F := fun i => (fun b => x b i, 0)
    have hW : ∀ q, W (q + δ) s = W q 0 := by
      intro q
      simp only [W, outEncoder_apply hα hk hkn]
      refine if_congr (and_congr ⟨fun h => ?_, fun h => ?_⟩ ?_) rfl rfl
      · convert h.sub (show IsShareVec α k s x from hx) using 1
        · rw [sub_self]
        · funext b i
          simp [δ]
      · convert h.add (show IsShareVec α k s x from hx) using 1
        rw [zero_add]
      · simp [δ]
    have hMδ : ∀ q q', M (q + δ) (q' + δ) = M q q' := by
      intro q q'
      have hδ : ∀ i ∈ T, δ i = 0 := fun i hi => by
        simp only [δ, hxT _ i hi]
        rfl
      exact hM.apply_eq (fun i hi => by simp [hδ i hi]) (fun i hi => by simp [hδ i hi])
        fun i _ => by simp
    rw [← Equiv.sum_comp (Equiv.addRight δ)]
    refine Finset.sum_congr rfl fun q' _ => ?_
    rw [← Equiv.sum_comp (Equiv.addRight δ)]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Equiv.coe_addRight, hW, hMδ]
  · rw [one_apply_ne hss, mul_zero, hentry]
    refine Finset.sum_eq_zero fun q' _ => Finset.sum_eq_zero fun q _ => ?_
    simp only [W, outEncoder_apply hα hk hkn]
    split_ifs with h h'
    · obtain ⟨b, hb⟩ := Function.ne_iff.1 hss
      obtain ⟨i, hi, hne⟩ : ∃ i ∉ T, q i ≠ q' i := by
        by_contra hno
        push Not at hno
        refine hb ((h.1 b).eq_of_agree hα (h'.1 b) (S := Tᶜ) ?_ fun i hi => ?_)
        · rw [Finset.card_compl]
          omega
        · change (q i).1 b = (q' i).1 b
          rw [hno i (Finset.mem_compl.1 hi)]
      rw [hM.apply_eq_zero hi hne, mul_zero, zero_mul]
    all_goals simp

/-- **A decoder for the cheaters' errors exists**: a channel whose Kraus operators act by scalars
on `E V` for every operator `E` on the cheaters' registers, with `V` the output encoder. -/
theorem exists_decoder_outEncoder (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0) {k t : ℕ}
    (htk : 2 * t + 1 ≤ k) (h2k : k + k ≤ Fintype.card ι + 1) {T : Finset ι} (hT : T.card ≤ t) :
    ∃ D : KrausFamily (ι → SiteReg F) (Fin 3 → F), D.IsTP ∧
      ∀ E : Matrix (ι → SiteReg F) (ι → SiteReg F) ℂ, ManyBody.IsSupportedOn E T →
        ∀ l, ∃ a : ℂ, D.op l * E * outEncoder α k = a • 1 := by
  classical
  set W := outEncoder α k
  obtain ⟨N, hN⟩ := exists_outEncoder_conj_eq hα h0 htk h2k hT (ManyBody.isSupportedOn_one T)
  rw [Matrix.mul_one] at hN
  -- the norm of a column of the encoder
  have hNr : N = ((∑ q, ‖W q 0‖ ^ 2 : ℝ) : ℂ) := by
    have h := congrFun (congrFun hN 0) 0
    rw [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at h
    rw [← h, Matrix.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [conjTranspose_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  set R : ℝ := ∑ q, ‖W q 0‖ ^ 2
  have hR : 0 < R := by
    refine Finset.sum_pos' (fun q _ => by positivity) ⟨0, Finset.mem_univ _, ?_⟩
    have : W 0 0 = 1 := by
      rw [show W 0 0 = _ from outEncoder_apply hα (by omega) (by omega) 0 0]
      refine ite_eq_left ⟨fun b => ⟨0, Submodule.zero_mem _, by simp, fun i => ?_⟩, fun i => rfl⟩
      simp
    rw [this]
    simp
  have hsq : (Real.sqrt R : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hR).ne'
  have hsq2 : (Real.sqrt R : ℂ) * Real.sqrt R = R := by
    exact_mod_cast Real.mul_self_sqrt hR.le
  set V := ((Real.sqrt R : ℂ)⁻¹) • W with hVdef
  have hconj : ∀ M, Vᴴ * M * V = (R : ℂ)⁻¹ • (Wᴴ * M * W) := by
    intro M
    rw [hVdef, conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← hsq2, mul_inv]
    simp
  have hV : Vᴴ * V = 1 := by
    have h := hconj 1
    rw [Matrix.mul_one, Matrix.mul_one, hN, hNr, smul_smul, inv_mul_cancel₀ (by
      exact_mod_cast hR.ne'), one_smul] at h
    exact h
  have hC : QCode.Corrects (LinearMap.range V.mulVecLin)
      (VQSS.supportedSet (A := SiteReg F) T) := by
    refine (QCode.corrects_range_iff hV).2 fun E hE E' hE' => ?_
    obtain ⟨c, hc⟩ := exists_outEncoder_conj_eq hα h0 htk h2k hT
      ((show ManyBody.IsSupportedOn E T from hE).conjTranspose.mul hE')
    refine ⟨(R : ℂ)⁻¹ * c, ?_⟩
    rw [hconj, hc, smul_smul]
  obtain ⟨D, hD, hdec, -⟩ := VQSS.exists_decoder_of_corrects hV hC
  refine ⟨D, hD, fun E hE l => ?_⟩
  obtain ⟨a, ha⟩ := hdec E hE l
  refine ⟨Real.sqrt R * a, ?_⟩
  rw [mul_smul, ← ha, hVdef, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hsq, one_smul]

/-- **Decoding the Toffoli output with a given decoder.** In the situation of
`PolynomialSharing.toffoli_mulVec_cheaters`, let `D` be any channel that decodes the errors on the
cheaters' registers (its Kraus operators act by scalars on `E V` for every `E` supported on `T`,
with `V` the output encoder; one exists by `PolynomialSharing.exists_decoder_outEncoder`). Then
`D` maps the (unnormalized) output state to a multiple of the Toffoli gate applied to the data. -/
theorem toffoli_decoded_cheaters_of_decoder (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0)
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) {k t : ℕ} (htk : 2 * t + 1 ≤ k)
    (h2k : k + k ≤ Fintype.card ι + 1) {r : ι → F} (hr : IsRecombination α (Fintype.card ι) r)
    (γ : F) {T : Finset ι} (hT : T.card ≤ t) {y ybc : Fin 3 → ι → F}
    (hybc : ∀ b, ∀ i ∉ T, ybc b i = y b i) {m : Fin 3 → F}
    (hm : ∀ b, ∃ S : Finset ι, S.card ≤ t ∧ ∃ x,
      IsShare α (toffoliThresholds (Fintype.card ι) k b) (m b) x ∧ ∀ i ∉ S, ybc b i = x i)
    (X : Matrix (ι → SiteReg F) (ι → SiteReg F) ℂ) (hX : ManyBody.IsSupportedOn X T)
    {D : KrausFamily (ι → SiteReg F) (Fin 3 → F)} (hD : D.IsTP)
    (hdecD : ∀ E : Matrix (ι → SiteReg F) (ι → SiteReg F) ℂ, ManyBody.IsSupportedOn E T →
      ∀ l, ∃ a : ℂ, D.op l * E * outEncoder α k = a • 1)
    (v : (Fin 3 → F) → ℂ) :
    ∃ c : ℂ, D.map (vecMulVec
        (X *ᵥ ((piKronecker fun i => if i ∈ T then 1 else
          gadgetSite χ γ m (nodeWeight α (some i)) (r i) (fun b => y b i)) *ᵥ
        playersVec (encoder α k *ᵥ v)
          (encoderMixed α (toffoliThresholds (Fintype.card ι) k) *ᵥ cczMagic χ γ)))
        (star (X *ᵥ ((piKronecker fun i => if i ∈ T then 1 else
          gadgetSite χ γ m (nodeWeight α (some i)) (r i) (fun b => y b i)) *ᵥ
        playersVec (encoder α k *ᵥ v)
          (encoderMixed α (toffoliThresholds (Fintype.card ι) k) *ᵥ cczMagic χ γ))))) =
      c • vecMulVec (Qudit.permMatrix (toffoliPerm (γ / -nodeWeight α none)) *ᵥ v)
        (star (Qudit.permMatrix (toffoliPerm (γ / -nodeWeight α none)) *ᵥ v)) := by
  obtain ⟨E, hE, heq⟩ := toffoli_mulVec_cheaters hα h0 hχ htk h2k hr γ hT hybc hm X hX v
  set φ := Qudit.permMatrix (toffoliPerm (γ / -nodeWeight α none)) *ᵥ v
  rw [heq, ← outEncoder_mulVec, mulVec_mulVec, vecMulVec_mulVec_star]
  choose a ha using hdecD E hE
  have ha' : ∀ l, D.op l * (E * outEncoder α k) = a l • 1 := fun l => by
    rw [← Matrix.mul_assoc, ha l]
  refine ⟨∑ l, star (a l) * a l, ?_⟩
  rw [VQSS.map_mul_mul_conjTranspose_of_scalar hD ha' ha']
  have hsum := hD.conjTranspose_mul_mul_eq_sum E E (outEncoder α k) (outEncoder α k)
  have hG : (E * outEncoder α k)ᴴ * (E * outEncoder α k) =
      (∑ l, star (a l) * a l) • (1 : Matrix (Fin 3 → F) (Fin 3 → F) ℂ) := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ, ← Matrix.mul_assoc, hsum,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ha l]
    simp [smul_smul, mul_comm]
  rw [hG, smul_mul, Matrix.one_mul]

/-- **The honest players reconstruct the Toffoli output** (the encoded Toffoli gate on
honest-reconstructed shares). For the set `T` of at most `t` cheaters there is one channel `D`,
which depends only on the nodes, the threshold and `T`, that maps the (unnormalized) output state
of `PolynomialSharing.toffoli_mulVec_cheaters` to a multiple of the Toffoli gate applied to the
data, for all measurement outcomes, all broadcasts of the cheaters and every operator `X` of the
cheaters on their registers. -/
theorem toffoli_decoded_cheaters (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0) {k t : ℕ}
    (htk : 2 * t + 1 ≤ k) (h2k : k + k ≤ Fintype.card ι + 1) {T : Finset ι} (hT : T.card ≤ t) :
    ∃ D : KrausFamily (ι → SiteReg F) (Fin 3 → F), D.IsTP ∧
      ∀ {χ : AddChar F ℂ}, χ ≠ 1 → ∀ {r : ι → F}, IsRecombination α (Fintype.card ι) r →
      ∀ (γ : F) {y ybc : Fin 3 → ι → F}, (∀ b, ∀ i ∉ T, ybc b i = y b i) →
      ∀ {m : Fin 3 → F}, (∀ b, ∃ S : Finset ι, S.card ≤ t ∧ ∃ x,
        IsShare α (toffoliThresholds (Fintype.card ι) k b) (m b) x ∧ ∀ i ∉ S, ybc b i = x i) →
      ∀ X : Matrix (ι → SiteReg F) (ι → SiteReg F) ℂ, ManyBody.IsSupportedOn X T →
      ∀ v : (Fin 3 → F) → ℂ, ∃ c : ℂ, D.map (vecMulVec
        (X *ᵥ ((piKronecker fun i => if i ∈ T then 1 else
          gadgetSite χ γ m (nodeWeight α (some i)) (r i) (fun b => y b i)) *ᵥ
        playersVec (encoder α k *ᵥ v)
          (encoderMixed α (toffoliThresholds (Fintype.card ι) k) *ᵥ cczMagic χ γ)))
        (star (X *ᵥ ((piKronecker fun i => if i ∈ T then 1 else
          gadgetSite χ γ m (nodeWeight α (some i)) (r i) (fun b => y b i)) *ᵥ
        playersVec (encoder α k *ᵥ v)
          (encoderMixed α (toffoliThresholds (Fintype.card ι) k) *ᵥ cczMagic χ γ))))) =
      c • vecMulVec (Qudit.permMatrix (toffoliPerm (γ / -nodeWeight α none)) *ᵥ v)
        (star (Qudit.permMatrix (toffoliPerm (γ / -nodeWeight α none)) *ᵥ v)) := by
  obtain ⟨D, hD, hdec⟩ := exists_decoder_outEncoder hα h0 htk h2k hT
  exact ⟨D, hD, fun hχ _ hr γ _ _ hybc _ hm X hX v =>
    toffoli_decoded_cheaters_of_decoder hα h0 hχ htk h2k hr γ hT hybc hm X hX hD hdec v⟩

/-- **Verified magic state, cheaters, and the Toffoli gadget.** The honest players first test
the shared magic register (logical content `w` arbitrary) by the kickback measurement of the
magic stabilizers from a shared cat state, accepting on `∑ᵢ uᵢ = 0`
(`PolynomialSharing.kickOut_accept`); then they run the gadget while the cheaters act on their
own registers. The output is `E` applied to the encoded Toffoli output for an operator `E` on the
cheaters' registers (the overlap `⟨M|w⟩` of the register with the magic state is absorbed in
`E`). -/
theorem toffoli_mulVec_cheaters_verified (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0)
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) {k t : ℕ} (htk : 2 * t + 1 ≤ k)
    (h2k : k + k ≤ Fintype.card ι + 1) {r : ι → F} (hr : IsRecombination α (Fintype.card ι) r)
    (γ : F) {u : ι → Fin 3 → F} (hu : ∑ i, u i = 0) (w : (Fin 3 → F) → ℂ) {T : Finset ι}
    (hT : T.card ≤ t) {y ybc : Fin 3 → ι → F} (hybc : ∀ b, ∀ i ∉ T, ybc b i = y b i)
    {m : Fin 3 → F}
    (hm : ∀ b, ∃ S : Finset ι, S.card ≤ t ∧ ∃ x,
      IsShare α (toffoliThresholds (Fintype.card ι) k b) (m b) x ∧ ∀ i ∉ S, ybc b i = x i)
    (X : Matrix (ι → SiteReg F) (ι → SiteReg F) ℂ) (hX : ManyBody.IsSupportedOn X T)
    (v : (Fin 3 → F) → ℂ) :
    ∃ E : Matrix (ι → SiteReg F) (ι → SiteReg F) ℂ, ManyBody.IsSupportedOn E T ∧
      X *ᵥ ((piKronecker fun i => if i ∈ T then 1 else
          gadgetSite χ γ m (nodeWeight α (some i)) (r i) (fun b => y b i)) *ᵥ
        playersVec (encoder α k *ᵥ v)
          (kickOut χ r γ u (encoderMixed α (toffoliThresholds (Fintype.card ι) k) *ᵥ w))) =
      E *ᵥ playersVec
        (encoder α k *ᵥ (Qudit.permMatrix (toffoliPerm (γ / -nodeWeight α none)) *ᵥ v))
        zeroVec := by
  have hn : 1 ≤ Fintype.card ι := by omega
  have hk : 1 ≤ k := by omega
  obtain ⟨E, hE, heq⟩ := toffoli_mulVec_cheaters hα h0 hχ htk h2k hr γ hT hybc hm X hX v
  have hkick : kickOut χ r γ u (encoderMixed α (toffoliThresholds (Fintype.card ι) k) *ᵥ w) =
      (star (cczMagic χ γ) ⬝ᵥ w) •
        (encoderMixed α (toffoliThresholds (Fintype.card ι) k) *ᵥ cczMagic χ γ) := by
    rw [kickOut_accept (sum_eq_one_of_isRecombination hn hr) χ γ hu,
      encTest_mulVec_encoderMixed hα hk h2k hr χ γ w, smul_smul, ← mul_assoc,
      mul_inv_cancel₀ card_pow_ne_zero, one_mul]
  have hpv : playersVec (encoder α k *ᵥ v)
      ((star (cczMagic χ γ) ⬝ᵥ w) •
        (encoderMixed α (toffoliThresholds (Fintype.card ι) k) *ᵥ cczMagic χ γ)) =
      (star (cczMagic χ γ) ⬝ᵥ w) • playersVec (encoder α k *ᵥ v)
        (encoderMixed α (toffoliThresholds (Fintype.card ι) k) *ᵥ cczMagic χ γ) := by
    funext q
    simp only [Function.comp_apply, vt, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨(star (cczMagic χ γ) ⬝ᵥ w) • E, hE.smul _, ?_⟩
  rw [hkick, hpv, mulVec_smul, mulVec_smul, heq, smul_mulVec]

end Cheaters

/-! ### The kickback test with a verified cat state -/

section Cat

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι]
  [DecidableEq ι]

/-- **The kickback test with an arbitrary control state** `κ` of the players' control triples in
place of the cat state (`PolynomialSharing.kickOut` is the case `κ = catState`). -/
noncomputable def kickOutWith (χ : AddChar F ℂ) (r : ι → F) (γ : F) (u : ι → Fin 3 → F)
    (κ : (ι → Fin 3 → F) → ℂ) (ψ : (Fin 3 → ι → F) → ℂ) : (Fin 3 → ι → F) → ℂ := fun x =>
  ∑ c : ι → Fin 3 → F, κ c * ((∏ i, χ (-(u i ⬝ᵥ c i))) *
    ∑ x₀, (∏ i, siteStab χ γ (r i) (c i) (fun b => x b i) (fun b => x₀ b i)) * ψ x₀)

theorem kickOutWith_catState (χ : AddChar F ℂ) (r : ι → F) (γ : F) (u : ι → Fin 3 → F)
    (ψ : (Fin 3 → ι → F) → ℂ) : kickOutWith χ r γ u catState ψ = kickOut χ r γ u ψ := rfl

theorem kickOutWith_smul (χ : AddChar F ℂ) (r : ι → F) (γ : F) (u : ι → Fin 3 → F) (a : ℂ)
    (κ : (ι → Fin 3 → F) → ℂ) (ψ : (Fin 3 → ι → F) → ℂ) :
    kickOutWith χ r γ u (a • κ) ψ = a • kickOutWith χ r γ u κ ψ := by
  funext x
  simp only [kickOutWith, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

omit [Field F] [DecidableEq ι] in
theorem star_catState (c : ι → Fin 3 → F) : star (catState c) = catState c := by
  classical
  simp only [catState, star_sum, apply_ite star, star_one, star_zero]

omit [Field F] in
/-- The cat state has squared norm `|F|³`. -/
theorem star_catState_dotProduct [Nonempty ι] :
    star (catState (ι := ι) (F := F)) ⬝ᵥ catState = (Fintype.card F : ℂ) ^ 3 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hconst : ∀ a a' : Fin 3 → F, ((fun _ : ι => a) = fun _ => a') ↔ a = a' :=
    fun a a' => ⟨fun h => congrFun h i₀, fun h => h ▸ rfl⟩
  simp only [dotProduct, Pi.star_apply, star_catState]
  have h : ∀ c : ι → Fin 3 → F, catState c * catState c =
      ∑ a : Fin 3 → F, if c = (fun _ => a) then catState (fun _ : ι => a) else 0 := fun c => by
    conv_lhs => rw [catState, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with hc
    · rw [one_mul, hc]
      rfl
    · rw [zero_mul]
  simp only [h]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', mem_univ, ite_true, catState, hconst, Finset.sum_ite_eq,
    Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  ring

/-- **The cat test**: the projector onto the normalized cat state. -/
noncomputable def catProj : Matrix (ι → Fin 3 → F) (ι → Fin 3 → F) ℂ :=
  ((Fintype.card F : ℂ) ^ 3)⁻¹ • vecMulVec catState (star catState)

omit [Field F] in
theorem catProj_mulVec (κ : (ι → Fin 3 → F) → ℂ) :
    catProj *ᵥ κ = (((Fintype.card F : ℂ) ^ 3)⁻¹ * (star catState ⬝ᵥ κ)) • catState := by
  funext c
  rw [catProj, smul_mulVec, vecMulVec_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, op_smul_eq_mul]
  ring

/-- **Kickback with a cat-tested control state is the magic test**: for every control state
`κ`, the kickback from the projection of `κ` on the cat state, accepted on `∑ᵢ uᵢ = 0`, is the
magic test on the shares times the overlap `⟨cat|κ⟩`. -/
theorem kickOutWith_catProj_accept {r : ι → F} {α : ι → F} {n : ℕ} (hn : 1 ≤ n)
    (hr : IsRecombination α n r) (χ : AddChar F ℂ) (γ : F) {u : ι → Fin 3 → F}
    (hu : ∑ i, u i = 0) (κ : (ι → Fin 3 → F) → ℂ) (ψ : (Fin 3 → ι → F) → ℂ) :
    kickOutWith χ r γ u (catProj *ᵥ κ) ψ = (star catState ⬝ᵥ κ) • (encTest χ r γ *ᵥ ψ) := by
  rw [catProj_mulVec, kickOutWith_smul, kickOutWith_catState,
    kickOut_accept (sum_eq_one_of_isRecombination hn hr) χ γ hu, smul_smul]
  congr 1
  field_simp [card_pow_ne_zero (F := F)]

omit [Field F] [DecidableEq ι] in
theorem conjTranspose_catProj : (catProj (ι := ι) (F := F))ᴴ = catProj := by
  rw [catProj, conjTranspose_smul, conjTranspose_vecMulVec, star_star, star_inv₀, star_pow,
    star_natCast]

theorem catProj_mul_self [Nonempty ι] :
    catProj (ι := ι) (F := F) * catProj = catProj := by
  rw [catProj, smul_mul_smul_comm, vecMulVec_mul_vecMulVec, star_catState_dotProduct,
    vecMulVec_smul, smul_smul]
  congr 1
  field_simp [card_pow_ne_zero (F := F)]

omit [Field F] in
/-- The cat test is rank one: `Π σ Π = tr (Π σ) Π`. -/
theorem catProj_mul_mul [Nonempty ι] (σ : Matrix (ι → Fin 3 → F) (ι → Fin 3 → F) ℂ) :
    catProj * σ * catProj = (catProj * σ).trace • catProj := by
  rw [catProj]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, vecMulVec_mul,
    vecMul_vecMulVec, vecMulVec_smul, trace_vecMulVec, smul_eq_mul]
  congr 1
  rw [dotProduct_comm]
  ring

/-- **Gentle measurement for the cat test**: a control state `σ` passing the cat test with
probability `p > 0` is within trace distance `√(1 - p)` of the normalized cat state. -/
theorem traceDistance_catProj_le [Nonempty ι] {σ : Matrix (ι → Fin 3 → F) (ι → Fin 3 → F) ℂ}
    (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1) (hp : 0 < (catProj * σ).trace.re) :
    traceDistance σ catProj ≤ √(1 - (catProj * σ).trace.re) := by
  have h := VQSS.traceDistance_conj_proj_le hσ hσ1 conjTranspose_catProj catProj_mul_self hp
  have hre := VQSS.trace_proj_mul_eq_re hσ conjTranspose_catProj catProj_mul_self
  rw [catProj_mul_mul, hre] at h
  simp only [Complex.ofReal_re] at h
  have hp0 : (catProj * σ).trace.re ≠ 0 := hp.ne'
  convert h using 2
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hp0, Complex.ofReal_one, one_mul]

end Cat

/-! ### The cat test is the CSS consistency check of the repetition code -/

section CatCSS

open VQSS

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι]
  [DecidableEq ι]

/-- **The repetition code on the control qudits** (sites `(i, b)`: qudit `b` of player `i`):
every player holds the same triple. The cat state is its uniform superposition. -/
def repCode (ι F : Type) [Field F] : Submodule F (ι × Fin 3 → F) where
  carrier := {c | ∀ i j b, c (i, b) = c (j, b)}
  add_mem' ha hb i j b := by simp only [Pi.add_apply, ha i j b, hb i j b]
  zero_mem' _ _ _ := rfl
  smul_mem' a c hc i j b := by simp only [Pi.smul_apply, hc i j b]

omit [DecidableEq ι] in
open Classical in
/-- On the sites `(i, b)`, the cat state is the indicator of the repetition code. -/
theorem catState_curry [Nonempty ι] (x : ι × Fin 3 → F) :
    catState (Equiv.curry ι (Fin 3) F x) = if x ∈ repCode ι F then 1 else 0 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [catState]
  by_cases hx : x ∈ repCode ι F
  · rw [ite_eq_left hx, Finset.sum_eq_single (fun b => x (i₀, b))]
    · rw [ite_eq_left]
      funext i b
      exact hx i i₀ b
    · intro a _ ha
      rw [ite_eq_right]
      intro h
      exact ha (funext fun b => (congrFun (congrFun h i₀) b).symm)
    · intro h
      exact absurd (mem_univ _) h
  · rw [ite_eq_right hx]
    refine Finset.sum_eq_zero fun a _ => ite_eq_right fun h => hx fun i j b => ?_
    have hi := congrFun (congrFun h i) b
    have hj := congrFun (congrFun h j) b
    exact hi.trans hj.symm

omit [Field F] in
theorem diagProj_congr {Ω : Type} [DecidableEq Ω] {P Q : Ω → Prop} [DecidablePred P]
    [DecidablePred Q] (h : ∀ ω, P ω ↔ Q ω) : diagProj P = diagProj Q := by
  have : P = Q := funext fun ω => propext (h ω)
  subst this
  congr

omit [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι] in
theorem agreesOn_univ_iff {ι : Type} [Fintype ι] {C : Submodule F (ι → F)} {x : ι → F} :
    AgreesOn C univ x ↔ x ∈ C := by
  constructor
  · rintro ⟨y, hy, h⟩
    rwa [funext fun i => h i (mem_univ i)]
  · intro hx
    exact ⟨x, hx, fun _ _ => rfl⟩

omit [DecidableEq F] in
open Classical in
/-- The repetition code has `|F|³` words. -/
theorem card_repCode [Nonempty ι] :
    ((univ.filter (· ∈ repCode ι F)).card : ℂ) = (Fintype.card F : ℂ) ^ 3 := by
  classical
  rw [← star_catState_dotProduct (ι := ι) (F := F), dotProduct,
    ← Equiv.sum_comp (Equiv.curry ι (Fin 3) F)]
  simp only [Pi.star_apply, catState_curry, apply_ite star, star_one, star_zero]
  rw [Finset.sum_congr rfl fun x _ => (by split_ifs <;> simp :
    ((if x ∈ repCode ι F then (1 : ℂ) else 0) * if x ∈ repCode ι F then 1 else 0) =
      if x ∈ repCode ι F then 1 else 0), Finset.sum_boole]

open Classical in
/-- The normalized cat state as a label encoder of the repetition code (one logical state). -/
noncomputable def catMat (ι F : Type) [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] :
    Matrix (ι × Fin 3 → F) Unit ℂ :=
  labelMat (repCode ι F) (fun _ => ())
    (((√((univ.filter (· ∈ repCode ι F)).card : ℝ))⁻¹ : ℝ) : ℂ)

open Classical in
/-- **The cat test is the CSS consistency projector of the repetition code**, with all sites
honest: on the control qudits, `Π_cat = Π_X Π_Z` for `C_X` the repetition code and `C_Z` its
dual. So the two-basis checks of verifiable secret sharing verify the cat state. -/
theorem catProj_submatrix_eq [Nonempty ι] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    (catProj (ι := ι) (F := F)).submatrix (Equiv.curry ι (Fin 3) F) (Equiv.curry ι (Fin 3) F) =
      diagProj (AgreesOn (repCode ι F) univ) *
        fourierPassProj ψ (LinearCode.dual (repCode ι F)) univ := by
  have hlab : ∀ x ∈ repCode ι F, ∀ x' ∈ repCode ι F,
      ((fun _ => ()) x = (fun _ => ()) x' ↔ x - x' ∈ repCode ι F) := fun x hx x' hx' =>
    ⟨fun _ => (repCode ι F).sub_mem hx hx', fun _ => rfl⟩
  have hiso := labelMat_isometry hlab le_rfl fun _ => ⟨0, (repCode ι F).zero_mem, rfl⟩
  have hW := (isLabelEncoder_labelMat (repCode ι F) (fun _ : ι × Fin 3 → F => ())
    (((√((univ.filter (· ∈ repCode ι F)).card : ℝ))⁻¹ : ℝ) : ℂ))
  have hnorm := hW.normSq_mul_card hlab le_rfl hiso
  rw [card_repCode] at hnorm
  have hP : diagProj (AgreesOn (repCode ι F) univ) *
      fourierPassProj ψ (LinearCode.dual (repCode ι F)) univ =
      diagProj (fun x => x ∈ repCode ι F) *
        fourierDiag ψ (fun y => y ∈ LinearCode.dual (repCode ι F)) := by
    rw [fourierPassProj, fourierDiag, diagProj_congr fun x => agreesOn_univ_iff,
      diagProj_congr (P := AgreesOn (LinearCode.dual (repCode ι F)) univ)
        fun x => agreesOn_univ_iff]
  rw [hP, ← hW.mul_conjTranspose_eq hψ le_rfl hlab hiso]
  ext x x'
  rw [submatrix_apply, catProj, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
    star_catState, catState_curry, catState_curry, Matrix.mul_apply, Fintype.sum_unique]
  simp only [conjTranspose_apply, labelMat, of_apply, and_true, apply_ite star, star_zero,
    smul_eq_mul]
  have hc := eq_inv_of_mul_eq_one_left hnorm
  split_ifs <;> simp only [mul_one, mul_zero, zero_mul]
  rw [← hc, mul_comm]

open Classical in
/-- The normalized cat state realizes the CSS projector of the repetition code. -/
theorem catMat_mul_conjTranspose {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    catMat ι F * (catMat ι F)ᴴ = diagProj (fun x => x ∈ repCode ι F) *
      fourierDiag ψ (fun y => y ∈ LinearCode.dual (repCode ι F)) := by
  have hlab : ∀ x ∈ repCode ι F, ∀ x' ∈ repCode ι F,
      ((fun _ => ()) x = (fun _ => ()) x' ↔ x - x' ∈ repCode ι F) := fun x hx x' hx' =>
    ⟨fun _ => (repCode ι F).sub_mem hx hx', fun _ => rfl⟩
  exact (isLabelEncoder_labelMat _ _ _).mul_conjTranspose_eq hψ le_rfl hlab
    (labelMat_isometry hlab le_rfl fun _ => ⟨0, (repCode ι F).zero_mem, rfl⟩)

open Classical in
/-- **Verifying the cat state of the kickback test by the two-basis checks** (honest players).
An untrusted source prepares **any** joint state `ρ` of the control qudits (sites `(i, b)`), of
check ancillas and of an environment. The players run the verification of `VQSS.afterRounds`
with `m` bit checks against the repetition code and `k` phase checks against its dual, all sites
honest. Averaged over the coefficients, the weight with which all checks pass but the accepted
control state then fails the cat test `Π_cat` is at most `|F|^{-m} + |F|^{-k}`. On the passing
outcome of the cat test the kickback is exactly the magic test
(`PolynomialSharing.kickOutWith_catProj_accept`), and a control state passing it with probability
`p` is `√(1 - p)`-close to the cat state (`PolynomialSharing.traceDistance_catProj_le`). -/
theorem average_catRounds [Nonempty ι] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {E : Type} [Fintype E]
    [DecidableEq E] {m k : ℕ}
    {ρ : Matrix (RegistersK F (ι × Fin 3) E m k) (RegistersK F (ι × Fin 3) E m k) ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    (((Fintype.card F : ℝ) ^ (k + 1)) ^ m * (Fintype.card F : ℝ) ^ k)⁻¹ *
        ∑ r : Fin m → F × (Fin k → F), ∑ s : Fin k → F,
          ((dataPart (afterRounds (repCode ι F) univ
              (fourierPassProjK ψ (LinearCode.dual (repCode ι F)) univ) r s ρ)).trace.re -
            ((catProj (ι := ι) (F := F)).submatrix (Equiv.curry ι (Fin 3) F)
                (Equiv.curry ι (Fin 3) F) *
              dataPart (afterRounds (repCode ι F) univ
                (fourierPassProjK ψ (LinearCode.dual (repCode ι F)) univ) r s ρ)).trace.re) ≤
      ((Fintype.card F : ℝ) ^ m)⁻¹ + ((Fintype.card F : ℝ) ^ k)⁻¹ := by
  rw [catProj_submatrix_eq hψ]
  exact average_afterRounds_consistent hψ _ _ univ (catMat_mul_conjTranspose hψ) hρ htr

end CatCSS

end PolynomialSharing

/-! ### A concrete instance -/

namespace PolynomialSharing

section Example

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The nodes `1, …, 5` in `GF(7)`. -/
def nodes7 : Fin 5 → ZMod 7 := fun i => ((i : ℕ) : ZMod 7) + 1

theorem nodes7_injective : Function.Injective nodes7 := by decide

theorem nodes7_ne_zero : ∀ i, nodes7 i ≠ 0 := by decide

/-- **The hypotheses are satisfiable**: over `GF(7)` with `5` players and `t = 1` cheater, the
doubled VQSS (`FieldStabCode.exists_vqss_doubled_css`, `FieldStabCode.vqss_doubled_schedule`:
`n ≥ 4 t + 1`, a recombination vector for threshold `2 t + 1`) and the cheater-robust Toffoli
gadget (`PolynomialSharing.toffoli_mulVec_cheaters`: threshold `k = 3 ≥ 2 t + 1`,
`2 k ≤ n + 1`, a recombination vector for threshold `n`) apply, with the nontrivial standard
character. -/
theorem cheaters_zmod7_hypotheses :
    Function.Injective nodes7 ∧ (∀ i, nodes7 i ≠ 0) ∧ 4 * 1 + 1 ≤ Fintype.card (Fin 5) ∧
      2 * 1 + 1 ≤ 3 ∧ 3 + 3 ≤ Fintype.card (Fin 5) + 1 ∧
      (∃ r : Fin 5 → ZMod 7, IsRecombination nodes7 (2 * 1 + 1) r) ∧
      (∃ r : Fin 5 → ZMod 7, IsRecombination nodes7 (Fintype.card (Fin 5)) r) ∧
      (ZMod.stdAddChar : AddChar (ZMod 7) ℂ) ≠ 1 :=
  ⟨nodes7_injective, nodes7_ne_zero, by simp, le_rfl, by simp,
    exists_isRecombination nodes7_injective (by simp),
    exists_isRecombination nodes7_injective le_rfl, VQSS.stdAddChar_ne_one 7⟩

end Example

end PolynomialSharing
