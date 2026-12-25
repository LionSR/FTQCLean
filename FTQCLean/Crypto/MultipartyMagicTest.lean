/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Crypto.MultipartyToffoliMixed
import FTQCLean.Crypto.VerifiableSharingGentle

/-!
# Verifying the shared magic state and composing it with the Toffoli gadget

Gottesman's book, Chapter 21 (secure multiparty quantum computation; the chapter text lists
section titles only), after Crépeau, Gottesman and Smith (2002) and Ben-Or, Crépeau, Gottesman,
Hassidim and Smith (2006). `PolynomialSharing.toffoli_mulVec_encoder_mixed` applies the Toffoli
gate to shared data **if** the injected register holds the `CCZ` magic state. Verifiable sharing
(`FTQCLean.Crypto.VerifiableSharingGentle`) certifies that a register is a consistent sharing,
not that its **logical content** is the magic state. This file supplies that missing step: a
test of the logical content by the **magic stabilizers**, implemented on the shares by local
operations, and composes it with the Toffoli gadget into one statement.

## The test

The magic state `|M⟩ = ∑ₐ χ (γ a₀ a₁ a₂) |a⟩` is stabilized by the conjugated shifts
`W d = CCZ · X^d · CCZ†` (`PolynomialSharing.magicStab`, `d ∈ F³`): `W d` is the shift by `d`
times a **diagonal Clifford** phase (`PolynomialSharing.magicStab_eq_clifford`, the controlled-`Z`
and `Z` gates `corrA (-γ) d`, `corrB (-γ) d` of the injection gadget), so it is transversal on
polynomial sharings. Averaging the stabilizer group gives the projector
`Π = |F|⁻³ ∑_d W d = |F|⁻³ |M⟩⟨M|` (`PolynomialSharing.magicTest_eq`): the test accepts
**exactly** the magic state (`PolynomialSharing.magicTest_mulVec_eq_self_iff`), and a register in
the mixed state `σ` passing with probability `p` is conditioned to the magic state and was
`√(1 - p)`-close to it (`PolynomialSharing.magicTest_mul_mul`,
`PolynomialSharing.traceDistance_magicTest_le`).

On the shares, every player applies the shift by `d` and its single-site phase to its three
shares (`PolynomialSharing.transStab`); on the mixed-threshold encoder this is the logical `W d`
(`PolynomialSharing.transStab_mulVec_encoderMixed`). The projective measurement of the
stabilizers is done by **phase kickback from a shared cat state**: the players hold
`∑ₐ |a, a, …, a⟩` (one qudit triple each), each applies its share operation controlled by its own
cat qudits, measures them in the Fourier basis and broadcasts the outcome `u i`
(`PolynomialSharing.kickOut`). The post-measurement state is
`∑ₐ χ (-(∑ᵢ uᵢ) · a) W a` applied to the register (`PolynomialSharing.kickOut_eq`); the test
**accepts iff `∑ᵢ uᵢ = 0`**, and then the register is projected by `|F|³ Π`
(`PolynomialSharing.kickOut_accept`).

## Main result

* `PolynomialSharing.toffoli_mulVec_encoder_verified` (**verified magic state + Toffoli
  gadget**): for any data `v`, any logical content `w` of the shared magic register (shared with
  the thresholds `(k, k, n + 1 - k)`, but otherwise arbitrary), any accepting outcomes of the
  test (`∑ᵢ uᵢ = 0`) and any broadcast words `y` of the injection, the gadget applied with the
  **tested** register outputs `⟨M|w⟩ |F|^n χ (γ m₀ m₁ m₂)` times the encoded Toffoli gate on `v`.
  The amplitude `⟨M|w⟩` is the overlap of the register with the magic state: whatever the
  register held, after acceptance the gadget implements the Toffoli gate exactly.
* `PolynomialSharing.toffoli_verified_zmod5_four`: the instance with `4` players, threshold `2`
  over `GF(5)` (non-self-dual).

## Restrictions

* Honest players: the cat state is assumed correctly shared, and the players follow the
  kickback circuit. Verifying the cat state, cheaters deviating from the frame picture, and
  simulation-based security are not formalized.
* The register is assumed to be a sharing with the right thresholds (as certified by VQSS); the
  test checks its logical content. The combination with the VQSS binding bound of
  `FTQCLean.Crypto.VerifiableSharingGentle` into one cheater-robust statement is not done.

## References

* C. Crépeau, D. Gottesman, A. Smith, *Secure multi-party quantum computation*, STOC 2002,
  arXiv:quant-ph/0206138.
* M. Ben-Or, C. Crépeau, D. Gottesman, A. Hassidim, A. Smith, *Secure multiparty quantum
  computation with (only) a strict honest majority*, FOCS 2006.
* Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Section 21.3
  (title only); Section 13.3 (magic states).
-/

open Matrix Finset
open scoped ComplexOrder

namespace PolynomialSharing

/-- A sum over a finite additive group of a function of `x₀` with the constraint `x = x₀ + d`. -/
theorem sum_ite_eq_add {X M : Type} [AddCommGroup X] [Fintype X] [DecidableEq X]
    [AddCommMonoid M] (x d : X) (f : X → M) :
    ∑ x₀, (if x = x₀ + d then f x₀ else 0) = f (x - d) := by
  rw [Finset.sum_eq_single (x - d)]
  · simp
  · intro b _ hb
    rw [ite_eq_right_iff]
    intro h
    exact absurd (by rw [h, add_sub_cancel_right]) hb
  · simp

/-! ### The magic stabilizers and the test on the logical level -/

section Logical

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **The magic stabilizer** `W d = CCZ · X^d · CCZ†` of the `CCZ`-type magic state:
`|s⟩ ↦ χ (γ (s + d)₀ (s + d)₁ (s + d)₂ - γ s₀ s₁ s₂) |s + d⟩`. -/
noncomputable def magicStab (χ : AddChar F ℂ) (γ : F) (d : Fin 3 → F) :
    Matrix (Fin 3 → F) (Fin 3 → F) ℂ :=
  of fun s' s => if s' = s + d then χ (γ * s' 0 * s' 1 * s' 2 - γ * s 0 * s 1 * s 2) else 0

/-- The magic stabilizer is the shift conjugated by the `CCZ`-type gate. -/
theorem magicStab_eq_conj (χ : AddChar F ℂ) (γ : F) (d : Fin 3 → F) :
    magicStab χ γ d = cczPhase χ γ * VQSS.shiftOp d * cczPhase χ (-γ) := by
  ext s' s
  rw [cczPhase, cczPhase, mul_diagonal, diagonal_mul]
  simp only [magicStab, VQSS.shiftOp, of_apply]
  split_ifs
  · rw [mul_one, ← AddChar.map_add_eq_mul]
    ring_nf
  · simp

/-- **The magic stabilizer is a Clifford gate**: the shift by `d` after the diagonal Clifford
gate with the controlled-`Z`-type part `corrA (-γ) d` and the `Z`-type part `corrB (-γ) d`, up
to the phase `χ (γ d₀ d₁ d₂)`. -/
theorem magicStab_eq_clifford (χ : AddChar F ℂ) (γ : F) (d : Fin 3 → F) :
    magicStab χ γ d =
      χ (γ * d 0 * d 1 * d 2) • (VQSS.shiftOp d * quadPhase χ (corrA (-γ) d) (corrB (-γ) d)) := by
  ext s' s
  rw [Matrix.smul_apply, quadPhase, mul_diagonal]
  simp only [magicStab, VQSS.shiftOp, of_apply]
  split_ifs with h
  · rw [one_mul, smul_eq_mul, ← AddChar.map_add_eq_mul, h]
    congr 1
    simp [Fin.sum_univ_three, corrA, corrB]
    ring
  · simp

/-- The magic stabilizers fix the magic state. -/
theorem magicStab_mulVec_cczMagic (χ : AddChar F ℂ) (γ : F) (d : Fin 3 → F) :
    magicStab χ γ d *ᵥ cczMagic χ γ = cczMagic χ γ := by
  funext s'
  simp only [mulVec, dotProduct, magicStab, of_apply, ite_mul, zero_mul]
  rw [sum_ite_eq_add, cczMagic, cczMagic, ← AddChar.map_add_eq_mul]
  ring_nf

/-- **The magic test**: the average `|F|⁻³ ∑_d W d` of the stabilizer group, the projector of
accepting all three stabilizer measurements. -/
noncomputable def magicTest (χ : AddChar F ℂ) (γ : F) : Matrix (Fin 3 → F) (Fin 3 → F) ℂ :=
  ((Fintype.card F : ℂ) ^ 3)⁻¹ • ∑ d, magicStab χ γ d

omit [Field F] [DecidableEq F] in
theorem card_fin_three_fun : Fintype.card (Fin 3 → F) = Fintype.card F ^ 3 := by
  simp

/-- **The magic test is the projector onto the magic state**:
`|F|⁻³ ∑_d W d = |F|⁻³ |M⟩⟨M|`. -/
theorem magicTest_eq (χ : AddChar F ℂ) (γ : F) :
    magicTest χ γ =
      ((Fintype.card F : ℂ) ^ 3)⁻¹ • vecMulVec (cczMagic χ γ) (star (cczMagic χ γ)) := by
  ext s' s
  rw [magicTest, Matrix.smul_apply, Matrix.smul_apply, Matrix.sum_apply]
  congr 1
  simp only [magicStab, of_apply, vecMulVec_apply, Pi.star_apply, cczMagic,
    GenPauli.star_addChar]
  have h : ∀ d : Fin 3 → F, (s' = s + d) ↔ (d = s' - s) := fun d => by
    constructor
    · rintro rfl
      abel
    · rintro rfl
      abel
  simp only [h, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
  rw [← AddChar.map_add_eq_mul]
  ring_nf

omit [DecidableEq F] in
/-- The magic state has squared norm `|F|³`. -/
theorem star_cczMagic_dotProduct (χ : AddChar F ℂ) (γ : F) :
    star (cczMagic χ γ) ⬝ᵥ cczMagic χ γ = (Fintype.card F : ℂ) ^ 3 := by
  simp only [dotProduct, Pi.star_apply, cczMagic, GenPauli.star_addChar, ← AddChar.map_add_eq_mul,
    neg_add_cancel, AddChar.map_zero_eq_one, sum_const, card_univ, card_fin_three_fun,
    nsmul_eq_mul, mul_one]
  push_cast
  ring

/-- **The test applied to any register state** gives its overlap with the magic state times
the magic state. -/
theorem magicTest_mulVec (χ : AddChar F ℂ) (γ : F) (w : (Fin 3 → F) → ℂ) :
    magicTest χ γ *ᵥ w =
      (((Fintype.card F : ℂ) ^ 3)⁻¹ * (star (cczMagic χ γ) ⬝ᵥ w)) • cczMagic χ γ := by
  funext s
  rw [magicTest_eq, smul_mulVec, vecMulVec_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, op_smul_eq_mul]
  ring

omit [DecidableEq F] in
theorem card_pow_ne_zero : ((Fintype.card F : ℂ) ^ 3) ≠ 0 :=
  pow_ne_zero 3 (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- **The test accepts exactly the magic state**: `Π w = w` iff `w` is a multiple of `|M⟩`. -/
theorem magicTest_mulVec_eq_self_iff (χ : AddChar F ℂ) (γ : F) (w : (Fin 3 → F) → ℂ) :
    magicTest χ γ *ᵥ w = w ↔ ∃ c : ℂ, w = c • cczMagic χ γ := by
  constructor
  · intro h
    exact ⟨_, h.symm.trans (magicTest_mulVec χ γ w)⟩
  · rintro ⟨c, rfl⟩
    rw [magicTest_mulVec, dotProduct_smul, star_cczMagic_dotProduct, smul_eq_mul]
    congr 1
    field_simp [card_pow_ne_zero]

theorem conjTranspose_magicTest (χ : AddChar F ℂ) (γ : F) : (magicTest χ γ)ᴴ = magicTest χ γ := by
  rw [magicTest_eq, conjTranspose_smul, conjTranspose_vecMulVec, star_star, star_inv₀, star_pow,
    star_natCast]

theorem magicTest_mul_self (χ : AddChar F ℂ) (γ : F) :
    magicTest χ γ * magicTest χ γ = magicTest χ γ := by
  rw [magicTest_eq, smul_mul_smul_comm, vecMulVec_mul_vecMulVec, star_cczMagic_dotProduct,
    vecMulVec_smul, smul_smul]
  congr 1
  field_simp [card_pow_ne_zero]

/-- **A tested mixed register is the magic state**: `Π σ Π = tr (Π σ) Π`, so the state
conditioned on acceptance is the (normalized) magic state `Π = |M̂⟩⟨M̂|`. -/
theorem magicTest_mul_mul (χ : AddChar F ℂ) (γ : F) (σ : Matrix (Fin 3 → F) (Fin 3 → F) ℂ) :
    magicTest χ γ * σ * magicTest χ γ = (magicTest χ γ * σ).trace • magicTest χ γ := by
  rw [magicTest_eq]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, vecMulVec_mul,
    vecMul_vecMulVec, vecMulVec_smul, trace_vecMulVec, smul_eq_mul]
  congr 1
  rw [dotProduct_comm]
  ring

/-- **Gentle measurement for the magic test**: a register state `σ` passing the test with
probability `p > 0` is within trace distance `√(1 - p)` of the magic state. -/
theorem traceDistance_magicTest_le (χ : AddChar F ℂ) (γ : F)
    {σ : Matrix (Fin 3 → F) (Fin 3 → F) ℂ} (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1)
    (hp : 0 < (magicTest χ γ * σ).trace.re) :
    traceDistance σ (magicTest χ γ) ≤ √(1 - (magicTest χ γ * σ).trace.re) := by
  have h := VQSS.traceDistance_conj_proj_le hσ hσ1 (conjTranspose_magicTest χ γ)
    (magicTest_mul_self χ γ) hp
  have hre := VQSS.trace_proj_mul_eq_re hσ (conjTranspose_magicTest χ γ) (magicTest_mul_self χ γ)
  rw [magicTest_mul_mul, hre] at h
  simp only [Complex.ofReal_re] at h
  have hp0 : (magicTest χ γ * σ).trace.re ≠ 0 := hp.ne'
  convert h using 2
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hp0, Complex.ofReal_one, one_mul]

end Logical

/-! ### The test on the shares -/

section Encoded

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι]
  [DecidableEq ι] {α : ι → F}

/-- The constant shares `d̂ b i = d b`. -/
def constShares (d : Fin 3 → F) : Fin 3 → ι → F := fun b _ => d b

/-- **The transversal shift**: every player adds `d b` to its share of the block `b`. -/
def transShift (d : Fin 3 → F) : Matrix (Fin 3 → ι → F) (Fin 3 → ι → F) ℂ :=
  of fun x' x => if x' = x + constShares d then 1 else 0

/-- **The transversal magic stabilizer**: every player shifts its three shares by `d` and applies
the single-site phase of the diagonal Clifford part of `W d` (with its recombination
coefficient `r i`); the global phase is `χ (γ d₀ d₁ d₂)`. -/
noncomputable def transStab (χ : AddChar F ℂ) (r : ι → F) (γ : F) (d : Fin 3 → F) :
    Matrix (Fin 3 → ι → F) (Fin 3 → ι → F) ℂ :=
  χ (γ * d 0 * d 1 * d 2) • (transShift d * transversalQuad χ r r (corrA (-γ) d) (corrB (-γ) d))

theorem transStab_apply (χ : AddChar F ℂ) (r : ι → F) (γ : F) (d : Fin 3 → F)
    (x' x : Fin 3 → ι → F) :
    transStab χ r γ d x' x = if x' = x + constShares d then
      χ (γ * d 0 * d 1 * d 2) *
        ∏ i, siteQuad χ (corrA (-γ) d) (corrB (-γ) d) (r i) (r i) (fun b => x b i)
      else 0 := by
  rw [transStab, Matrix.smul_apply, transversalQuad, mul_diagonal, smul_eq_mul]
  simp only [transShift, of_apply]
  split_ifs <;> simp

omit [Fintype F] [DecidableEq F] in
/-- The block thresholds of the injected register allow the products of the stabilizer phases:
`corrA` only uses the pairs `(0, 1)`, `(0, 2)`, `(1, 2)`. -/
theorem toffoliThresholds_corrA {n k : ℕ} (h2k : k + k ≤ n + 1) {γ : F} {d : Fin 3 → F}
    {b b' : Fin 3} (h : corrA γ d b b' ≠ 0) :
    toffoliThresholds n k b + toffoliThresholds n k b' - 1 ≤ n := by
  rcases corrA_ne_zero_imp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [toffoliThresholds] <;> omega

/-- **On the shares the transversal stabilizer is the logical magic stabilizer** (for the
register shared with the thresholds `(k, k, n + 1 - k)` and the recombination vector `r` of
threshold `n`). -/
theorem transStab_mulVec_encoderMixed (hα : Function.Injective α) {k : ℕ} (hk : 1 ≤ k)
    (h2k : k + k ≤ Fintype.card ι + 1) {r : ι → F}
    (hr : IsRecombination α (Fintype.card ι) r) (χ : AddChar F ℂ) (γ : F) (d : Fin 3 → F)
    (w : (Fin 3 → F) → ℂ) :
    transStab χ r γ d *ᵥ (encoderMixed α (toffoliThresholds (Fintype.card ι) k) *ᵥ w) =
      encoderMixed α (toffoliThresholds (Fintype.card ι) k) *ᵥ (magicStab χ γ d *ᵥ w) := by
  set n := Fintype.card ι
  set κ := toffoliThresholds n k
  have hκ1 : ∀ b, 1 ≤ κ b := fun b => by
    fin_cases b <;> simp [κ, toffoliThresholds] <;> omega
  have hκn : ∀ b, κ b ≤ n := fun b => by
    fin_cases b <;> simp [κ, toffoliThresholds] <;> omega
  funext x
  simp only [mulVec, dotProduct, transStab_apply, ite_mul, zero_mul]
  rw [sum_ite_eq_add]
  by_cases hx : ∃ s : Fin 3 → F, ∀ b, IsShare α (κ b) (s b) ((x - constShares (ι := ι) d) b)
  · obtain ⟨s, hs⟩ := hx
    have hs' : ∀ b, IsShare α (κ b) ((s + d) b) (x b) := fun b => by
      have := (hs b).add_const (hκ1 b) (d b)
      convert this using 1
      funext i
      simp [constShares]
    have h1 := encoderMixed_mulVec_of_isShare hα hκ1 hκn hs w
    have h2 := encoderMixed_mulVec_of_isShare hα hκ1 hκn hs' (magicStab χ γ d *ᵥ w)
    simp only [mulVec, dotProduct] at h1 h2
    rw [h1, h2, prod_siteQuad_of_mixed hr hr χ _ _ hκn
      (fun b b' h => toffoliThresholds_corrA h2k h) hs]
    simp only [magicStab, of_apply, ite_mul, zero_mul]
    rw [sum_ite_eq_add, add_sub_cancel_right, ← AddChar.map_add_eq_mul]
    congr 2
    simp [Fin.sum_univ_three, corrA, corrB]
    ring
  · push Not at hx
    have hx1 : ∀ s : Fin 3 → F, ¬ ∀ b, IsShare α (κ b) (s b) ((x - constShares (ι := ι) d) b) :=
      fun s h => by
        obtain ⟨b, hb⟩ := hx s
        exact hb (h b)
    have hx2 : ∀ s : Fin 3 → F, ¬ ∀ b, IsShare α (κ b) (s b) (x b) := fun s h => by
      refine hx1 (s - d) fun b => ?_
      have := (h b).add_const (hκ1 b) (-d b)
      convert this using 1
      · simp [sub_eq_add_neg]
      · funext i
        simp [constShares, sub_eq_add_neg]
    have h1 := encoderMixed_mulVec_of_forall_not hκ1 hx1 w
    have h2 := encoderMixed_mulVec_of_forall_not hκ1 hx2 (magicStab χ γ d *ᵥ w)
    simp only [mulVec, dotProduct] at h1 h2
    rw [h1, h2, mul_zero]

/-- **The magic test on the shares**: the average of the transversal stabilizers. -/
noncomputable def encTest (χ : AddChar F ℂ) (r : ι → F) (γ : F) :
    Matrix (Fin 3 → ι → F) (Fin 3 → ι → F) ℂ :=
  ((Fintype.card F : ℂ) ^ 3)⁻¹ • ∑ d, transStab χ r γ d

/-- **The test on the shares projects the encoded register onto the encoded magic state**, with
the overlap `⟨M|w⟩` of the logical content `w`. -/
theorem encTest_mulVec_encoderMixed (hα : Function.Injective α) {k : ℕ} (hk : 1 ≤ k)
    (h2k : k + k ≤ Fintype.card ι + 1) {r : ι → F}
    (hr : IsRecombination α (Fintype.card ι) r) (χ : AddChar F ℂ) (γ : F)
    (w : (Fin 3 → F) → ℂ) :
    encTest χ r γ *ᵥ (encoderMixed α (toffoliThresholds (Fintype.card ι) k) *ᵥ w) =
      (((Fintype.card F : ℂ) ^ 3)⁻¹ * (star (cczMagic χ γ) ⬝ᵥ w)) •
        (encoderMixed α (toffoliThresholds (Fintype.card ι) k) *ᵥ cczMagic χ γ) := by
  rw [encTest, smul_mulVec, sum_mulVec]
  simp only [transStab_mulVec_encoderMixed hα hk h2k hr χ γ]
  rw [← mulVec_sum, ← sum_mulVec, ← mulVec_smul, ← smul_mulVec, ← magicTest,
    magicTest_mulVec, mulVec_smul]

end Encoded

/-! ### Measuring the stabilizers by phase kickback from a cat state -/

section Kickback

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι]
  [DecidableEq ι] {α : ι → F}

/-- **The cat state** `∑ₐ |a, a, …, a⟩` of the players' control qudit triples. -/
noncomputable def catState (c : ι → Fin 3 → F) : ℂ :=
  ∑ a : Fin 3 → F, if c = fun _ => a then 1 else 0

/-- **The controlled site operation of one player**: controlled by its cat triple `d`, the
player shifts its three shares by `d` and applies its single-site phase, with its share
`χ (ρ γ d₀ d₁ d₂)` of the global phase (`ρ` its recombination coefficient). -/
noncomputable def siteStab (χ : AddChar F ℂ) (γ ρ : F) (d : Fin 3 → F) (z' z : Fin 3 → F) : ℂ :=
  if z' = z + d then
    χ (ρ * (γ * d 0 * d 1 * d 2)) * siteQuad χ (corrA (-γ) d) (corrB (-γ) d) ρ ρ z
  else 0

omit [Fintype F] [DecidableEq F] [DecidableEq ι] in
/-- A recombination vector of a positive threshold sums to `1` (it reconstructs the constant
polynomial `1`). -/
theorem sum_eq_one_of_isRecombination {n : ℕ} (hn : 1 ≤ n) {r : ι → F}
    (hr : IsRecombination α n r) : ∑ i, r i = 1 := by
  have h := hr (Polynomial.C 1) (Polynomial.mem_degreeLT.2
    ((Polynomial.degree_C_le).trans_lt (by exact_mod_cast hn)))
  simpa using h

/-- **The site operations multiply to the transversal stabilizer.** -/
theorem prod_siteStab {r : ι → F} (hr1 : ∑ i, r i = 1) (χ : AddChar F ℂ) (γ : F)
    (d : Fin 3 → F) (x' x : Fin 3 → ι → F) :
    ∏ i, siteStab χ γ (r i) d (fun b => x' b i) (fun b => x b i) = transStab χ r γ d x' x := by
  rw [transStab_apply]
  have hiff : (x' = x + constShares d) ↔
      ∀ i, (fun b => x' b i) = (fun b => x b i) + d := by
    constructor
    · rintro rfl i
      funext b
      simp [constShares]
    · intro h
      funext b i
      have := congrFun (h i) b
      simpa [constShares] using this
  split_ifs with h
  · simp only [siteStab, hiff.1 h, ↓reduceIte]
    rw [Finset.prod_mul_distrib, ← GenPauli.addChar_map_sum, ← Finset.sum_mul, hr1, one_mul]
  · obtain ⟨i, hi⟩ := not_forall.1 (mt hiff.2 h)
    exact Finset.prod_eq_zero (mem_univ i) (by simp [siteStab, hi])

/-- **The state after the kickback circuit** with the Fourier outcomes `u` of the players' cat
triples: the players share the cat state, apply their controlled site operations to the
register `ψ`, and measure their cat triples in the Fourier basis (the amplitude of the outcome
`u i` on the value `c i` is `χ (-(u i · c i))`). -/
noncomputable def kickOut (χ : AddChar F ℂ) (r : ι → F) (γ : F) (u : ι → Fin 3 → F)
    (ψ : (Fin 3 → ι → F) → ℂ) : (Fin 3 → ι → F) → ℂ := fun x =>
  ∑ c : ι → Fin 3 → F, catState c * ((∏ i, χ (-(u i ⬝ᵥ c i))) *
    ∑ x₀, (∏ i, siteStab χ γ (r i) (c i) (fun b => x b i) (fun b => x₀ b i)) * ψ x₀)

omit [Field F] in
/-- Summing against the cat state restricts to the constant control values. -/
theorem sum_catState_mul (G : (ι → Fin 3 → F) → ℂ) :
    ∑ c, catState c * G c = ∑ a : Fin 3 → F, G fun _ => a := by
  simp only [catState, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq']
  simp

/-- **The kickback measures the stabilizers**: the output is `∑ₐ χ (-(∑ᵢ uᵢ) · a) W a ψ`, the
projection onto the joint eigenspace with eigenvalues `χ ((∑ᵢ uᵢ) · a)` (times `|F|³`). -/
theorem kickOut_eq {r : ι → F} (hr1 : ∑ i, r i = 1) (χ : AddChar F ℂ) (γ : F)
    (u : ι → Fin 3 → F) (ψ : (Fin 3 → ι → F) → ℂ) :
    kickOut χ r γ u ψ = ∑ a, χ (-((∑ i, u i) ⬝ᵥ a)) • (transStab χ r γ a *ᵥ ψ) := by
  funext x
  rw [kickOut, sum_catState_mul, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [prod_siteStab hr1, Pi.smul_apply, smul_eq_mul]
  rw [← GenPauli.addChar_map_sum, Finset.sum_neg_distrib, ← sum_dotProduct]
  rfl

/-- **The test accepts on `∑ᵢ uᵢ = 0`**, and then the register is projected by the magic test
(times `|F|³`). -/
theorem kickOut_accept {r : ι → F} (hr1 : ∑ i, r i = 1) (χ : AddChar F ℂ) (γ : F)
    {u : ι → Fin 3 → F} (hu : ∑ i, u i = 0) (ψ : (Fin 3 → ι → F) → ℂ) :
    kickOut χ r γ u ψ = ((Fintype.card F : ℂ) ^ 3) • (encTest χ r γ *ᵥ ψ) := by
  rw [kickOut_eq hr1, hu, encTest, smul_mulVec, smul_smul, mul_inv_cancel₀ card_pow_ne_zero,
    one_smul, sum_mulVec]
  simp

end Kickback

/-! ### Verified magic state and the Toffoli gadget -/

section Verified

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι]
  [DecidableEq ι] {α : ι → F}

theorem injectPost_smul_right {X : Type} [AddGroup X] [Fintype X] [DecidableEq X] (a : ℂ)
    (v w : X → ℂ) (m : X) : injectPost v (a • w) m = a • injectPost v w m := by
  funext x
  simp only [injectPost_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Secure evaluation of the Toffoli gate with a verified magic state, honest players.**
Take `n` players with distinct nonzero nodes, threshold `k` with `2k ≤ n + 1`, and the
recombination vector `r` of threshold `n`. Let the magic register be a sharing with the
thresholds `(k, k, n + 1 - k)` of an **arbitrary** logical state `w`. The players

1. **test** the register: kickback of the transversal magic stabilizers from a shared cat
   state, accepting on the broadcast Fourier outcomes `u` with `∑ᵢ uᵢ = 0`
   (`PolynomialSharing.kickOut`);
2. run the Toffoli gadget of `PolynomialSharing.toffoli_mulVec_encoder_mixed` with the tested
   register (broadcast words `y` sharing `m`).

Then the shares of the data encode the **Toffoli gate** applied to `v`, with the factor
`⟨M|w⟩ |F|^n χ (γ m₀ m₁ m₂)`: whatever the register held, the accepted branch implements the
gate exactly, with amplitude the overlap of the register with the magic state. -/
theorem toffoli_mulVec_encoder_verified (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0)
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) {k : ℕ} (hk : 1 ≤ k) (h2k : k + k ≤ Fintype.card ι + 1)
    {r : ι → F} (hr : IsRecombination α (Fintype.card ι) r) (γ : F) {u : ι → Fin 3 → F}
    (hu : ∑ i, u i = 0) {m : Fin 3 → F} {y : Fin 3 → ι → F}
    (hy : ∀ b, IsShare α (toffoliThresholds (Fintype.card ι) k b) (m b) (y b))
    (v w : (Fin 3 → F) → ℂ) :
    blockOp 2 (transversalFourier χ fun i => -nodeWeight α (some i)) *ᵥ
        (transversalQuad χ r r (corrA γ m) (corrB γ m) *ᵥ
          injectPost (blockOp 2 (transversalFourier χ fun i => nodeWeight α (some i)) *ᵥ
              (encoder α k *ᵥ v))
            (kickOut χ r γ u (encoderMixed α (toffoliThresholds (Fintype.card ι) k) *ᵥ w)) y) =
      ((star (cczMagic χ γ) ⬝ᵥ w) * (Fintype.card F : ℂ) ^ Fintype.card ι *
          χ (γ * m 0 * m 1 * m 2)) •
        (encoder α k *ᵥ (Qudit.permMatrix (toffoliPerm (γ / -nodeWeight α none)) *ᵥ v)) := by
  have hn : 1 ≤ Fintype.card ι := by omega
  rw [kickOut_accept (sum_eq_one_of_isRecombination hn hr) χ γ hu,
    encTest_mulVec_encoderMixed hα hk h2k hr χ γ w, smul_smul, ← mul_assoc,
    mul_inv_cancel₀ card_pow_ne_zero, one_mul, injectPost_smul_right, mulVec_smul, mulVec_smul,
    toffoli_mulVec_encoder_mixed hα h0 hχ hk h2k hr γ hy v, smul_smul]
  congr 1
  ring

end Verified

/-! ### A concrete instance -/

section Example

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- **The verified Toffoli gadget for `4` players, threshold `2`, over `GF(5)`** (a
non-self-dual case, `γ = 1`): after an accepting magic test of a register with logical content
`w` (thresholds `(2, 2, 3)`), the gadget applies the standard Toffoli gate
`s₂ ↦ s₂ + s₀ s₁` with the factor `⟨M|w⟩ 5⁴ χ (m₀ m₁ m₂)`. -/
theorem toffoli_verified_zmod5_four :
    ∃ r : Fin 4 → ZMod 5, ∀ (u : Fin 4 → Fin 3 → ZMod 5), ∑ i, u i = 0 →
      ∀ (m : Fin 3 → ZMod 5) (y : Fin 3 → Fin 4 → ZMod 5),
      (∀ b, IsShare (nodes5 4) (![2, 2, 3] b) (m b) (y b)) → ∀ v w : (Fin 3 → ZMod 5) → ℂ,
      blockOp 2 (transversalFourier ZMod.stdAddChar fun i => -nodeWeight (nodes5 4) (some i)) *ᵥ
          (transversalQuad ZMod.stdAddChar r r (corrA 1 m) (corrB 1 m) *ᵥ
            injectPost (blockOp 2 (transversalFourier ZMod.stdAddChar
                fun i => nodeWeight (nodes5 4) (some i)) *ᵥ (encoder (nodes5 4) 2 *ᵥ v))
              (kickOut ZMod.stdAddChar r 1 u (encoderMixed (nodes5 4) ![2, 2, 3] *ᵥ w)) y) =
        ((star (cczMagic ZMod.stdAddChar (1 : ZMod 5)) ⬝ᵥ w) * (5 : ℂ) ^ 4 *
            ZMod.stdAddChar (1 * m 0 * m 1 * m 2)) •
          (encoder (nodes5 4) 2 *ᵥ (Qudit.permMatrix (toffoliPerm 1) *ᵥ v)) := by
  obtain ⟨r, hr⟩ := exists_isRecombination (k := Fintype.card (Fin 4)) nodes5_four_injective
    le_rfl
  refine ⟨r, fun u hu m y hy v w => ?_⟩
  have hth : toffoliThresholds (Fintype.card (Fin 4)) 2 = ![2, 2, 3] := by
    funext b
    fin_cases b <;> rfl
  have h := toffoli_mulVec_encoder_verified nodes5_four_injective nodes5_four_ne_zero
    (VQSS.stdAddChar_ne_one 5) (k := 2) (by norm_num) (by simp) hr 1 hu (m := m) (y := y)
    (by rw [hth]; exact hy) v w
  rw [hth, nodeWeight_zmod5_four, div_neg_four_zmod5, ZMod.card, Fintype.card_fin] at h
  rw [h]
  norm_num

end Example

end PolynomialSharing
