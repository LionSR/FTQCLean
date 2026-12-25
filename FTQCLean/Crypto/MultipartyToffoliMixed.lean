/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Crypto.MultipartyFourier
import FTQCLean.Crypto.VerifiableSharingTwoBasis

/-!
# The Toffoli gadget on polynomial sharings for any number of players

Gottesman's book, Chapter 21 (multiparty quantum computation; the chapter text lists section
titles only), after Crépeau, Gottesman and Smith (2002) and Ben-Or, Crépeau, Gottesman,
Hassidim and Smith (2006). In the **self-dual** case `n = 2k - 1` the transversal Fourier
transform maps the threshold-`k` code to itself. For `n > 2k - 1` it maps threshold `k` to
threshold `k' = n + 1 - k ≠ k`, so the target block lives in a different code while the `CCZ`
magic state is injected. Both cases are the gadget for the **block thresholds**
`(k, k, n + 1 - k)`, proved here with concrete numeric instances.

## Main results

* `PolynomialSharing.toffoli_mulVec_encoder_mixed` (**the Toffoli gadget for every
  `n ≥ 2k - 1`**): Fourier on block 2 (threshold `k → n + 1 - k`), injection of a `CCZ` magic
  state shared with thresholds `(k, k, n + 1 - k)`, measured corrections, inverse Fourier (back to
  threshold `k`): the encoded Toffoli gate `Toffoli_{γ / (-u₀)}` up to the factor
  `|F|^n χ (γ m₀ m₁ m₂)`. `PolynomialSharing.toffoli_mulVec_encoder` is the self-dual case.
* Concrete instances over `GF(5)`: `PolynomialSharing.nodeWeight_zmod5_four` (`u₀ = 4` for the
  nodes `1, 2, 3, 4`), `PolynomialSharing.toffoli_zmod5_four` (the gadget for `n = 4`, `k = 2`, a
  **non-self-dual** case, implementing the standard Toffoli gate `s₂ ↦ s₂ + s₀ s₁` with `γ = 1`),
  and `PolynomialSharing.toffoli_zmod5_three` (the self-dual case `n = 3`, `k = 2`).

## Restrictions

* Honest players. The magic state is assumed to be shared with the thresholds `(k, k, n + 1 - k)`;
  its verification is the subject of `FTQCLean.Crypto.VerifiableSharingGentle`, but the binding
  statements there are for the code with a fixed decoder and do not certify the *logical
  content* (that the shared state is the `CCZ` magic state), so the two are not composed into
  one statement here.
* Cheaters beyond the frame picture of `FTQCLean.Crypto.MultipartyMagic` and simulation-based
  security are not formalized.

## References

* C. Crépeau, D. Gottesman, A. Smith, *Secure multi-party quantum computation*, STOC 2002,
  arXiv:quant-ph/0206138.
* M. Ben-Or, C. Crépeau, D. Gottesman, A. Hassidim, A. Smith, *Secure multiparty quantum
  computation with (only) a strict honest majority*, FOCS 2006.
* Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Section 21.3
  (title only).
-/

open Matrix Polynomial Finset

namespace PolynomialSharing

/-! ### The Toffoli gadget for any number of players -/

section Gadget

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι]
  [DecidableEq ι] {α : ι → F}

/-- The block thresholds `(k, k, n + 1 - k)` of the data while the target block is in the
Fourier-dual code. -/
def toffoliThresholds (n k : ℕ) : Fin 3 → ℕ :=
  ![k, k, n + 1 - k]

theorem update_const_toffoliThresholds (n k : ℕ) :
    Function.update (fun _ : Fin 3 => k) 2 (n + 1 - k) = toffoliThresholds n k := by
  funext b
  fin_cases b <;> rfl

theorem update_toffoliThresholds (n k : ℕ) :
    Function.update (toffoliThresholds n k) 2 k = fun _ => k := by
  funext b
  fin_cases b <;> rfl

omit [Fintype F] [DecidableEq F] in
theorem corrA_ne_zero_imp {γ : F} {m : Fin 3 → F} {b b' : Fin 3} (h : corrA γ m b b' ≠ 0) :
    (b = 0 ∧ b' = 1) ∨ (b = 0 ∧ b' = 2) ∨ (b = 1 ∧ b' = 2) := by
  fin_cases b <;> fin_cases b' <;> simp_all [corrA]

theorem toffoliThresholds_le {n k : ℕ} (hk : 1 ≤ k) (h2k : k + k ≤ n + 1) (b : Fin 3) :
    toffoliThresholds n k b ≤ n := by
  fin_cases b <;> simp [toffoliThresholds] <;> omega

/-- The Toffoli gadget of `PolynomialSharing.toffoli_mulVec_encoder_mixed` with separate
recombination vectors: `r`, for a threshold `N` that bounds the three block thresholds, in the
phases of the shares, and `r'`, for threshold `n`, in the phases of their products. -/
theorem toffoli_mulVec_encoder_of (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0)
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) {k : ℕ} (hk : 1 ≤ k) (h2k : k + k ≤ Fintype.card ι + 1)
    {N : ℕ} (hN : ∀ b, toffoliThresholds (Fintype.card ι) k b ≤ N) {r r' : ι → F}
    (hr : IsRecombination α N r) (hr' : IsRecombination α (Fintype.card ι) r') (γ : F)
    {m : Fin 3 → F} {y : Fin 3 → ι → F}
    (hy : ∀ b, IsShare α (toffoliThresholds (Fintype.card ι) k b) (m b) (y b))
    (v : (Fin 3 → F) → ℂ) :
    blockOp 2 (transversalFourier χ fun i => -nodeWeight α (some i)) *ᵥ
        (transversalQuad χ r r' (corrA γ m) (corrB γ m) *ᵥ
          injectPost (blockOp 2 (transversalFourier χ fun i => nodeWeight α (some i)) *ᵥ
              (encoder α k *ᵥ v))
            (encoderMixed α (toffoliThresholds (Fintype.card ι) k) *ᵥ cczMagic χ γ) y) =
      ((Fintype.card F : ℂ) ^ Fintype.card ι * χ (γ * m 0 * m 1 * m 2)) •
        (encoder α k *ᵥ (Qudit.permMatrix (toffoliPerm (γ / -nodeWeight α none)) *ᵥ v)) := by
  set n := Fintype.card ι with hn
  have hκ1 : ∀ b, 1 ≤ toffoliThresholds n k b := fun b => by
    fin_cases b <;> simp [toffoliThresholds] <;> omega
  have hκn := toffoliThresholds_le hk h2k
  have hκκ : ∀ b b', corrA γ m b b' ≠ 0 →
      toffoliThresholds n k b + toffoliThresholds n k b' - 1 ≤ n := fun b b' h => by
    rcases corrA_ne_zero_imp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [toffoliThresholds] <;> omega
  have hc : -(1 * nodeWeight α none) ≠ 0 :=
    neg_ne_zero.2 (by rw [one_mul]; exact nodeWeight_ne_zero hα h0 none)
  have h1 := blockOp_transversalFourier_mul_encoderMixed (B := Fin 3) hα h0 hχ
    (κ := fun _ => k) (b₀ := 2) (k' := n + 1 - k) hk (by omega) (by omega) (lam := 1) one_ne_zero
  have h2 := blockOp_transversalFourier_mul_encoderMixed (B := Fin 3) hα h0 hχ
    (κ := toffoliThresholds n k) (b₀ := 2) (k' := k) (hκ1 2) hk
    (by simp [toffoliThresholds]; omega) (lam := -1) (neg_ne_zero.2 one_ne_zero)
  rw [update_toffoliThresholds] at h2
  simp only [one_mul, neg_one_mul, neg_neg, encoderMixed_const,
    update_const_toffoliThresholds] at h1 h2
  have hT := blockOp_logicalFourier_mul_cczPhase_mul hχ (c := -nodeWeight α none)
    (by simpa using hc) γ
  rw [neg_neg] at hT
  have s1 : ∀ w : (Fin 3 → F) → ℂ,
      blockOp (2 : Fin 3) (transversalFourier χ fun i => nodeWeight α (some i)) *ᵥ
      (encoder α k *ᵥ w) = ((Fintype.card F : ℂ) ^ (k - 1)) •
        (encoderMixed α (toffoliThresholds n k) *ᵥ
        (blockOp 2 (logicalFourier χ (-nodeWeight α none)) *ᵥ w)) := fun w => by
    rw [mulVec_mulVec, h1, smul_mulVec, ← mulVec_mulVec]
  have s3 : ∀ w : (Fin 3 → F) → ℂ,
      blockOp (2 : Fin 3) (transversalFourier χ fun i => -nodeWeight α (some i)) *ᵥ
      (encoderMixed α (toffoliThresholds n k) *ᵥ w) =
        ((Fintype.card F : ℂ) ^ (toffoliThresholds n k 2 - 1)) • (encoder α k *ᵥ
        (blockOp 2 (logicalFourier χ (nodeWeight α none)) *ᵥ w)) := fun w => by
    rw [mulVec_mulVec, h2, smul_mulVec, ← mulVec_mulVec]
  have hlog : blockOp 2 (logicalFourier χ (nodeWeight α none)) *ᵥ (cczPhase χ γ *ᵥ
      (blockOp 2 (logicalFourier χ (-nodeWeight α none)) *ᵥ v)) =
      (Fintype.card F : ℂ) • (Qudit.permMatrix (toffoliPerm (γ / -nodeWeight α none)) *ᵥ v) := by
    rw [mulVec_mulVec, mulVec_mulVec, hT, smul_mulVec]
  rw [s1, injectPost_smul_left, mulVec_smul,
    transversalQuad_mulVec_injectPost_mixed hα hκ1 hκn hr hr' χ hN hκκ
      (quadPhase_mulVec_injectPost χ γ m) hy, mulVec_smul, mulVec_smul, s3, hlog, mulVec_smul]
  simp only [smul_smul]
  congr 1
  have hκ2 : toffoliThresholds n k 2 = n + 1 - k := rfl
  have hpow : (Fintype.card F : ℂ) ^ n = (Fintype.card F : ℂ) ^ (k - 1) *
      (Fintype.card F : ℂ) ^ (n + 1 - k - 1) * Fintype.card F := by
    rw [← pow_add, ← pow_succ]
    congr 1
    omega
  rw [hκ2, hpow]
  ring

/-- **Secure evaluation of the Toffoli gate on polynomial sharings for any `n ≥ 2k - 1`, honest
players** (Crépeau-Gottesman-Smith 2002; Gottesman, Section 21.3). Take `n` players with
distinct nonzero nodes and threshold `k` with `2k ≤ n + 1` (not necessarily `n = 2k - 1`), and
let `r` be the recombination vector for threshold `n`. The players

1. apply the transversal Fourier transform with the coefficients `u_i` to their shares of the
   target block: it becomes a sharing of threshold `n + 1 - k`, with the logical Fourier gate
   `F_c`, `c = -u₀` (`PolynomialSharing.blockOp_transversalFourier_mul_encoderMixed`);
2. inject the `CCZ`-type gate with a magic state shared with the thresholds `(k, k, n + 1 - k)`,
   measuring and broadcasting the magic shares `y` and applying the transversal diagonal
   Clifford correction (the products of shares it uses have degree `< n`);
3. apply the transversal Fourier transform with the coefficients `-u_i` to the target block,
   which returns it to threshold `k` (logical `F_{-c}`).

The result is the threshold-`k` encoding of the **Toffoli gate**
`|s₀, s₁, s₂⟩ ↦ |s₀, s₁, s₂ + (γ / c) s₀ s₁⟩`, up to the factor `|F|^n χ (γ m₀ m₁ m₂)`. For
`n = 2k - 1` this is `PolynomialSharing.toffoli_mulVec_encoder`. -/
theorem toffoli_mulVec_encoder_mixed (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0)
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) {k : ℕ} (hk : 1 ≤ k) (h2k : k + k ≤ Fintype.card ι + 1)
    {r : ι → F} (hr : IsRecombination α (Fintype.card ι) r) (γ : F) {m : Fin 3 → F}
    {y : Fin 3 → ι → F}
    (hy : ∀ b, IsShare α (toffoliThresholds (Fintype.card ι) k b) (m b) (y b))
    (v : (Fin 3 → F) → ℂ) :
    blockOp 2 (transversalFourier χ fun i => -nodeWeight α (some i)) *ᵥ
        (transversalQuad χ r r (corrA γ m) (corrB γ m) *ᵥ
          injectPost (blockOp 2 (transversalFourier χ fun i => nodeWeight α (some i)) *ᵥ
              (encoder α k *ᵥ v))
            (encoderMixed α (toffoliThresholds (Fintype.card ι) k) *ᵥ cczMagic χ γ) y) =
      ((Fintype.card F : ℂ) ^ Fintype.card ι * χ (γ * m 0 * m 1 * m 2)) •
        (encoder α k *ᵥ (Qudit.permMatrix (toffoliPerm (γ / -nodeWeight α none)) *ᵥ v)) :=
  toffoli_mulVec_encoder_of hα h0 hχ hk h2k (toffoliThresholds_le hk h2k) hr hr γ hy v

/-- **Secure evaluation of the Toffoli gate on self-dual polynomial sharings, honest players**
(Crépeau-Gottesman-Smith 2002; Gottesman, Section 21.3). Take `n = 2k - 1` players with distinct
nonzero nodes (the CGS parameters `n = 4t + 1`, `k = 2t + 1`), and three encoded data blocks
`encoder α k *ᵥ v`. The players

1. apply the transversal Fourier transform with the coefficients `u_i` to their shares of the
   target block (logical Fourier gate `F_c`, `c = -u₀`);
2. inject the `CCZ`-type gate with the encoded magic state, measuring and broadcasting the magic
   shares `y` (share vectors of the outcome `m`) and applying the transversal diagonal Clifford
   correction (`PolynomialSharing.transversalQuad_mulVec_injectPost`);
3. apply the transversal Fourier transform with the coefficients `-u_i` to the target block
   (logical `F_{-c}`).

The result is the encoded output of the **Toffoli gate** `|s₀, s₁, s₂⟩ ↦ |s₀, s₁, s₂ + (γ/c) s₀ s₁⟩`
(`PolynomialSharing.blockOp_logicalFourier_mul_cczPhase_mul`), up to the factor
`|F|^{2k-1} χ (γ m₀ m₁ m₂)` of the unnormalized gates. -/
theorem toffoli_mulVec_encoder (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0)
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) {k : ℕ} (hk : 1 ≤ k) (hkk : k + k = Fintype.card ι + 1)
    {r r' : ι → F} (hr : IsRecombination α k r) (hr' : IsRecombination α (k + k - 1) r')
    (γ : F) {m : Fin 3 → F} {y : Fin 3 → ι → F} (hy : IsShareVec α k m y)
    (v : (Fin 3 → F) → ℂ) :
    blockOp 2 (transversalFourier χ fun i => -nodeWeight α (some i)) *ᵥ
        (transversalQuad χ r r' (corrA γ m) (corrB γ m) *ᵥ
          injectPost (blockOp 2 (transversalFourier χ fun i => nodeWeight α (some i)) *ᵥ
              (encoder α k *ᵥ v))
            (encoder α k *ᵥ cczMagic χ γ) y) =
      ((Fintype.card F : ℂ) ^ (2 * k - 1) * χ (γ * m 0 * m 1 * m 2)) •
        (encoder α k *ᵥ (Qudit.permMatrix (toffoliPerm (γ / -nodeWeight α none)) *ᵥ v)) := by
  have hth : toffoliThresholds (Fintype.card ι) k = fun _ => k := by
    funext b
    fin_cases b <;> simp [toffoliThresholds]
    omega
  have h := toffoli_mulVec_encoder_of hα h0 hχ hk hkk.le (N := k) (by simp [hth]) hr
    (by rwa [← show k + k - 1 = Fintype.card ι by omega]) γ (y := y) (by rw [hth]; exact hy) v
  rwa [hth, encoderMixed_const, ← show 2 * k - 1 = Fintype.card ι by omega] at h

end Gadget

/-! ### Concrete instances over `GF(5)` -/

section Example

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The nodes `1, …, n` in `GF(5)`. -/
def nodes5 (n : ℕ) : Fin n → ZMod 5 := fun i => ((i : ℕ) : ZMod 5) + 1

theorem nodes5_four_injective : Function.Injective (nodes5 4) := by decide

theorem nodes5_four_ne_zero : ∀ i, nodes5 4 i ≠ 0 := by decide

theorem nodes5_three_injective : Function.Injective (nodes5 3) := by decide

theorem nodes5_three_ne_zero : ∀ i, nodes5 3 i ≠ 0 := by decide

theorem inv_four_zmod5 : (4 : ZMod 5)⁻¹ = 4 :=
  inv_eq_of_mul_eq_one_right (by decide)

/-- The dual weight of the secret node for the nodes `1, 2, 3, 4` in `GF(5)`:
`u₀ = 1 / ((0 - 1)(0 - 2)(0 - 3)(0 - 4)) = 1 / 24 = 4`. -/
theorem nodeWeight_zmod5_four : nodeWeight (nodes5 4) none = 4 := by
  have h : ∏ o' ∈ (univ : Finset (Option (Fin 4))).erase none,
      (extNode (nodes5 4) none - extNode (nodes5 4) o') = 4 := by decide
  rw [nodeWeight, h, inv_four_zmod5]

/-- The dual weight of the secret node for the nodes `1, 2, 3` in `GF(5)`:
`u₀ = 1 / ((0 - 1)(0 - 2)(0 - 3)) = 1 / (-6) = 4`. -/
theorem nodeWeight_zmod5_three : nodeWeight (nodes5 3) none = 4 := by
  have h : ∏ o' ∈ (univ : Finset (Option (Fin 3))).erase none,
      (extNode (nodes5 3) none - extNode (nodes5 3) o') = 4 := by decide
  rw [nodeWeight, h, inv_four_zmod5]

theorem div_neg_four_zmod5 (γ : ZMod 5) : γ / -4 = γ := by
  rw [show (-4 : ZMod 5) = 1 by decide, div_one]

/-- **The Toffoli gadget for `n = 4` players, threshold `k = 2`, over `GF(5)`** (a
non-self-dual case, `n ≠ 2k - 1`): with the nodes `1, 2, 3, 4`, the standard character, and the
`CCZ` magic state with `γ = 1` shared with the thresholds `(2, 2, 3)`, the gadget of
`PolynomialSharing.toffoli_mulVec_encoder_mixed` applies the **standard Toffoli gate**
`s₂ ↦ s₂ + s₀ s₁` to the encoded data, up to the factor `5⁴ χ (m₀ m₁ m₂)`, for every
broadcast outcome. -/
theorem toffoli_zmod5_four :
    ∃ r : Fin 4 → ZMod 5, ∀ (m : Fin 3 → ZMod 5) (y : Fin 3 → Fin 4 → ZMod 5),
      (∀ b, IsShare (nodes5 4) (![2, 2, 3] b) (m b) (y b)) → ∀ v : (Fin 3 → ZMod 5) → ℂ,
      blockOp 2 (transversalFourier ZMod.stdAddChar fun i => -nodeWeight (nodes5 4) (some i)) *ᵥ
          (transversalQuad ZMod.stdAddChar r r (corrA 1 m) (corrB 1 m) *ᵥ
            injectPost (blockOp 2 (transversalFourier ZMod.stdAddChar
                fun i => nodeWeight (nodes5 4) (some i)) *ᵥ (encoder (nodes5 4) 2 *ᵥ v))
              (encoderMixed (nodes5 4) ![2, 2, 3] *ᵥ cczMagic ZMod.stdAddChar 1) y) =
        ((5 : ℂ) ^ 4 * ZMod.stdAddChar (1 * m 0 * m 1 * m 2)) •
          (encoder (nodes5 4) 2 *ᵥ (Qudit.permMatrix (toffoliPerm 1) *ᵥ v)) := by
  obtain ⟨r, hr⟩ := exists_isRecombination (k := Fintype.card (Fin 4)) nodes5_four_injective
    le_rfl
  refine ⟨r, fun m y hy v => ?_⟩
  have hth : toffoliThresholds (Fintype.card (Fin 4)) 2 = ![2, 2, 3] := by
    funext b
    fin_cases b <;> rfl
  have h := toffoli_mulVec_encoder_mixed nodes5_four_injective nodes5_four_ne_zero
    (VQSS.stdAddChar_ne_one 5) (k := 2) (by norm_num) (by simp) hr 1 (m := m) (y := y)
    (by rw [hth]; exact hy) v
  rw [hth, nodeWeight_zmod5_four, div_neg_four_zmod5, ZMod.card, Fintype.card_fin] at h
  rw [h]
  norm_num

/-- **The Toffoli gadget for `n = 3` players, threshold `k = 2`, over `GF(5)`** (the self-dual
case of `PolynomialSharing.toffoli_mulVec_encoder`): with the nodes `1, 2, 3`, the standard
character and the threshold-`2` `CCZ` magic state with `γ = 1`, the gadget applies the
standard Toffoli gate `s₂ ↦ s₂ + s₀ s₁`, up to the factor `5³ χ (m₀ m₁ m₂)`. -/
theorem toffoli_zmod5_three :
    ∃ r r' : Fin 3 → ZMod 5, ∀ (m : Fin 3 → ZMod 5) (y : Fin 3 → Fin 3 → ZMod 5),
      IsShareVec (nodes5 3) 2 m y → ∀ v : (Fin 3 → ZMod 5) → ℂ,
      blockOp 2 (transversalFourier ZMod.stdAddChar fun i => -nodeWeight (nodes5 3) (some i)) *ᵥ
          (transversalQuad ZMod.stdAddChar r r' (corrA 1 m) (corrB 1 m) *ᵥ
            injectPost (blockOp 2 (transversalFourier ZMod.stdAddChar
                fun i => nodeWeight (nodes5 3) (some i)) *ᵥ (encoder (nodes5 3) 2 *ᵥ v))
              (encoder (nodes5 3) 2 *ᵥ cczMagic ZMod.stdAddChar 1) y) =
        ((5 : ℂ) ^ 3 * ZMod.stdAddChar (1 * m 0 * m 1 * m 2)) •
          (encoder (nodes5 3) 2 *ᵥ (Qudit.permMatrix (toffoliPerm 1) *ᵥ v)) := by
  obtain ⟨r, r', hr, hr'⟩ := exists_isRecombination_pair (k := 2) nodes5_three_injective
    (by simp) (by norm_num)
  refine ⟨r, r', fun m y hy v => ?_⟩
  have h := toffoli_mulVec_encoder nodes5_three_injective nodes5_three_ne_zero
    (VQSS.stdAddChar_ne_one 5) (k := 2) (by norm_num) (by simp) hr hr' 1 hy v
  rw [nodeWeight_zmod5_three, div_neg_four_zmod5, ZMod.card] at h
  rw [h]
  norm_num

end Example

end PolynomialSharing
