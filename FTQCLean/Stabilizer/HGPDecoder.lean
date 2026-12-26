/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CSSCorrection
import FTQCLean.Stabilizer.HGP

/-!
# Decoding hypergraph product codes with classical decoders

Let `H₁ : 𝔽₂^{r₁ × n₁}` and `H₂ : 𝔽₂^{r₂ × n₂}` be parity-check matrices. A `Z` error `e` on the
hypergraph product `CSSCode.hgp H₁ H₂` is split into its blocks `E_v ∈ 𝔽₂^{n₁ × n₂}` and
`E_c ∈ 𝔽₂^{r₁ × r₂}`, and its syndrome, read as an `r₁ × n₂` matrix, is `S = H₁ E_v + E_c H₂`.
If `H₂` has a right inverse `G` (`H₂ G = 1`, the notes' `H⁻¹`) and `P`, `R` satisfy `H₂ P = 0`
and `G H₂ + P R = 1`, the decoder of the notes computes `S P = H₁ (E_v P)`, decodes every column
of `S P` with a classical decoder of `H₁` and returns
`Ê_v = D(S P) R`, `Ê_c = S G`.
If the classical decoder corrects every error of weight at most `t` and `|e| ≤ t`, then the
residual `e + ê` is the image under `H_Zᵀ` of `W = E_v G`, a `Z` stabilizer. The `X` errors are
treated by exchanging the two factors.

**Conventions.** The notes' hypergraph product `HGP(H₁, H₂)` (their Lemma 2.2) has the check
matrices `hgpHX H₁ H₂`, `hgpHZ H₁ H₂`, so it is `CSSCode.hgp H₁ H₂`; the hypergraph product of a
code with itself, the setting of Lemma 3.1, is `CSSCode.hgp H H`.

**Local fix (Lemma 3.1, the matrices `P`, `R`, `H⁻¹`).** The notes write `H = [A Q]` with `Q`
invertible; for a matrix of full row rank this holds only after a permutation of the columns.
What the proof uses is `H H⁻¹ = 1`, `H P = 0` and `H⁻¹ H + P R = 1`, which every matrix with
linearly independent rows admits (`P = 1 - H⁻¹ H`, `R = 1`). The notes also print
`P ∈ 𝔽₂^{n × r}` and `S̃ ∈ 𝔽₂^{r × r}`; the shapes are `n × (n - r)` and `r × (n - r)`.
Recorded in `docs/paper-gaps/trivedi_hgp_decoder_matrices.tex`.

The decoder here is stated for an arbitrary pair `H₁`, `H₂`: correcting `Z` errors needs a
decoder of `H₁` and a right inverse of `H₂`, correcting `X` errors a decoder of `H₂` and a right
inverse of `H₁`. For `H₁ = H₂ = H` these are the hypotheses of the notes.

Source: R. Trivedi, NAT7038: High rate codes (Winter 2026), *Hypergraph product codes*, §3.2,
Lemma 3.1 and its proof.

## Main definitions

* `CSSCode.hgpZDecoder`, `CSSCode.hgpXDecoder`: the decoders of the proof of Lemma 3.1.
* `CSSCode.hgpCorrection`: the Pauli correction they determine from the full syndrome.

## Main statements

* `CSSCode.hgpSyndrome_eq`: the syndrome of a `Z` error is `H₁ E_v + E_c H₂` (eq. (3.1)).
* `CSSCode.add_hgpZDecoder_mem_C_Z`, `CSSCode.add_hgpXDecoder_mem_C_X`: the residual errors are
  stabilizers.
* `CSSCode.exists_hgp_decoders`: Lemma 3.1 for `CSSCode.hgp H H` with `H` of full row rank.
* `CSSCode.exists_toMatrix_hgpCorrection_mulVec_eq`: the correction undoes every Pauli error
  whose `X` and `Z` parts have weight at most `t`, up to a global phase.
-/

open Matrix Module

namespace CSSCode

variable {r₁ n₁ r₂ n₂ κ : Type*} [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
  [Fintype κ] [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]

/-- The block `E_v` of a qubit vector of a hypergraph product, as an `n₁ × n₂` matrix (Trivedi,
NAT7038 (2026), HGP notes, proof of Lemma 3.1). -/
def hgpVBlock (e : (n₁ × n₂) ⊕ (r₁ × r₂) → F2) : Matrix n₁ n₂ F2 :=
  Matrix.of fun j₁ j₂ ↦ e (Sum.inl (j₁, j₂))

/-- The block `E_c` of a qubit vector of a hypergraph product, as an `r₁ × r₂` matrix (Trivedi,
NAT7038 (2026), HGP notes, proof of Lemma 3.1). -/
def hgpCBlock (e : (n₁ × n₂) ⊕ (r₁ × r₂) → F2) : Matrix r₁ r₂ F2 :=
  Matrix.of fun i₁ i₂ ↦ e (Sum.inr (i₁, i₂))

omit [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂] [DecidableEq r₁] [DecidableEq n₁]
  [DecidableEq r₂] [DecidableEq n₂] in
/-- A qubit vector is determined by its two blocks. -/
theorem eq_sumElim_hgpVBlock_hgpCBlock (e : (n₁ × n₂) ⊕ (r₁ × r₂) → F2) :
    e = Sum.elim (fun p ↦ hgpVBlock e p.1 p.2) (fun p ↦ hgpCBlock e p.1 p.2) := by
  funext q
  rcases q with ⟨j₁, j₂⟩ | ⟨i₁, i₂⟩ <;> rfl

omit [DecidableEq n₁] [DecidableEq r₂] in
/-- **Trivedi, NAT7038 (2026), HGP notes, eq. (3.1).** The `X`-syndrome of a `Z` error `e` of a
hypergraph product, read as an `r₁ × n₂` matrix, is `S = H₁ E_v + E_c H₂`. -/
theorem hgpSyndrome_eq (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2)
    (e : (n₁ × n₂) ⊕ (r₁ × r₂) → F2) :
    Matrix.of (fun i j ↦ (hgpHX H₁ H₂ *ᵥ e) (i, j)) = H₁ * hgpVBlock e + hgpCBlock e * H₂ := by
  ext i j
  simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_prod_type, hgpHX_apply_inl, hgpHX_apply_inr, Matrix.add_apply, Matrix.mul_apply,
    hgpVBlock, hgpCBlock, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro i' _ hi'
    simp [Ne.symm hi']
  · simp

omit [Fintype r₁] [Fintype n₂] [DecidableEq r₁] [DecidableEq n₂] in
/-- The vector `H_Zᵀ W` of a hypergraph product has the blocks `W H₂` and `H₁ W` (Trivedi,
NAT7038 (2026), HGP notes, eq. (3.6)). -/
theorem vecMul_hgpHZ (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) (W : Matrix n₁ r₂ F2) :
    (fun p : n₁ × r₂ ↦ W p.1 p.2) ᵥ* hgpHZ H₁ H₂ =
      Sum.elim (fun p ↦ (W * H₂) p.1 p.2) (fun p ↦ (H₁ * W) p.1 p.2) := by
  funext q
  rcases q with ⟨j₁, j₂⟩ | ⟨i₁, i₂⟩
  · simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, hgpHZ_apply_inl,
      Sum.elim_inl, Matrix.mul_apply, mul_ite, mul_zero]
    rw [Finset.sum_eq_single j₁]
    · simp
    · intro j' _ hj'
      simp [hj']
    · simp
  · simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, hgpHZ_apply_inr,
      Sum.elim_inr, Matrix.mul_apply, mul_ite, mul_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single i₂]
    · simp [mul_comm]
    · intro i' _ hi'
      simp [hi']
    · simp

omit [Fintype κ] [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂] in
/-- Every column of `E_v M` has weight at most the weight of `e`: it is supported on the nonzero
rows of `E_v` (Trivedi, NAT7038 (2026), HGP notes, proof of Lemma 3.1). -/
theorem hammingNorm_col_hgpVBlock_mul_le (e : (n₁ × n₂) ⊕ (r₁ × r₂) → F2)
    (M : Matrix n₂ κ F2) (k : κ) : hammingNorm ((hgpVBlock e * M).col k) ≤ hammingNorm e := by
  classical
  calc hammingNorm ((hgpVBlock e * M).col k)
      ≤ ((Finset.univ.filter fun p : n₁ × n₂ ↦ e (Sum.inl p) ≠ 0).image Prod.fst).card := by
        refine Finset.card_le_card fun j hj ↦ ?_
        have hj' : ∑ j₂, hgpVBlock e j j₂ * M j₂ k ≠ 0 := by
          simpa [Matrix.col_apply, Matrix.mul_apply] using (Finset.mem_filter.1 hj).2
        obtain ⟨j₂, -, hj₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj'
        exact Finset.mem_image.2 ⟨(j, j₂), by simpa [hgpVBlock] using left_ne_zero_of_mul hj₂,
          rfl⟩
    _ ≤ (Finset.univ.filter fun p : n₁ × n₂ ↦ e (Sum.inl p) ≠ 0).card := Finset.card_image_le
    _ ≤ hammingNorm e := by
        rw [hammingNorm, ← Finset.card_map ⟨Sum.inl, Sum.inl_injective⟩]
        refine Finset.card_le_card fun q hq ↦ ?_
        obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 hq
        simpa using hp

/-- **The decoder of `Z` errors of Lemma 3.1** (Trivedi, NAT7038 (2026), HGP notes, eq. (3.4)).
From the `X`-syndrome `s`, read as the matrix `S`, decode every column of `S P` with the classical
decoder `D` of `H₁` and return `Ê_v = D(S P) R` and `Ê_c = S G`. -/
def hgpZDecoder (D : (r₁ → F2) → n₁ → F2) (G : Matrix n₂ r₂ F2) (P : Matrix n₂ κ F2)
    (R : Matrix κ n₂ F2) (s : r₁ × n₂ → F2) : (n₁ × n₂) ⊕ (r₁ × r₂) → F2 :=
  let S : Matrix r₁ n₂ F2 := Matrix.of fun i j ↦ s (i, j)
  let F : Matrix n₁ κ F2 := Matrix.of fun j k ↦ D ((S * P).col k) j
  Sum.elim (fun p ↦ (F * R) p.1 p.2) (fun p ↦ (S * G) p.1 p.2)

omit [DecidableEq n₁] [DecidableEq r₂] in
private theorem matrix_add_self {m n : Type*} (A : Matrix m n F2) : A + A = 0 := by
  ext i j
  exact F2.add_self _

/-- **Trivedi, NAT7038 (2026), HGP notes, Lemma 3.1 (the `Z` errors).** Let `D` be a decoder of
`H₁` correcting every error of weight at most `t`, and let `H₂ G = 1`, `H₂ P = 0` and
`G H₂ + P R = 1`. For every `Z` error `e` of weight at most `t`, the residual `e + ê` of the
decoded error `ê = hgpZDecoder D G P R (H_X e)` lies in the `Z` stabilizer space of
`CSSCode.hgp H₁ H₂`: it is `H_Zᵀ W` with `W = E_v G` (eqs. (3.6)–(3.8)). -/
theorem add_hgpZDecoder_mem_C_Z {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2} {t : ℕ}
    {D : (r₁ → F2) → n₁ → F2} (hD : LinearCode.IsSyndromeDecoder H₁ {x | hammingNorm x ≤ t} D)
    {G : Matrix n₂ r₂ F2} {P : Matrix n₂ κ F2} {R : Matrix κ n₂ F2} (hG : H₂ * G = 1)
    (hP : H₂ * P = 0) (hPR : G * H₂ + P * R = 1) {e : (n₁ × n₂) ⊕ (r₁ × r₂) → F2}
    (he : hammingNorm e ≤ t) :
    e + hgpZDecoder D G P R (hgpHX H₁ H₂ *ᵥ e) ∈ (CSSCode.hgp H₁ H₂).C_Z := by
  obtain ⟨S, hS⟩ : ∃ S, S = Matrix.of (fun i j ↦ (hgpHX H₁ H₂ *ᵥ e) (i, j)) := ⟨_, rfl⟩
  have hSe := hgpSyndrome_eq H₁ H₂ e
  rw [← hS] at hSe
  -- the decoded columns are the columns of `E_v P`
  have hSP : S * P = H₁ * (hgpVBlock e * P) := by
    rw [hSe, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hP, Matrix.mul_zero, add_zero]
  have hF : (Matrix.of fun j k ↦ D ((S * P).col k) j) = hgpVBlock e * P := by
    ext j k
    have hcol : (S * P).col k = H₁ *ᵥ (hgpVBlock e * P).col k := by
      rw [hSP]
      funext i
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [Matrix.of_apply, hcol, hD _ ((hammingNorm_col_hgpVBlock_mul_le e P k).trans he)]
    rfl
  have hdec : hgpZDecoder D G P R (hgpHX H₁ H₂ *ᵥ e) =
      Sum.elim (fun p ↦ (hgpVBlock e * P * R) p.1 p.2) (fun p ↦ (S * G) p.1 p.2) := by
    simp only [hgpZDecoder]
    rw [← hS, hF]
  -- the residual blocks are `E_v G H₂` and `H₁ E_v G`
  have hV : hgpVBlock e + hgpVBlock e * P * R = hgpVBlock e * G * H₂ := by
    have h1 : (1 : Matrix n₂ n₂ F2) + P * R = G * H₂ := by
      rw [← hPR, add_comm, add_left_comm, matrix_add_self, add_zero]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← h1, Matrix.mul_add, Matrix.mul_one]
  have hC : hgpCBlock e + S * G = H₁ * (hgpVBlock e * G) := by
    rw [hSe, Matrix.add_mul, Matrix.mul_assoc (hgpCBlock e), hG, Matrix.mul_one, ← add_assoc,
      add_comm (hgpCBlock e), add_assoc, matrix_add_self, add_zero, Matrix.mul_assoc]
  rw [hgp, ofCheck_C_Z, LinearCode.mem_ofGenerator]
  refine ⟨fun p ↦ (hgpVBlock e * G) p.1 p.2, ?_⟩
  rw [vecMul_hgpHZ, hdec]
  conv_rhs => rw [eq_sumElim_hgpVBlock_hgpCBlock e]
  funext q
  rcases q with ⟨j₁, j₂⟩ | ⟨i₁, i₂⟩
  · simp only [Sum.elim_inl, Pi.add_apply]
    rw [← hV]
    rfl
  · simp only [Sum.elim_inr, Pi.add_apply]
    rw [← hC]
    rfl

/-- **The decoder of `X` errors of Lemma 3.1** (Trivedi, NAT7038 (2026), HGP notes, proof of
Lemma 3.1, "a similar analysis can be performed for `X` errors"). It is the decoder of `Z` errors
of `CSSCode.hgp H₂ H₁`, transported along the exchange of the two factors: from the `Z`-syndrome
`s`, decode with the classical decoder `D` of `H₂` and the data `G`, `P`, `R` of `H₁`. -/
def hgpXDecoder (D : (r₂ → F2) → n₂ → F2) (G : Matrix n₁ r₁ F2) (P : Matrix n₁ κ F2)
    (R : Matrix κ n₁ F2) (s : n₁ × r₂ → F2) : (n₁ × n₂) ⊕ (r₁ × r₂) → F2 :=
  hgpZDecoder D G P R (s ∘ Prod.swap) ∘ hgpSwapEquiv r₁ n₁ r₂ n₂

/-- **Trivedi, NAT7038 (2026), HGP notes, Lemma 3.1 (the `X` errors).** Let `D` be a decoder of
`H₂` correcting every error of weight at most `t`, and let `H₁ G = 1`, `H₁ P = 0` and
`G H₁ + P R = 1`. For every `X` error `e` of weight at most `t`, the residual `e + ê` of the
decoded error `ê = hgpXDecoder D G P R (H_Z e)` lies in the `X` stabilizer space of
`CSSCode.hgp H₁ H₂`. -/
theorem add_hgpXDecoder_mem_C_X {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2} {t : ℕ}
    {D : (r₂ → F2) → n₂ → F2} (hD : LinearCode.IsSyndromeDecoder H₂ {x | hammingNorm x ≤ t} D)
    {G : Matrix n₁ r₁ F2} {P : Matrix n₁ κ F2} {R : Matrix κ n₁ F2} (hG : H₁ * G = 1)
    (hP : H₁ * P = 0) (hPR : G * H₁ + P * R = 1) {e : (n₁ × n₂) ⊕ (r₁ × r₂) → F2}
    (he : hammingNorm e ≤ t) :
    e + hgpXDecoder D G P R (hgpHZ H₁ H₂ *ᵥ e) ∈ (CSSCode.hgp H₁ H₂).C_X := by
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = hgpSwapEquiv r₁ n₁ r₂ n₂ := ⟨_, rfl⟩
  have he' : hammingNorm (e ∘ σ.symm) ≤ t := by rwa [hammingNorm_comp_equiv]
  have hs : (hgpHZ H₁ H₂ *ᵥ e) ∘ Prod.swap = hgpHX H₂ H₁ *ᵥ (e ∘ σ.symm) := by
    rw [hgpHZ_eq_submatrix_hgpHX, submatrix_mulVec_equiv, hσ]
    funext p
    simp
  have h := add_hgpZDecoder_mem_C_Z hD hG hP hPR he'
  rw [← hs, hgp, ofCheck_C_Z, LinearCode.mem_ofGenerator] at h
  obtain ⟨c, hc⟩ := h
  rw [hgp, ofCheck_C_X, LinearCode.mem_ofGenerator]
  refine ⟨c ∘ Prod.swap, ?_⟩
  rw [hgpHX_eq_submatrix_hgpHZ, ← Equiv.coe_prodComm, submatrix_vecMul_equiv, ← hσ]
  have hc' : (c ∘ ⇑(Equiv.prodComm r₁ n₂)) ∘ ⇑(Equiv.prodComm r₁ n₂).symm = c := by
    funext p
    simp
  rw [hc', hc, hgpXDecoder, ← hσ]
  funext q
  simp

/-- A matrix with linearly independent rows has a right inverse `G`, and `P = 1 - G H`,
`R = 1` satisfy `H P = 0` and `G H + P R = 1` (Trivedi, NAT7038 (2026), HGP notes, eq. (3.2) and
the identities after it). -/
theorem exists_rightInverse_data {r n : Type*} [Fintype r] [Fintype n] [DecidableEq r]
    [DecidableEq n] {H : Matrix r n F2} (hH : LinearIndependent F2 H.row) :
    ∃ G : Matrix n r F2, H * G = 1 ∧ H * (1 - G * H) = 0 ∧ G * H + (1 - G * H) * 1 = 1 := by
  obtain ⟨G, hG⟩ := mulVec_surjective_iff_exists_right_inverse.1 hH.mulVec_surjective
  refine ⟨G, hG, ?_, by rw [Matrix.mul_one, add_sub_cancel]⟩
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hG, Matrix.one_mul, sub_self]

/-- **Trivedi, NAT7038 (2026), HGP notes, Lemma 3.1.** Let `CSSCode.hgp H H` be the hypergraph
product of the code checked by `H` with itself, where `H` has full row rank, and let `D` be a
decoder of `H` correcting every error of weight at most `t` (`D (H e) = e` when `|e| ≤ t`).
Then there are decoders of the `X`-syndromes and of the `Z`-syndromes that also correct every
error of weight at most `t`: the decoded error differs from the actual one by a stabilizer. -/
theorem exists_hgp_decoders {r n : Type*} [Fintype r] [Fintype n] [DecidableEq r]
    [DecidableEq n] {H : Matrix r n F2} (hH : LinearIndependent F2 H.row) {t : ℕ}
    {D : (r → F2) → n → F2} (hD : LinearCode.IsSyndromeDecoder H {x | hammingNorm x ≤ t} D) :
    ∃ (decZ : (r × n → F2) → (n × n) ⊕ (r × r) → F2)
      (decX : (n × r → F2) → (n × n) ⊕ (r × r) → F2),
      (∀ e, hammingNorm e ≤ t → e + decZ (hgpHX H H *ᵥ e) ∈ (CSSCode.hgp H H).C_Z) ∧
      ∀ e, hammingNorm e ≤ t → e + decX (hgpHZ H H *ᵥ e) ∈ (CSSCode.hgp H H).C_X := by
  obtain ⟨G, hG, hP, hPR⟩ := exists_rightInverse_data hH
  exact ⟨hgpZDecoder D G (1 - G * H) 1, hgpXDecoder D G (1 - G * H) 1,
    fun e he ↦ add_hgpZDecoder_mem_C_Z hD hG hP hPR he,
    fun e he ↦ add_hgpXDecoder_mem_C_X hD hG hP hPR he⟩

/-- **Trivedi, NAT7038 (2026), HGP notes, Lemma 3.1 (Pauli form).** Under the hypotheses of
Lemma 3.1, there is a correction, a function of the measured syndrome, that undoes every Pauli
error `E` whose `X` part and `Z` part have weight at most `t`: applied to `E |ψ⟩` it returns
`|ψ⟩` up to a global phase, for every code state `|ψ⟩` of `CSSCode.hgp H H`. -/
theorem exists_hgpCorrection {r n : Type*} [Fintype r] [Fintype n] [DecidableEq r]
    [DecidableEq n] {H : Matrix r n F2} (hH : LinearIndependent F2 H.row) {t : ℕ}
    {D : (r → F2) → n → F2} (hD : LinearCode.IsSyndromeDecoder H {x | hammingNorm x ≤ t} D) :
    ∃ corr : ((r × n) ⊕ (n × r) → F2) → Pauli ((n × n) ⊕ (r × r)),
      ∀ E : Pauli ((n × n) ⊕ (r × r)), hammingNorm E.x ≤ t → hammingNorm E.z ≤ t →
        ∀ ψ ∈ (CSSCode.hgp H H).toStabCode.codeSpace, ∃ k : ZMod 4,
          Pauli.toMatrix (corr (Pauli.syndrome (checkGenerators (hgpHX H H) (hgpHZ H H)) E)) *ᵥ
            (Pauli.toMatrix E *ᵥ ψ) = Complex.I ^ k.val • ψ := by
  obtain ⟨decZ, decX, hZ, hX⟩ := exists_hgp_decoders hH hD
  refine ⟨fun s ↦ Pauli.ofZ (decZ (s ∘ Sum.inl)) * Pauli.ofX (decX (s ∘ Sum.inr)),
    fun E hEx hEz ψ hψ ↦ ?_⟩
  have hmem : (Pauli.ofZ (decZ (hgpHX H H *ᵥ E.z)) * Pauli.ofX (decX (hgpHZ H H *ᵥ E.x)) *
      E).toSymp ∈ (CSSCode.hgp H H).toStabCode.hat := by
    rw [mem_hat_toStabCode]
    simp only [GenPauli.toSymp_mul, map_add, GenPauli.x_toSymp, GenPauli.z_toSymp,
      GenPauli.ofX_x, GenPauli.ofX_z, GenPauli.ofZ_x, GenPauli.ofZ_z, zero_add, add_zero]
    exact ⟨add_comm E.x _ ▸ hX E.x hEx, add_comm E.z _ ▸ hZ E.z hEz⟩
  obtain ⟨k, hk⟩ := StabCode.exists_toMatrix_mulVec_eq_of_toSymp_mem_hat hmem hψ
  refine ⟨k, ?_⟩
  rw [syndrome_checkGenerators]
  rw [map_mul, ← Matrix.mulVec_mulVec] at hk
  exact hk

end CSSCode
