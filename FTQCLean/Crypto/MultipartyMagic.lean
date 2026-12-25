/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Crypto.MultipartyComputation

/-!
# Non-Clifford gates on polynomial sharings: magic-state injection

`FTQCLean.Crypto.MultipartyComputation` evaluates linear gates and Pauli gates transversally on
the polynomial sharings of secure multiparty quantum computation (Crépeau-Gottesman-Smith 2002)
and leaves out non-Clifford gates. This file supplies the gate pieces for them: transversal
diagonal Clifford gates, and the injection of a magic state for a non-Clifford diagonal gate,
correct on honest shares, with the frame-level behaviour against cheaters.

**Transversal diagonal Clifford gates** (`PolynomialSharing.transversalQuad_mul_encoder`). The
site-wise product of share vectors of `s` and `t` (threshold `k`) is a share vector of `s t` for
the threshold `2k - 1` (`PolynomialSharing.IsShare.mul`). Hence, with recombination vectors `r`
for degree `k` and `r'` for degree `2k - 1` (both exist when `n ≥ 2k - 1`:
`PolynomialSharing.exists_isRecombination_pair`), the single-site phases
`χ (∑ A_{bb'} r'ᵢ x_{bi} x_{b'i} + ∑ β_b rᵢ x_{bi})` act on the encoded states as the logical
quadratic phase `χ (∑ A_{bb'} s_b s_{b'} + ∑ β_b s_b)`: controlled-`Z`-type gates and quadratic
phase gates are transversal on the code space, without degree reduction (only the Fourier
transform needs it).

**Magic-state injection** (`PolynomialSharing.quadPhase_mulVec_injectPost`). For the
`CCZ`-type gate `|s⟩ ↦ χ (γ s₀ s₁ s₂) |s⟩` (`PolynomialSharing.cczPhase`) with the magic state
`∑ₐ χ (γ a₀ a₁ a₂) |a⟩`: subtract the data from the magic register, measure it with outcome `m`,
and apply the diagonal **Clifford** correction (controlled-`Z`-type gates `χ (-γ m_c x_a x_b)`
and `Z`-type gates `χ (-γ m_a m_b x_c)`). The output is the gate applied to the data, up to the
global phase `χ (γ m₀ m₁ m₂)`. Every outcome has the weight of the data
(`PolynomialSharing.sum_norm_sq_injectPost`): the broadcast outcome is uniformly distributed and
reveals nothing about the data. The same holds for the cubic phase gate `χ (γ s³)`, the qudit
analogue of `T` (`PolynomialSharing.quadPhase_mulVec_injectPost_cubic`).

**On shares, honest players** (`PolynomialSharing.transversalQuad_mulVec_injectPost_of`,
`PolynomialSharing.transversalQuad_mulVec_injectPost`,
`PolynomialSharing.transversalQuad_mulVec_injectPost_cubic`). With the data and the magic state
both shared, each player subtracts its data shares from its magic shares, measures and
broadcasts its magic shares, and applies its single-site correction phases; if the broadcast
words are share vectors of `m`, the shares encode the gate's output. Honest broadcast words are
always share vectors (`PolynomialSharing.injectPost_eq_zero_of_forall_not`).

**Against `t` cheaters, in the frame picture.** The cheaters can broadcast arbitrary values for
their own shares. When `n ≥ k + 2t`, the outcome is still determined
(`PolynomialSharing.IsShare.eq_of_agree_off`, from `PolynomialSharing.IsShare.eq_of_agree`:
agreement on `k` sites), so every honest player applies the right correction. The circuit does
not spread errors: the transversal subtraction maps shift errors supported on the cheaters'
sites to shift errors supported there (`PolynomialSharing.subMagic_add`,
`PolynomialSharing.SupportedOn.sub`). A transversal phase maps a shift error on the cheaters'
sites to itself times a diagonal factor depending only on the shares at those sites
(`PolynomialSharing.prod_site_add_of_supportedOn`, with `PolynomialSharing.siteQuad_ne_zero`).

Restrictions. The magic state is assumed to be correctly shared: its logical content is not
verified here. VQSS (`FTQCLean.Crypto.VerifiableSharingRounds`) certifies only the consistency of
the sharing, and CGS verify magic states by further tests or distillation. The Fourier transform
and the resulting Toffoli gate (`CCZ` conjugated by Fourier transforms) are in
`FTQCLean.Crypto.MultipartyToffoliMixed`, and degree reduction is in
`FTQCLean.Crypto.DegreeReduction`. The cheaters' behaviour is described in the frame picture
(shift errors and diagonal factors on their sites, decoding of the broadcast words), not for
arbitrary quantum attacks. The simulation-based security of the protocol is not formalized.

Sources:
* C. Crépeau, D. Gottesman, A. Smith, *Secure multi-party quantum computation*, STOC 2002,
  arXiv:quant-ph/0206138 (Section 4: evaluation of gates on shared data).
* Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Section 21.3
  (title only); Section 13.3 (gate teleportation and magic states); Section 8.3 (polynomial
  codes).

## Main definitions

* `PolynomialSharing.quadPhase`, `PolynomialSharing.siteQuad`,
  `PolynomialSharing.transversalQuad`: diagonal Clifford gates and their transversal form.
* `PolynomialSharing.cczPhase`, `PolynomialSharing.cczMagic`, `PolynomialSharing.corrA`,
  `PolynomialSharing.corrB`, `PolynomialSharing.cubicPhase`, `PolynomialSharing.cubicMagic`.
* `PolynomialSharing.subMagic`, `PolynomialSharing.injectPost`: the injection circuit.
* `PolynomialSharing.SupportedOn`: errors on the cheaters' sites.

## Main statements

* `PolynomialSharing.IsShare.mul`, `PolynomialSharing.IsShare.eq_of_agree`,
  `PolynomialSharing.IsShare.eq_of_agree_off`.
* `PolynomialSharing.transversalQuad_mul_encoder`.
* `PolynomialSharing.quadPhase_mulVec_injectPost`, `PolynomialSharing.sum_norm_sq_injectPost`,
  `PolynomialSharing.quadPhase_mulVec_injectPost_cubic`.
* `PolynomialSharing.transversalQuad_mulVec_injectPost_of`,
  `PolynomialSharing.transversalQuad_mulVec_injectPost`,
  `PolynomialSharing.transversalQuad_mulVec_injectPost_cubic`,
  `PolynomialSharing.injectPost_eq_zero_of_forall_not`.
* `PolynomialSharing.subMagic_add`, `PolynomialSharing.prod_site_add_of_supportedOn`.
* `PolynomialSharing.exists_isRecombination_pair_zmod5`: a concrete instance.
-/

open Matrix Polynomial Finset

namespace PolynomialSharing

/-! ### Products and reconstruction of share vectors -/

section Products

variable {F : Type} [Field F] {ι : Type} {α : ι → F}

/-- The product of polynomials of degree less than `k` and `k'` has degree less than
`k + k' - 1`. -/
theorem mul_mem_degreeLT {k k' : ℕ} {f g : F[X]} (hf : f ∈ degreeLT F k)
    (hg : g ∈ degreeLT F k') : f * g ∈ degreeLT F (k + k' - 1) := by
  rw [mem_degreeLT] at hf hg ⊢
  by_cases hf0 : f = 0
  · simp [hf0]
  by_cases hg0 : g = 0
  · simp [hg0]
  rw [degree_eq_natDegree hf0] at hf
  rw [degree_eq_natDegree hg0] at hg
  have hf' : f.natDegree < k := by exact_mod_cast hf
  have hg' : g.natDegree < k' := by exact_mod_cast hg
  rw [degree_mul, degree_eq_natDegree hf0, degree_eq_natDegree hg0]
  exact_mod_cast (by omega : f.natDegree + g.natDegree < k + k' - 1)

/-- **Products of shares are shares of the product**, for the doubled degree: if `x` shares `s`
and `y` shares `t` with thresholds `k` and `k'`, the site-wise product `x * y` shares `s * t`
with threshold `k + k' - 1`. -/
theorem IsShare.mul {k k' : ℕ} {s t : F} {x y : ι → F} (h : IsShare α k s x)
    (h' : IsShare α k' t y) : IsShare α (k + k' - 1) (s * t) (x * y) := by
  obtain ⟨f, hf, hf0, hfx⟩ := h
  obtain ⟨g, hg, hg0, hgy⟩ := h'
  exact ⟨f * g, mul_mem_degreeLT hf hg, by simp [hf0, hg0], fun i => by simp [hfx, hgy]⟩

theorem IsShare.add {k : ℕ} {s t : F} {x y : ι → F} (h : IsShare α k s x)
    (h' : IsShare α k t y) : IsShare α k (s + t) (x + y) := by
  obtain ⟨f, hf, hf0, hfx⟩ := h
  obtain ⟨g, hg, hg0, hgy⟩ := h'
  exact ⟨f + g, Submodule.add_mem _ hf hg, by simp [hf0, hg0], fun i => by simp [hfx, hgy]⟩

theorem IsShare.sub {k : ℕ} {s t : F} {x y : ι → F} (h : IsShare α k s x)
    (h' : IsShare α k t y) : IsShare α k (s - t) (x - y) := by
  obtain ⟨f, hf, hf0, hfx⟩ := h
  obtain ⟨g, hg, hg0, hgy⟩ := h'
  exact ⟨f - g, Submodule.sub_mem _ hf hg, by simp [hf0, hg0], fun i => by simp [hfx, hgy]⟩

theorem IsShareVec.add {B : Type} {k : ℕ} {s t : B → F} {x y : B → ι → F}
    (h : IsShareVec α k s x) (h' : IsShareVec α k t y) : IsShareVec α k (s + t) (x + y) :=
  fun b => (h b).add (h' b)

theorem IsShareVec.sub {B : Type} {k : ℕ} {s t : B → F} {x y : B → ι → F}
    (h : IsShareVec α k s x) (h' : IsShareVec α k t y) : IsShareVec α k (s - t) (x - y) :=
  fun b => (h b).sub (h' b)

/-- **Reconstruction from `k` honest shares**: share vectors of `s` and `s'` (threshold `k`,
distinct nodes) that agree on a set of `k` sites share the same secret. -/
theorem IsShare.eq_of_agree {k : ℕ} (hα : Function.Injective α) {s s' : F} {x x' : ι → F}
    (h : IsShare α k s x) (h' : IsShare α k s' x') {S : Finset ι} (hS : k ≤ #S)
    (hagree : ∀ i ∈ S, x i = x' i) : s = s' := by
  classical
  obtain ⟨f, hf, hf0, hfx⟩ := h
  obtain ⟨g, hg, hg0, hgy⟩ := h'
  have hfg : f - g = 0 := by
    by_contra hne
    refine hne (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (S.image α) ?_ ?_)
    · intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
      simp [hfx, hgy, hagree i hi]
    · rw [Finset.card_image_of_injective _ hα]
      have hdeg := mem_degreeLT.1 (Submodule.sub_mem _ hf hg)
      exact ((natDegree_lt_iff_degree_lt hne).2 hdeg).trans_le hS
  rw [← hf0, ← hg0, sub_eq_zero.1 hfg]

/-- **Decoding against `t` cheaters**: if `n ≥ k + 2 t`, a broadcast word `y` that agrees with a
share vector of `s` outside a set `T` of at most `t` sites and with a share vector of `s'`
outside a set `T'` of at most `t` sites determines the secret: `s = s'`. The `t` cheaters, who
broadcast arbitrary values for their own shares, cannot change the reconstructed outcome. -/
theorem IsShare.eq_of_agree_off [Fintype ι] {k t : ℕ} (hα : Function.Injective α)
    (hn : k + 2 * t ≤ Fintype.card ι) {s s' : F} {x x' y : ι → F} (h : IsShare α k s x)
    (h' : IsShare α k s' x') {T T' : Finset ι} (hT : #T ≤ t) (hT' : #T' ≤ t)
    (hy : ∀ i ∉ T, y i = x i) (hy' : ∀ i ∉ T', y i = x' i) : s = s' := by
  classical
  refine h.eq_of_agree hα h' (S := univ \ (T ∪ T')) ?_ fun i hi => ?_
  · have h1 := Finset.card_union_le T T'
    have h2 : #(univ \ (T ∪ T')) = Fintype.card ι - #(T ∪ T') := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  · simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, not_or, true_and] at hi
    rw [← hy i hi.1, hy' i hi.2]

end Products

/-! ### Transversal quadratic phases -/

section Quadratic

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι]
  {α : ι → F} {k : ℕ} {B : Type} [Fintype B]

/-- The logical **quadratic phase gate** `|s⟩ ↦ χ (∑ A b b' s_b s_b' + ∑ β_b s_b) |s⟩` on the
blocks `B`: controlled-`Z`-type gates (`A` off the diagonal), quadratic phase gates (`A` on
the diagonal) and Pauli `Z` gates (`β`). These are the diagonal Clifford gates. -/
noncomputable def quadPhase (χ : AddChar F ℂ) (A : B → B → F) (β : B → F) :
    Matrix (B → F) (B → F) ℂ :=
  diagonal fun s => χ (∑ b, ∑ b', A b b' * s b * s b' + ∑ b, β b * s b)

/-- The single-site phase applied by one player to its shares `z` of the blocks, with the
public recombination coefficients `ρ` (degree `k`) and `ρ'` (degree `2k - 1`) of its site. -/
noncomputable def siteQuad (χ : AddChar F ℂ) (A : B → B → F) (β : B → F) (ρ ρ' : F)
    (z : B → F) : ℂ :=
  χ (∑ b, ∑ b', A b b' * ρ' * z b * z b' + ∑ b, β b * ρ * z b)

/-- The **transversal quadratic phase**: every player `i` applies `siteQuad` with its own
recombination coefficients `r i`, `r' i` to its own shares. -/
noncomputable def transversalQuad (χ : AddChar F ℂ) (r r' : ι → F) (A : B → B → F)
    (β : B → F) : Matrix (B → ι → F) (B → ι → F) ℂ :=
  diagonal fun x => ∏ i, siteQuad χ A β (r i) (r' i) (fun b => x b i)

omit [Fintype F] [DecidableEq F] in
/-- **Transversal quadratic phases.** If `r` reconstructs the secrets from the shares, and `r'`
reconstructs every product that the gate uses (`A b b' ≠ 0`) from the products of the shares, the
single-site phases multiply to the logical phase at the secrets. -/
theorem prod_siteQuad_of_sum_mul_eq {r r' : ι → F} (χ : AddChar F ℂ) (A : B → B → F) (β : B → F)
    {s : B → F} {x : B → ι → F} (hr : ∀ b, ∑ i, r i * x b i = s b)
    (hr' : ∀ b b', A b b' ≠ 0 → ∑ i, r' i * (x b * x b') i = s b * s b') :
    ∏ i, siteQuad χ A β (r i) (r' i) (fun b => x b i) =
      χ (∑ b, ∑ b', A b b' * s b * s b' + ∑ b, β b * s b) := by
  simp only [siteQuad]
  rw [← GenPauli.addChar_map_sum]
  congr 1
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => ?_
    by_cases hA : A b b' = 0
    · simp [hA]
    rw [mul_assoc (A b b'), ← hr' b b' hA, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.mul_apply]
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← hr b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

omit [Fintype F] [DecidableEq F] [Fintype ι] in
/-- A share vector for a threshold is a share vector for every larger threshold. -/
theorem IsShare.mono {k k' : ℕ} (hkk : k ≤ k') {s : F} {x : ι → F} (h : IsShare α k s x) :
    IsShare α k' s x := by
  obtain ⟨f, hf, hf0, hfx⟩ := h
  exact ⟨f, degreeLT_mono hkk hf, hf0, hfx⟩

omit [Fintype F] [DecidableEq F] in
/-- **Transversal quadratic phases on mixed-threshold share vectors.** Let the recombination
vector `r` be for a threshold `N` bounding every block threshold, and `r'` for a threshold `N'`
bounding `κ b + κ b' - 1` for every product that the gate uses (`A b b' ≠ 0`). Then the single-site
phases act as the logical quadratic phase at the secrets. -/
theorem prod_siteQuad_of_mixed {N N' : ℕ} {r r' : ι → F} (hr : IsRecombination α N r)
    (hr' : IsRecombination α N' r') (χ : AddChar F ℂ) (A : B → B → F) (β : B → F)
    {κ : B → ℕ} (hκ : ∀ b, κ b ≤ N) (hκκ : ∀ b b', A b b' ≠ 0 → κ b + κ b' - 1 ≤ N')
    {s : B → F} {x : B → ι → F} (h : ∀ b, IsShare α (κ b) (s b) (x b)) :
    ∏ i, siteQuad χ A β (r i) (r' i) (fun b => x b i) =
      χ (∑ b, ∑ b', A b b' * s b * s b' + ∑ b, β b * s b) :=
  prod_siteQuad_of_sum_mul_eq χ A β (fun b => ((h b).mono (hκ b)).sum_mul_eq hr)
    fun b b' hA => (((h b).mul (h b')).mono (hκκ b b' hA)).sum_mul_eq hr'

omit [Fintype F] [DecidableEq F] in
/-- On share vectors of `s` the transversal phase is the logical phase at `s`: the products of
shares are shares of the products for the doubled degree (`PolynomialSharing.IsShare.mul`),
which the recombination vector `r'` reconstructs. -/
theorem prod_siteQuad_of_isShareVec {r r' : ι → F} (hr : IsRecombination α k r)
    (hr' : IsRecombination α (k + k - 1) r') (χ : AddChar F ℂ) (A : B → B → F) (β : B → F)
    {s : B → F} {x : B → ι → F} (h : IsShareVec α k s x) :
    ∏ i, siteQuad χ A β (r i) (r' i) (fun b => x b i) =
      χ (∑ b, ∑ b', A b b' * s b * s b' + ∑ b, β b * s b) :=
  prod_siteQuad_of_mixed (κ := fun _ => k) hr hr' χ A β (fun _ => le_rfl) (fun _ _ _ => le_rfl) h

/-- **Transversal diagonal Clifford gates on polynomial sharings.** With a recombination vector
`r` for degree `k` and a recombination vector `r'` for degree `2k - 1` (which exist when
`n ≥ 2k - 1`), the single-site phases `siteQuad` act on the encoded states as the logical
quadratic phase gate: controlled-`Z`-type and quadratic phase gates are transversal, without
degree reduction. -/
theorem transversalQuad_mul_encoder [DecidableEq ι] [DecidableEq B]
    (hα : Function.Injective α) (hk1 : 1 ≤ k)
    (hk : k ≤ Fintype.card ι) {r r' : ι → F} (hr : IsRecombination α k r)
    (hr' : IsRecombination α (k + k - 1) r') (χ : AddChar F ℂ) (A : B → B → F) (β : B → F) :
    transversalQuad χ r r' A β * encoder (B := B) α k = encoder α k * quadPhase χ A β := by
  ext x s
  rw [transversalQuad, quadPhase, diagonal_mul, mul_diagonal]
  by_cases h : IsShareVec α k s x
  · rw [encoder_apply_of_isShareVec hα hk h, one_mul, mul_one,
      prod_siteQuad_of_isShareVec hr hr' χ A β h]
  · rw [encoder_apply_of_not_isShareVec hk1 h, mul_zero, zero_mul]

omit [Fintype F] [DecidableEq F] in
/-- Both recombination vectors exist when `n ≥ 2k - 1` nodes are distinct. -/
theorem exists_isRecombination_pair (hα : Function.Injective α)
    (hk : k + k - 1 ≤ Fintype.card ι) (hk1 : 1 ≤ k) :
    ∃ r r' : ι → F, IsRecombination α k r ∧ IsRecombination α (k + k - 1) r' := by
  obtain ⟨r, hr⟩ := exists_isRecombination hα (k := k) (by omega)
  obtain ⟨r', hr'⟩ := exists_isRecombination hα hk
  exact ⟨r, r', hr, hr'⟩

variable [DecidableEq B]

/-- The amplitude of a mixed-threshold encoded state on a share vector of `s` is the logical
amplitude at `s`. -/
theorem encoderMixed_mulVec_of_isShare (hα : Function.Injective α) {κ : B → ℕ}
    (hκ1 : ∀ b, 1 ≤ κ b) (hκ : ∀ b, κ b ≤ Fintype.card ι) {s : B → F} {x : B → ι → F}
    (h : ∀ b, IsShare α (κ b) (s b) (x b)) (v : (B → F) → ℂ) :
    (encoderMixed α κ *ᵥ v) x = v s := by
  rw [mulVec, dotProduct, Finset.sum_eq_single s]
  · rw [encoderMixed_apply_of_isShare hα hκ h, one_mul]
  · intro s' _ hs'
    by_cases h' : ∀ b, IsShare α (κ b) (s' b) (x b)
    · refine absurd (funext fun b => ?_) hs'
      obtain ⟨r, hr⟩ := exists_isRecombination hα (hκ b)
      exact ((h' b).sum_mul_eq hr).symm.trans ((h b).sum_mul_eq hr)
    · rw [encoderMixed_apply_of_not hκ1 h', zero_mul]
  · simp

theorem encoderMixed_mulVec_of_forall_not {κ : B → ℕ} (hκ1 : ∀ b, 1 ≤ κ b) {x : B → ι → F}
    (h : ∀ s : B → F, ¬ ∀ b, IsShare α (κ b) (s b) (x b)) (v : (B → F) → ℂ) :
    (encoderMixed α κ *ᵥ v) x = 0 := by
  rw [mulVec, dotProduct]
  exact Finset.sum_eq_zero fun s _ => by rw [encoderMixed_apply_of_not hκ1 (h s), zero_mul]

/-- The amplitude of an encoded state on a share vector of `s` is the logical amplitude
at `s`. -/
theorem encoder_mulVec_of_isShareVec (hα : Function.Injective α) (hk1 : 1 ≤ k)
    (hk : k ≤ Fintype.card ι) {s : B → F} {x : B → ι → F} (h : IsShareVec α k s x)
    (v : (B → F) → ℂ) : (encoder α k *ᵥ v) x = v s :=
  encoderMixed_mulVec_of_isShare hα (fun _ => hk1) (fun _ => hk) h v

/-- The amplitude of an encoded state vanishes off the share vectors. -/
theorem encoder_mulVec_of_forall_not (hk1 : 1 ≤ k) {x : B → ι → F}
    (h : ∀ s, ¬ IsShareVec α k s x) (v : (B → F) → ℂ) : (encoder α k *ᵥ v) x = 0 :=
  encoderMixed_mulVec_of_forall_not (fun _ => hk1) h v

end Quadratic

/-! ### Magic-state injection of a `CCZ`-type gate -/

section Gadget

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The logical **`CCZ`-type gate** `|s₀, s₁, s₂⟩ ↦ χ (γ s₀ s₁ s₂) |s₀, s₁, s₂⟩` on three
qudits: for `γ ≠ 0` and `χ` nontrivial a non-Clifford gate (the controlled-controlled-`Z` gate
for qubits; with the Fourier transform it gives the Toffoli gate). -/
noncomputable def cczPhase (χ : AddChar F ℂ) (γ : F) : Matrix (Fin 3 → F) (Fin 3 → F) ℂ :=
  diagonal fun s => χ (γ * s 0 * s 1 * s 2)

/-- The (unnormalized) **magic state** `∑ₐ χ (γ a₀ a₁ a₂) |a⟩` of the `CCZ`-type gate. -/
noncomputable def cczMagic (χ : AddChar F ℂ) (γ : F) : (Fin 3 → F) → ℂ :=
  fun a => χ (γ * a 0 * a 1 * a 2)

/-- The magic state is the gate applied to `|+⟩^{⊗ 3}` (unnormalized). -/
theorem cczMagic_eq (χ : AddChar F ℂ) (γ : F) :
    cczMagic χ γ = cczPhase χ γ *ᵥ fun _ => 1 := by
  funext a
  simp [cczMagic, cczPhase, mulVec_diagonal]

/-- The controlled-`Z`-type part of the correction after the outcome `m`. -/
def corrA (γ : F) (m : Fin 3 → F) : Fin 3 → Fin 3 → F :=
  ![![0, -γ * m 2, -γ * m 1], ![0, 0, -γ * m 0], ![0, 0, 0]]

/-- The Pauli `Z` part of the correction after the outcome `m`. -/
def corrB (γ : F) (m : Fin 3 → F) : Fin 3 → F :=
  ![-γ * (m 1 * m 2), -γ * (m 0 * m 2), -γ * (m 0 * m 1)]

/-- The subtraction of the data from the magic register, `|x, a⟩ ↦ |x, a - x⟩` (an inverse
`SUM` gate on every pair of qudits; on shares, every player subtracts its data share from its
magic share). -/
def subMagic {X : Type} [AddGroup X] : Equiv.Perm (X × X) where
  toFun p := (p.1, p.2 - p.1)
  invFun p := (p.1, p.2 + p.1)
  left_inv p := by simp
  right_inv p := by simp

/-- **The state after the injection circuit with outcome `m`**: the data `v` and the magic
state `w`, the subtraction `subMagic`, and the projection of the magic register on the
computational-basis outcome `m` (unnormalized). -/
noncomputable def injectPost {X : Type} [AddGroup X] [Fintype X] [DecidableEq X]
    (v w : X → ℂ) (m : X) : X → ℂ :=
  fun x => (Qudit.permMatrix subMagic *ᵥ fun p : X × X => v p.1 * w p.2) (x, m)

omit [Field F] [Fintype F] [DecidableEq F] in
theorem injectPost_apply {X : Type} [AddGroup X] [Fintype X] [DecidableEq X]
    (v w : X → ℂ) (m x : X) : injectPost v w m x = v x * w (m + x) := by
  rw [injectPost, mulVec, dotProduct, Finset.sum_eq_single (x, m + x)]
  · simp [Qudit.permMatrix_apply, subMagic]
  · intro p _ hp
    rw [Qudit.permMatrix_apply]
    split_ifs with h
    · exfalso
      apply hp
      obtain ⟨p1, p2⟩ := p
      simp only [subMagic, Equiv.coe_fn_mk, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    · rw [zero_mul]
  · simp

omit [Fintype F] [DecidableEq F] in
theorem addChar_mul_mul_eq (χ : AddChar F ℂ) {c g e f : F} (z : ℂ) (h : c + g = e + f) :
    χ c * (z * χ g) = χ e * (χ f * z) := by
  calc χ c * (z * χ g) = χ (c + g) * z := by rw [AddChar.map_add_eq_mul]; ring
    _ = χ (e + f) * z := by rw [h]
    _ = χ e * (χ f * z) := by rw [AddChar.map_add_eq_mul]; ring

/-- **Magic-state injection of the `CCZ`-type gate** (gate teleportation for diagonal gates).
For every data state `v` and every outcome `m`, subtracting the data from the magic state,
measuring the magic register with outcome `m` and applying the **diagonal Clifford**
correction `quadPhase χ (corrA γ m) (corrB γ m)` (controlled-`Z`-type gates with coefficients
`-γ m_c` and Pauli `Z` gates with coefficients `-γ m_a m_b`) applies the `CCZ`-type gate to the
data, up to the global phase `χ (γ m₀ m₁ m₂)`. -/
theorem quadPhase_mulVec_injectPost (χ : AddChar F ℂ) (γ : F) (m : Fin 3 → F)
    (v : (Fin 3 → F) → ℂ) :
    quadPhase χ (corrA γ m) (corrB γ m) *ᵥ injectPost v (cczMagic χ γ) m =
      χ (γ * m 0 * m 1 * m 2) • (cczPhase χ γ *ᵥ v) := by
  funext x
  simp only [quadPhase, cczPhase, mulVec_diagonal, injectPost_apply, cczMagic, Pi.smul_apply,
    smul_eq_mul]
  refine addChar_mul_mul_eq χ (v x) ?_
  simp only [Fin.sum_univ_three, corrA, corrB, Pi.add_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- **The outcome reveals nothing about the data**: the probability weight of every outcome `m`
is the norm of the data (the magic state has unimodular amplitudes), so with normalized states
the outcome is uniformly distributed, independently of the data. -/
theorem sum_norm_sq_injectPost (χ : AddChar F ℂ) (γ : F) (m : Fin 3 → F)
    (v : (Fin 3 → F) → ℂ) :
    ∑ x, ‖injectPost v (cczMagic χ γ) m x‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
  simp [injectPost_apply, cczMagic, AddChar.norm_apply]

/-! ### The injection on polynomial sharings -/

variable {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → F} {k : ℕ}

/-- **Magic-state injection on mixed-threshold sharings, honest players.** Suppose that on the
logical level, injecting the magic state `w` with outcome `m` and correcting by
`quadPhase χ A β` applies the gate `G` up to the factor `c`. If the data and the magic state are
both shared with the block thresholds `κ`, the broadcast words `y` share `m` with these
thresholds, and the recombination vectors `r` and `r'` reconstruct every share and every product
that the correction uses, then the transversal subtraction, measurement and transversal
correction map the encoded data to `c` times the encoded output. -/
theorem transversalQuad_mulVec_injectPost_mixed {B : Type} [Fintype B] [DecidableEq B]
    (hα : Function.Injective α) {κ : B → ℕ}
    (hκ1 : ∀ b, 1 ≤ κ b) (hκ : ∀ b, κ b ≤ Fintype.card ι) {N N' : ℕ}
    {r r' : ι → F} (hr : IsRecombination α N r) (hr' : IsRecombination α N' r') (χ : AddChar F ℂ)
    {A : B → B → F} {β : B → F} (hN : ∀ b, κ b ≤ N)
    (hN' : ∀ b b', A b b' ≠ 0 → κ b + κ b' - 1 ≤ N')
    {w : (B → F) → ℂ} {G : Matrix (B → F) (B → F) ℂ} {c : ℂ} {m : B → F}
    (hlog : ∀ v, quadPhase χ A β *ᵥ injectPost v w m = c • (G *ᵥ v))
    {y : B → ι → F} (hy : ∀ b, IsShare α (κ b) (m b) (y b)) (v : (B → F) → ℂ) :
    transversalQuad χ r r' A β *ᵥ injectPost (encoderMixed α κ *ᵥ v) (encoderMixed α κ *ᵥ w) y =
      c • (encoderMixed α κ *ᵥ (G *ᵥ v)) := by
  funext x
  rw [transversalQuad, mulVec_diagonal, injectPost_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hx : ∃ s : B → F, ∀ b, IsShare α (κ b) (s b) (x b)
  · obtain ⟨s, hs⟩ := hx
    rw [encoderMixed_mulVec_of_isShare hα hκ1 hκ hs,
      encoderMixed_mulVec_of_isShare hα hκ1 hκ (s := m + s) (x := y + x)
        (fun b => (hy b).add (hs b)),
      encoderMixed_mulVec_of_isShare hα hκ1 hκ hs,
      prod_siteQuad_of_mixed hr hr' χ A β hN hN' hs]
    have h := congrFun (hlog v) s
    rw [quadPhase, mulVec_diagonal, injectPost_apply, Pi.smul_apply, smul_eq_mul] at h
    exact h
  · push Not at hx
    have hx' : ∀ s : B → F, ¬ ∀ b, IsShare α (κ b) (s b) (x b) := fun s h => by
      obtain ⟨b, hb⟩ := hx s
      exact hb (h b)
    rw [encoderMixed_mulVec_of_forall_not hκ1 hx', encoderMixed_mulVec_of_forall_not hκ1 hx']
    simp

/-- **Magic-state injection on polynomial sharings, honest players, for any diagonal gate whose
correction is a quadratic phase.** Suppose that on the logical level, injecting the magic state
`w` with outcome `m` and correcting by `quadPhase χ A β` applies the gate `G` up to the factor
`c`, for every data state. The data blocks hold `encoder α k *ᵥ v` and further blocks hold the
encoded magic state `encoder α k *ᵥ w`. Every player subtracts its data shares from its magic
shares (`subMagic`, site by site), measures its magic shares in the computational basis and
broadcasts them; if the broadcast words `y` are share vectors of `m`, every player applies the
single-site phases of `transversalQuad χ r r' A β`. The result is the encoded output
`encoder α k *ᵥ (G *ᵥ v)` times `c`. -/
theorem transversalQuad_mulVec_injectPost_of {B : Type} [Fintype B] [DecidableEq B]
    (hα : Function.Injective α) (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) {r r' : ι → F}
    (hr : IsRecombination α k r) (hr' : IsRecombination α (k + k - 1) r') (χ : AddChar F ℂ)
    {A : B → B → F} {β : B → F} {w : (B → F) → ℂ} {G : Matrix (B → F) (B → F) ℂ} {c : ℂ}
    {m : B → F} (hlog : ∀ v, quadPhase χ A β *ᵥ injectPost v w m = c • (G *ᵥ v))
    {y : B → ι → F} (hy : IsShareVec α k m y) (v : (B → F) → ℂ) :
    transversalQuad χ r r' A β *ᵥ injectPost (encoder α k *ᵥ v) (encoder α k *ᵥ w) y =
      c • (encoder α k *ᵥ (G *ᵥ v)) :=
  transversalQuad_mulVec_injectPost_mixed (κ := fun _ => k) hα (fun _ => hk1) (fun _ => hk) hr hr'
    χ (fun _ => le_rfl) (fun _ _ _ => le_rfl) hlog hy v

/-- **Secure evaluation of the `CCZ`-type gate on polynomial sharings, honest players**
(Crépeau-Gottesman-Smith 2002, with a magic state). Subtracting the data shares from the shares
of the encoded magic state, measuring and broadcasting the magic shares, and applying the
transversal diagonal Clifford correction maps the encoded data `encoder α k *ᵥ v` to the encoded
output `encoder α k *ᵥ (cczPhase χ γ *ᵥ v)`, up to the global phase `χ (γ m₀ m₁ m₂)`. -/
theorem transversalQuad_mulVec_injectPost (hα : Function.Injective α) (hk1 : 1 ≤ k)
    (hk : k ≤ Fintype.card ι) {r r' : ι → F} (hr : IsRecombination α k r)
    (hr' : IsRecombination α (k + k - 1) r') (χ : AddChar F ℂ) (γ : F) {m : Fin 3 → F}
    {y : Fin 3 → ι → F} (hy : IsShareVec α k m y) (v : (Fin 3 → F) → ℂ) :
    transversalQuad χ r r' (corrA γ m) (corrB γ m) *ᵥ
        injectPost (encoder α k *ᵥ v) (encoder α k *ᵥ cczMagic χ γ) y =
      χ (γ * m 0 * m 1 * m 2) • (encoder α k *ᵥ (cczPhase χ γ *ᵥ v)) :=
  transversalQuad_mulVec_injectPost_of hα hk1 hk hr hr' χ
    (quadPhase_mulVec_injectPost χ γ m) hy v

/-- The logical **cubic phase gate** `|s⟩ ↦ χ (γ s³) |s⟩` on one qudit (one block): for `p > 3`
and `γ ≠ 0` a non-Clifford gate of the third level of the Clifford hierarchy, the qudit analogue
of the `T` gate. -/
noncomputable def cubicPhase (χ : AddChar F ℂ) (γ : F) : Matrix (Fin 1 → F) (Fin 1 → F) ℂ :=
  diagonal fun s => χ (γ * s 0 ^ 3)

/-- The magic state `∑ₐ χ (γ a³) |a⟩` of the cubic phase gate. -/
noncomputable def cubicMagic (χ : AddChar F ℂ) (γ : F) : (Fin 1 → F) → ℂ :=
  fun a => χ (γ * a 0 ^ 3)

/-- **Magic-state injection of the cubic phase gate**: the correction after the outcome `m` is
the quadratic phase gate `χ (-3 γ m x²)` times the Pauli `Z`-type gate `χ (-3 γ m² x)`. -/
theorem quadPhase_mulVec_injectPost_cubic (χ : AddChar F ℂ) (γ : F) (m : Fin 1 → F)
    (v : (Fin 1 → F) → ℂ) :
    quadPhase χ (fun _ _ => -3 * γ * m 0) (fun _ => -3 * γ * m 0 ^ 2) *ᵥ
        injectPost v (cubicMagic χ γ) m =
      χ (γ * m 0 ^ 3) • (cubicPhase χ γ *ᵥ v) := by
  funext x
  simp only [quadPhase, cubicPhase, mulVec_diagonal, injectPost_apply, cubicMagic,
    Pi.smul_apply, smul_eq_mul]
  refine addChar_mul_mul_eq χ (v x) ?_
  simp only [Fin.sum_univ_one, Pi.add_apply]
  ring

/-- **Secure evaluation of the cubic phase gate on polynomial sharings, honest players.** -/
theorem transversalQuad_mulVec_injectPost_cubic (hα : Function.Injective α) (hk1 : 1 ≤ k)
    (hk : k ≤ Fintype.card ι) {r r' : ι → F} (hr : IsRecombination α k r)
    (hr' : IsRecombination α (k + k - 1) r') (χ : AddChar F ℂ) (γ : F) {m : Fin 1 → F}
    {y : Fin 1 → ι → F} (hy : IsShareVec α k m y) (v : (Fin 1 → F) → ℂ) :
    transversalQuad χ r r' (fun _ _ => -3 * γ * m 0) (fun _ => -3 * γ * m 0 ^ 2) *ᵥ
        injectPost (encoder α k *ᵥ v) (encoder α k *ᵥ cubicMagic χ γ) y =
      χ (γ * m 0 ^ 3) • (encoder α k *ᵥ (cubicPhase χ γ *ᵥ v)) :=
  transversalQuad_mulVec_injectPost_of hα hk1 hk hr hr' χ
    (quadPhase_mulVec_injectPost_cubic χ γ m) hy v

/-- **Honest outcomes are share vectors**: a broadcast word that is not a share vector of any
outcome has probability zero. -/
theorem injectPost_eq_zero_of_forall_not (hk1 : 1 ≤ k) {y : Fin 3 → ι → F}
    (hy : ∀ m, ¬ IsShareVec α k m y) (v w : (Fin 3 → F) → ℂ) :
    injectPost (encoder α k *ᵥ v) (encoder α k *ᵥ w) y = 0 := by
  funext x
  rw [injectPost_apply, Pi.zero_apply]
  by_cases hx : ∃ s, IsShareVec α k s x
  · obtain ⟨s, hs⟩ := hx
    rw [encoder_mulVec_of_forall_not hk1 (x := y + x) (fun a ha => hy (a - s) (by
      have h := ha.sub hs
      rwa [add_sub_cancel_right] at h)), mul_zero]
  · push Not at hx
    rw [encoder_mulVec_of_forall_not hk1 hx, zero_mul]

end Gadget

/-! ### Cheaters: the frame picture -/

section Frames

variable {F : Type} [Field F] {ι B : Type}

/-- The error `e` on the shares is **supported on the sites `T`** of the cheaters. -/
def SupportedOn (T : Finset ι) (e : B → ι → F) : Prop :=
  ∀ b, ∀ i ∉ T, e b i = 0

theorem SupportedOn.sub {T : Finset ι} {e e' : B → ι → F} (he : SupportedOn T e)
    (he' : SupportedOn T e') : SupportedOn T (e' - e) := fun b i hi => by
  simp [he b i hi, he' b i hi]

/-- **The transversal subtraction does not spread errors**: shift errors `e` on the data and
`e'` on the magic shares become the errors `e` and `e' - e`, still supported on the cheaters'
sites. -/
theorem subMagic_add (x z e e' : B → ι → F) :
    subMagic (x + e, z + e') = subMagic (x, z) + (e, e' - e) := by
  simp only [subMagic, Equiv.coe_fn_mk, Prod.mk_add_mk, Prod.mk.injEq, true_and]
  abel

/-- **The transversal phases do not spread errors**: a product of single-site phases `φ i`
(nonzero), evaluated after a shift error `e` supported on `T`, is the product before the error
times a factor that depends only on the shares at the sites of `T`. In operator form: a Pauli
`X`-type error on the cheaters' sites is mapped by a transversal diagonal gate to itself times
a diagonal operator acting on the cheaters' sites only. -/
theorem prod_site_add_of_supportedOn [Fintype ι] {T : Finset ι} {e : B → ι → F}
    (he : SupportedOn T e) (φ : ι → (B → F) → ℂ) (hφ : ∀ i z, φ i z ≠ 0) (x : B → ι → F) :
    ∏ i, φ i (fun b => (x + e) b i) =
      (∏ i ∈ T, φ i (fun b => (x + e) b i) / φ i (fun b => x b i)) *
        ∏ i, φ i (fun b => x b i) := by
  classical
  rw [← Finset.prod_mul_prod_compl T, ← Finset.prod_mul_prod_compl T (fun i => φ i _),
    Finset.prod_div_distrib, ← mul_assoc, div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.2
      fun i _ => hφ i _)]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  congr 1
  funext b
  simp [he b i (Finset.mem_compl.1 hi)]

/-- The single-site phases of `transversalQuad` are nonzero. -/
theorem siteQuad_ne_zero [Fintype B] [Finite F] (χ : AddChar F ℂ) (A : B → B → F) (β : B → F)
    (ρ ρ' : F) (z : B → F) : siteQuad χ A β ρ ρ' z ≠ 0 := by
  intro h
  have := AddChar.norm_apply χ (∑ b, ∑ b', A b b' * ρ' * z b * z b' + ∑ b, β b * ρ * z b)
  rw [← siteQuad, h, norm_zero] at this
  exact zero_ne_one this

end Frames

/-! ### A concrete instance -/

section Example

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- **The hypotheses are satisfiable**: over `GF(5)`, with the `n = 4` distinct nodes
`1, 2, 3, 4` and threshold `k = 2` (polynomials of degree at most `1`; `n ≥ 2k - 1` and
`n ≥ k + 2t` for `t = 1` cheater), both recombination vectors exist. -/
theorem exists_isRecombination_pair_zmod5 :
    ∃ r r' : Fin 4 → ZMod 5, IsRecombination (fun i : Fin 4 => ((i : ℕ) : ZMod 5) + 1) 2 r ∧
      IsRecombination (fun i : Fin 4 => ((i : ℕ) : ZMod 5) + 1) (2 + 2 - 1) r' :=
  exists_isRecombination_pair (by decide) (by simp) (by norm_num)

end Example

end PolynomialSharing
