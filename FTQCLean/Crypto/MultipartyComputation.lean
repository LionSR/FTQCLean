/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GaloisCodewords
import FTQCLean.Clifford.QuditClifford

/-!
# Transversal Clifford gates on polynomial sharings

In secure multiparty quantum computation (Crépeau-Gottesman-Smith 2002) the players hold
polynomial sharings of the inputs and evaluate the circuit gate by gate, each player acting
only on its own shares. For the polynomial code with parameters `(n, k, 1)` over `GF(q)`
(Gottesman, Definition 8.9) the encoded basis state `|s̄⟩` is the superposition of the share
vectors `(f (α 1), …, f (α n))` of the polynomials `f` of degree less than `k` with `f 0 = s`.
Because the share vectors of a linear combination of secrets are the same combination of the
share vectors, linear gates act transversally:

* **linear gates** (`SUM`, multiplication by a nonzero scalar, any invertible linear map `L`
  of the secrets of several sharings): applying `L` at every site to the shares of the blocks
  acts on the encoded states as `L` on the logical basis (`transversal_mul_encoder`);
* **Pauli `X` gates**: shifting every share of a block by `a` shifts its secret by `a`
  (`shift_mul_encoder`);
* **Pauli `Z` gates, up to known coefficients**: with a recombination vector `r`
  (`f 0 = ∑ i, r i * f (α i)`, the Lagrange coefficients, which exist for `n ≥ k` distinct
  nodes: `exists_isRecombination`), the phase `χ (β * r i * ·)` at site `i` acts as the logical
  phase `χ (β * ·)` (`transversalPhase_mul_encoder`).

Consequently a circuit of such gates evaluated transversally on the shares maps the encoding of
any logical state to the encoding of the output state (`circuit_mul_encoder`,
`circuit_mulVec_encoder`): the sharing is preserved.

The Fourier transform maps the polynomial code of degree less than `k` to the code of the dual
degree; Crépeau-Gottesman-Smith handle it by a degree-reduction step, which is not formalized here.
The quadratic phase gate needs no degree reduction: it is transversal once `n ≥ 2k - 1`
(`transversalQuad_mul_encoder` in `FTQCLean.Crypto.MultipartyMagic`), which module also treats
non-Clifford gates by magic-state injection on the shares.

## Sources

* C. Crépeau, D. Gottesman, A. Smith, *Secure multi-party quantum computation*, STOC 2002,
  arXiv:quant-ph/0206138: transversal Clifford operations on polynomial sharings.
* Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
  Section 21.3 (title only), Section 8.3 (polynomial codes, eq. (8.67)).

## Main definitions

* `PolynomialSharing.IsShare`, `PolynomialSharing.IsShareVec`: share vectors of a secret.
* `PolynomialSharing.shareState`: the encoded basis state, `LinearCode.polyCodeword`.
* `PolynomialSharing.encoder`: the encoder of several sharings.
* `PolynomialSharing.transversal`, `PolynomialSharing.shiftShares`,
  `PolynomialSharing.transversalPhase`: the transversal gates; `PolynomialSharing.Gate`.
* `PolynomialSharing.IsRecombination`: recombination vectors.

## Main statements

* `PolynomialSharing.shareState_apply_of_isShare`,
  `PolynomialSharing.shareState_apply_of_not_isShare`: the encoded state is the indicator of
  the share vectors.
* `PolynomialSharing.transversal_mul_encoder`, `PolynomialSharing.shift_mul_encoder`,
  `PolynomialSharing.transversalPhase_mul_encoder`, `PolynomialSharing.circuit_mul_encoder`,
  `PolynomialSharing.circuit_mulVec_encoder`.
* `PolynomialSharing.transversal_sumGate_mulVec`: transversal `SUM`,
  `|s₀‾⟩ |s₁‾⟩ ↦ |s₀‾⟩ |(s₀ + s₁)‾⟩`; `PolynomialSharing.transversal_mulGate_mulVec`.
-/

open Matrix Polynomial

namespace PolynomialSharing

/-! ### Share vectors -/

section Shares

variable {F : Type} [Field F] {ι : Type} {α : ι → F} {k : ℕ}

/-- The word `x` is a **vector of shares of the secret `s`** for the polynomial sharing with
nodes `α` and threshold `k`: `x i = f (α i)` for a polynomial `f` of degree less than `k` with
`f 0 = s` (Shamir's sharing; Gottesman, Definition 8.9 with `k₂ = 1`). -/
def IsShare (α : ι → F) (k : ℕ) (s : F) (x : ι → F) : Prop :=
  ∃ f ∈ degreeLT F k, f.eval 0 = s ∧ ∀ i, f.eval (α i) = x i

/-- Translating every share by `a` translates the secret by `a`. -/
theorem IsShare.add_const (hk : 1 ≤ k) {s : F} {x : ι → F} (h : IsShare α k s x) (a : F) :
    IsShare α k (s + a) (x + fun _ ↦ a) := by
  obtain ⟨f, hf, hf0, hfx⟩ := h
  refine ⟨f + C a, Submodule.add_mem _ hf (mem_degreeLT.mpr ?_), by simp [hf0], fun i ↦ ?_⟩
  · exact (degree_C_le).trans_lt (by exact_mod_cast hk)
  · simp [hfx i]

variable {B : Type}

/-- The words `x b` are share vectors of the secrets `s b`, for every block `b`. -/
def IsShareVec (α : ι → F) (k : ℕ) (s : B → F) (x : B → ι → F) : Prop :=
  ∀ b, IsShare α k (s b) (x b)

/-- Shares of linear combinations: applying a linear map `L` to the secrets and, site by site,
to the shares of all blocks gives share vectors of the new secrets. -/
theorem IsShareVec.map [Finite B] (L : (B → F) →ₗ[F] (B → F)) {s : B → F} {x : B → ι → F}
    (h : IsShareVec α k s x) :
    IsShareVec α k (L s) fun b i ↦ L (fun b' ↦ x b' i) b := by
  classical
  have := Fintype.ofFinite B
  choose f hf hf0 hfx using h
  intro b
  refine ⟨∑ b', LinearMap.toMatrix' L b b' • f b',
    Submodule.sum_mem _ fun b' _ ↦ Submodule.smul_mem _ _ (hf b'), ?_, fun i ↦ ?_⟩
  · rw [← LinearMap.toMatrix'_mulVec L s, mulVec, dotProduct, eval_finsetSum]
    simp only [eval_smul, hf0, smul_eq_mul]
  · change eval (α i) _ = L (fun b' ↦ x b' i) b
    rw [← LinearMap.toMatrix'_mulVec L (fun b' ↦ x b' i), mulVec, dotProduct, eval_finsetSum]
    simp only [eval_smul, hfx, smul_eq_mul]

/-- The **transversal** application of the linear map `L`: at every site `i`, `L` acts on the
shares of the blocks at `i`. For two blocks and `L (s₀, s₁) = (s₀, s₀ + s₁)` this is the
transversal `SUM` gate, and for one block and `L s = c s` the transversal multiplication. -/
def transversal (L : (B → F) ≃ₗ[F] (B → F)) : Equiv.Perm (B → ι → F) where
  toFun x b i := L (fun b' ↦ x b' i) b
  invFun x b i := L.symm (fun b' ↦ x b' i) b
  left_inv x := by
    funext b i
    change L.symm (L fun b' ↦ x b' i) b = x b i
    rw [LinearEquiv.symm_apply_apply]
  right_inv x := by
    funext b i
    change L (L.symm fun b' ↦ x b' i) b = x b i
    rw [LinearEquiv.apply_symm_apply]

theorem isShareVec_transversal_iff [Finite B] (L : (B → F) ≃ₗ[F] (B → F)) (s : B → F)
    (x : B → ι → F) :
    IsShareVec α k (L s) (transversal L x) ↔ IsShareVec α k s x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map L.toLinearMap⟩
  have h' := h.map L.symm.toLinearMap
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] at h'
  convert h' using 1
  funext b i
  change x b i = L.symm (L fun b' ↦ x b' i) b
  rw [LinearEquiv.symm_apply_apply]

/-- The shift by `a b` of every share of the block `b`: the transversal Pauli `X` gate. -/
def shiftShares (a : B → F) : Equiv.Perm (B → ι → F) :=
  Equiv.addRight fun b _ ↦ a b

theorem isShareVec_shift_iff (hk : 1 ≤ k) (a : B → F) (s : B → F) (x : B → ι → F) :
    IsShareVec α k (Equiv.addRight a s) (shiftShares a x) ↔ IsShareVec α k s x := by
  refine ⟨fun h b ↦ ?_, fun h b ↦ (h b).add_const hk (a b)⟩
  have h' := (h b).add_const hk (-a b)
  simp only [Equiv.coe_addRight, Pi.add_apply, shiftShares, add_neg_cancel_right] at h'
  convert h' using 1
  funext i
  simp

variable [Fintype ι]

/-- A **recombination vector**: the secret is the combination `∑ i, r i * x i` of the shares,
`f 0 = ∑ i, r i * f (α i)` for every polynomial of degree less than `k` (the Lagrange
coefficients at `0`). -/
def IsRecombination (α : ι → F) (k : ℕ) (r : ι → F) : Prop :=
  ∀ f ∈ degreeLT F k, ∑ i, r i * f.eval (α i) = f.eval 0

theorem IsShare.sum_mul_eq {r : ι → F} (hr : IsRecombination α k r) {s : F} {x : ι → F}
    (h : IsShare α k s x) : ∑ i, r i * x i = s := by
  obtain ⟨f, hf, hf0, hfx⟩ := h
  rw [← hf0, ← hr f hf]
  simp [hfx]

/-- **Recombination vectors exist** when there are at least `k` distinct nodes: a polynomial of
degree less than `k` is determined by its values at the nodes, so its constant term is a
linear function of them. -/
theorem exists_isRecombination (hα : Function.Injective α) (hk : k ≤ Fintype.card ι) :
    ∃ r : ι → F, IsRecombination α k r := by
  classical
  let ev : degreeLT F k →ₗ[F] (ι → F) :=
    LinearMap.pi fun i ↦ (leval (α i)).comp (degreeLT F k).subtype
  have hker : LinearMap.ker ev = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun f hf ↦ Subtype.ext ?_
    have hf' : ∀ i, (f : F[X]).eval (α i) = 0 := fun i ↦ congrFun hf i
    by_contra hne
    refine hne (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hα hf' ?_)
    have hdeg := mem_degreeLT.mp f.property
    exact ((natDegree_lt_iff_degree_lt hne).mpr hdeg).trans_le hk
  obtain ⟨g, hg⟩ := ev.exists_leftInverse_of_injective hker
  let φ : (ι → F) →ₗ[F] F := (leval 0).comp ((degreeLT F k).subtype.comp g)
  refine ⟨fun i ↦ φ fun j ↦ if i = j then 1 else 0, fun f hf ↦ ?_⟩
  have h1 : φ (ev ⟨f, hf⟩) = f.eval 0 := by
    change (g (ev ⟨f, hf⟩) : F[X]).eval 0 = f.eval 0
    rw [← LinearMap.comp_apply, hg, LinearMap.id_apply]
  rw [← h1, LinearMap.pi_apply_eq_sum_univ φ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_mul, mul_comm]
  rfl

end Shares

/-- An additive character turns sums into products. -/
theorem addChar_sum {A κ : Type} [AddCommMonoid A] (χ : AddChar A ℂ) (s : Finset κ)
    (f : κ → A) : χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-! ### Encoded states -/

section Encoded

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι]

/-- The (unnormalized) encoded basis state `|s̄⟩` of the polynomial code with parameters
`(n, k, 1)`: the superposition of the evaluation words of all polynomials of degree less than
`k` with constant term `s` (Gottesman, eq. (8.67)). These states span the code space of the
polynomial code (`FieldStabCode.span_polyCodeword`). -/
noncomputable def shareState (α : ι → F) (k : ℕ) (s : F) : (ι → F) → ℂ :=
  LinearCode.polyCodeword α k 1 fun _ ↦ s

variable {α : ι → F} {k : ℕ}

/-- The amplitude of a word in `|s̄⟩` is `1` on the share vectors of `s`. -/
theorem shareState_apply_of_isShare (hα : Function.Injective α) (hk : k ≤ Fintype.card ι)
    {s : F} {x : ι → F} (hx : IsShare α k s x) : shareState α k s x = 1 := by
  obtain ⟨f, hf, hf0, hfx⟩ := hx
  rw [mem_degreeLT] at hf
  have hev : LinearCode.evalWord α (fun j : Fin k ↦ f.coeff j) = x := by
    rw [LinearCode.evalWord_coeff α hf]
    exact funext hfx
  rw [shareState, LinearCode.polyCodeword, Finset.sum_apply,
    Finset.sum_eq_single (fun j : Fin k ↦ f.coeff j)]
  · rw [Pi.single_apply]
    split_ifs with h
    · rfl
    · exact absurd hev.symm h
  · intro c _ hc
    rw [Pi.single_apply]
    split_ifs with hxc
    · exact absurd (LinearCode.evalWord_injective hα hk (hxc ▸ hev).symm) hc
    · rfl
  · intro hnot
    refine absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj ↦ ?_⟩) hnot
    have hj0 : (j : ℕ) = 0 := by omega
    change f.coeff j = s
    rw [hj0, coeff_zero_eq_eval_zero, hf0]

/-- The amplitude of a word in `|s̄⟩` vanishes off the share vectors of `s`. -/
theorem shareState_apply_of_not_isShare (hk : 1 ≤ k) {s : F} {x : ι → F}
    (hx : ¬ IsShare α k s x) :
    shareState α k s x = 0 := by
  rw [shareState, LinearCode.polyCodeword, Finset.sum_apply]
  refine Finset.sum_eq_zero fun c hc ↦ ?_
  rw [Pi.single_apply]
  split_ifs with hxc
  swap
  · rfl
  subst hxc
  have hc' := (Finset.mem_filter.mp hc).2
  refine absurd ⟨LinearCode.coeffPoly c, mem_degreeLT.mpr (LinearCode.degree_coeffPoly_lt c), ?_,
    fun i ↦ ?_⟩ hx
  · rw [← coeff_zero_eq_eval_zero, LinearCode.coeff_coeffPoly]
    split_ifs with h
    · exact hc' ⟨0, h⟩ Nat.zero_lt_one
    · omega
  · rw [LinearCode.evalWord_eq_eval]

variable {B : Type} [Fintype B]

variable (α) in
/-- The (unnormalized) **encoder of blocks with the thresholds `κ b`**: the column of the
logical basis vector `s` is `⨂ b, |(s b)‾⟩` with the block `b` shared with threshold `κ b`. -/
noncomputable def encoderMixed (κ : B → ℕ) : Matrix (B → ι → F) (B → F) ℂ :=
  of fun x s => ∏ b, shareState α (κ b) (s b) (x b)

/-- The (unnormalized) encoder of the blocks `B` of polynomial sharings: the column of the
logical basis vector `s` is `⨂ b, |(s b)‾⟩`. -/
noncomputable def encoder (α : ι → F) (k : ℕ) : Matrix (B → ι → F) (B → F) ℂ :=
  of fun x s ↦ ∏ b, shareState α k (s b) (x b)

theorem encoderMixed_const (k : ℕ) : encoderMixed (B := B) α (fun _ => k) = encoder α k := rfl

theorem encoderMixed_apply_of_isShare (hα : Function.Injective α) {κ : B → ℕ}
    (hκ : ∀ b, κ b ≤ Fintype.card ι) {s : B → F} {x : B → ι → F}
    (h : ∀ b, IsShare α (κ b) (s b) (x b)) : encoderMixed α κ x s = 1 :=
  Finset.prod_eq_one fun b _ => shareState_apply_of_isShare hα (hκ b) (h b)

theorem encoderMixed_apply_of_not {κ : B → ℕ} (hκ1 : ∀ b, 1 ≤ κ b) {s : B → F} {x : B → ι → F}
    (h : ¬ ∀ b, IsShare α (κ b) (s b) (x b)) : encoderMixed α κ x s = 0 := by
  obtain ⟨b, hb⟩ := not_forall.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ b) (shareState_apply_of_not_isShare (hκ1 b) hb)

theorem encoder_apply_of_isShareVec (hα : Function.Injective α) (hk : k ≤ Fintype.card ι)
    {s : B → F} {x : B → ι → F} (h : IsShareVec α k s x) : encoder α k x s = 1 :=
  encoderMixed_apply_of_isShare hα (fun _ => hk) h

theorem encoder_apply_of_not_isShareVec (hk : 1 ≤ k) {s : B → F} {x : B → ι → F}
    (h : ¬ IsShareVec α k s x) : encoder α k x s = 0 :=
  encoderMixed_apply_of_not (fun _ => hk) h

theorem encoder_apply_eq_of_iff (hα : Function.Injective α) (hk1 : 1 ≤ k)
    (hk : k ≤ Fintype.card ι) {s s' : B → F} {x x' : B → ι → F}
    (h : IsShareVec α k s x ↔ IsShareVec α k s' x') : encoder α k x s = encoder α k x' s' := by
  by_cases hs : IsShareVec α k s x
  · rw [encoder_apply_of_isShareVec hα hk hs, encoder_apply_of_isShareVec hα hk (h.mp hs)]
  · rw [encoder_apply_of_not_isShareVec hk1 hs,
      encoder_apply_of_not_isShareVec hk1 fun h' ↦ hs (h.mpr h')]

variable [DecidableEq ι] [DecidableEq B]

/-- A permutation `T` of the share configurations that maps the share vectors of `s` exactly
onto the share vectors of `σ s` acts on the encoded states as `σ` acts on the logical basis. -/
theorem permMatrix_mul_encoder (hα : Function.Injective α) (hk1 : 1 ≤ k)
    (hk : k ≤ Fintype.card ι) {σ : Equiv.Perm (B → F)} {T : Equiv.Perm (B → ι → F)}
    (h : ∀ s x, IsShareVec α k (σ s) (T x) ↔ IsShareVec α k s x) :
    Qudit.permMatrix T * encoder α k = encoder α k * Qudit.permMatrix σ := by
  ext x s
  have hl : (Qudit.permMatrix T * encoder α k : Matrix (B → ι → F) (B → F) ℂ) x s =
      encoder α k (T.symm x) s := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (T.symm x)]
    · rw [Qudit.permMatrix_apply, T.apply_symm_apply]
      simp
    · intro y _ hy
      rw [Qudit.permMatrix_apply]
      have hne : x ≠ T y := fun hxy ↦ hy (by rw [hxy, T.symm_apply_apply])
      simp [hne]
    · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
  have hr : (encoder α k * Qudit.permMatrix σ : Matrix (B → ι → F) (B → F) ℂ) x s =
      encoder α k x (σ s) := by
    simp only [Matrix.mul_apply, Qudit.permMatrix_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hl, hr]
  refine encoder_apply_eq_of_iff hα hk1 hk ?_
  rw [← h s (T.symm x), T.apply_symm_apply]

/-- **Transversal linear gates** (Crépeau-Gottesman-Smith 2002; Gottesman, Section 8.3): the
transversal application of an invertible linear map `L` (for instance `SUM`, or multiplication
by a nonzero scalar) to the shares of polynomial sharings acts on the encoded states as `L`
acts on the logical basis. -/
theorem transversal_mul_encoder (hα : Function.Injective α) (hk1 : 1 ≤ k)
    (hk : k ≤ Fintype.card ι) (L : (B → F) ≃ₗ[F] (B → F)) :
    Qudit.permMatrix (transversal L) * encoder α k =
      encoder α k * Qudit.permMatrix L.toEquiv :=
  permMatrix_mul_encoder hα hk1 hk fun s x ↦ isShareVec_transversal_iff L s x

/-- **Transversal `X` gates**: shifting every share of the block `b` by `a b` shifts the secret
of the block `b` by `a b`. -/
theorem shift_mul_encoder (hα : Function.Injective α) (hk1 : 1 ≤ k)
    (hk : k ≤ Fintype.card ι) (a : B → F) :
    Qudit.permMatrix (shiftShares (ι := ι) a) * encoder α k =
      encoder α k * Qudit.permMatrix (Equiv.addRight a) :=
  permMatrix_mul_encoder hα hk1 hk fun s x ↦ isShareVec_shift_iff hk1 a s x

/-- The logical `Z`-type gate `|s⟩ ↦ χ (∑ b, β b * s b) |s⟩` for an additive character `χ`. -/
noncomputable def logicalPhase (χ : AddChar F ℂ) (β : B → F) : Matrix (B → F) (B → F) ℂ :=
  diagonal fun s ↦ χ (∑ b, β b * s b)

/-- The transversal `Z`-type gate: the share at site `i` of the block `b` receives the
single-site phase `χ (β b * r i * x)`, `r` being a recombination vector. -/
noncomputable def transversalPhase (χ : AddChar F ℂ) (r : ι → F) (β : B → F) :
    Matrix (B → ι → F) (B → ι → F) ℂ :=
  diagonal fun x ↦ ∏ b, ∏ i, χ (β b * r i * x b i)

/-- **Transversal `Z` gates up to known coefficients**: with a recombination vector `r`, the
phase `χ (β b * r i * ·)` on every site `i` of every block `b` acts on the encoded states as the
logical phase `χ (∑ b, β b * s b)`. -/
theorem transversalPhase_mul_encoder (hα : Function.Injective α) (hk1 : 1 ≤ k)
    (hk : k ≤ Fintype.card ι) {r : ι → F} (hr : IsRecombination α k r) (χ : AddChar F ℂ)
    (β : B → F) :
    transversalPhase χ r β * encoder α k = encoder α k * logicalPhase χ β := by
  ext x s
  rw [transversalPhase, logicalPhase, diagonal_mul, mul_diagonal]
  by_cases h : IsShareVec α k s x
  · rw [encoder_apply_of_isShareVec hα hk h, one_mul, mul_one, addChar_sum]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [← addChar_sum, ← (h b).sum_mul_eq hr, Finset.mul_sum]
    simp only [mul_assoc]
  · rw [encoder_apply_of_not_isShareVec hk1 h, mul_zero, zero_mul]

/-! ### Clifford circuits evaluated transversally -/

/-- The gates of the transversally evaluated circuits on the blocks `B`: invertible linear maps
(`SUM`, multiplication), Pauli `X` shifts and Pauli `Z` phases. -/
inductive Gate (B F : Type) [Field F] where
  /-- The linear gate `|s⟩ ↦ |L s⟩`. -/
  | linear (L : (B → F) ≃ₗ[F] (B → F))
  /-- The Pauli shift `|s⟩ ↦ |s + a⟩`. -/
  | shift (a : B → F)
  /-- The Pauli phase `|s⟩ ↦ χ (∑ b, β b * s b) |s⟩`. -/
  | phase (β : B → F)

/-- The logical action of a gate. -/
noncomputable def Gate.logical (χ : AddChar F ℂ) : Gate B F → Matrix (B → F) (B → F) ℂ
  | .linear L => Qudit.permMatrix L.toEquiv
  | .shift a => Qudit.permMatrix (Equiv.addRight a)
  | .phase β => logicalPhase χ β

/-- The transversal implementation of a gate on the shares. -/
noncomputable def Gate.physical (χ : AddChar F ℂ) (r : ι → F) :
    Gate B F → Matrix (B → ι → F) (B → ι → F) ℂ
  | .linear L => Qudit.permMatrix (transversal L)
  | .shift a => Qudit.permMatrix (shiftShares a)
  | .phase β => transversalPhase χ r β

theorem Gate.physical_mul_encoder (hα : Function.Injective α) (hk1 : 1 ≤ k)
    (hk : k ≤ Fintype.card ι) {r : ι → F} (hr : IsRecombination α k r) (χ : AddChar F ℂ)
    (g : Gate B F) : g.physical χ r * encoder α k = encoder α k * g.logical χ := by
  cases g with
  | linear L => exact transversal_mul_encoder hα hk1 hk L
  | shift a => exact shift_mul_encoder hα hk1 hk a
  | phase β => exact transversalPhase_mul_encoder hα hk1 hk hr χ β

/-- **Secure multiparty evaluation of Clifford circuits on shares** (Crépeau-Gottesman-Smith
2002): evaluating a circuit of linear gates and Pauli gates transversally on polynomial
sharings preserves the sharing, the shares then encoding the output of the logical circuit.
As matrices: the transversal circuit composed with the encoder is the encoder composed with the
logical circuit. -/
theorem circuit_mul_encoder (hα : Function.Injective α) (hk1 : 1 ≤ k)
    (hk : k ≤ Fintype.card ι) {r : ι → F} (hr : IsRecombination α k r) (χ : AddChar F ℂ)
    (gs : List (Gate B F)) :
    (gs.map (Gate.physical χ r)).prod * encoder α k =
      encoder α k * (gs.map (Gate.logical χ)).prod := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [Matrix.mul_assoc, ih, ← Matrix.mul_assoc, g.physical_mul_encoder hα hk1 hk hr χ,
      Matrix.mul_assoc]

/-- The same statement for encoded states: applying the transversal circuit to the encoding of
the logical state `ψ` gives the encoding of the output state of the logical circuit. -/
theorem circuit_mulVec_encoder (hα : Function.Injective α) (hk1 : 1 ≤ k)
    (hk : k ≤ Fintype.card ι) {r : ι → F} (hr : IsRecombination α k r) (χ : AddChar F ℂ)
    (gs : List (Gate B F)) (ψ : (B → F) → ℂ) :
    (gs.map (Gate.physical χ r)).prod *ᵥ (encoder α k *ᵥ ψ) =
      encoder α k *ᵥ ((gs.map (Gate.logical χ)).prod *ᵥ ψ) := by
  rw [mulVec_mulVec, circuit_mul_encoder hα hk1 hk hr χ gs, ← mulVec_mulVec]

end Encoded

/-! ### The `SUM` gate and multiplication -/

section Examples

variable {F : Type} [Field F]

/-- The qudit `SUM` gate (generalized `CNOT`) on two registers: `(s₀, s₁) ↦ (s₀, s₀ + s₁)`. -/
def sumGate : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F) where
  toFun v := ![v 0, v 0 + v 1]
  invFun v := ![v 0, v 1 - v 0]
  map_add' v w := by
    ext i
    fin_cases i <;> simp [add_add_add_comm]
  map_smul' c v := by
    ext i
    fin_cases i <;> simp [mul_add]
  left_inv v := by
    ext i
    fin_cases i <;> simp
  right_inv v := by
    ext i
    fin_cases i <;> simp

@[simp]
theorem sumGate_apply (v : Fin 2 → F) : sumGate v = ![v 0, v 0 + v 1] :=
  rfl

/-- Multiplication of every register by the nonzero scalar `c`: `s ↦ c s`. -/
def mulGate {B : Type} (c : Fˣ) : (B → F) ≃ₗ[F] (B → F) :=
  LinearEquiv.smulOfUnit c

variable [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → F}
  {k : ℕ}

omit [Fintype F] [DecidableEq F] in
/-- A permutation matrix maps a basis vector to a basis vector. -/
theorem permMatrix_mulVec_single {X : Type} [Fintype X] [DecidableEq X] (σ : Equiv.Perm X)
    (x : X) : Qudit.permMatrix σ *ᵥ Pi.single x (1 : ℂ) = Pi.single (σ x) 1 := by
  ext y
  simp only [mulVec, dotProduct, Qudit.permMatrix_apply, Pi.single_apply, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_ite_eq']
  simp

/-- **Transversal `SUM`** (Crépeau-Gottesman-Smith 2002; Gottesman, Section 8.3): applying the
`SUM` gate at every site, from the share of the first sharing to the share of the second,
maps the encoded state `|s₀‾⟩ |s₁‾⟩` to `|s₀‾⟩ |(s₀ + s₁)‾⟩`. -/
theorem transversal_sumGate_mulVec (hα : Function.Injective α) (hk1 : 1 ≤ k)
    (hk : k ≤ Fintype.card ι) (s : Fin 2 → F) :
    Qudit.permMatrix (transversal (ι := ι) sumGate) *ᵥ (encoder α k *ᵥ Pi.single s 1) =
      encoder α k *ᵥ Pi.single ![s 0, s 0 + s 1] 1 := by
  rw [mulVec_mulVec, transversal_mul_encoder hα hk1 hk, ← mulVec_mulVec,
    permMatrix_mulVec_single]
  rfl

/-- **Transversal multiplication**: multiplying every share of every block by the nonzero
scalar `c` maps the encoded state `⨂ b, |(s b)‾⟩` to `⨂ b, |(c s b)‾⟩`. -/
theorem transversal_mulGate_mulVec {B : Type} [Fintype B] [DecidableEq B]
    (hα : Function.Injective α) (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) (c : Fˣ) (s : B → F) :
    Qudit.permMatrix (transversal (ι := ι) (mulGate c)) *ᵥ (encoder α k *ᵥ Pi.single s 1) =
      encoder α k *ᵥ Pi.single ((c : F) • s) 1 := by
  rw [mulVec_mulVec, transversal_mul_encoder hα hk1 hk, ← mulVec_mulVec,
    permMatrix_mulVec_single]
  rfl

end Examples

end PolynomialSharing
