/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.GeneralCode.Gadgets
import FTQCLean.FT.Location.FaultExpansion

/-!
# Multi-block gadgets for an arbitrary code: eqs. (10.12), (10.14) and Proposition 11.1

A gate gadget may act on several blocks of a code. Gottesman states the GPP and the GCP for
two-qubit gate gadgets with separate filters and separate ideal decoders on the two blocks
(eqs. (10.12) and (10.14)), and proves in Proposition 11.1 that every transversal gate gadget on
`m` blocks satisfies them. This file states both properties in Hilbert space for an arbitrary code
on any set `B` of blocks, specializes them to the two-block equations, and proves
Proposition 11.1 for `m` blocks.

The state space of the blocks `B` of a code on the register `X` is `B → ∀ i, X i`. The filter on
the blocks is the product `⨂ a, Π_{r a}` of the filters of the blocks (`blockFilterProj`); its
range is spanned by the products of filtered states (`blockFilterSpace`), equivalently by the
corrupted codewords `E Ψ` with `Ψ` a (possibly entangled) codeword of all blocks and `E` an error
on at most `r a` sites of each block `a` (`blockFilterSpace_eq_errorRange`, eq. (11.1)). The ideal
decoder of the blocks is the product of the ideal decoders (`IdealDecoder.blockDec`).

A transversal operator (Definition 11.1) is `⨂ i, V i` with `V i` acting on the `i`-th sites of
all blocks (`transversalOp`). The proof of Proposition 11.1 follows the book: a product error is
a transversal operator (`piKron_piKron_eq_transversalOp`), the faulty gadget after a product
error is the ideal gadget followed by a transversal operator that is the identity off the fault
path and the supports of the input errors (eqs. (11.2)–(11.3),
`transversalOp_mul_piKron_piKron`), and such an operator is an error on at most
`∑ a, r a + s` sites of every block (`transversalOp_mem_blockErrors`). The GCP then follows from
`decodeCorrectWith_of_forall` (eqs. (11.4)–(11.7)).

## Main definitions

* `QCode.blockVec`, `QCode.tensorCode`: product states and codewords of all blocks.
* `QCode.blockErrors X r`: errors on at most `r a` sites of each block `a`.
* `QCode.blockFilterSpace`, `QCode.blockFilterProj`: the filters on the blocks.
* `QCode.MapsBlockFilter`: propagation through the filters on the blocks.
* `QCode.IdealDecoder.blockDec`, `QCode.IdealDecoder.BlockDecodeCorrect`.
* `QCode.IdealDecoder.IsFTBlockGate`: GPP and GCP of a gate gadget on the blocks.
* `QCode.IsGPP₂`, `QCode.IdealDecoder.IsGCP₂`: eqs. (10.12) and (10.14) as projector equations.
* `QCode.transversalOp`: Definition 11.1.

## Main statements

* `QCode.blockFilterProj_mulVec_eq_self_iff`, `QCode.blockFilterSpace_eq_errorRange`,
  `QCode.mapsBlockFilter_iff_blockFilterProj`.
* `QCode.IdealDecoder.blockDec_isTP`, `QCode.IdealDecoder.blockDec_exists_scalar`.
* `QCode.IdealDecoder.isFTBlockGate_fin_two_iff`: the multi-block properties for two blocks are
  eqs. (10.12) and (10.14).
* `QCode.IdealDecoder.isFTBlockGate_encode`: the ideal logical gate on the blocks.
* `QCode.transversal_mapsBlockFilter`: Proposition 11.1, GPP for `m` blocks, in the stronger form
  without the bound `t` (the remark after the proof).
* `QCode.IdealDecoder.transversal_blockDecodeCorrect`: Proposition 11.1, GCP for `m` blocks.
* `QCode.IdealDecoder.transversal_isFTBlockGate`: **Proposition 11.1 for `m` blocks**, for a
  transversal gadget of a given logical gate; `transversal_isFTBlockGate_of_preserves`: the
  statement of the book, for a transversal unitary mapping codewords to codewords
  (`mul_blockEnc_eq_of_preserves` gives its logical gate).
* `QCode.IdealDecoder.transversal_span_isFTBlockGate`: the same for every operator in the span of
  the faulty realizations on a fault path (correlated faults, Theorem 10.1).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definitions 10.10 and 10.11 (eqs. (10.12), (10.14)), Definition 11.1, Proposition 11.1
(eqs. (11.1)–(11.7)).
-/

open Matrix

/-! ### Product operators and product states as multilinear maps -/

section Multilinear

variable {ι : Type*} [Fintype ι] {X Y : ι → Type*}

/-- The product operator `⨂ i, K i` as a multilinear function of the factors. -/
def Matrix.piKronML (X Y : ι → Type*) :
    MultilinearMap (RingHom.id ℂ) (fun i => Matrix (X i) (Y i) ℂ)
      (Matrix (∀ i, X i) (∀ i, Y i) ℂ) where
  toFun K := Matrix.piKronecker K
  map_update_add' K i M N := Matrix.piKronecker_update_add K i M N
  map_update_smul' K i c M := Matrix.piKronecker_update_smul_eq_smul K i c M

@[simp]
theorem Matrix.piKronML_apply (K : ∀ i, Matrix (X i) (Y i) ℂ) :
    Matrix.piKronML X Y K = Matrix.piKronecker K :=
  rfl

end Multilinear

namespace QCode

section Blocks

variable {B : Type*} [Fintype B]

/-- The product state `⨂ a, ψ a` of states of the blocks `a`. -/
def blockVec {Y : Type*} (ψ : B → Y → ℂ) : (B → Y) → ℂ :=
  fun σ => ∏ a, ψ a (σ a)

theorem blockVec_apply {Y : Type*} (ψ : B → Y → ℂ) (σ : B → Y) :
    blockVec ψ σ = ∏ a, ψ a (σ a) :=
  rfl

/-- The product state as a multilinear function of the states of the blocks. -/
def blockVecML (B Y : Type*) [Fintype B] :
    MultilinearMap (RingHom.id ℂ) (fun _ : B => Y → ℂ) ((B → Y) → ℂ) :=
  MultilinearMap.pi fun σ : B → Y =>
    (MultilinearMap.mkPiAlgebra ℂ B ℂ).compLinearMap fun a => LinearMap.proj (σ a)

@[simp]
theorem blockVecML_apply {Y : Type*} (ψ : B → Y → ℂ) : blockVecML B Y ψ = blockVec ψ := by
  funext σ
  simp [blockVecML, blockVec]

/-- A product operator acts on a product state factor by factor. -/
theorem piKron_mulVec_blockVec [DecidableEq B] {Y Z : Type*} [Fintype Z] (K : B → Matrix Y Z ℂ)
    (ψ : B → Z → ℂ) :
    Matrix.piKronecker K *ᵥ blockVec ψ = blockVec fun a => K a *ᵥ ψ a := by
  funext σ
  simp only [Matrix.mulVec, dotProduct, blockVec]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.prod_mul_distrib, Matrix.piKronecker_apply]

/-- The product of basis states is the basis state of the product configuration. -/
theorem blockVec_single {Y : Type*} [DecidableEq Y] (τ : B → Y) :
    blockVec (fun a => (Pi.single (τ a) 1 : Y → ℂ)) = Pi.single τ 1 := by
  funext σ
  simp only [blockVec, Pi.single_apply]
  by_cases h : σ = τ
  · subst h
    simp
  · obtain ⟨a, ha⟩ := Function.ne_iff.mp h
    simp only [h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])

/-- Every state of the blocks is a combination of products of basis states. -/
theorem eq_sum_blockVec [DecidableEq B] {Y : Type*} [Fintype Y] [DecidableEq Y] (v : (B → Y) → ℂ) :
    v = ∑ τ, v τ • blockVec (fun a => (Pi.single (τ a) 1 : Y → ℂ)) := by
  simp only [blockVec_single]
  funext σ
  simp [Finset.sum_apply, Pi.single_apply]

/-- A product operator whose factors are scalar multiples of the identity is the product of the
scalars times the identity. -/
theorem piKronecker_smul_one {Y : Type*} [DecidableEq Y] (c : B → ℂ) :
    Matrix.piKronecker (fun a => c a • (1 : Matrix Y Y ℂ)) = (∏ a, c a) • 1 := by
  ext σ τ
  simp only [Matrix.piKronecker_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  by_cases h : σ = τ
  · subst h
    simp
  · obtain ⟨a, ha⟩ := Function.ne_iff.mp h
    simp only [h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])

end Blocks

/-! ### Codewords and filters on several blocks -/

section BlockFilter

variable {B : Type} [Fintype B] [DecidableEq B] {ι : Type} [Fintype ι] [DecidableEq ι]
  {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- The errors acting on each block of `B` separately, on at most `r a` sites of the block `a`:
the span of the product operators `⨂ a, E a` with `E a` an error on at most `r a` sites. These are
the errors `E_j` of eq. (11.1) (`wt E_j|_{block a} ≤ r_a`). -/
def blockErrors (X : ι → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (r : B → ℕ) :
    Submodule ℂ (Matrix (B → ∀ i, X i) (B → ∀ i, X i) ℂ) :=
  Submodule.span ℂ
    {M | ∃ E : B → Matrix (∀ i, X i) (∀ i, X i) ℂ, (∀ a, E a ∈ ManyBody.weightAtMostOperators X (r
        a)) ∧
      M = Matrix.piKronecker E}

omit [DecidableEq B] in
theorem piKron_mem_blockErrors {r : B → ℕ} {E : B → Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hE : ∀ a, E a ∈ ManyBody.weightAtMostOperators X (r a)) : Matrix.piKronecker E ∈ blockErrors X
        r :=
  Submodule.subset_span ⟨E, hE, rfl⟩

omit [DecidableEq B] in
theorem blockErrors_mono {r r' : B → ℕ} (h : ∀ a, r a ≤ r' a) :
    blockErrors (B := B) X r ≤ blockErrors X r' :=
  Submodule.span_mono fun _ ⟨E, hE, hM⟩ => ⟨E, fun a => ManyBody.weightAtMostOperators_mono (h a)
      (hE a), hM⟩

/-- The codewords of `C` on the blocks `B`: the span of the products of codewords, a possibly
entangled state of valid codewords on all blocks (the states `|ψ_j⟩` of eq. (11.1)). -/
def tensorCode (C : QCode (∀ i, X i)) (B : Type) [Fintype B] : QCode (B → ∀ i, X i) :=
  Submodule.span ℂ {Ψ | ∃ ψ : B → (∀ i, X i) → ℂ, (∀ a, ψ a ∈ C) ∧ Ψ = blockVec ψ}

/-- **The filters on several blocks** (the left-hand sides of eqs. (10.12) and (10.14)): the
range of the product `⨂ a, Π_{r a}` of the `r a`-filters on the blocks `a`, spanned by the
products of states each passing the filter of its block. -/
def blockFilterSpace (C : QCode (∀ i, X i)) (r : B → ℕ) : QCode (B → ∀ i, X i) :=
  Submodule.span ℂ {Ψ | ∃ φ : B → (∀ i, X i) → ℂ, (∀ a, φ a ∈ filterSpace C (r a)) ∧
    Ψ = blockVec φ}

/-- The product `⨂ a, Π_{r a}` of the filters on the blocks. -/
noncomputable def blockFilterProj (C : QCode (∀ i, X i)) (r : B → ℕ) :
    Matrix (B → ∀ i, X i) (B → ∀ i, X i) ℂ :=
  Matrix.piKronecker fun a => filterProj C (r a)

variable {C : QCode (∀ i, X i)} {r r' : B → ℕ}

omit [DecidableEq B] in
theorem blockVec_mem_blockFilterSpace {φ : B → (∀ i, X i) → ℂ}
    (hφ : ∀ a, φ a ∈ filterSpace C (r a)) : blockVec φ ∈ blockFilterSpace C r :=
  Submodule.subset_span ⟨φ, hφ, rfl⟩

theorem blockFilterProj_mulVec_mem (v : (B → ∀ i, X i) → ℂ) :
    blockFilterProj C r *ᵥ v ∈ blockFilterSpace C r := by
  rw [eq_sum_blockVec v, Matrix.mulVec_sum]
  refine Submodule.sum_mem _ fun τ _ => ?_
  rw [Matrix.mulVec_smul, blockFilterProj, piKron_mulVec_blockVec]
  exact Submodule.smul_mem _ _ (blockVec_mem_blockFilterSpace fun a => filterProj_mulVec_mem C _ _)

theorem blockFilterProj_mulVec_of_mem {Ψ : (B → ∀ i, X i) → ℂ}
    (hΨ : Ψ ∈ blockFilterSpace C r) :
    blockFilterProj C r *ᵥ Ψ = Ψ := by
  induction hΨ using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨φ, hφ, rfl⟩ := hφ
    rw [blockFilterProj, piKron_mulVec_blockVec]
    exact congrArg blockVec (funext fun a => filterProj_mulVec_eq_self_iff.mpr (hφ a))
  | zero => simp
  | add v w _ _ hv hw => rw [Matrix.mulVec_add, hv, hw]
  | smul c v _ hv => rw [Matrix.mulVec_smul, hv]

/-- **The filters on several blocks pass exactly their range:** a state is unchanged by
`⨂ a, Π_{r a}` exactly when it lies in `blockFilterSpace C r`. -/
theorem blockFilterProj_mulVec_eq_self_iff {Ψ : (B → ∀ i, X i) → ℂ} :
    blockFilterProj C r *ᵥ Ψ = Ψ ↔ Ψ ∈ blockFilterSpace C r :=
  ⟨fun h => h ▸ blockFilterProj_mulVec_mem Ψ, blockFilterProj_mulVec_of_mem⟩

theorem blockFilterProj_mul_self :
    blockFilterProj C r * blockFilterProj C r = blockFilterProj C r := by
  rw [blockFilterProj, Matrix.piKronecker_mul]
  simp only [filterProj_mul_self]

omit [DecidableEq B] in
theorem blockFilterProj_isHermitian : (blockFilterProj C r).IsHermitian := by
  rw [Matrix.IsHermitian, blockFilterProj, Matrix.conjTranspose_piKronecker]
  simp only [(filterProj_isHermitian C _).eq]

omit [DecidableEq B] in
theorem blockFilterSpace_mono (h : ∀ a, r a ≤ r' a) :
    blockFilterSpace C r ≤ blockFilterSpace C r' :=
  Submodule.span_mono fun _ ⟨φ, hφ, hΨ⟩ => ⟨φ, fun a => filterSpace_mono C (h a) (hφ a), hΨ⟩

/-- The product encoder of the blocks. -/
def blockEnc {L : Type} [Fintype L] [DecidableEq L] (U : Encoder C L) (B : Type) [Fintype B] :
    Matrix (B → ∀ i, X i) (B → L) ℂ :=
  Matrix.piKronecker fun _ : B => U.toMatrix

variable {L : Type} [Fintype L] [DecidableEq L]

omit [∀ i, DecidableEq (X i)] in
theorem blockEnc_isometry (U : Encoder C L) : (blockEnc U B)ᴴ * blockEnc U B = 1 := by
  rw [blockEnc, Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul]
  simp only [U.isometry, Matrix.piKronecker_one]

omit [∀ i, DecidableEq (X i)] in
theorem blockEnc_mulVec_mem_tensorCode (U : Encoder C L) (x : (B → L) → ℂ) :
    blockEnc U B *ᵥ x ∈ tensorCode C B := by
  rw [eq_sum_blockVec x, Matrix.mulVec_sum]
  refine Submodule.sum_mem _ fun τ _ => ?_
  rw [Matrix.mulVec_smul, blockEnc, piKron_mulVec_blockVec]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun a => U.mulVec_mem _, rfl⟩)

omit [∀ i, DecidableEq (X i)] in
/-- With an encoder of `C`, the codewords on the blocks are the range of the product encoder. -/
theorem tensorCode_eq_range (U : Encoder C L) :
    tensorCode C B = LinearMap.range (blockEnc U B).mulVecLin := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨ψ, hψ, rfl⟩
    choose x hx using fun a => U.exists_eq_mulVec (hψ a)
    refine ⟨blockVec x, ?_⟩
    rw [Matrix.mulVecLin_apply, blockEnc, piKron_mulVec_blockVec]
    exact congrArg blockVec (funext hx)
  · rintro _ ⟨x, rfl⟩
    exact blockEnc_mulVec_mem_tensorCode U x

/-- **The filters on several blocks pass the corrupted codewords** (eq. (11.1)): with an
encoder, the range of `⨂ a, Π_{r a}` is spanned by the states `E (⨂ U) x` with `E` an error on at
most `r a` sites of every block `a`. -/
theorem blockFilterSpace_eq_errorRange (U : Encoder C L) :
    blockFilterSpace C r = errorRange (blockEnc U B) (blockErrors X r) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨φ, hφ, rfl⟩
    rw [← blockVecML_apply]
    refine (blockVecML B _).mem_of_forall_mem_span _
      (fun a => {ψ | ∃ E ∈ ManyBody.weightAtMostOperators X (r a), ∃ x : L → ℂ, ψ = E *ᵥ
          (U.toMatrix *ᵥ x)})
      (fun g hg => ?_) φ fun a => ?_
    · choose E hE x hx using hg
      rw [blockVecML_apply, show g = fun a => E a *ᵥ (U.toMatrix *ᵥ x a) from funext hx,
        ← piKron_mulVec_blockVec, ← piKron_mulVec_blockVec (fun _ => U.toMatrix)]
      exact mulVec_mem_errorRange (piKron_mem_blockErrors hE) _
    · have h := hφ a
      rwa [filterSpace_eq_errorRange U] at h
  · rintro _ ⟨E, hE, x, rfl⟩
    induction hE using Submodule.span_induction with
    | mem M hM =>
      obtain ⟨E, hE, rfl⟩ := hM
      rw [eq_sum_blockVec x, Matrix.mulVec_sum, Matrix.mulVec_sum]
      refine Submodule.sum_mem _ fun τ _ => ?_
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, blockEnc, piKron_mulVec_blockVec,
        piKron_mulVec_blockVec]
      exact Submodule.smul_mem _ _ (blockVec_mem_blockFilterSpace fun a =>
        mulVec_mem_filterSpace (hE a) (U.mulVec_mem _))
    | zero => simp
    | add M N _ _ hM hN =>
      rw [Matrix.add_mulVec]
      exact add_mem hM hN
    | smul c M _ hM =>
      rw [Matrix.smul_mulVec]
      exact Submodule.smul_mem _ c hM

omit [DecidableEq B] in
/-- Every codeword on the blocks passes the filters on the blocks. -/
theorem tensorCode_le_blockFilterSpace : tensorCode C B ≤ blockFilterSpace C r :=
  Submodule.span_le.mpr fun _ ⟨_, hψ, hΨ⟩ =>
    hΨ ▸ blockVec_mem_blockFilterSpace fun a => le_filterSpace C (r a) (hψ a)

/-- The operator `op` on the blocks maps the `r`-filtered states (filter `r a` on the block `a`)
into the `r'`-filtered states (the error propagation part of eq. (10.12)). -/
def MapsBlockFilter (C : QCode (∀ i, X i)) (r r' : B → ℕ)
    (op : Matrix (B → ∀ i, X i) (B → ∀ i, X i) ℂ) : Prop :=
  ∀ Ψ ∈ blockFilterSpace C r, op *ᵥ Ψ ∈ blockFilterSpace C r'

/-- **Eq. (10.12) as a projector identity:** `op` maps the `r`-filtered states into the
`r'`-filtered states exactly when `(⨂ Π_{r'}) op (⨂ Π_r) = op (⨂ Π_r)`. -/
theorem mapsBlockFilter_iff_blockFilterProj
    {op : Matrix (B → ∀ i, X i) (B → ∀ i, X i) ℂ} :
    MapsBlockFilter C r r' op ↔
      blockFilterProj C r' * op * blockFilterProj C r = op * blockFilterProj C r := by
  constructor
  · intro h
    refine PauliFrame.matrix_eq_of_forall_mulVec fun φ => ?_
    simp only [← Matrix.mulVec_mulVec]
    exact blockFilterProj_mulVec_of_mem (h _ (blockFilterProj_mulVec_mem φ))
  · intro h Ψ hΨ
    have h1 : op *ᵥ Ψ = (blockFilterProj C r' * op * blockFilterProj C r) *ᵥ Ψ := by
      rw [h, ← Matrix.mulVec_mulVec, blockFilterProj_mulVec_of_mem hΨ]
    rw [h1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact blockFilterProj_mulVec_mem _

theorem MapsBlockFilter.mono {op : Matrix (B → ∀ i, X i) (B → ∀ i, X i) ℂ} {q q' : B → ℕ}
    (h : MapsBlockFilter C r r' op) (hq : ∀ a, q a ≤ r a) (hq' : ∀ a, r' a ≤ q' a) :
    MapsBlockFilter C q q' op :=
  fun Ψ hΨ => blockFilterSpace_mono hq' (h Ψ (blockFilterSpace_mono hq hΨ))

/-- The operators mapping the `r`-filtered states into the `r'`-filtered states, a subspace. -/
def mapsBlockFilterSpace (C : QCode (∀ i, X i)) (r r' : B → ℕ) :
    Submodule ℂ (Matrix (B → ∀ i, X i) (B → ∀ i, X i) ℂ) where
  carrier := {op | MapsBlockFilter C r r' op}
  add_mem' ha hb ψ hψ := by
    rw [Matrix.add_mulVec]
    exact add_mem (ha ψ hψ) (hb ψ hψ)
  zero_mem' ψ _ := by
    rw [Matrix.zero_mulVec]
    exact zero_mem _
  smul_mem' c a ha ψ hψ := by
    rw [Matrix.smul_mulVec]
    exact Submodule.smul_mem _ c (ha ψ hψ)

end BlockFilter

/-! ### The ideal decoder on several blocks and the multi-block gate properties -/

section BlockDecoder

variable {B : Type} [Fintype B] [DecidableEq B] {ι : Type} [Fintype ι] [DecidableEq ι]
  {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

namespace IdealDecoder

variable {C : QCode (∀ i, X i)} {t : ℕ} {L : Type} [Fintype L] [DecidableEq L]
  (D : IdealDecoder C t L)

/-- The ideal decoder applied to each block of `B` (the decoders on the right of eq. (10.14)):
its Kraus operators are the products `⨂ a, dec (k a)`. -/
def blockDec (B : Type) [Fintype B] [DecidableEq B] : KrausFamily (B → ∀ i, X i) (B → L) :=
  ⟨B → D.dec.Index, fun k => Matrix.piKronecker fun a => D.dec.op (k a)⟩

theorem blockDec_op (k : B → D.dec.Index) :
    (D.blockDec B).op k = Matrix.piKronecker fun a => D.dec.op (k a) :=
  rfl

/-- The ideal decoder on the blocks is a quantum channel. -/
theorem blockDec_isTP : (D.blockDec B).IsTP := by
  change ∑ k : B → D.dec.Index, (Matrix.piKronecker fun a => D.dec.op (k a))ᴴ *
    Matrix.piKronecker (fun a => D.dec.op (k a)) = 1
  simp only [Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul]
  rw [Matrix.sum_piKronecker (fun (_ : B) j => (D.dec.op j)ᴴ * D.dec.op j)]
  have h : ∑ j, (D.dec.op j)ᴴ * D.dec.op j = 1 := D.isTP
  simp only [h, Matrix.piKronecker_one]

/-- The ideal decoder on the blocks corrects every error on at most `t` sites of each block. -/
theorem blockDec_exists_scalar {r : B → ℕ} (hr : ∀ a, r a ≤ t)
    {E : Matrix (B → ∀ i, X i) (B → ∀ i, X i) ℂ} (hE : E ∈ blockErrors X r)
    (k : (D.blockDec B).Index) :
    ∃ c : ℂ, (D.blockDec B).op k * E * blockEnc D.enc B = c • 1 := by
  induction hE using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨E, hE, rfl⟩ := hM
    choose c hc using fun a => D.exists_scalar_of_le (hr a) (hE a) (k a)
    refine ⟨∏ a, c a, ?_⟩
    change Matrix.piKronecker (fun a => D.dec.op (k a)) * Matrix.piKronecker E * blockEnc D.enc B =
        _
    rw [blockEnc, Matrix.piKronecker_mul, Matrix.piKronecker_mul]
    simp only [hc]
    exact piKronecker_smul_one c
  | zero => exact ⟨0, by simp⟩
  | add E F _ _ hE hF =>
    obtain ⟨a, ha⟩ := hE
    obtain ⟨b, hb⟩ := hF
    exact ⟨a + b, by rw [Matrix.mul_add, Matrix.add_mul, ha, hb, add_smul]⟩
  | smul c E _ hE =>
    obtain ⟨a, ha⟩ := hE
    exact ⟨c * a, by rw [Matrix.mul_smul, Matrix.smul_mul, ha, smul_smul]⟩

/-- **Ideal-decoder correctness on several blocks** (the picture (10.14)): after the ideal
decoders on all blocks, `op` acts on the states passing the filter `r a` on every block `a` as
the logical operator `U` on the blocks after the ideal decoders. -/
def BlockDecodeCorrect (r : B → ℕ) (U : Matrix (B → L) (B → L) ℂ)
    (op : Matrix (B → ∀ i, X i) (B → ∀ i, X i) ℂ) : Prop :=
  DecodeCorrectWith (D.blockDec B) (blockFilterProj C r) (D.blockDec B) U op

/-- **Definitions 10.10 and 10.11 for a gate gadget on the blocks `B`** (eqs. (10.12) and
(10.14) for two blocks, and the form used in Proposition 11.1 for `m` blocks). The operator `op`
is a Kraus branch of the gadget with `s` faults implementing the logical gate `U` on the blocks.
Whenever the input errors `r a` on the blocks and the faults satisfy `∑ a, r a + s ≤ t`:
* **GPP**: every output block passes the filter `∑ a, r a + s`;
* **GCP**: after the ideal decoders on all blocks, `op` acts as `U`. -/
structure IsFTBlockGate (U : Matrix (B → L) (B → L) ℂ)
    (op : Matrix (B → ∀ i, X i) (B → ∀ i, X i) ℂ) (s : ℕ) : Prop where
  /-- FT Gate Error Propagation Property on the blocks. -/
  gpp : ∀ r : B → ℕ, ∑ a, r a + s ≤ t → MapsBlockFilter C r (fun _ => ∑ a, r a + s) op
  /-- FT Gate Correctness Property on the blocks. -/
  gcp : ∀ r : B → ℕ, ∑ a, r a + s ≤ t → D.BlockDecodeCorrect r U op

/-- The gate branches on the blocks with `s` faults satisfying GPP and GCP, a subspace
(Theorem 10.1). -/
noncomputable def ftBlockGateSpace (B : Type) [Fintype B] [DecidableEq B]
    (U : Matrix (B → L) (B → L) ℂ) (s : ℕ) :
    Submodule ℂ (Matrix (B → ∀ i, X i) (B → ∀ i, X i) ℂ) :=
  ⨅ (r : B → ℕ) (_ : ∑ a, r a + s ≤ t),
    mapsBlockFilterSpace C r (fun _ => ∑ a, r a + s) ⊓
      decodeCorrectSpace (D.blockDec B) (blockFilterProj C r) (D.blockDec B) U

theorem mem_ftBlockGateSpace {U : Matrix (B → L) (B → L) ℂ} {s : ℕ}
    {op : Matrix (B → ∀ i, X i) (B → ∀ i, X i) ℂ} :
    op ∈ D.ftBlockGateSpace B U s ↔ D.IsFTBlockGate U op s := by
  simp only [ftBlockGateSpace, Submodule.mem_iInf, Submodule.mem_inf]
  exact ⟨fun h => ⟨fun r hr => (h r hr).1, fun r hr => (h r hr).2⟩,
    fun h r hr => ⟨h.gpp r hr, h.gcp r hr⟩⟩

/-- Ideal-decoder correctness on the blocks from the corrupted codewords
(`decodeCorrectWith_of_forall` for the decoders on the blocks). -/
theorem blockDecodeCorrect_of_forall [Nonempty L] {r : B → ℕ} (hr : ∀ a, r a ≤ t)
    {U : Matrix (B → L) (B → L) ℂ} {op : Matrix (B → ∀ i, X i) (B → ∀ i, X i) ℂ}
    (h : ∀ E ∈ blockErrors X r, ∀ k,
      ∃ a : ℂ, (D.blockDec B).op k * op * E * blockEnc D.enc B = a • U) :
    D.BlockDecodeCorrect r U op :=
  decodeCorrectWith_of_forall (D.blockDec_isTP (B := B))
    (fun _ hE k => D.blockDec_exists_scalar hr hE k)
    (fun v => by
      rw [← blockFilterSpace_eq_errorRange D.enc]
      exact blockFilterProj_mulVec_mem v) h

/-- **The ideal logical gate on the blocks is fault tolerant:** for every logical operator `U`
on the blocks, `(⨂ enc) U (⨂ enc)ᴴ` satisfies the multi-block GPP and GCP with no faults. -/
theorem isFTBlockGate_encode [Nonempty L] (U : Matrix (B → L) (B → L) ℂ) :
    D.IsFTBlockGate U (blockEnc D.enc B * U * (blockEnc D.enc B)ᴴ) 0 := by
  refine ⟨fun r _ Ψ _ => ?_, fun r hr => D.blockDecodeCorrect_of_forall
    (fun a => le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
      (by omega)) fun E hE k => ?_⟩
  · simp only [← Matrix.mulVec_mulVec]
    exact tensorCode_le_blockFilterSpace (blockEnc_mulVec_mem_tensorCode D.enc _)
  · have hr' : ∀ a, r a ≤ t := fun a =>
      le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)) (by omega)
    have h1 : ∀ j, ∃ a : ℂ, (D.blockDec B).op j * blockEnc D.enc B = a • 1 := fun j => by
      simpa using D.blockDec_exists_scalar (B := B) (r := fun _ => 0) (fun _ => Nat.zero_le _)
        (piKron_mem_blockErrors fun _ => ManyBody.one_mem_weightAtMostOperators 0) j
    obtain ⟨c, hc⟩ := exists_conjTranspose_mul_mul_eq_smul_one (D.blockDec_isTP (B := B)) h1
      (D.blockDec_exists_scalar hr' hE)
    obtain ⟨a, ha⟩ := h1 k
    refine ⟨a * c, ?_⟩
    calc (D.blockDec B).op k * (blockEnc D.enc B * U * (blockEnc D.enc B)ᴴ) * E * blockEnc D.enc B
        = ((D.blockDec B).op k * blockEnc D.enc B) * U *
            ((blockEnc D.enc B)ᴴ * E * blockEnc D.enc B) := by simp only [Matrix.mul_assoc]
      _ = (a * c) • U := by
          rw [ha, hc, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
            mul_comm]

end IdealDecoder

end BlockDecoder

/-! ### Two blocks: eqs. (10.12) and (10.14) -/

section TwoBlock

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

/-- A product operator on two blocks is the Kronecker product of its two factors. -/
theorem piKron_fin_two {Y Z : Type*} (K : Fin 2 → Matrix Y Z ℂ) :
    Matrix.piKronecker K = Matrix.piKronecker ![K 0, K 1] := by
  congr 1
  funext a
  fin_cases a <;> rfl

/-- **Eq. (10.12): the GPP of a two-block gate gadget** (Gottesman, p. 168). Whenever
`r₁ + r₂ + s ≤ t`, after the filters `r₁` and `r₂` on the two input blocks, both output blocks
pass the filter `r₁ + r₂ + s`:
`(Π_{r₁+r₂+s} ⊗ Π_{r₁+r₂+s}) G (Π_{r₁} ⊗ Π_{r₂}) = G (Π_{r₁} ⊗ Π_{r₂})`. -/
def IsGPP₂ (C : QCode (∀ i, X i)) (t : ℕ) (op : Matrix (Fin 2 → ∀ i, X i) (Fin 2 → ∀ i, X i) ℂ)
    (s : ℕ) : Prop :=
  ∀ r₁ r₂ : ℕ, r₁ + r₂ + s ≤ t →
    Matrix.piKronecker ![filterProj C (r₁ + r₂ + s), filterProj C (r₁ + r₂ + s)] * op *
        Matrix.piKronecker ![filterProj C r₁, filterProj C r₂] =
      op * Matrix.piKronecker ![filterProj C r₁, filterProj C r₂]

namespace IdealDecoder

variable {C : QCode (∀ i, X i)} {t : ℕ} {L : Type} [Fintype L] [DecidableEq L]
  (D : IdealDecoder C t L)

/-- **Eq. (10.14): the GCP of a two-block gate gadget implementing the two-qubit logical gate
`U`** (Gottesman, p. 168). Whenever `r₁ + r₂ + s ≤ t`, after the ideal decoders on both blocks,
the gadget acts on the states passing the filters `r₁`, `r₂` as `U` after the ideal decoders:
every pair `k` of Kraus branches of the two decoders gives a combination of the pairs `j` of
branches followed by `U`. -/
def IsGCP₂ (U : Matrix (Fin 2 → L) (Fin 2 → L) ℂ)
    (op : Matrix (Fin 2 → ∀ i, X i) (Fin 2 → ∀ i, X i) ℂ) (s : ℕ) : Prop :=
  ∀ r₁ r₂ : ℕ, r₁ + r₂ + s ≤ t →
    ∃ A : Matrix (Fin 2 → D.dec.Index) (Fin 2 → D.dec.Index) ℂ, ∀ k : Fin 2 → D.dec.Index,
      Matrix.piKronecker ![D.dec.op (k 0), D.dec.op (k 1)] * op *
          Matrix.piKronecker ![filterProj C r₁, filterProj C r₂] =
        ∑ j, A k j • (U * Matrix.piKronecker ![D.dec.op (j 0), D.dec.op (j 1)] *
          Matrix.piKronecker ![filterProj C r₁, filterProj C r₂])

/-- **The two-block GPP and GCP are the multi-block properties for two blocks**: a gadget on two
blocks satisfies eqs. (10.12) and (10.14) exactly when it satisfies `IsFTBlockGate` for the
blocks `Fin 2`. -/
theorem isFTBlockGate_fin_two_iff {U : Matrix (Fin 2 → L) (Fin 2 → L) ℂ}
    {op : Matrix (Fin 2 → ∀ i, X i) (Fin 2 → ∀ i, X i) ℂ} {s : ℕ} :
    D.IsFTBlockGate U op s ↔ IsGPP₂ C t op s ∧ D.IsGCP₂ U op s := by
  have hP : ∀ r : Fin 2 → ℕ,
      blockFilterProj C r = Matrix.piKronecker ![filterProj C (r 0), filterProj C (r 1)] :=
    fun r => piKron_fin_two _
  have hD : ∀ k : Fin 2 → D.dec.Index, (D.blockDec (Fin 2)).op k =
      Matrix.piKronecker ![D.dec.op (k 0), D.dec.op (k 1)] := fun k => piKron_fin_two _
  have hr : ∀ r₁ r₂ : ℕ, ∑ a, (![r₁, r₂] : Fin 2 → ℕ) a = r₁ + r₂ := fun r₁ r₂ => by
    simp [Fin.sum_univ_two]
  constructor
  · intro h
    refine ⟨fun r₁ r₂ hrs => ?_, fun r₁ r₂ hrs => ?_⟩
    · have h1 := mapsBlockFilter_iff_blockFilterProj.mp (h.gpp ![r₁, r₂] (by rw [hr]; exact hrs))
      rw [hP, hP] at h1
      simpa [hr] using h1
    · obtain ⟨A, hA⟩ := h.gcp ![r₁, r₂] (by rw [hr]; exact hrs)
      refine ⟨A, fun k => ?_⟩
      have h1 := hA k
      rw [hD k, hP] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hD j]
  · rintro ⟨h₁, h₂⟩
    have hsum : ∀ r : Fin 2 → ℕ, ∑ a, r a = r 0 + r 1 := fun r => Fin.sum_univ_two r
    refine ⟨fun r hrs => ?_, fun r hrs => ?_⟩
    · rw [mapsBlockFilter_iff_blockFilterProj, hP, hP, hsum]
      exact h₁ (r 0) (r 1) (by rw [← hsum]; exact hrs)
    · obtain ⟨A, hA⟩ := h₂ (r 0) (r 1) (by rw [← hsum]; exact hrs)
      refine ⟨A, fun k => ?_⟩
      change (D.blockDec (Fin 2)).op k * op * blockFilterProj C r =
        ∑ j, A k j • (U * (D.blockDec (Fin 2)).op j * blockFilterProj C r)
      simp only [hD, hP]
      exact hA k

end IdealDecoder

end TwoBlock

/-! ### Definition 11.1 and Proposition 11.1: transversal gadgets on `m` blocks -/

section TransversalOp

variable {B : Type} {ι : Type} [Fintype ι] {X : ι → Type}

/-- The configurations of the blocks `B` regrouped by position: the `i`-th site of all blocks. -/
def colEquiv (B : Type) (X : ι → Type) : (B → ∀ i, X i) ≃ (∀ i, B → X i) where
  toFun σ i a := σ a i
  invFun f a i := f i a
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Definition 11.1: a transversal operator on the blocks `B`** (Gottesman, p. 179): the
product `⨂ i, V i` in which `V i` acts on the `i`-th sites of all blocks (a space of dimension
`q^m` for `m` blocks of qudits of dimension `q`). -/
def transversalOp (V : ∀ i, Matrix (B → X i) (B → X i) ℂ) :
    Matrix (B → ∀ i, X i) (B → ∀ i, X i) ℂ :=
  (Matrix.piKronecker V).submatrix (colEquiv B X) (colEquiv B X)

theorem transversalOp_apply (V : ∀ i, Matrix (B → X i) (B → X i) ℂ) (σ τ : B → ∀ i, X i) :
    transversalOp V σ τ = ∏ i, V i (fun a => σ a i) (fun a => τ a i) :=
  rfl

theorem transversalOp_conjTranspose (V : ∀ i, Matrix (B → X i) (B → X i) ℂ) :
    (transversalOp V)ᴴ = transversalOp fun i => (V i)ᴴ := by
  rw [transversalOp, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_piKronecker]
  rfl

theorem transversalOp_mul [Fintype B] [DecidableEq B] [DecidableEq ι] [∀ i, Fintype (X i)]
    (V W : ∀ i, Matrix (B → X i) (B → X i) ℂ) :
    transversalOp V * transversalOp W = transversalOp fun i => V i * W i := by
  rw [transversalOp, transversalOp, Matrix.submatrix_mul_equiv, Matrix.piKronecker_mul]
  rfl

@[simp]
theorem transversalOp_one [Fintype B] [∀ i, DecidableEq (X i)] :
    transversalOp (fun i => (1 : Matrix (B → X i) (B → X i) ℂ)) = 1 := by
  rw [transversalOp, Matrix.piKronecker_one, Matrix.submatrix_one_equiv]

/-- The transversal operator as a multilinear function of its factors. -/
def transversalOpML (B : Type) (X : ι → Type) :
    MultilinearMap (RingHom.id ℂ) (fun i => Matrix (B → X i) (B → X i) ℂ)
      (Matrix (B → ∀ i, X i) (B → ∀ i, X i) ℂ) :=
  (Matrix.reindexLinearEquiv ℂ ℂ (colEquiv B X).symm
    (colEquiv B X).symm).toLinearMap.compMultilinearMap (Matrix.piKronML _ _)

@[simp]
theorem transversalOpML_apply (V : ∀ i, Matrix (B → X i) (B → X i) ℂ) :
    transversalOpML B X V = transversalOp V := by
  simp [transversalOpML, transversalOp, Matrix.reindex_apply]

end TransversalOp

section Transversal

variable {B : Type} [Fintype B] [DecidableEq B] {ι : Type} [Fintype ι] [DecidableEq ι]
  {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

omit [DecidableEq B] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
/-- A product over the blocks of product operators over the sites is a transversal operator: the
error `⨂ a, ⨂ i, e a i` is `⨂ i, (⨂ a, e a i)` (the decomposition `E_j = ⨂ i, E_{ij}` of the proof
of Proposition 11.1). -/
theorem piKron_piKron_eq_transversalOp (e : B → ∀ i, Matrix (X i) (X i) ℂ) :
    Matrix.piKronecker (fun a => Matrix.piKronecker (e a)) =
      transversalOp fun i => (Matrix.piKronecker fun a => e a i : Matrix (B → X i) (B → X i) ℂ) :=
          by
  ext σ τ
  rw [transversalOp_apply]
  simp only [Matrix.piKronecker_apply]
  exact Finset.prod_comm

omit [DecidableEq B] in
/-- The operators on `B → Y` are spanned by the product operators over the blocks. -/
theorem mem_span_range_piKron {Y : Type} [Finite Y] (M : Matrix (B → Y) (B → Y) ℂ) :
    M ∈ Submodule.span ℂ (Set.range fun h : B → Matrix Y Y ℂ => Matrix.piKronecker h) := by
  classical
  cases nonempty_fintype Y
  rw [Matrix.matrix_eq_sum_single M]
  refine Submodule.sum_mem _ fun σ _ => Submodule.sum_mem _ fun τ _ => ?_
  rw [show Matrix.single σ τ (M σ τ) = M σ τ • Matrix.single σ τ (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], Matrix.single_eq_piKronecker]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

omit [DecidableEq B] in
/-- **A transversal operator that is the identity off `T` is an error on at most `|T|` sites of
every block** (the operator `G_j` of eq. (11.3), which is not the identity on at most
`s + ∑ a r_a` of the spaces `ℋ_i`). -/
theorem transversalOp_mem_blockErrors {T : Finset ι} {G : ∀ i, Matrix (B → X i) (B → X i) ℂ}
    (hG : ∀ i ∉ T, G i = 1) : transversalOp G ∈ blockErrors X (fun _ : B => T.card) := by
  classical
  let Gen : ∀ i, Set (Matrix (B → X i) (B → X i) ℂ) := fun i =>
    if i ∈ T then Set.range fun h : B → Matrix (X i) (X i) ℂ => Matrix.piKronecker h else {1}
  rw [← transversalOpML_apply]
  refine (transversalOpML B X).mem_of_forall_mem_span _ Gen (fun g hg => ?_) G fun i => ?_
  · have hex : ∀ i, ∃ h : B → Matrix (X i) (X i) ℂ,
        g i = Matrix.piKronecker fun a => if i ∈ T then h a else 1 := by
      intro i
      by_cases hi : i ∈ T
      · have h1 := hg i
        simp only [Gen, hi, ↓reduceIte, Set.mem_range] at h1
        obtain ⟨h, hh⟩ := h1
        exact ⟨h, by simp [hi, hh]⟩
      · have h1 := hg i
        simp only [Gen, hi, ↓reduceIte, Set.mem_singleton_iff] at h1
        exact ⟨fun _ => 1, by simp [hi, h1]⟩
    choose h hh using hex
    rw [transversalOpML_apply,
      show g = fun i => Matrix.piKronecker fun a => if i ∈ T then h i a else 1 from funext hh,
      ← piKron_piKron_eq_transversalOp fun a i => if i ∈ T then h i a else 1]
    exact piKron_mem_blockErrors fun a =>
      ManyBody.IsSupportedOn.mem_weightAtMostOperators
        (ManyBody.piKronecker_mem_supportedOperators (D := T)
          (m := fun i => if i ∈ T then h i a else 1) fun _ hv =>
          ite_eq_right_iff.mpr fun h => absurd h hv) le_rfl
  · by_cases hi : i ∈ T
    · simp only [Gen, hi, ↓reduceIte]
      exact mem_span_range_piKron (G i)
    · simp only [Gen, hi, ↓reduceIte]
      rw [hG i hi]
      exact Submodule.subset_span rfl

/-- The errors on at most `r` sites are spanned by the product operators that are the identity
off a set of at most `r` sites. -/
theorem mem_span_piKron_of_mem_siteErrors {r : ℕ} {E : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hE : E ∈ ManyBody.weightAtMostOperators X r) :
    E ∈ Submodule.span ℂ {M | ∃ S : Finset ι, S.card ≤ r ∧ ∃ b : ∀ i, Matrix (X i) (X i) ℂ,
      M = Matrix.piKronecker fun i => if i ∈ S then b i else 1} := by
  refine (iSup_le fun S => ?_ : ManyBody.weightAtMostOperators X r ≤ _) hE
  rw [ManyBody.supportedOperators_toSubmodule_eq_span]
  refine Submodule.span_mono fun _ ⟨m, hm, hA⟩ => ⟨S.val, S.property, m, hA.trans ?_⟩
  congr 1
  funext i
  split_ifs with h
  · rfl
  · exact hm i h

omit [DecidableEq B] in
/-- **Reduction to product errors** (the step "we can also assume `E_j` is a tensor product" of
the proof of Proposition 11.1): a subspace containing every product error `⨂ a, ⨂ i, e a i`
with `e a i = 1` off a set `S a` of at most `r a` sites contains all errors on at most `r a`
sites of every block `a`. -/
theorem blockErrors_le_of_forall {r : B → ℕ}
    {P : Submodule ℂ (Matrix (B → ∀ i, X i) (B → ∀ i, X i) ℂ)}
    (h : ∀ S : B → Finset ι, (∀ a, (S a).card ≤ r a) → ∀ e : B → ∀ i, Matrix (X i) (X i) ℂ,
      (∀ a, ∀ i ∉ S a, e a i = 1) → Matrix.piKronecker (fun a => Matrix.piKronecker (e a)) ∈ P) :
    blockErrors X r ≤ P := by
  classical
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨E, hE, rfl⟩
  rw [← Matrix.piKronML_apply]
  refine (Matrix.piKronML _ _).mem_of_forall_mem_span P
    (fun a => {M | ∃ S : Finset ι, S.card ≤ r a ∧ ∃ b : ∀ i, Matrix (X i) (X i) ℂ,
      M = Matrix.piKronecker fun i => if i ∈ S then b i else 1}) (fun g hg => ?_) E
    fun a => mem_span_piKron_of_mem_siteErrors (hE a)
  choose S hS b hb using hg
  rw [Matrix.piKronML_apply,
    show g = fun a => Matrix.piKronecker fun i => if i ∈ S a then b a i else 1 from funext hb]
  exact h S hS (fun a i => if i ∈ S a then b a i else 1) fun a i hi => by simp [hi]

/-- **Eq. (11.2)–(11.3):** a faulty transversal gadget `⨂ i, F i V i` after a product error
`⨂ a, ⨂ i, e a i` is the ideal transversal gadget followed by the transversal operator
`⨂ i, F i V i E_i V iᴴ`, `E_i = ⨂ a, e a i`. -/
theorem transversalOp_mul_piKron_piKron {V F : ∀ i, Matrix (B → X i) (B → X i) ℂ}
    (hV : ∀ i, (V i)ᴴ * V i = 1) (e : B → ∀ i, Matrix (X i) (X i) ℂ) :
    transversalOp (fun i => F i * V i) * Matrix.piKronecker (fun a => Matrix.piKronecker (e a)) =
      transversalOp (fun i => F i * V i *
        (Matrix.piKronecker (fun a => e a i) : Matrix (B → X i) (B → X i) ℂ) * (V i)ᴴ) *
        transversalOp V := by
  rw [piKron_piKron_eq_transversalOp, transversalOp_mul, transversalOp_mul]
  congr 1
  funext i
  simp only [Matrix.mul_assoc, hV, Matrix.mul_one]

omit [Fintype ι] in
/-- The propagated error `⨂ i, F i V i E_i V iᴴ` is the identity off the fault path `Φ` and the
supports `S a` of the input errors. -/
theorem propagated_eq_one {V F : ∀ i, Matrix (B → X i) (B → X i) ℂ}
    (hV : ∀ i, (V i)ᴴ * V i = 1) {Φ : Finset ι} (hF : ∀ i ∉ Φ, F i = 1) {S : B → Finset ι}
    {e : B → ∀ i, Matrix (X i) (X i) ℂ} (he : ∀ a, ∀ i ∉ S a, e a i = 1) :
    ∀ i ∉ Φ ∪ Finset.univ.biUnion S,
      F i * V i * (Matrix.piKronecker (fun a => e a i) : Matrix (B → X i) (B → X i) ℂ) * (V i)ᴴ = 1
          := by
  intro i hi
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, not_or,
    not_exists] at hi
  rw [hF i hi.1, show (fun a => e a i) = fun _ => (1 : Matrix (X i) (X i) ℂ) from
    funext fun a => he a i (hi.2 a), Matrix.piKronecker_one, Matrix.one_mul, Matrix.mul_one]
  exact mul_eq_one_comm.mp (hV i)

omit [DecidableEq B] [Fintype ι] in
theorem card_union_biUnion_le {Φ : Finset ι} {S : B → Finset ι} {r : B → ℕ}
    (hS : ∀ a, (S a).card ≤ r a) : (Φ ∪ Finset.univ.biUnion S).card ≤ ∑ a, r a + Φ.card :=
  (Finset.card_union_le _ _).trans (by
    have := (Finset.card_biUnion_le (s := Finset.univ) (t := S)).trans
      (Finset.sum_le_sum fun a _ => hS a)
    omega)

/-- The operators `M` such that `op (M (U x))` lies in `T` for every `x`, a subspace. -/
def preimageSpace {n m L : Type} [Fintype n] [Fintype L] (op : Matrix m n ℂ) (U : Matrix n L ℂ)
    (T : Submodule ℂ (m → ℂ)) : Submodule ℂ (Matrix n n ℂ) where
  carrier := {M | ∀ x, op *ᵥ (M *ᵥ (U *ᵥ x)) ∈ T}
  add_mem' ha hb x := by
    rw [Matrix.add_mulVec, Matrix.mulVec_add]
    exact add_mem (ha x) (hb x)
  zero_mem' x := by simp
  smul_mem' c a ha x := by
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul]
    exact Submodule.smul_mem _ c (ha x)

/-- **Proposition 11.1, GPP for `m` blocks, in the stronger form without the bound `t`**
(Gottesman, pp. 180–181, and the remark after the proof). Let `⨂ i, V i` be a transversal
unitary that maps the codewords of `C` on the blocks `B` to codewords, and let the faulty gadget
put arbitrary operators `F i` after the `V i` on the fault path `Φ` (`F i = 1` off `Φ`). After
the filters `r a` on the input blocks, every output block passes the filter `∑ a, r a + |Φ|`. -/
theorem transversal_mapsBlockFilter {V F : ∀ i, Matrix (B → X i) (B → X i) ℂ}
    (hV : ∀ i, (V i)ᴴ * V i = 1) {C : QCode (∀ i, X i)}
    (hcode : ∀ Ψ ∈ tensorCode C B, transversalOp V *ᵥ Ψ ∈ tensorCode C B) {Φ : Finset ι}
    (hF : ∀ i ∉ Φ, F i = 1) (r : B → ℕ) :
    MapsBlockFilter C r (fun _ => ∑ a, r a + Φ.card) (transversalOp fun i => F i * V i) := by
  obtain ⟨U⟩ := nonempty_encoder C
  set Ub := blockEnc U B
  have key : blockErrors X r ≤ preimageSpace (transversalOp fun i => F i * V i) Ub
      (errorRange Ub (blockErrors X fun _ => ∑ a, r a + Φ.card)) := by
    refine blockErrors_le_of_forall fun S hS e he x => ?_
    rw [Matrix.mulVec_mulVec, transversalOp_mul_piKron_piKron hV, ← Matrix.mulVec_mulVec]
    obtain ⟨y, hy⟩ : transversalOp V *ᵥ (Ub *ᵥ x) ∈ LinearMap.range Ub.mulVecLin := by
      rw [← tensorCode_eq_range U]
      exact hcode _ (blockEnc_mulVec_mem_tensorCode U x)
    rw [← hy, Matrix.mulVecLin_apply]
    refine errorRange_mono (blockErrors_mono fun _ => card_union_biUnion_le hS)
      (mulVec_mem_errorRange (transversalOp_mem_blockErrors (propagated_eq_one hV hF he)) y)
  intro Ψ hΨ
  rw [blockFilterSpace_eq_errorRange U] at hΨ ⊢
  induction hΨ using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨E, hE, x, rfl⟩ := hφ
    exact key hE x
  | zero => simp
  | add v w _ _ hv hw =>
    rw [Matrix.mulVec_add]
    exact add_mem hv hw
  | smul c v _ hv =>
    rw [Matrix.mulVec_smul]
    exact Submodule.smul_mem _ c hv

namespace IdealDecoder

variable {C : QCode (∀ i, X i)} {t : ℕ} {L : Type} [Fintype L] [DecidableEq L]
  (D : IdealDecoder C t L)

/-- **Proposition 11.1, GCP for `m` blocks** (Gottesman, pp. 180–181, eqs. (11.4)–(11.7)). Let
`⨂ i, V i` be a transversal unitary gadget for the logical gate `U` on the blocks
(`(⨂ V) (⨂ enc) = (⨂ enc) U`), with arbitrary operators `F i` after `V i` on the fault path `Φ`.
If `∑ a, r a + |Φ| ≤ t`, then after the ideal decoders on all blocks the faulty gadget acts on the
states passing the filters `r a` as `U` after the ideal decoders. -/
theorem transversal_blockDecodeCorrect [Nonempty L] {V F : ∀ i, Matrix (B → X i) (B → X i) ℂ}
    (hV : ∀ i, (V i)ᴴ * V i = 1) {U : Matrix (B → L) (B → L) ℂ}
    (hU : transversalOp V * blockEnc D.enc B = blockEnc D.enc B * U) {Φ : Finset ι}
    (hF : ∀ i ∉ Φ, F i = 1) {r : B → ℕ} (hr : ∑ a, r a + Φ.card ≤ t) :
    D.BlockDecodeCorrect r U (transversalOp fun i => F i * V i) := by
  have hra : ∀ a, r a ≤ t := fun a =>
    le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)) (by omega)
  refine D.blockDecodeCorrect_of_forall hra fun E hE k => ?_
  let P : Submodule ℂ (Matrix (B → ∀ i, X i) (B → ∀ i, X i) ℂ) :=
    { carrier := {M | ∃ a : ℂ, (D.blockDec B).op k * (transversalOp fun i => F i * V i) * M *
        blockEnc D.enc B = a • U}
      add_mem' := by
        rintro M N ⟨a, ha⟩ ⟨b, hb⟩
        exact ⟨a + b, by rw [Matrix.mul_add, Matrix.add_mul, ha, hb, add_smul]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c M ⟨a, ha⟩
        exact ⟨c * a, by rw [Matrix.mul_smul, Matrix.smul_mul, ha, smul_smul]⟩ }
  refine (blockErrors_le_of_forall (P := P) fun S hS e he => ?_) hE
  obtain ⟨c, hc⟩ := D.blockDec_exists_scalar
    (fun _ => (card_union_biUnion_le hS).trans hr)
    (transversalOp_mem_blockErrors (propagated_eq_one hV hF he)) k
  refine ⟨c, ?_⟩
  change (D.blockDec B).op k * (transversalOp fun i => F i * V i) *
    Matrix.piKronecker (fun a => Matrix.piKronecker (e a)) * blockEnc D.enc B = c • U
  rw [Matrix.mul_assoc ((D.blockDec B).op k), transversalOp_mul_piKron_piKron hV]
  calc (D.blockDec B).op k * (transversalOp (fun i => F i * V i *
          (Matrix.piKronecker (fun a => e a i) : Matrix (B → X i) (B → X i) ℂ) * (V i)ᴴ) *
          transversalOp V) * blockEnc D.enc B
      = (D.blockDec B).op k * transversalOp (fun i => F i * V i *
          (Matrix.piKronecker (fun a => e a i) : Matrix (B → X i) (B → X i) ℂ) * (V i)ᴴ) *
          (transversalOp V * blockEnc D.enc B) := by simp only [Matrix.mul_assoc]
    _ = ((D.blockDec B).op k * transversalOp (fun i => F i * V i *
          (Matrix.piKronecker (fun a => e a i) : Matrix (B → X i) (B → X i) ℂ) * (V i)ᴴ) *
          blockEnc D.enc B) * U := by rw [hU]; simp only [Matrix.mul_assoc]
    _ = c • U := by rw [hc, Matrix.smul_mul, Matrix.one_mul]

/-- **Proposition 11.1 for `m` blocks of an arbitrary code** (Gottesman, p. 180): a transversal
gate gadget `⨂ i, V i` (unitary factors, `V i` acting on the `i`-th sites of all blocks) that is a
gadget for the logical gate `U` (`(⨂ V) (⨂ enc) = (⨂ enc) U`) satisfies the GPP and the GCP: with
arbitrary operators `F i` after the `V i` on a fault path `Φ` of at most `s` locations, it
satisfies `IsFTBlockGate` with `s` faults. -/
theorem transversal_isFTBlockGate [Nonempty L] {V F : ∀ i, Matrix (B → X i) (B → X i) ℂ}
    (hV : ∀ i, (V i)ᴴ * V i = 1) {U : Matrix (B → L) (B → L) ℂ}
    (hU : transversalOp V * blockEnc D.enc B = blockEnc D.enc B * U) {Φ : Finset ι} {s : ℕ}
    (hΦ : Φ.card ≤ s) (hF : ∀ i ∉ Φ, F i = 1) :
    D.IsFTBlockGate U (transversalOp fun i => F i * V i) s := by
  have hcode : ∀ Ψ ∈ tensorCode C B, transversalOp V *ᵥ Ψ ∈ tensorCode C B := by
    intro Ψ hΨ
    rw [tensorCode_eq_range D.enc] at hΨ ⊢
    obtain ⟨x, rfl⟩ := hΨ
    refine ⟨U *ᵥ x, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hU]
  refine ⟨fun r _ => (transversal_mapsBlockFilter hV hcode hF r).mono (fun _ => le_rfl)
    fun _ => by omega, fun r hr => D.transversal_blockDecodeCorrect hV hU hF (by omega)⟩

omit [∀ i, DecidableEq (X i)] in
/-- **The logical gate of a gadget** (Definition 10.4): an operator mapping the codewords of the
blocks to codewords acts on the encoded states as the logical operator `encᴴ op enc`. -/
theorem mul_blockEnc_eq_of_preserves {op : Matrix (B → ∀ i, X i) (B → ∀ i, X i) ℂ}
    (hop : ∀ Ψ ∈ tensorCode C B, op *ᵥ Ψ ∈ tensorCode C B) (U : Encoder C L) :
    op * blockEnc U B = blockEnc U B * ((blockEnc U B)ᴴ * op * blockEnc U B) := by
  refine PauliFrame.matrix_eq_of_forall_mulVec fun v => ?_
  obtain ⟨y, hy⟩ : op *ᵥ (blockEnc U B *ᵥ v) ∈ LinearMap.range (blockEnc U B).mulVecLin := by
    rw [← tensorCode_eq_range U]
    exact hop _ (blockEnc_mulVec_mem_tensorCode U v)
  rw [Matrix.mulVecLin_apply] at hy
  calc (op * blockEnc U B) *ᵥ v = blockEnc U B *ᵥ y := by rw [← Matrix.mulVec_mulVec, hy]
    _ = blockEnc U B *ᵥ (((blockEnc U B)ᴴ * blockEnc U B) *ᵥ y) := by
        rw [blockEnc_isometry, Matrix.one_mulVec]
    _ = (blockEnc U B * ((blockEnc U B)ᴴ * op * blockEnc U B)) *ᵥ v := by
        rw [← Matrix.mulVec_mulVec, hy]
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **Proposition 11.1 for `m` blocks, as stated in the book** (Gottesman, p. 180): a transversal
gate gadget, that is, a transversal unitary `⨂ i, V i` mapping codewords of the blocks to
codewords, satisfies the GPP and the GCP for its logical gate `encᴴ (⨂ V) enc`, with arbitrary
operators `F i` after the `V i` on a fault path `Φ` of at most `s` locations. -/
theorem transversal_isFTBlockGate_of_preserves [Nonempty L]
    {V F : ∀ i, Matrix (B → X i) (B → X i) ℂ} (hV : ∀ i, (V i)ᴴ * V i = 1)
    (hcode : ∀ Ψ ∈ tensorCode C B, transversalOp V *ᵥ Ψ ∈ tensorCode C B) {Φ : Finset ι}
    {s : ℕ} (hΦ : Φ.card ≤ s) (hF : ∀ i ∉ Φ, F i = 1) :
    D.IsFTBlockGate ((blockEnc D.enc B)ᴴ * transversalOp V * blockEnc D.enc B)
      (transversalOp fun i => F i * V i) s :=
  D.transversal_isFTBlockGate hV (mul_blockEnc_eq_of_preserves hcode D.enc) hΦ hF

/-- **Proposition 11.1 with correlated faults on the fault path** (Theorem 10.1): the GPP and GCP
hold for every operator in the span of the faulty transversal gadgets with fault path `Φ`, for
instance a Kraus operator of a CP map acting jointly on the locations of `Φ`. -/
theorem transversal_span_isFTBlockGate [Nonempty L] {V : ∀ i, Matrix (B → X i) (B → X i) ℂ}
    (hV : ∀ i, (V i)ᴴ * V i = 1) {U : Matrix (B → L) (B → L) ℂ}
    (hU : transversalOp V * blockEnc D.enc B = blockEnc D.enc B * U) {Φ : Finset ι} {s : ℕ}
    (hΦ : Φ.card ≤ s) {op : Matrix (B → ∀ i, X i) (B → ∀ i, X i) ℂ}
    (hop : op ∈ Submodule.span ℂ {M | ∃ F : ∀ i, Matrix (B → X i) (B → X i) ℂ,
      (∀ i ∉ Φ, F i = 1) ∧ M = transversalOp fun i => F i * V i}) :
    D.IsFTBlockGate U op s := by
  refine D.mem_ftBlockGateSpace.mp ((Submodule.span_le.mpr ?_) hop)
  rintro _ ⟨F, hF, rfl⟩
  exact D.mem_ftBlockGateSpace.mpr (D.transversal_isFTBlockGate hV hU hΦ hF)

end IdealDecoder

end Transversal

end QCode
