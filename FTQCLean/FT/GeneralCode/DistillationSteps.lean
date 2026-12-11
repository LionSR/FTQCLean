/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.GeneralCode.DistillationGadget
import FTQCLean.FT.GeneralCode.CSSProtocol

/-!
# Protocol 13.4, steps 3 and 6–7: block-linear transversal circuits and per-block budgets

`FTQCLean.FT.GeneralCode.DistillationGadget` proves Protocol 13.4 (Gottesman, p. 239) with two
abstract stages: a fault-tolerant preparation of the outer `|+̄⟩` on the blocks (step 3) and a
gadget from the blocks to one block (steps 6–7). Both are counted with one **global** fault
budget `∑ j, (rP j + …) + sD ≤ t`. That budget cannot be met by an honest step 3: one fault in an
encoding circuit made of transversal gates leaves an error of weight one on *every* block it
touches, so `∑ j, rP j` is the number of blocks, not the number of faults.

This file supplies the general theory for concrete stages 3 and 6–7.

## Block-linear transversal circuits

A CNOT circuit acting on the `i`-th qubits of all blocks `J` computes a linear bijection
`y ↦ M y` of `𝔽₂^J`. We model the whole circuit, applied transversally, as one transversal gate
`⨂ i, F i (permMat M)` with arbitrary faults `F i` on a set of positions `i` (Definition 11.1).
This covers every fault of the CNOT network: a fault on the qubits at position `i` can be moved
to the end of the network at position `i`, where it is an arbitrary operator on the `i`-th qubits
of the blocks.

* `QCode.blkLin`, `QCode.permMat`: the block-linear map of `M : Matrix J J 𝔽₂` and its
  permutation matrix on `J → V`, for any `𝔽₂`-module `V`.
* `QCode.transversalOp_permMat`: the transversal `permMat M` is `permMat M` on whole blocks.
* `QCode.transversalOp_permMat_mul_cosetEnc`: **for every coset encoder** (in particular every
  CSS code, `CSSProtocol.encoderMatrix_apply`) the transversal `permMat M` is the logical
  `permMat M`. This generalizes the transversal `CNOT` of Section 11.3 to all CNOT circuits.
* `CSSProtocol.transversalPerm_isFTBlockGate`: for every CSS code, a faulty transversal CNOT
  circuit is a fault-tolerant gate on the blocks (`IsFTBlockGate`).

## Reading several measured blocks

* `QCode.contractExcept p κ`: keep block `p`, read every other block `a` with the covector
  `κ a`.
* `QCode.IdealDecoder.contractExcept_mul_blockEnc`: measurement branches satisfying the MCP for
  `|l a⟩⟨l a|` on every block `a ≠ p` read a corrupted encoder of the blocks as a corrupted
  encoder of block `p` times the logical contraction with `⟨l a|`.

## Per-block budgets

* `QCode.IdealDecoder.IsBlockToOneLocal`: a gadget from the blocks to one block that tolerates
  input errors of weight `r a` on **each** block with `r a + e a ≤ t` (its EC on block `a` has
  `e a` faults), and outputs an error of weight `∑ a, e a + s`.
* `QCode.IdealDecoder.IsBlockToOne.isBlockToOneLocal_ec`: EC on every block followed by an
  `IsBlockToOne` gadget.
* `QCode.IdealDecoder.isBlockToOne_contract_gate`: a block gate followed by measurements of all
  blocks but one is an `IsBlockToOne` gadget.
* `QCode.IdealDecoder.distillOp_mul_blockEnc_local`, `distillOp_isFTPrep_local`: **Protocol 13.4
  with per-block budgets.** The step-3 errors `rP j`, the magic-input errors, the slot faults and
  the decoder's EC faults on block `j` need only satisfy `rP j + rM j + faults j + e j ≤ t` for each
  `j`; only the decoder's own faults are summed, `∑ j, e j + sD ≤ t`. One fault in step 3 may thus
  touch all 15 blocks.

## Restrictions

The CNOT network is modelled by its linear map (one transversal location per position);
the decomposition of `M` into CNOT gates is not formalized.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Protocol 13.4 (p. 239), Definition 11.1, Proposition 11.1, Section 11.3, Lemma 13.5,
Definitions 10.10–10.18.
-/

open Finset Matrix

namespace QCode

/-! ### Block-linear maps -/

section BlockLinear

variable {J : Type} [Fintype J]

/-- **The block-linear map of `M : Matrix J J 𝔽₂`** on `J → V`: `(M y) a = ∑ b, M a b • y b`. A
CNOT circuit on the blocks `J` computes such a map on the bits of each position. -/
def blkLin {V : Type*} [AddCommMonoid V] [Module F2 V] (M : Matrix J J F2) (y : J → V) :
    J → V :=
  fun a => ∑ b, M a b • y b

section Module

variable {V : Type*} [AddCommGroup V] [Module F2 V]

theorem blkLin_apply (M : Matrix J J F2) (y : J → V) (a : J) :
    blkLin M y a = ∑ b, M a b • y b := rfl

theorem blkLin_add (M : Matrix J J F2) (x y : J → V) :
    blkLin M (x + y) = blkLin M x + blkLin M y := by
  funext a
  simp only [blkLin, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem blkLin_blkLin (M N : Matrix J J F2) (y : J → V) :
    blkLin M (blkLin N y) = blkLin (M * N) y := by
  funext a
  simp only [blkLin, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem blkLin_one [DecidableEq J] (y : J → V) : blkLin (1 : Matrix J J F2) y = y := by
  funext a
  simp only [blkLin, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/-- Block-linear maps commute with `𝔽₂`-linear maps applied to every block. -/
theorem map_blkLin {W : Type*} [AddCommGroup W] [Module F2 W] (φ : V →ₗ[F2] W)
    (M : Matrix J J F2) (y : J → V) (a : J) : φ (blkLin M y a) = blkLin M (fun b => φ (y b)) a := by
  simp only [blkLin, map_sum, map_smul]

/-- A block-linear map on blocks of bit strings acts on every position separately. -/
theorem blkLin_apply_apply {ι : Type*} (M : Matrix J J F2) (y : J → ι → F2) (a : J) (i : ι) :
    blkLin M y a i = blkLin M (fun b => y b i) a := by
  simp only [blkLin, Finset.sum_apply, Pi.smul_apply]

/-- Block-linear maps preserve "every block lies in the submodule `S`". -/
theorem blkLin_mem {S : Submodule F2 V} (M : Matrix J J F2) {y : J → V} (hy : ∀ b, y b ∈ S)
    (a : J) : blkLin M y a ∈ S :=
  Submodule.sum_mem _ fun b _ => S.smul_mem _ (hy b)

end Module

/-- **The permutation matrix of a block-linear map**: `|y⟩ ↦ |M y⟩` on `J → V`. -/
def permMat (M : Matrix J J F2) (V : Type*) [AddCommMonoid V] [Module F2 V] [DecidableEq V] :
    Matrix (J → V) (J → V) ℂ :=
  Matrix.of fun x y => if x = blkLin M y then 1 else 0

variable {V : Type*} [AddCommGroup V] [Module F2 V] [DecidableEq V]
  {M Minv : Matrix J J F2}

theorem permMat_apply (x y : J → V) : permMat M V x y = if x = blkLin M y then 1 else 0 := rfl

omit [DecidableEq V] in
theorem blkLin_inj [DecidableEq J] (h : Minv * M = 1) {x y : J → V}
    (hxy : blkLin M x = blkLin M y) : x = y := by
  have := congrArg (blkLin Minv) hxy
  rwa [blkLin_blkLin, blkLin_blkLin, h, blkLin_one, blkLin_one] at this

theorem mul_permMat_apply [DecidableEq J] [Fintype V] {Z : Type*} (N : Matrix Z (J → V) ℂ) (x : Z)
    (l : J → V) :
    (N * permMat M V) x l = N x (blkLin M l) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (blkLin M l)]
  · rw [permMat_apply, ite_eq_left rfl, mul_one]
  · intro y _ hy
    rw [permMat_apply, ite_eq_right hy, mul_zero]
  · simp

theorem permMat_mul_permMat [DecidableEq J] [Fintype V] (M N : Matrix J J F2) :
    permMat M V * permMat N V = permMat (M * N) V := by
  ext x z
  rw [mul_permMat_apply, permMat_apply, permMat_apply, blkLin_blkLin]

variable [DecidableEq J] [Fintype V]

theorem permMat_mul_apply (h1 : Minv * M = 1) (h2 : M * Minv = 1) {Z : Type*}
    (N : Matrix (J → V) Z ℂ) (x : J → V) (l : Z) :
    (permMat M V * N) x l = N (blkLin Minv x) l := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (blkLin Minv x)]
  · rw [permMat_apply, blkLin_blkLin, h2, blkLin_one, ite_eq_left rfl, one_mul]
  · intro y _ hy
    rw [permMat_apply, ite_eq_right, zero_mul]
    intro hxy
    apply hy
    rw [hxy, blkLin_blkLin, h1, blkLin_one]
  · simp

theorem permMat_mulVec_apply (h1 : Minv * M = 1) (h2 : M * Minv = 1) (ψ : (J → V) → ℂ)
    (x : J → V) : (permMat M V *ᵥ ψ) x = ψ (blkLin Minv x) := by
  have h := permMat_mul_apply h1 h2 (Matrix.of fun y (_ : Unit) => ψ y) x ()
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h

/-- The permutation matrix of an invertible block-linear map is unitary. -/
theorem permMat_unitary (h1 : Minv * M = 1) : (permMat M V)ᴴ * permMat M V = 1 := by
  ext x y
  rw [mul_permMat_apply, conjTranspose_apply, permMat_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [ite_eq_right (fun h => hxy (blkLin_inj h1 h).symm), ite_eq_right hxy, star_zero]

omit [DecidableEq J] in
/-- **The transversal permutation matrix** (Definition 11.1): `permMat M` on the `i`-th qubits
of the blocks, for every position `i`, is `permMat M` on whole blocks. -/
theorem transversalOp_permMat {ι : Type} [Fintype ι] (M : Matrix J J F2) :
    transversalOp (X := fun _ : ι => F2) (fun _ => permMat M F2) = permMat M (ι → F2) := by
  ext x y
  rw [transversalOp_apply]
  simp only [permMat_apply]
  rw [Finset.prod_boole]
  congr 1
  apply propext
  simp only [Finset.mem_univ, forall_const, funext_iff, blkLin_apply_apply]
  exact ⟨fun h a i => h i a, fun h i a => h a i⟩

/-- `𝔽₂`-scalars commute with additive maps. -/
theorem addHom_smul {W W' : Type*} [AddCommGroup W] [Module F2 W] [AddCommGroup W']
    [Module F2 W'] (U : W →+ W') (c : F2) (w : W) : U (c • w) = c • U w := by
  rcases F2.eq_zero_or_eq_one c with rfl | rfl <;> simp

/-- An additive map between `𝔽₂`-modules as a linear map. -/
def addHomLin {W W' : Type*} [AddCommGroup W] [Module F2 W] [AddCommGroup W'] [Module F2 W']
    (U : W →+ W') : W →ₗ[F2] W' where
  toFun := U
  map_add' := U.map_add
  map_smul' c w := addHom_smul U c w

open Classical in
/-- **A transversal CNOT circuit on coset encoders is the logical CNOT circuit** (Section 11.3
for every CNOT network): if every column `l` of an encoder is `c` times the indicator of the coset
`S + U l` of a subspace `S`, for an additive map `U`, then the transversal `permMat M` of an
invertible block-linear map `M` is the logical `permMat M`. -/
theorem transversalOp_permMat_mul_cosetEnc {ι lam : Type} [Fintype ι] [DecidableEq ι]
    [Fintype lam] [DecidableEq lam] {S : Submodule F2 (ι → F2)}
    {U : (lam → F2) →+ (ι → F2)} {c : ℂ} {enc : Matrix (ι → F2) (lam → F2) ℂ}
    (henc : ∀ x l, enc x l = c * if x + U l ∈ S then 1 else 0)
    (h1 : Minv * M = 1) (h2 : M * Minv = 1) :
    transversalOp (X := fun _ : ι => F2) (fun _ => permMat M F2) * piKronecker (fun _ : J => enc) =
      piKronecker (fun _ : J => enc) * permMat M (lam → F2) := by
  rw [transversalOp_permMat]
  ext x l
  rw [permMat_mul_apply h1 h2, mul_permMat_apply, piKronecker_apply, piKronecker_apply]
  simp only [henc]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_boole, Finset.prod_boole]
  set w : J → ι → F2 := x + blkLin M (fun b => U (l b))
  have hU : ∀ a, U (blkLin M l a) = blkLin M (fun b => U (l b)) a := fun a =>
    map_blkLin (addHomLin U) M l a
  have hw : ∀ a, blkLin Minv x a + U (l a) = blkLin Minv w a := fun a => by
    simp only [w, blkLin_add, blkLin_blkLin, h1, blkLin_one, Pi.add_apply]
  have hw' : ∀ a, x a + U (blkLin M l a) = w a := fun a => by
    simp only [w, Pi.add_apply, hU]
  have key : (∀ a ∈ (univ : Finset J), blkLin Minv x a + U (l a) ∈ S) ↔
      ∀ a ∈ (univ : Finset J), x a + U (blkLin M l a) ∈ S := by
    simp only [Finset.mem_univ, forall_const, hw, hw']
    constructor
    · intro h a
      have := blkLin_mem M h a
      rwa [blkLin_blkLin, h2, blkLin_one] at this
    · exact fun h a => blkLin_mem Minv h a
  by_cases hP : ∀ a ∈ (univ : Finset J), blkLin Minv x a + U (l a) ∈ S
  · rw [ite_eq_left hP, ite_eq_left (key.1 hP)]
  · rw [ite_eq_right hP, ite_eq_right (fun h => hP (key.2 h))]

end BlockLinear

/-! ### Reading all blocks but one -/

section Contract

variable {J : Type} [Fintype J] [DecidableEq J]

/-- **Reading all blocks but `p`**: the operator `⨂_{a ≠ p} ⟨κ a|` from the blocks `J` to the
block `p`. -/
def contractExcept {Y : Type*} [DecidableEq Y] (p : J) (κ : J → Y → ℂ) : Matrix Y (J → Y) ℂ :=
  Matrix.of fun x σ => ∏ a, if a = p then (if σ a = x then 1 else 0) else κ a (σ a)

variable {Y : Type*} [DecidableEq Y]

theorem contractExcept_apply (p : J) (κ : J → Y → ℂ) (x : Y) (σ : J → Y) :
    contractExcept p κ x σ = ∏ a, if a = p then (if σ a = x then 1 else 0) else κ a (σ a) :=
  rfl

theorem contractExcept_congr (p : J) {κ κ' : J → Y → ℂ} (h : ∀ a, a ≠ p → κ a = κ' a) :
    contractExcept p κ = contractExcept p κ' := by
  ext x σ
  refine Finset.prod_congr rfl fun a _ => ?_
  by_cases ha : a = p
  · rw [ite_eq_left ha, ite_eq_left ha]
  · rw [ite_eq_right ha, ite_eq_right ha, h a ha]

theorem contractExcept_smul (p : J) (c : J → ℂ) (κ : J → Y → ℂ) :
    contractExcept p (fun a => c a • κ a) =
      (∏ a, if a = p then 1 else c a) • contractExcept p κ := by
  ext x σ
  simp only [contractExcept_apply, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  split_ifs <;> simp

/-- **Reading the blocks of a product operator**:
`(⨂_{a ≠ p} ⟨κ a|) (⨂ a, A a) = A p (⨂_{a ≠ p} ⟨κ a A a|)`. -/
theorem contractExcept_mul_piKron [Fintype Y] {Z : Type*} [Fintype Z] [DecidableEq Z] (p : J)
    (κ : J → Y → ℂ) (A : J → Matrix Y Z ℂ) :
    contractExcept p κ * Matrix.piKronecker A = A p * contractExcept p (fun a => κ a ᵥ* A a) := by
  ext x τ
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [contractExcept_apply, Matrix.piKronecker_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun a y => (if a = p then (if y = x then 1 else 0) else κ a y) *
    A a y (τ a))]
  have hp : ∀ y, (∏ a, if a = p then (if τ a = y then (1 : ℂ) else 0) else (κ a ᵥ* A a) (τ a)) =
      (if τ p = y then 1 else 0) * ∏ a ∈ univ.erase p, (κ a ᵥ* A a) (τ a) := by
    intro y
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p), ite_eq_left rfl]
    congr 1
    refine Finset.prod_congr rfl fun a ha => ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase ha)]
  have hL : (∏ a, ∑ y, (if a = p then (if y = x then (1 : ℂ) else 0) else κ a y) *
      A a y (τ a)) = A p x (τ p) * ∏ a ∈ univ.erase p, (κ a ᵥ* A a) (τ a) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p)]
    congr 1
    · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · refine Finset.prod_congr rfl fun a ha => ?_
      rw [vecMul, dotProduct]
      exact Finset.sum_congr rfl fun y _ => by rw [ite_eq_right (Finset.ne_of_mem_erase ha)]
  rw [hL]
  simp only [hp, mul_ite, mul_zero, ← mul_assoc, mul_one]
  rw [← Finset.sum_mul]
  congr 1
  rw [Finset.sum_ite_eq]
  simp

end Contract

/-! ### Measurements of several blocks on corrupted encoders -/

section Measure

variable {J : Type} [Fintype J] [DecidableEq J] {ι : Type} [Fintype ι] [DecidableEq ι]
  {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {C : QCode (∀ i, X i)} {t : ℕ}
  {L : Type} [Fintype L] [DecidableEq L]

namespace IdealDecoder

variable (D : IdealDecoder C t L)

/-- **A row of a measurement branch on a corrupted encoder** (the rank-one MCP): the row `ρ` of
`K E enc` is a multiple of `⟨l|` when `K` satisfies the MCP for `|l⟩⟨l|`. -/
theorem IsFTMeas.row_eq [Nonempty L] {l : L} {O : Type*} {K : Matrix O (∀ i, X i) ℂ} {s : ℕ}
    (hK : D.IsFTMeas (Matrix.single l l 1) K s) (ρ : O) {f : ℕ} (hf : f + s ≤ t)
    {E : Matrix (∀ i, X i) (∀ i, X i) ℂ} (hE : E ∈ ManyBody.weightAtMostOperators X f) :
    K ρ ᵥ* (E * D.enc.toMatrix) = (K * E * D.enc.toMatrix) ρ l • (Pi.single l 1 : L → ℂ) := by
  have hPl : (Matrix.single l l (1 : ℂ)) * Matrix.single l l 1 = Matrix.single l l 1 := by
    rw [Matrix.single_mul_single_same, mul_one]
  have h1 := hK.mul_enc_mul_proj D hPl hf hE
  funext y
  have e1 : (K ρ ᵥ* (E * D.enc.toMatrix)) y =
      (K * E * D.enc.toMatrix * Matrix.single l l (1 : ℂ)) ρ y := by
    rw [h1, Matrix.mul_assoc K, Matrix.mul_apply]
    rfl
  rw [e1, Matrix.mul_apply, Finset.sum_eq_single l]
  · by_cases hy : y = l
    · subst hy
      simp
    · simp [hy, Ne.symm hy]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- **Reading the measured blocks of a corrupted encoder.** Let `K a` be measurement branches
with `sM a` faults for the rank-one projectors `|l a⟩⟨l a|` (`a ≠ p`), with kept rows `ρ a`. For
every error `W` on at most `f` sites of each block, `f + sM a ≤ t`, reading all blocks but `p`
with `⟨ρ a| K a` after `W (⨂ enc)` is `F enc (⨂_{a ≠ p} ⟨l a|)` with `F` on at most `f` sites of
block `p`. -/
theorem contractExcept_mul_blockEnc [Nonempty L] (p : J) {O : Type*} {l : J → L}
    {K : J → Matrix O (∀ i, X i) ℂ} {sM : J → ℕ}
    (hK : ∀ a, a ≠ p → D.IsFTMeas (Matrix.single (l a) (l a) 1) (K a) (sM a)) (ρ : J → O)
    {f : ℕ} (hf : ∀ a, a ≠ p → f + sM a ≤ t)
    {W : Matrix (J → ∀ i, X i) (J → ∀ i, X i) ℂ} (hW : W ∈ blockErrors X (fun _ : J => f)) :
    ∃ F ∈ ManyBody.weightAtMostOperators X f, contractExcept p (fun a => K a (ρ a)) * W * blockEnc
        D.enc J =
      F * D.enc.toMatrix * contractExcept p (fun a => (Pi.single (l a) 1 : L → ℂ)) := by
  induction hW using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨E, hE, rfl⟩ := hM
    set c : J → ℂ := fun a => if a = p then 1 else (K a * E a * D.enc.toMatrix) (ρ a) (l a)
    have hrows : contractExcept p (fun a => K a (ρ a) ᵥ* (E a * D.enc.toMatrix)) =
        contractExcept p (fun a => c a • (Pi.single (l a) 1 : L → ℂ)) := by
      refine contractExcept_congr p fun a ha => ?_
      rw [(hK a ha).row_eq D (ρ a) (hf a ha) (hE a)]
      simp only [c, ite_eq_right ha]
    refine ⟨(∏ a, if a = p then 1 else c a) • E p, Submodule.smul_mem _ _ (hE p), ?_⟩
    rw [blockEnc, Matrix.mul_assoc, Matrix.piKronecker_mul, contractExcept_mul_piKron, hrows,
      contractExcept_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add M N _ _ hM hN =>
    obtain ⟨F, hF, hMF⟩ := hM
    obtain ⟨F', hF', hNF⟩ := hN
    exact ⟨F + F', add_mem hF hF', by rw [Matrix.mul_add, Matrix.add_mul, hMF, hNF,
      Matrix.add_mul, Matrix.add_mul]⟩
  | smul c M _ hM =>
    obtain ⟨F, hF, hMF⟩ := hM
    exact ⟨c • F, Submodule.smul_mem _ c hF, by rw [Matrix.mul_smul, Matrix.smul_mul, hMF,
      Matrix.smul_mul, Matrix.smul_mul]⟩

/-! ### Gadgets from the blocks to one block -/

/-- **A gadget from the blocks `J` to one block with per-block input budgets** (steps 6–7 of
Protocol 13.4 with EC on every block first): with `e a` faults in its EC on block `a` and `s`
other faults, for input errors of weight `r a` on block `a` with `r a + e a ≤ t` and
`∑ a, e a + s ≤ t`, `op E (⨂ enc) = F enc M` with `F` on at most `∑ a, e a + s` sites. The input
errors are not summed over the blocks. -/
def IsBlockToOneLocal (op : Matrix (∀ i, X i) (J → ∀ i, X i) ℂ) (M : Matrix L (J → L) ℂ)
    (e : J → ℕ) (s : ℕ) : Prop :=
  ∀ r : J → ℕ, (∀ a, r a + e a ≤ t) → ∑ a, e a + s ≤ t → ∀ E ∈ blockErrors X r,
    ∃ F ∈ ManyBody.weightAtMostOperators X (∑ a, e a + s), op * E * blockEnc D.enc J = F *
        D.enc.toMatrix * M

/-- **EC on every block, then a gadget to one block**: the composite tolerates per-block input
errors. -/
theorem IsBlockToOne.isBlockToOneLocal_ec [Nonempty L] {op : Matrix (∀ i, X i) (J → ∀ i, X i) ℂ}
    {M : Matrix L (J → L) ℂ} {s : ℕ} (hD : D.IsBlockToOne op M s)
    {ec : J → Matrix (∀ i, X i) (∀ i, X i) ℂ} {e : J → ℕ} (hec : ∀ a, D.IsFTEC (ec a) (e a)) :
    D.IsBlockToOneLocal (op * Matrix.piKronecker ec) M e s := by
  intro r hr hs E hE
  obtain ⟨W, hW, hWe⟩ := D.piKron_ec_mul_blockEnc hec hr hE
  obtain ⟨F, hF, hFe⟩ := hD e hs W hW
  refine ⟨F, hF, ?_⟩
  rw [Matrix.mul_assoc op, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ E, hWe,
    ← Matrix.mul_assoc, hFe]

/-- **A block gate followed by the measurement of all blocks but one** is a gadget from the
blocks to one block: the gate (`sG` faults, logical `U`) and the rank-one measurement branches
(`sM a` faults, outcomes `l a`, kept rows `ρ a`) implement `(⨂_{a ≠ p} ⟨l a|) U`. -/
theorem isBlockToOne_contract_gate [Nonempty L] (p : J) {U : Matrix (J → L) (J → L) ℂ}
    {G : Matrix (J → ∀ i, X i) (J → ∀ i, X i) ℂ} {sG : ℕ} (hG : D.IsFTBlockGate U G sG)
    {O : Type*} {l : J → L} {K : J → Matrix O (∀ i, X i) ℂ} {sM : J → ℕ}
    (hK : ∀ a, a ≠ p → D.IsFTMeas (Matrix.single (l a) (l a) 1) (K a) (sM a)) (ρ : J → O) :
    D.IsBlockToOne (contractExcept p (fun a => K a (ρ a)) * G)
      (contractExcept p (fun a => (Pi.single (l a) 1 : L → ℂ)) * U)
      (sG + ∑ a ∈ univ.erase p, sM a) := by
  intro r hr E hE
  obtain ⟨W, hW, hWe⟩ := hG.exists_mul_blockEnc D (w := r) (by omega) hE
  have hf : ∀ a, a ≠ p → (∑ b, r b + sG) + sM a ≤ t := fun a ha => by
    have := Finset.single_le_sum (fun b _ => Nat.zero_le (sM b))
      (Finset.mem_erase.2 ⟨ha, Finset.mem_univ a⟩)
    omega
  obtain ⟨F, hF, hFe⟩ := D.contractExcept_mul_blockEnc p hK ρ hf hW
  refine ⟨F, ManyBody.weightAtMostOperators_mono (by omega) hF, ?_⟩
  rw [Matrix.mul_assoc _ G, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc G, hWe,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hFe]
  simp only [Matrix.mul_assoc]

end IdealDecoder

end Measure

/-! ### Protocol 13.4 with per-block budgets -/

section Distill

variable {J : Type} [Fintype J] [DecidableEq J] {ι : Type} [Fintype ι] [DecidableEq ι]
  {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {C : QCode (∀ i, X i)} {t : ℕ}
  {L : Type} [Fintype L] [DecidableEq L]

namespace IdealDecoder

variable {D : IdealDecoder C t L}

/-- **Protocol 13.4 on corrupted encoders, with per-block budgets** (Gottesman, p. 239). As in
`distillOp_mul_blockEnc`, but the stage from the blocks to one block tolerates per-block errors
(`IsBlockToOneLocal`, with `e j` faults of its EC on block `j` and `sD` others). The hypotheses
are only, for each block `j`, `rP j + rM j + faults j + e j ≤ t` (step-3 output errors, input
errors of the magic block, faults of the slot and of the EC on block `j`), and
`∑ j, e j + sD ≤ t`. The output error has weight at most `∑ j, e j + sD`: the errors of steps
3–5 are removed by the EC of the last stage, whatever their total over the blocks. -/
theorem distillOp_mul_blockEnc_local [Nonempty L] {O : Type} (S : J → D.TeleSlot O)
    {xP : (J → L) → ℂ} {ΨP : (J → ∀ i, X i) → ℂ} {rP : J → ℕ} (hP : D.IsFTBlockPrep xP ΨP rP)
    {Dop : Matrix (∀ i, X i) (J → ∀ i, X i) ℂ} {Mdec : Matrix L (J → L) ℂ} {e : J → ℕ} {sD : ℕ}
    (hD : D.IsBlockToOneLocal Dop Mdec e sD)
    {rM : J → ℕ} {WM : Matrix (J → ∀ i, X i) (J → ∀ i, X i) ℂ} (hWM : WM ∈ blockErrors X rM)
    (hblk : ∀ j, rP j + rM j + (S j).faults + e j ≤ t) (hsum : ∑ j, e j + sD ≤ t) :
    ∃ G ∈ ManyBody.weightAtMostOperators X (∑ j, e j + sD),
      distillOp S ΨP Dop * WM * blockEnc D.enc J =
        G * D.enc.toMatrix * distillLogical S xP Mdec := by
  have hrP : ∀ j, rP j ≤ t := fun j => by
    have := hblk j
    omega
  obtain ⟨WP, hWP, rfl⟩ := hP.exists_eq D hrP
  obtain ⟨W, hW, hzip⟩ := zipPairs_mul_mem_pairErrors D.enc.toMatrix hWP hWM xP
  set g : J → ℕ := fun j => rP j + rM j + (S j).sG + (S j).sC
  obtain ⟨F, hF, hFe⟩ := piKron_mul_pairErrors D.enc.toMatrix (fun j => (S j).op)
    (fun j => (S j).logical) (g := g) (fun j E hE => by
      have h := (S j).mul_piKron (w := ![rP j, rM j]) (by
        have := hblk j
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        omega) E hE
      simpa using h) hW
  have hg : ∀ j, g j + e j ≤ t := fun j => by
    have := hblk j
    simp only [g, TeleSlot.faults] at this ⊢
    omega
  obtain ⟨G, hG, hGe⟩ := hD g hg hsum F hF
  refine ⟨G, hG, ?_⟩
  calc distillOp S ((WP * blockEnc D.enc J) *ᵥ xP) Dop * WM * blockEnc D.enc J
      = Dop * (Matrix.piKronecker (fun j => (S j).op) * (zipPairs ((WP * blockEnc D.enc J) *ᵥ xP) *
          (WM * blockEnc D.enc J))) := by
        simp only [distillOp, Matrix.mul_assoc]
    _ = Dop * (Matrix.piKronecker (fun j => (S j).op) * W *
          Matrix.piKronecker (fun _ : J => Matrix.piKronecker fun _ : Fin 2 => D.enc.toMatrix)) *
          zipPairs xP := by
        rw [blockEnc, hzip]
        simp only [Matrix.mul_assoc]
    _ = Dop * F * blockEnc D.enc J * (Matrix.piKronecker (fun j => (S j).logical) * zipPairs xP) :=
        by
        rw [hFe, blockEnc]
        simp only [Matrix.mul_assoc]
    _ = G * D.enc.toMatrix * distillLogical S xP Mdec := by
        rw [hGe]
        simp only [distillLogical, Matrix.mul_assoc]

/-- **Protocol 13.4, steps 2–7, as a fault-tolerant preparation with per-block budgets.** The
magic blocks are in an arbitrary state `Ψin` (step 1); step 2 is an EC branch `ec j` with
`e₂ j` faults on every magic block; the ideal decoders after step 2 land in a subspace `V` on
which the logical circuit outputs multiples of `m`. If for each block
`rP j + e₂ j + faults j + e j ≤ t` and `∑ j, e j + sD ≤ t`, the output satisfies PPP and PCP for
`m`, with output errors of weight at most `∑ j, e j + sD`. -/
theorem distillOp_isFTPrep_local [Nonempty L] {O : Type} (S : J → D.TeleSlot O)
    {xP : (J → L) → ℂ} {ΨP : (J → ∀ i, X i) → ℂ} {rP : J → ℕ} (hP : D.IsFTBlockPrep xP ΨP rP)
    {Dop : Matrix (∀ i, X i) (J → ∀ i, X i) ℂ} {Mdec : Matrix L (J → L) ℂ} {e : J → ℕ} {sD : ℕ}
    (hD : D.IsBlockToOneLocal Dop Mdec e sD) {ec : J → Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {e₂ : J → ℕ} (hec : ∀ j, D.IsFTEC (ec j) (e₂ j)) (Ψin : (J → ∀ i, X i) → ℂ)
    {V : Submodule ℂ ((J → L) → ℂ)}
    (hV : ∀ k, (D.blockDec J).op k *ᵥ (Matrix.piKronecker ec *ᵥ Ψin) ∈ V) {m : L → ℂ}
    (hm : ∀ y ∈ V, ∃ c : ℂ, distillLogical S xP Mdec *ᵥ y = c • m)
    (hblk : ∀ j, rP j + e₂ j + (S j).faults + e j ≤ t) (hsum : ∑ j, e j + sD ≤ t) :
    D.IsFTPrep m (distillOp S ΨP Dop *ᵥ (Matrix.piKronecker ec *ᵥ Ψin)) (∑ j, e j + sD) := by
  have he : ∀ j, e₂ j ≤ t := fun j => by
    have := hblk j
    omega
  have hmem := piKron_mulVec_mem_blockFilterSpace ec (C := C) (e := e₂)
    (fun j ψ => (hec j).ecrp (he j) ψ) Ψin
  obtain ⟨Y, hY, hrec⟩ := D.exists_block_reconstruct he
  choose E hE hEY using hY
  set Ψ' := Matrix.piKronecker ec *ᵥ Ψin
  have hterm : ∀ k : J → D.dec.Index, ∃ G ∈ ManyBody.weightAtMostOperators X (∑ j, e j + sD), ∃ c :
      ℂ,
      distillOp S ΨP Dop *ᵥ (Matrix.piKronecker (fun a => Y a (k a)) *ᵥ
        ((D.blockDec J).op k *ᵥ Ψ')) = (G * D.enc.toMatrix) *ᵥ (c • m) := by
    intro k
    obtain ⟨G, hG, hGe⟩ := distillOp_mul_blockEnc_local S hP hD
      (piKron_mem_blockErrors (r := e₂) fun a => hE a (k a)) hblk hsum
    obtain ⟨c, hc⟩ := hm _ (hV k)
    refine ⟨G, hG, c, ?_⟩
    calc distillOp S ΨP Dop *ᵥ (Matrix.piKronecker (fun a => Y a (k a)) *ᵥ
          ((D.blockDec J).op k *ᵥ Ψ'))
        = (distillOp S ΨP Dop * Matrix.piKronecker (fun a => E a (k a)) * blockEnc D.enc J) *ᵥ
            ((D.blockDec J).op k *ᵥ Ψ') := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, blockEnc, Matrix.piKronecker_mul,
            show (fun a => E a (k a) * D.enc.toMatrix) = fun a => Y a (k a) from
              funext fun a => (hEY a (k a)).symm]
      _ = (G * D.enc.toMatrix) *ᵥ (distillLogical S xP Mdec *ᵥ ((D.blockDec J).op k *ᵥ Ψ')) := by
          rw [hGe]
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (G * D.enc.toMatrix) *ᵥ (c • m) := by rw [hc]
  choose G hG c hc using hterm
  refine D.isFTPrep_of_eq_sum hG c ?_
  conv_lhs => rw [hrec Ψ' hmem, Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun k _ => hc k

end IdealDecoder

end Distill

end QCode

/-! ### CSS codes: transversal CNOT circuits are fault-tolerant block gates -/

namespace CSSProtocol

open QCode

variable {ι lam : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  {C : CSSCode ι} {κ : Type} [Fintype κ] [DecidableEq κ]

open Classical in
/-- **A transversal CNOT circuit is the logical CNOT circuit for every CSS code** (Section 11.3):
for an invertible block-linear map `M` of the blocks, the transversal `permMat M` acts on the
encoded blocks as the logical `permMat M`. -/
theorem transversalOp_permMat_mul_encoder {L : C.toStabCode.LogicalFrame lam}
    {u v : lam → ι → F2} (hu : ∀ j, L.xbar j = Pauli.ofX (u j))
    (hv : ∀ j, L.zbar j = Pauli.ofZ (v j)) (z : L.ZeroState) {J : Type} [Fintype J]
    [DecidableEq J] {M Minv : Matrix J J F2} (h1 : Minv * M = 1) (h2 : M * Minv = 1) :
    QCode.transversalOp (X := fun _ : ι => F2) (fun _ => permMat M F2) *
        piKronecker (fun _ : J => L.encoderMatrix z) =
      piKronecker (fun _ : J => L.encoderMatrix z) * permMat M (lam → F2) :=
  transversalOp_permMat_mul_cosetEnc (encoderMatrix_apply hu hv z) h1 h2

/-- **A faulty transversal CNOT circuit of a CSS code is a fault-tolerant gate on the blocks**
(Proposition 11.1 for the network of Protocol 13.4): arbitrary faults `Fo i` on at most `s`
positions after the transversal `permMat M`. -/
theorem transversalPerm_isFTBlockGate (F : C.toStabCode.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t : ℕ}
    (hd : C.toStabCode.DistGE (2 * t + 1)) {u v : lam → ι → F2}
    (hu : ∀ j, F.xbar j = Pauli.ofX (u j)) (hv : ∀ j, F.zbar j = Pauli.ofZ (v j)) {J : Type}
    [Fintype J] [DecidableEq J] {M Minv : Matrix J J F2} (h1 : Minv * M = 1)
    (h2 : M * Minv = 1) {Φ : Finset ι} {s : ℕ} (hΦ : Φ.card ≤ s)
    {Fo : ι → Matrix (J → F2) (J → F2) ℂ} (hF : ∀ i ∉ Φ, Fo i = 1) :
    (F.toIdealDecoder z hMin hd).IsFTBlockGate (permMat M (lam → F2))
      (QCode.transversalOp (X := fun _ : ι => F2) fun i => Fo i * permMat M F2) s :=
  (F.toIdealDecoder z hMin hd).transversal_isFTBlockGate (fun _ => permMat_unitary h1)
    (transversalOp_permMat_mul_encoder (L := F.toLogicalFrame) hu hv z h1 h2) hΦ hF

end CSSProtocol
