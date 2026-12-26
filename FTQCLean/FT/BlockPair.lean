/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.SmallSetFlipSector
import FTQCLean.FT.Noise.FaultSetBound
import FTQCLean.Symplectic.Basic

/-!
# Pairs of code blocks at the level of Pauli errors

A logical gate on a block of a CSS code is applied by teleportation (Gottesman,
`arXiv:1310.2984v3`, Section 6, after Knill): the data block and the first block of an encoded
ancilla pair undergo a transversal Bell measurement, and a correction read off the decoded
outcomes is applied to the second block. This file collects the linear algebra of a pair of
blocks used by the teleportation steps of the single-shot line and by the unencoding tower:

* `transversalCNOT`, `transversalCNOTDual`: the transversal CNOT on the bit-flip and on the
  phase-flip error vectors of the two blocks.
* `CircuitMemory.fstBlock`, `CircuitMemory.sndBlock`, `CircuitMemory.inlPart`,
  `CircuitMemory.inrPart`: the halves of an error vector and of a region of the two blocks.
* `CircuitMemory.IsPairStab`, `CircuitMemory.graphStab`: the stabilizer subspace of an ancilla
  pair matched to a correction rule, and the graph subspace of a Pauli-frame correction, which
  satisfies it (`CircuitMemory.isPairStab_graphStab`); for the identity correction it contains
  the stabilizers of the encoded Bell pair (Gottesman, Section 6, lines 441–449).
* `CircuitMemory.sumCheck`, `CircuitMemory.sumStab`: the checks and stabilizers of two sectors
  side by side, with the syndrome computed block by block (`CircuitMemory.sumCheck_mulVec`).
* `CircuitMemory.sympRegion`, `CircuitMemory.pairSymp`, `CircuitMemory.pairRegion`: the region
  of both sectors over a region of qubits, a Pauli error on two blocks as a pair of Pauli errors
  of one block, and its region (`CircuitMemory.isSupportedMod_pairSymp`).
* `SmallSetFlip.IsLocalStochasticSet.sympRegion`, `SmallSetFlip.IsLocalStochasticSet.pairRegion`:
  these regions have a local stochastic law of rate `√p` when the region of qubits has one of
  rate `p ≤ 1`.
-/

open Finset Matrix

/-! ## The transversal CNOT on error vectors -/

section TransversalCNOT

variable {ι : Type*}

/-- **The transversal CNOT on bit-flip errors**: a bit flip on a control qubit spreads to its
target, `(a, b) ↦ (a, a + b)` on the error vectors of the control and target blocks. -/
def transversalCNOT : ((ι → F2) × (ι → F2)) →ₗ[F2] (ι → F2) × (ι → F2) :=
  (LinearMap.fst F2 (ι → F2) (ι → F2)).prod
    (LinearMap.fst F2 (ι → F2) (ι → F2) + LinearMap.snd F2 (ι → F2) (ι → F2))

/-- **The transversal CNOT on phase-flip errors**: a phase flip on a target qubit spreads to its
control, `(a, b) ↦ (a + b, b)`. -/
def transversalCNOTDual : ((ι → F2) × (ι → F2)) →ₗ[F2] (ι → F2) × (ι → F2) :=
  (LinearMap.fst F2 (ι → F2) (ι → F2) + LinearMap.snd F2 (ι → F2) (ι → F2)).prod
    (LinearMap.snd F2 (ι → F2) (ι → F2))

end TransversalCNOT

namespace CircuitMemory

open SmallSetFlip

/-! ## Two blocks -/

section Blocks

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The qubits of the first block lying in a region of the disjoint union of two blocks. -/
def inlPart (J : Finset (Q ⊕ Q)) : Finset Q := univ.filter fun q ↦ Sum.inl q ∈ J

/-- The qubits of the second block lying in a region of the disjoint union of two blocks. -/
def inrPart (J : Finset (Q ⊕ Q)) : Finset Q := univ.filter fun q ↦ Sum.inr q ∈ J

omit [Fintype Q] [DecidableEq Q] in
/-- The error vector of the first of two blocks. -/
def fstBlock : (Q ⊕ Q → F2) →ₗ[F2] (Q → F2) := LinearMap.funLeft F2 F2 Sum.inl

omit [Fintype Q] [DecidableEq Q] in
/-- The error vector of the second of two blocks. -/
def sndBlock : (Q ⊕ Q → F2) →ₗ[F2] (Q → F2) := LinearMap.funLeft F2 F2 Sum.inr

omit [Fintype Q] [DecidableEq Q] in
@[simp]
theorem fstBlock_apply (p : Q ⊕ Q → F2) (q : Q) : fstBlock p q = p (Sum.inl q) := rfl

omit [Fintype Q] [DecidableEq Q] in
@[simp]
theorem sndBlock_apply (p : Q ⊕ Q → F2) (q : Q) : sndBlock p q = p (Sum.inr q) := rfl

/-- **The stabilizer subspace `Sp` of an ancilla pair matches the correction rule `corr`**
(Gottesman `1310.2984v3`, Section 6, lines 441–449: the data is teleported through the encoded
state `(I ⊗ U)(|00⟩ + |11⟩)` and a correction depending on the Bell measurement is applied to the
second block). An element `p` of `Sp` is an error of the pair that acts trivially on the ideal
ancilla state; it may be a logical operator on each block, such as `Z̄ ⊗ Z̄` on the encoded Bell
pair. The two conditions:

* `synd`: the measured half `fstBlock p` has zero syndrome, so the decoder does not see it;
* `corr_mem`: shifting an outcome `x` by `fstBlock p` and a stabilizer `s` changes the
  correction by `sndBlock p`, up to a stabilizer: the shift of the outcome is a shift of the
  Bell measurement result that the correction compensates on the output block. -/
structure IsPairStab {C : Type*} [Fintype C] (H : Matrix C Q F2) (S : Submodule F2 (Q → F2))
    (Sp : Submodule F2 (Q ⊕ Q → F2)) (corr : (Q → F2) → Q → F2) : Prop where
  /-- The measured half of an element of `Sp` has zero syndrome. -/
  synd : ∀ p ∈ Sp, H *ᵥ fstBlock p = 0
  /-- Shifting the outcome by the measured half of an element of `Sp` and a stabilizer changes
  the correction by its output half, up to a stabilizer. -/
  corr_mem : ∀ x, ∀ p ∈ Sp, ∀ s ∈ S, corr (x + fstBlock p + s) + corr x + sndBlock p ∈ S

/-- **The graph subspace of a Pauli-frame correction** `L`: the errors `p` of a pair of blocks
whose measured half has zero syndrome and whose output half equals `L` of the measured half up to
a stabilizer. For a correction `L` that preserves the stabilizers it satisfies `IsPairStab`
(`isPairStab_graphStab`); for `L = id` it contains the stabilizers of the encoded Bell pair
(Gottesman `1310.2984v3`, Section 6, lines 441–449), `Z̄ ⊗ Z̄` in the bit-flip sector. -/
def graphStab {C : Type*} [Fintype C] (H : Matrix C Q F2) (S : Submodule F2 (Q → F2))
    (L : (Q → F2) →ₗ[F2] (Q → F2)) : Submodule F2 (Q ⊕ Q → F2) where
  carrier := {p | H *ᵥ fstBlock p = 0 ∧ sndBlock p + L (fstBlock p) ∈ S}
  add_mem' {p p'} hp hp' := by
    refine ⟨by rw [map_add, mulVec_add, hp.1, hp'.1, add_zero], ?_⟩
    have e : sndBlock (p + p') + L (fstBlock (p + p')) =
        (sndBlock p + L (fstBlock p)) + (sndBlock p' + L (fstBlock p')) := by
      simp only [map_add]
      abel
    rw [e]
    exact S.add_mem hp.2 hp'.2
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' c p hp := by
    refine ⟨by rw [map_smul, mulVec_smul, hp.1, smul_zero], ?_⟩
    have e : sndBlock (c • p) + L (fstBlock (c • p)) = c • (sndBlock p + L (fstBlock p)) := by
      simp only [map_smul, smul_add]
    rw [e]
    exact S.smul_mem c hp.2

omit [DecidableEq Q] in
/-- **The graph subspace satisfies `IsPairStab`** for the correction `L` when `L` maps
stabilizers to stabilizers (Gottesman `1310.2984v3`, Section 6, lines 441–449; `L = id` is the
encoded Bell pair). -/
theorem isPairStab_graphStab {C : Type*} [Fintype C] {H : Matrix C Q F2}
    {S : Submodule F2 (Q → F2)} {L : (Q → F2) →ₗ[F2] (Q → F2)} (hL : ∀ s ∈ S, L s ∈ S) :
    IsPairStab H S (graphStab H S L) L where
  synd _ hp := hp.1
  corr_mem x p hp s hs := by
    have e : L (x + fstBlock p + s) + L x + sndBlock p = (sndBlock p + L (fstBlock p)) + L s := by
      simp only [map_add]
      ext q
      simp only [Pi.add_apply]
      ring_nf
      simp [CharTwo.two_eq_zero]
    rw [e]
    exact S.add_mem hp.2 (hL s hs)

end Blocks

/-! ## Two sectors side by side -/

section Sum

variable {Q₁ Q₂ C₁ C₂ : Type*}

/-- **The checks of the direct sum of two sectors**: the block-diagonal matrix with blocks `H₁`
and `H₂`. -/
def sumCheck (H₁ : Matrix C₁ Q₁ F2) (H₂ : Matrix C₂ Q₂ F2) : Matrix (C₁ ⊕ C₂) (Q₁ ⊕ Q₂) F2 :=
  Matrix.fromBlocks H₁ 0 0 H₂

/-- **The stabilizers of the direct sum of two sectors**: the pairs of stabilizers. -/
def sumStab (S₁ : Submodule F2 (Q₁ → F2)) (S₂ : Submodule F2 (Q₂ → F2)) :
    Submodule F2 (Q₁ ⊕ Q₂ → F2) :=
  S₁.comap (LinearMap.funLeft F2 F2 Sum.inl) ⊓ S₂.comap (LinearMap.funLeft F2 F2 Sum.inr)

/-- Membership in the stabilizers of the direct sum is membership of both blocks. -/
@[simp]
theorem sumElim_mem_sumStab {S₁ : Submodule F2 (Q₁ → F2)} {S₂ : Submodule F2 (Q₂ → F2)}
    {a : Q₁ → F2} {b : Q₂ → F2} : Sum.elim a b ∈ sumStab S₁ S₂ ↔ a ∈ S₁ ∧ b ∈ S₂ :=
  Iff.rfl

variable [Fintype Q₁] [Fintype Q₂]

/-- **The syndrome of the direct sum is computed block by block.** -/
@[simp]
theorem sumCheck_mulVec_sumElim (H₁ : Matrix C₁ Q₁ F2) (H₂ : Matrix C₂ Q₂ F2) (a : Q₁ → F2)
    (b : Q₂ → F2) : sumCheck H₁ H₂ *ᵥ Sum.elim a b = Sum.elim (H₁ *ᵥ a) (H₂ *ᵥ b) := by
  rw [sumCheck, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec,
    zero_mulVec, add_zero, zero_add]

/-- **The syndrome of the direct sum is computed block by block.** -/
theorem sumCheck_mulVec (H₁ : Matrix C₁ Q₁ F2) (H₂ : Matrix C₂ Q₂ F2) (ε : Q₁ ⊕ Q₂ → F2) :
    sumCheck H₁ H₂ *ᵥ ε = Sum.elim (H₁ *ᵥ (ε ∘ Sum.inl)) (H₂ *ᵥ (ε ∘ Sum.inr)) := by
  conv_lhs => rw [← Sum.elim_comp_inl_inr ε]
  exact sumCheck_mulVec_sumElim H₁ H₂ _ _

end Sum

/-! ## The region of both sectors -/

section Region

/-- **The region of both sectors over a region of qubits**: every qubit of `J` in the `X` and in
the `Z` sector. -/
def sympRegion {O : Type*} (J : Finset O) : Finset (O ⊕ O) := J.disjSum J

/-- A point of the doubled region is a point of `J` in either sector. -/
@[simp]
theorem mem_sympRegion {O : Type*} {J : Finset O} {x : O ⊕ O} :
    x ∈ sympRegion J ↔ Sum.elim (· ∈ J) (· ∈ J) x := by
  rcases x with x | x <;> simp [sympRegion]

/-- A point of the doubled region lies over a point of `J`. -/
theorem mem_sympRegion_iff {O : Type*} {J : Finset O} {x : O ⊕ O} :
    x ∈ sympRegion J ↔ Sum.elim id id x ∈ J := by
  rcases x with x | x <;> simp [sympRegion]

/-- The doubled region of the empty region is empty. -/
@[simp]
theorem sympRegion_empty {O : Type*} : sympRegion (∅ : Finset O) = ∅ := by
  simp [sympRegion]

/-- The doubled region is monotone. -/
theorem sympRegion_mono {O : Type*} {J J' : Finset O} (h : J ⊆ J') :
    sympRegion J ⊆ sympRegion J' :=
  disjSum_mono h h

end Region

/-! ## Two blocks of symplectic vectors -/

section Pair

variable {Q : Type*}

/-- **A symplectic vector on two blocks as a pair of symplectic vectors**: the vector with `X`
part `(x₁, x₂)` and `Z` part `(z₁, z₂)` is read as the pair `((x₁, z₁), (x₂, z₂))`, whose first
and second blocks (`fstBlock`, `sndBlock`) are the Pauli errors of the two blocks. -/
def pairSymp : Symp (Q ⊕ Q) F2 ≃ₗ[F2] ((Q ⊕ Q) ⊕ (Q ⊕ Q) → F2) :=
  LinearEquiv.funCongrLeft F2 F2 (Equiv.sumSumSumComm Q Q Q Q)

/-- The first block of `pairSymp w` is the Pauli error of `w` on the first block. -/
@[simp]
theorem fstBlock_pairSymp (w : Symp (Q ⊕ Q) F2) :
    fstBlock (pairSymp w) = Symp.mk (fstBlock (Symp.x w)) (fstBlock (Symp.z w)) := by
  funext i
  rcases i with i | i <;> rfl

/-- The second block of `pairSymp w` is the Pauli error of `w` on the second block. -/
@[simp]
theorem sndBlock_pairSymp (w : Symp (Q ⊕ Q) F2) :
    sndBlock (pairSymp w) = Symp.mk (sndBlock (Symp.x w)) (sndBlock (Symp.z w)) := by
  funext i
  rcases i with i | i <;> rfl

/-- **The region of a pair of blocks over a region of qubits**: the doubled region of `J`, read
in the coordinates of `pairSymp`. -/
def pairRegion (J : Finset (Q ⊕ Q)) : Finset ((Q ⊕ Q) ⊕ (Q ⊕ Q)) :=
  (sympRegion J).map (Equiv.sumSumSumComm Q Q Q Q).toEmbedding

/-- **Support modulo stabilizers, read in the coordinates of `pairSymp`**: a symplectic vector
on two blocks supported in the doubled region of `J` modulo the preimage of `Sp` is, after
`pairSymp`, supported in `pairRegion J` modulo `Sp`. -/
theorem isSupportedMod_pairSymp {Sp : Submodule F2 ((Q ⊕ Q) ⊕ (Q ⊕ Q) → F2)}
    {x : Symp (Q ⊕ Q) F2} {J : Finset (Q ⊕ Q)}
    (h : IsSupportedMod (Sp.comap (pairSymp (Q := Q)).toLinearMap) x (sympRegion J)) :
    IsSupportedMod Sp (pairSymp x) (pairRegion J) := by
  obtain ⟨y, hy, hP⟩ := h
  refine ⟨pairSymp y, hy, fun i hi ↦ mem_map.2 ⟨_, hP _ hi, ?_⟩⟩
  rcases i with (i | i) | (i | i) <;> rfl

end Pair

end CircuitMemory

namespace SmallSetFlip.IsLocalStochasticSet

open CircuitMemory

variable {Ω : Type*} [Fintype Ω]

/-- An image along an embedding keeps the rate of a local stochastic law (the case `k = 1` of
`IsLocalStochasticSet.image`). -/
theorem map_embedding {β γ : Type*} [Finite β] [DecidableEq β] [DecidableEq γ] {w : Ω → ℝ}
    (hw0 : ∀ ω, 0 ≤ w ω) {X : Ω → Finset β} {p : ℝ} (hX : IsLocalStochasticSet w X p)
    (hp : 0 ≤ p) (e : β ↪ γ) : IsLocalStochasticSet w (fun ω ↦ (X ω).map e) p := by
  have := Fintype.ofFinite β
  have h := hX.image hw0 hp e (k := 1) fun c ↦ card_le_one.2 fun b hb b' hb' ↦
    e.injective ((mem_filter.1 hb).2.trans (mem_filter.1 hb').2.symm)
  simp only [Nat.cast_one, one_mul] at h
  simpa only [map_eq_image] using h

/-- **The region of both sectors has a local stochastic law of rate `√p`** when the region of
qubits has one of rate `0 ≤ p ≤ 1`: a set `A` of the doubled region projects onto a set of at
least `|A| / 2` qubits of the region. -/
theorem sympRegion {O : Type*} [DecidableEq O] {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω)
    {J : Ω → Finset O} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hJ : IsLocalStochasticSet w J p) :
    IsLocalStochasticSet w (fun ω ↦ CircuitMemory.sympRegion (J ω)) (Real.sqrt p) := by
  intro A
  set A' : Finset O := A.image (Sum.elim id id) with hA'
  have hsub : A ⊆ A'.disjSum A' := by
    intro x hx
    rcases x with x | x
    · exact inl_mem_disjSum.2 (mem_image.2 ⟨.inl x, hx, rfl⟩)
    · exact inr_mem_disjSum.2 (mem_image.2 ⟨.inr x, hx, rfl⟩)
  have hcard : #A ≤ 2 * #A' := by
    have := card_le_card hsub
    rw [card_disjSum] at this
    omega
  calc ∑ ω with A ⊆ CircuitMemory.sympRegion (J ω), w ω ≤ ∑ ω with A' ⊆ J ω, w ω := by
        refine sum_le_sum_of_subset_of_nonneg (fun ω hω ↦ mem_filter.2 ⟨mem_univ _, ?_⟩)
          fun ω _ _ ↦ hw0 ω
        intro q hq
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hq
        have hxJ := (mem_filter.1 hω).2 hx
        rcases x with x | x <;> simpa using hxJ
    _ ≤ p ^ #A' := hJ A'
    _ = Real.sqrt p ^ (2 * #A') := by rw [pow_mul, Real.sq_sqrt hp0]
    _ ≤ Real.sqrt p ^ #A :=
        pow_le_pow_of_le_one (Real.sqrt_nonneg p) (Real.sqrt_le_one.2 hp1) hcard

/-- **The region of a pair of blocks has a local stochastic law of rate `√p`** when the region
of qubits has one of rate `0 ≤ p ≤ 1`. -/
theorem pairRegion {Q : Type*} [Finite Q] [DecidableEq Q] {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω)
    {J : Ω → Finset (Q ⊕ Q)} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hJ : IsLocalStochasticSet w J p) :
    IsLocalStochasticSet w (fun ω ↦ CircuitMemory.pairRegion (J ω)) (Real.sqrt p) :=
  (hJ.sympRegion hw0 hp0 hp1).map_embedding hw0 (Real.sqrt_nonneg p) _

end SmallSetFlip.IsLocalStochasticSet
