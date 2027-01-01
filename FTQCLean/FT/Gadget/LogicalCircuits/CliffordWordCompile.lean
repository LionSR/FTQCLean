/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.LogicalCircuits.CliffordWordLaw
import FTQCLean.Clifford.HierarchyLevels

/-!
# Compiling a logical Clifford circuit into teleported gates

Gottesman (arXiv:1310.2984, Section 6, l.441–447) performs a logical Clifford circuit on blocks of
logical qubits by teleporting one block at a time through the state `(I ⊗ U)|Φ⟩` of a gate `U`
acting on that block, and by transversal CNOTs between blocks. This file compiles a logical
Clifford circuit `C` on `Bd` data blocks into such a chain on the register of `Bd + 2` blocks
(the data blocks first, then two spare blocks), and identifies the output law of the chain with
the law `CliffordWord.cliffLawOn` of `C`, at the logical level.

## The compile pattern

Every step of the chain is a pair (`CliffordWord.OutPair`): the data block is teleported out to
the second spare block through a gate `U` on one block, measured with the first spare block, then
teleported back, and a transversal CNOT between two data blocks may follow. A logical gate of `C`
becomes:

* a Hadamard, a phase gate, or a CNOT inside one block: one pair whose gate is that gate on the
  block;
* a CNOT from qubit `i` of block `a` to qubit `j ≠ i` of block `b ≠ a`: three pairs, the gate
  sequence `T, CNOT_a(i, j), T, CNOT_a(i, j)` with `T` the transversal CNOT from `a` to `b`
  (`CliffordWord.crossPairs`);
* a CNOT from qubit `i` of block `a` to qubit `i` of block `b ≠ a`: the transversal CNOT if `i` is
  the only logical qubit of a block, otherwise the commutator `X, Y, X, Y` of `X = CNOT_b(k, i)`
  and `Y` the CNOT from `(a, i)` to `(b, k)` compiled as above, for some `k ≠ i`.

A final pair with the identity gate clears the spare blocks also for the empty circuit.

## Main statements

* `CliffordWord.mixedBorn_clearState_regTensor`: the spare marginal. For a product state
  `σ ⊗ τ` of the data and the spare blocks with `tr τ = 1`, the Born law with the spare blocks
  cleared reads `0` on the spare blocks and is the Born law of `σ` on the data blocks.
* `CliffordWord.outPairWord_compile`: the compiled pairs multiply to the unitary `cliffWord C`.
* `CliffordWord.outBackWord_outPairs`: the word of the out-and-back chain is the word of its pairs
  (`CliffordWord.pairWord`, any gates on the blocks of the pairs) on the data blocks, tensored with
  the identity on the spare blocks.
* `CliffordWord.mixedBorn_idealState_outPairs`: the output law of the ideal state of the chain of
  any nonempty list of pairs with any gates, from a product state of the data and the spare
  blocks; `CliffordWord.re_sum_readOut_outPairs` is the logical law of the chain with the gates of
  the circuits of the pairs.
* `CliffordWord.re_sum_readOut_compile`: **the logical compile theorem**. The signed pushforward
  of the phase-point coefficients of any input matrix `σ` (tensored with any trace-one state of
  the spare blocks) and of the teleportation states of the gates, along the linked logical run
  with every block read in its basis, is the law `cliffLawOn σ` of `C` on the data blocks, with
  the spare blocks reading `0`.
* `CliffordWord.star_mixedVec_dotProduct_eq_mixedAmp`: the Born amplitude in the mixed basis is
  the amplitude `LogicalCSS.mixedAmp` with the dot product of the bits of a block;
  `CliffordWord.cliffLaw_eq_mixedAmp` is the law of a circuit in that form.
-/

open Finset Matrix CSSTower CSSInput PhaseTeleport

namespace CliffordWord

/-! ### The data and the spare blocks -/

section Spare

variable {Bd : ℕ} {K : Type} [Fintype K] [DecidableEq K]

variable (Bd K) in
/-- The qubits of the register of `Bd` data blocks and two spare blocks (the blocks `Bd` and
`Bd + 1`), split into the qubits of the data blocks and those of the spare blocks. -/
def spareSplit : Fin (Bd + 2) × K ≃ (Fin Bd × K) ⊕ (Fin 2 × K) :=
  (Equiv.prodCongr finSumFinEquiv.symm (Equiv.refl K)).trans (Equiv.sumProdDistrib _ _ _)

omit [Fintype K] [DecidableEq K] in
@[simp] theorem spareSplit_castAdd (i : Fin Bd) (q : K) :
    spareSplit Bd K (Fin.castAdd 2 i, q) = Sum.inl (i, q) := by
  simp [spareSplit]

omit [Fintype K] [DecidableEq K] in
@[simp] theorem spareSplit_natAdd (j : Fin 2) (q : K) :
    spareSplit Bd K (Fin.natAdd Bd j, q) = Sum.inr (j, q) := by
  simp [spareSplit]

omit [Fintype K] [DecidableEq K] in
@[simp] theorem spareSplit_symm_inl (p : Fin Bd × K) :
    (spareSplit Bd K).symm (Sum.inl p) = (Fin.castAdd 2 p.1, p.2) := by
  rw [Equiv.symm_apply_eq, spareSplit_castAdd]

omit [Fintype K] [DecidableEq K] in
@[simp] theorem spareSplit_symm_inr (p : Fin 2 × K) :
    (spareSplit Bd K).symm (Sum.inr p) = (Fin.natAdd Bd p.1, p.2) := by
  rw [Equiv.symm_apply_eq, spareSplit_natAdd]

/-- **The tensor product of a state `σ` of the data blocks and a state `τ` of the spare blocks**,
on the register of `Bd + 2` blocks. -/
noncomputable def regTensor (σ : Matrix (Fin Bd × K → F2) (Fin Bd × K → F2) ℂ)
    (τ : Matrix (Fin 2 × K → F2) (Fin 2 × K → F2) ℂ) :
    Matrix (Fin (Bd + 2) × K → F2) (Fin (Bd + 2) × K → F2) ℂ :=
  (sumTensor σ τ).submatrix ((spareSplit Bd K).arrowCongr (Equiv.refl F2))
    ((spareSplit Bd K).arrowCongr (Equiv.refl F2))

omit [Fintype K] [DecidableEq K] in
/-- The entries of `σ ⊗ τ`: the entry of `σ` at the restrictions to the data blocks times the
entry of `τ` at the restrictions to the spare blocks. -/
theorem regTensor_apply (σ : Matrix (Fin Bd × K → F2) (Fin Bd × K → F2) ℂ)
    (τ : Matrix (Fin 2 × K → F2) (Fin 2 × K → F2) ℂ) (u v : Fin (Bd + 2) × K → F2) :
    regTensor σ τ u v =
      σ (fun p => u (Fin.castAdd 2 p.1, p.2)) (fun p => v (Fin.castAdd 2 p.1, p.2)) *
        τ (fun p => u (Fin.natAdd Bd p.1, p.2)) (fun p => v (Fin.natAdd Bd p.1, p.2)) := by
  simp [regTensor, sumTensor, Equiv.arrowCongr_apply]

theorem regTensor_mul (σ σ' : Matrix (Fin Bd × K → F2) (Fin Bd × K → F2) ℂ)
    (τ τ' : Matrix (Fin 2 × K → F2) (Fin 2 × K → F2) ℂ) :
    regTensor σ τ * regTensor σ' τ' = regTensor (σ * σ') (τ * τ') := by
  rw [regTensor, regTensor, submatrix_mul_equiv, sumTensor_mul, regTensor]

omit [Fintype K] [DecidableEq K] in
theorem conjTranspose_regTensor (σ : Matrix (Fin Bd × K → F2) (Fin Bd × K → F2) ℂ)
    (τ : Matrix (Fin 2 × K → F2) (Fin 2 × K → F2) ℂ) :
    (regTensor σ τ)ᴴ = regTensor σᴴ τᴴ := by
  rw [regTensor, conjTranspose_submatrix, conjTranspose_sumTensor, regTensor]

/-- **The weighted coefficients of a product state**: summing the coefficients of `σ ⊗ τ`
against a weight of the bits of the data blocks gives the weighted sum for `σ` times `tr τ`. -/
theorem sum_ppCoef_regTensor_mul (σ : Matrix (Fin Bd × K → F2) (Fin Bd × K → F2) ℂ)
    (τ : Matrix (Fin 2 × K → F2) (Fin 2 × K → F2) ℂ)
    (f : (Fin Bd × K → Bool) → (Fin Bd × K → Bool) → ℂ) :
    ∑ x, ∑ z, ppCoef (regTensor σ τ) x z *
        f (fun p => x (Fin.castAdd 2 p.1, p.2)) (fun p => z (Fin.castAdd 2 p.1, p.2)) =
      (∑ x, ∑ z, ppCoef σ x z * f x z) * trace τ := by
  have hre : ∀ F : (Fin (Bd + 2) × K → Bool) → (Fin (Bd + 2) × K → Bool) → ℂ,
      ∑ x, ∑ z, F x z = ∑ x : (Fin Bd × K) ⊕ (Fin 2 × K) → Bool, ∑ z : _ → Bool,
        F (x ∘ spareSplit Bd K) (z ∘ spareSplit Bd K) := by
    intro F
    refine (Fintype.sum_equiv ((spareSplit Bd K).arrowCongr (Equiv.refl Bool)) _ _ fun x => ?_)
    refine Fintype.sum_equiv ((spareSplit Bd K).arrowCongr (Equiv.refl Bool)) _ _ fun z => ?_
    congr 1 <;> funext p <;> simp [Equiv.arrowCongr_apply]
  rw [hre]
  simp only [regTensor, ppCoef_submatrix, Function.comp_assoc, Equiv.self_comp_symm,
    Function.comp_id, Function.comp_apply, spareSplit_castAdd]
  rw [sum_sumArrow]
  simp only [sum_sumArrow, ppCoef_sumTensor, Sum.elim_inl, trace_eq_sum_ppCoef τ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z₂ _ => ?_
  ring

omit [Fintype K] [DecidableEq K] in
/-- A data block is not a spare block. -/
theorem castAdd_ne_spare (i : Fin Bd) :
    ¬ (Fin.castAdd 2 i = Fin.natAdd Bd 0 ∨ Fin.castAdd 2 i = Fin.natAdd Bd 1) := by
  simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
  omega

omit [Fintype K] [DecidableEq K] in
/-- **The read-out with the spare blocks cleared**: it is `y` exactly when `y` vanishes on the
spare blocks and the read-out of the data blocks is the restriction of `y`. -/
theorem readOut_clearPt_spare_eq_iff (bas : Fin (Bd + 2) → Bool) (F : Fin (Bd + 2) → Symp K F2)
    (y : Fin (Bd + 2) → (K → F2) × (K → F2)) :
    readOut bas (clearPt (fun i => i = Fin.natAdd Bd 0 ∨ i = Fin.natAdd Bd 1) F) = y ↔
      (∀ j : Fin 2, y (Fin.natAdd Bd j) = 0) ∧
        readOut (fun i => bas (Fin.castAdd 2 i)) (fun i => F (Fin.castAdd 2 i)) =
          fun i => y (Fin.castAdd 2 i) := by
  rw [readOut_clearPt, funext_iff, funext_iff]
  constructor
  · intro h
    refine ⟨fun j => ?_, fun i => ?_⟩
    · have := h (Fin.natAdd Bd j)
      fin_cases j <;> simpa using this.symm
    · have := h (Fin.castAdd 2 i)
      rwa [ite_eq_right (castAdd_ne_spare i)] at this
  · rintro ⟨h1, h2⟩ i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [ite_eq_right (castAdd_ne_spare i)]
      exact h2 i
    · rw [h1 j]
      fin_cases j <;> simp

omit [Fintype K] [DecidableEq K] in
/-- The points of the data blocks of a point of the register. -/
theorem blkOf_bpt_castAdd (x z : Fin (Bd + 2) × K → Bool) (i : Fin Bd) :
    FTQCLean.Tower.blockFrame (bpt x z) (Fin.castAdd 2 i) = FTQCLean.Tower.blockFrame (bpt (fun p
      => x (Fin.castAdd 2 p.1, p.2))
      (fun p => z (Fin.castAdd 2 p.1, p.2))) i :=
  rfl

/-- **The mixed-basis Born law as weighted coefficients**: the probability of `y` is the real
part of the total coefficient of the points whose read-out is `y`. -/
theorem mixedBorn_eq_re_sum {B : ℕ} (ρ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ)
    (bas : Fin B → Bool) (y : Fin B → (K → F2) × (K → F2)) :
    mixedBorn ρ bas y = (∑ x, ∑ z, ppCoef ρ x z *
      (if readOut bas (FTQCLean.Tower.blockFrame (bpt x z)) = y then 1 else 0)).re := by
  rw [← ppPush_readOut]
  unfold ppPush
  simp only [mul_ite, mul_one, mul_zero]

/-- **The spare marginal** (Gottesman arXiv:1310.2984, Section 6, l.441–447: the spare blocks of
the teleported gates carry no outcome). Let `σ` be a matrix on the data blocks and `τ` a matrix
of trace one on the two spare blocks. Then the Born law of `σ ⊗ τ` with the spare blocks cleared
gives probability `0` to every outcome that does not read `0` on the spare blocks, and on the
others it is the Born law of `σ` on the data blocks. -/
theorem mixedBorn_clearState_regTensor (σ : Matrix (Fin Bd × K → F2) (Fin Bd × K → F2) ℂ)
    {τ : Matrix (Fin 2 × K → F2) (Fin 2 × K → F2) ℂ} (hτ : trace τ = 1)
    (bas : Fin (Bd + 2) → Bool) (y : Fin (Bd + 2) → (K → F2) × (K → F2)) :
    mixedBorn (clearState (fun i => i = Fin.natAdd Bd 0 ∨ i = Fin.natAdd Bd 1)
        (regTensor σ τ)) bas y =
      if ∀ j : Fin 2, y (Fin.natAdd Bd j) = 0 then
        mixedBorn σ (fun i => bas (Fin.castAdd 2 i)) (fun i => y (Fin.castAdd 2 i))
      else 0 := by
  rw [mixedBorn_eq_re_sum, sum_ppCoef_clearState_mul _ _ fun F => if readOut bas F = y then 1
    else 0]
  simp only [readOut_clearPt_spare_eq_iff, blkOf_bpt_castAdd]
  by_cases hy : ∀ j : Fin 2, y (Fin.natAdd Bd j) = 0
  · simp only [hy, implies_true, true_and, ite_true]
    rw [sum_ppCoef_regTensor_mul σ τ fun x z => if readOut (fun i => bas (Fin.castAdd 2 i))
      (FTQCLean.Tower.blockFrame (bpt x z)) = fun i => y (Fin.castAdd 2 i) then 1 else 0, hτ,
        mul_one,
      mixedBorn_eq_re_sum]
  · simp [hy]

end Spare

/-! ### Gates on the data blocks as gates on the register -/

section Embed

variable {Bd : ℕ} {K : Type} [Fintype K] [DecidableEq K]

/-- Every block of the register is a data block or a spare block. -/
theorem exists_castAdd_or_natAdd (i : Fin (Bd + 2)) :
    (∃ i', i = Fin.castAdd 2 i') ∨ ∃ j, i = Fin.natAdd Bd j :=
  Fin.addCases (fun i' => Or.inl ⟨i', rfl⟩) (fun j => Or.inr ⟨j, rfl⟩) i

/-- **A gate on a data block of the register** is the gate on that block of the data register,
tensored with the identity on the spare blocks. -/
theorem blockGate_castAdd (d : Fin Bd) (U : Matrix (K → F2) (K → F2) ℂ) :
    blockGate (Fin.castAdd 2 d) U = regTensor (blockGate d U) 1 := by
  ext u v
  rw [blockGate_apply, regTensor_apply, blockGate_apply, Matrix.one_apply]
  have key : (∀ p : Fin (Bd + 2) × K, p.1 ≠ Fin.castAdd 2 d → u p = v p) ↔
      (∀ p : Fin Bd × K, p.1 ≠ d → u (Fin.castAdd 2 p.1, p.2) = v (Fin.castAdd 2 p.1, p.2)) ∧
        ((fun p : Fin 2 × K => u (Fin.natAdd Bd p.1, p.2)) =
          fun p => v (Fin.natAdd Bd p.1, p.2)) := by
    constructor
    · intro h
      refine ⟨fun p hp => h _ fun e => hp (Fin.castAdd_injective _ _ e), funext fun p =>
        h _ fun e => ?_⟩
      have := congrArg Fin.val e
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    · rintro ⟨h1, h2⟩ ⟨i, q⟩ hi
      obtain ⟨i', rfl⟩ | ⟨j, rfl⟩ := exists_castAdd_or_natAdd i
      · exact h1 (i', q) fun e => hi (congrArg (Fin.castAdd 2) e)
      · exact congrFun h2 (j, q)
  by_cases h : ∀ p : Fin (Bd + 2) × K, p.1 ≠ Fin.castAdd 2 d → u p = v p
  · rw [ite_eq_left h, ite_eq_left (key.1 h).1, ite_eq_left (key.1 h).2, mul_one]
  · rw [ite_eq_right h]
    by_cases h1 : ∀ p : Fin Bd × K, p.1 ≠ d → u (Fin.castAdd 2 p.1, p.2) =
        v (Fin.castAdd 2 p.1, p.2)
    · rw [ite_eq_left h1, ite_eq_right fun h2 => h (key.2 ⟨h1, h2⟩), mul_zero]
    · rw [ite_eq_right h1, zero_mul]

omit [Fintype K] [DecidableEq K] in
/-- The transversal CNOT of a link on the bits of the blocks. -/
theorem linkEquiv_apply {B : ℕ} (e : Fin B × Fin B) (x : Fin B × K → F2) (p : Fin B × K) :
    SingleShotBlocks.TeleChain.linkEquiv e x p =
      if p.1 = e.2 ∧ e.1 ≠ e.2 then x p + x (e.1, p.2) else x p :=
  rfl

omit [DecidableEq K] in
/-- **A transversal CNOT between two data blocks of the register** is the transversal CNOT of
the data register, tensored with the identity on the spare blocks. -/
theorem permMat_linkEquiv_castAdd (a b : Fin Bd) :
    LogicalTeleport.permMat
        (SingleShotBlocks.TeleChain.linkEquiv (K := K) (Fin.castAdd 2 a, Fin.castAdd 2 b)) =
      regTensor (LogicalTeleport.permMat (SingleShotBlocks.TeleChain.linkEquiv (a, b))) 1 := by
  ext u v
  simp only [regTensor_apply, LogicalTeleport.permMat, of_apply, Matrix.one_apply]
  have hd : ∀ i q, SingleShotBlocks.TeleChain.linkEquiv (K := K)
      (Fin.castAdd 2 a, Fin.castAdd 2 b) v (Fin.castAdd 2 i, q) =
      SingleShotBlocks.TeleChain.linkEquiv (a, b) (fun p => v (Fin.castAdd 2 p.1, p.2)) (i, q) := by
    intro i q
    simp only [linkEquiv_apply, Fin.castAdd_inj, ne_eq]
  have hs : ∀ j q, SingleShotBlocks.TeleChain.linkEquiv (K := K)
      (Fin.castAdd 2 a, Fin.castAdd 2 b) v (Fin.natAdd Bd j, q) = v (Fin.natAdd Bd j, q) := by
    intro j q
    rw [linkEquiv_apply, ite_eq_right]
    rintro ⟨e, -⟩
    have := congrArg Fin.val e
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  have key : u = SingleShotBlocks.TeleChain.linkEquiv (Fin.castAdd 2 a, Fin.castAdd 2 b) v ↔
      (fun p : Fin Bd × K => u (Fin.castAdd 2 p.1, p.2)) =
        SingleShotBlocks.TeleChain.linkEquiv (a, b) (fun p => v (Fin.castAdd 2 p.1, p.2)) ∧
        ((fun p : Fin 2 × K => u (Fin.natAdd Bd p.1, p.2)) =
          fun p => v (Fin.natAdd Bd p.1, p.2)) := by
    constructor
    · rintro rfl
      exact ⟨funext fun p => hd p.1 p.2, funext fun p => hs p.1 p.2⟩
    · rintro ⟨h1, h2⟩
      funext ⟨i, q⟩
      obtain ⟨i', rfl⟩ | ⟨j, rfl⟩ := exists_castAdd_or_natAdd i
      · rw [hd]
        exact congrFun h1 (i', q)
      · rw [hs]
        exact congrFun h2 (j, q)
  by_cases h : u = SingleShotBlocks.TeleChain.linkEquiv (Fin.castAdd 2 a, Fin.castAdd 2 b) v
  · rw [ite_eq_left h, ite_eq_left (key.1 h).1, ite_eq_left (key.1 h).2, mul_one]
  · rw [ite_eq_right h]
    by_cases h1 : (fun p : Fin Bd × K => u (Fin.castAdd 2 p.1, p.2)) =
        SingleShotBlocks.TeleChain.linkEquiv (a, b) (fun p => v (Fin.castAdd 2 p.1, p.2))
    · rw [ite_eq_left h1, ite_eq_right fun h2 => h (key.2 ⟨h1, h2⟩), mul_zero]
    · rw [ite_eq_right h1, zero_mul]

omit [DecidableEq K] in
/-- The identity on the register is the identity on the data blocks tensored with the identity on
the spare blocks. -/
theorem regTensor_one_one : regTensor (1 : Matrix (Fin Bd × K → F2) (Fin Bd × K → F2) ℂ)
    (1 : Matrix (Fin 2 × K → F2) (Fin 2 × K → F2) ℂ) = 1 := by
  ext u v
  rw [regTensor_apply, Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases h : u = v
  · subst h
    simp
  · have hs : ¬ ((fun p : Fin Bd × K => u (Fin.castAdd 2 p.1, p.2)) =
        fun p => v (Fin.castAdd 2 p.1, p.2)) ∨ ¬ ((fun p : Fin 2 × K => u (Fin.natAdd Bd p.1, p.2))
          = fun p => v (Fin.natAdd Bd p.1, p.2)) := by
      by_contra hc
      push Not at hc
      refine h (funext fun ⟨i, q⟩ => ?_)
      obtain ⟨i', rfl⟩ | ⟨j, rfl⟩ := exists_castAdd_or_natAdd i
      exacts [congrFun hc.1 (i', q), congrFun hc.2 (j, q)]
    rcases hs with hs | hs <;> simp [hs, h]

end Embed

/-! ### The pairs of a compiled circuit -/

section Pairs

variable {Bd : ℕ} {K : Type} [Fintype K] [DecidableEq K]

/-- **One out-and-back pair of a compiled chain** (Gottesman arXiv:1310.2984, Section 6,
l.441–447): the data block `blk` is teleported out to a spare block through the gate `gate`, a
circuit of elementary gates on one block, and back; then the transversal CNOT `link` between two
distinct data blocks follows, if any. -/
structure OutPair (Bd : ℕ) (K : Type) where
  /-- The data block teleported through the gate. -/
  blk : Fin Bd
  /-- The gate on the block. -/
  gate : CliffordCircuit K
  /-- The transversal CNOT `(control, target)` after the pair, if any. -/
  link : Option (Fin Bd × Fin Bd)
  link_ne : ∀ e, link = some e → e.1 ≠ e.2

/-- The unitary of an optional transversal CNOT on the data register. -/
noncomputable def optLinkMat (l : Option (Fin Bd × Fin Bd)) :
    Matrix (Fin Bd × K → F2) (Fin Bd × K → F2) ℂ :=
  l.elim 1 fun e => LogicalTeleport.permMat (SingleShotBlocks.TeleChain.linkEquiv e)

/-- **The unitary of a pair** on the data register: the gate on its block, then its link. -/
noncomputable def OutPair.mat (p : OutPair Bd K) : Matrix (Fin Bd × K → F2) (Fin Bd × K → F2) ℂ :=
  optLinkMat p.link * blockGate p.blk (CliffordCircuit.toMatrix p.gate)

/-- **The unitary of a list of pairs** on the data register, the first pair rightmost. -/
noncomputable def outPairWord : List (OutPair Bd K) → Matrix (Fin Bd × K → F2) (Fin Bd × K → F2) ℂ
  | [] => 1
  | p :: P => outPairWord P * p.mat

theorem outPairWord_append (P P' : List (OutPair Bd K)) :
    outPairWord (P ++ P') = outPairWord P' * outPairWord P := by
  induction P with
  | nil => simp [outPairWord]
  | cons p P ih => rw [List.cons_append, outPairWord, ih, outPairWord, Matrix.mul_assoc]

/-- **The unitary of a list of pairs with the gates `W`** on the data register: pair `j` applies
the matrix `W j` on its block in place of the matrix of its circuit, then its link; the first pair
rightmost. -/
noncomputable def pairWord : List (OutPair Bd K) → (ℕ → Matrix (K → F2) (K → F2) ℂ) →
    Matrix (Fin Bd × K → F2) (Fin Bd × K → F2) ℂ
  | [], _ => 1
  | p :: P, W => pairWord P (fun j => W (j + 1)) * (optLinkMat p.link * blockGate p.blk (W 0))

theorem pairWord_append (P P' : List (OutPair Bd K)) (W : ℕ → Matrix (K → F2) (K → F2) ℂ) :
    pairWord (P ++ P') W = pairWord P' (fun j => W (j + P.length)) * pairWord P W := by
  induction P generalizing W with
  | nil => simp [pairWord]
  | cons p P ih =>
    rw [List.cons_append, pairWord, ih, pairWord, Matrix.mul_assoc]
    simp only [List.length_cons, add_assoc]

/-- The unitary of a list of pairs depends only on the gates of its pairs. -/
theorem pairWord_congr (P : List (OutPair Bd K)) {W W' : ℕ → Matrix (K → F2) (K → F2) ℂ}
    (h : ∀ j < P.length, W j = W' j) : pairWord P W = pairWord P W' := by
  induction P generalizing W W' with
  | nil => rfl
  | cons p P ih =>
    rw [pairWord, pairWord, ih fun j hj => h (j + 1) (by simp; omega),
      h 0 (by simp)]

/-- The unitary of a list of pairs is its unitary with the matrices of the circuits of the
pairs. -/
theorem outPairWord_eq_pairWord (P : List (OutPair Bd K)) :
    outPairWord P = pairWord P fun j =>
      if h : j < P.length then CliffordCircuit.toMatrix P[j].gate else 1 := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    rw [outPairWord, pairWord, ih, OutPair.mat]
    congr 1
    exact pairWord_congr P fun j hj => by simp [hj]

omit [DecidableEq K] in
/-- The transversal CNOT is the permutation matrix of its map of the bits. -/
theorem permMat_linkEquiv_eq {B : ℕ} (e : Fin B × Fin B) :
    LogicalTeleport.permMat (SingleShotBlocks.TeleChain.linkEquiv (K := K) e) =
      Clifford.permMat (SingleShotBlocks.TeleChain.linkEquiv e) :=
  rfl

/-- **The pairs of a CNOT between two blocks and two qubits** `(a, i) → (b, j)`, `a ≠ b`,
`i ≠ j`: the gate sequence `T, CNOT_a(i, j), T, CNOT_a(i, j)`, `T` the transversal CNOT from `a`
to `b`. -/
def crossPairs (a b : Fin Bd) (hab : a ≠ b) (i j : K) (hij : i ≠ j) : List (OutPair Bd K) :=
  [⟨a, [], some (a, b), fun _ he => Option.some_inj.1 he ▸ hab⟩,
    ⟨a, [.CNOT i j hij], some (a, b), fun _ he => Option.some_inj.1 he ▸ hab⟩,
    ⟨a, [.CNOT i j hij], none, fun _ he => nomatch he⟩]

/-- **The cross pattern** (Gottesman arXiv:1310.2984, Section 6, l.443): the gate sequence
`T, CNOT_a(i, j), T, CNOT_a(i, j)` is the CNOT from `(a, i)` to `(b, j)`. -/
theorem outPairWord_crossPairs {a b : Fin Bd} (hab : a ≠ b) {i j : K} (hij : i ≠ j) :
    outPairWord (crossPairs a b hab i j hij) = Clifford.cnot (a, i) (b, j) := by
  simp only [crossPairs, outPairWord, OutPair.mat, optLinkMat, Option.elim, CliffordGate.toMatrix,
    CliffordCircuit.toMatrix, blockGate_one, blockGate_cnot, Matrix.one_mul, Matrix.mul_one]
  rw [permMat_linkEquiv_eq, Clifford.cnot_eq_permMat, Clifford.cnot_eq_permMat,
    Clifford.permMat_mul_permMat, Clifford.permMat_mul_permMat, Clifford.permMat_mul_permMat]
  congr 1
  funext s p
  obtain ⟨c, k⟩ := p
  simp only [Function.comp_apply, linkEquiv_apply, Function.update_apply, Prod.mk.injEq, ne_eq]
  by_cases hc : c = b <;> by_cases hca : c = a <;> by_cases hk : k = j <;> by_cases hki : k = i <;>
    subst_vars <;> simp_all <;> ring_nf <;> simp [CharTwo.two_eq_zero]

/-- **The pairs of a CNOT between two blocks and one qubit** `(a, i) → (b, i)`, `a ≠ b`, through
another qubit `k ≠ i`: the commutator `X, Y, X, Y` of `X` the CNOT from `(b, k)` to `(b, i)` and
`Y` the CNOT from `(a, i)` to `(b, k)` compiled by `crossPairs`. -/
def samePairs (a b : Fin Bd) (hab : a ≠ b) (i k : K) (hk : k ≠ i) : List (OutPair Bd K) :=
  [⟨b, [.CNOT k i hk], none, fun _ he => nomatch he⟩] ++ crossPairs a b hab i k hk.symm ++
    ([⟨b, [.CNOT k i hk], none, fun _ he => nomatch he⟩] ++ crossPairs a b hab i k hk.symm)

/-- **The commutator pattern**: the gate sequence `X, Y, X, Y` is the CNOT from `(a, i)` to
`(b, i)`. -/
theorem outPairWord_samePairs {a b : Fin Bd} (hab : a ≠ b) {i k : K} (hk : k ≠ i) :
    outPairWord (samePairs a b hab i k hk) = Clifford.cnot (a, i) (b, i) := by
  simp only [samePairs, outPairWord_append, outPairWord_crossPairs, outPairWord, OutPair.mat,
    optLinkMat, Option.elim, CliffordGate.toMatrix, CliffordCircuit.toMatrix, blockGate_cnot,
    Matrix.one_mul]
  simp only [Clifford.cnot_eq_permMat, Clifford.permMat_mul_permMat]
  congr 1
  funext s p
  obtain ⟨c, q⟩ := p
  simp only [Function.comp_apply, Function.update_apply, Prod.mk.injEq]
  by_cases hc : c = b <;> by_cases hqi : q = i <;> by_cases hqk : q = k <;>
    subst_vars <;> simp_all <;> ring_nf <;> simp [CharTwo.two_eq_zero]

/-- The CNOT from `(a, i)` to `(b, i)` is the transversal CNOT from `a` to `b` when `i` is the
only logical qubit of a block. -/
theorem permMat_linkEquiv_of_subsingleton {a b : Fin Bd} (hab : a ≠ b) {i : K}
    (hK : ∀ k : K, k = i) :
    LogicalTeleport.permMat (SingleShotBlocks.TeleChain.linkEquiv (K := K) (a, b)) =
      Clifford.cnot (a, i) (b, i) := by
  rw [permMat_linkEquiv_eq, Clifford.cnot_eq_permMat]
  congr 1
  funext s p
  obtain ⟨c, q⟩ := p
  obtain rfl := hK q
  simp only [linkEquiv_apply, Function.update_apply, Prod.mk.injEq, and_true, ne_eq, hab,
    not_false_eq_true]
  by_cases hc : c = b <;> simp [hc]

/-- **The pairs of one step of a logical Clifford circuit** (Gottesman arXiv:1310.2984,
Section 6, l.441–447): a Hadamard, a phase gate or a CNOT within one block is one pair with that
gate on the block; a CNOT between two blocks is `crossPairs` for two distinct qubits, `samePairs`
for one qubit when a block has another logical qubit, and the transversal CNOT otherwise. -/
noncomputable def compileStep : CliffStep Bd K → List (OutPair Bd K)
  | .had q => [⟨q.1, [.H q.2], none, fun _ he => nomatch he⟩]
  | .phase q => [⟨q.1, [.S q.2], none, fun _ he => nomatch he⟩]
  | .cnot c t h =>
    if hb : c.1 = t.1 then
      [⟨c.1, [.CNOT c.2 t.2 fun e => h (Prod.ext hb e)], none, fun _ he => nomatch he⟩]
    else if hq : c.2 = t.2 then
      if hK : ∃ k, k ≠ c.2 then samePairs c.1 t.1 hb c.2 hK.choose hK.choose_spec
      else [⟨c.1, [], some (c.1, t.1), fun _ he => Option.some_inj.1 he ▸ hb⟩]
    else crossPairs c.1 t.1 hb c.2 t.2 hq

/-- **The pairs of a step multiply to its gate.** -/
theorem outPairWord_compileStep (s : CliffStep Bd K) :
    outPairWord (compileStep s) = CliffordCircuit.toMatrix [s.gate] := by
  cases s with
  | had q =>
    simp [compileStep, outPairWord, OutPair.mat, optLinkMat, CliffordCircuit.toMatrix,
      CliffordGate.toMatrix, CliffStep.gate, blockGate_hadamard]
  | phase q =>
    simp [compileStep, outPairWord, OutPair.mat, optLinkMat, CliffordCircuit.toMatrix,
      CliffordGate.toMatrix, CliffStep.gate, blockGate_phaseGate]
  | cnot c t h =>
    obtain ⟨a, i⟩ := c
    obtain ⟨b, j⟩ := t
    simp only [compileStep, CliffStep.gate, CliffordCircuit.toMatrix, CliffordGate.toMatrix,
      Matrix.one_mul]
    by_cases hb : a = b
    · subst hb
      simp [outPairWord, OutPair.mat, optLinkMat, CliffordCircuit.toMatrix, CliffordGate.toMatrix,
        blockGate_cnot]
    · rw [dite_eq_right hb]
      by_cases hq : i = j
      · subst hq
        rw [dite_eq_left rfl]
        by_cases hK : ∃ k, k ≠ i
        · rw [dite_eq_left hK, outPairWord_samePairs]
        · rw [dite_eq_right hK]
          push Not at hK
          simp [outPairWord, OutPair.mat, optLinkMat, CliffordCircuit.toMatrix, blockGate_one,
            permMat_linkEquiv_of_subsingleton hb hK]
      · rw [dite_eq_right hq, outPairWord_crossPairs]

/-- **The compiled pairs of a logical Clifford circuit**: the pairs of its steps, then one pair
with the identity gate on data block `0`, which clears the spare blocks also for the empty
circuit. -/
noncomputable def compileCliff (hBd : 0 < Bd) (C : List (CliffStep Bd K)) : List (OutPair Bd K) :=
  C.flatMap compileStep ++ [⟨⟨0, hBd⟩, [], none, fun _ he => nomatch he⟩]

theorem compileCliff_ne_nil (hBd : 0 < Bd) (C : List (CliffStep Bd K)) :
    compileCliff hBd C ≠ [] := by
  simp [compileCliff]

/-- **The compiled pairs multiply to the unitary of the circuit** (Gottesman arXiv:1310.2984,
Section 6, l.441–447). -/
theorem outPairWord_compile (hBd : 0 < Bd) (C : List (CliffStep Bd K)) :
    outPairWord (compileCliff hBd C) = cliffWord C := by
  rw [compileCliff, outPairWord_append]
  have hlast : outPairWord [(⟨⟨0, hBd⟩, [], none, fun _ he => nomatch he⟩ : OutPair Bd K)] = 1 := by
    simp [outPairWord, OutPair.mat, optLinkMat, CliffordCircuit.toMatrix, blockGate_one]
  rw [hlast, Matrix.one_mul]
  induction C with
  | nil => rfl
  | cons s C ih =>
    rw [List.flatMap_cons, outPairWord_append, ih, outPairWord_compileStep]
    simp [cliffWord, CliffordCircuit.toMatrix]

end Pairs

/-! ### The chain of the pairs -/

section Chain

open SingleShotBlocks SingleShotBlocks.TeleChain

variable {Bd : ℕ} {K : Type} [Fintype K] [DecidableEq K]

/-- The teleportation of data block `d` out to the spare block `Bd + 1`, measured with the spare
block `Bd`. -/
def outTele (d : Fin Bd) : TeleGate (Bd + 2) where
  data := Fin.castAdd 2 d
  anc₁ := Fin.natAdd Bd 0
  anc₂ := Fin.natAdd Bd 1
  data_ne_anc₁ := fun e => castAdd_ne_spare d (Or.inl e)
  data_ne_anc₂ := fun e => castAdd_ne_spare d (Or.inr e)
  anc₁_ne_anc₂ := by simp [Fin.ext_iff]

/-- The teleportation from the spare block `Bd + 1` back onto data block `d`, measured with the
spare block `Bd`. -/
def backTele (d : Fin Bd) : TeleGate (Bd + 2) where
  data := Fin.natAdd Bd 1
  anc₁ := Fin.natAdd Bd 0
  anc₂ := Fin.castAdd 2 d
  data_ne_anc₁ := by simp [Fin.ext_iff]
  data_ne_anc₂ := fun e => castAdd_ne_spare d (Or.inr e.symm)
  anc₁_ne_anc₂ := fun e => castAdd_ne_spare d (Or.inl e.symm)

/-- **The teleported gates of the chain of the pairs `P`** (Gottesman arXiv:1310.2984, Section 6,
l.441–447): step `2 m` teleports the block of pair `m` out, step `2 m + 1` teleports it back. -/
def outPairTele (P : List (OutPair Bd K)) (k : Fin (2 * P.length)) : TeleGate (Bd + 2) :=
  if (k : ℕ) % 2 = 0 then outTele (P[(k : ℕ) / 2]'(by have := k.isLt; omega)).blk
  else backTele (P[(k : ℕ) / 2]'(by have := k.isLt; omega)).blk

/-- **The links of the chain of the pairs `P`**: after step `2 m + 1` the link of pair `m`, between
the corresponding data blocks of the register; no link after the even steps. -/
def outPairLink (P : List (OutPair Bd K)) (k : Fin (2 * P.length)) :
    Option (Fin (Bd + 2) × Fin (Bd + 2)) :=
  if (k : ℕ) % 2 = 0 then none
  else (P[(k : ℕ) / 2]'(by have := k.isLt; omega)).link.map
    fun e => (Fin.castAdd 2 e.1, Fin.castAdd 2 e.2)

/-- **The gates of the chain of the pairs `P`**: step `2 m` the gate of pair `m`, step `2 m + 1`
the identity. -/
def outPairGate (P : List (OutPair Bd K)) (k : Fin (2 * P.length)) : CliffordCircuit K :=
  if (k : ℕ) % 2 = 0 then (P[(k : ℕ) / 2]'(by have := k.isLt; omega)).gate else []

omit [Fintype K] [DecidableEq K] in
theorem outPairTele_even (P : List (OutPair Bd K)) {m : ℕ} (h : 2 * m < 2 * P.length) :
    outPairTele P ⟨2 * m, h⟩ = outTele (P[m]'(by omega)).blk := by
  simp [outPairTele]

omit [Fintype K] [DecidableEq K] in
theorem outPairTele_odd (P : List (OutPair Bd K)) {m : ℕ} (h : 2 * m + 1 < 2 * P.length) :
    outPairTele P ⟨2 * m + 1, h⟩ = backTele (P[m]'(by omega)).blk := by
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  simp only [outPairTele, h1, h2]
  rfl

omit [Fintype K] [DecidableEq K] in
theorem outPairLink_even (P : List (OutPair Bd K)) {m : ℕ} (h : 2 * m < 2 * P.length) :
    outPairLink P ⟨2 * m, h⟩ = none := by
  simp [outPairLink]

omit [Fintype K] [DecidableEq K] in
theorem outPairLink_odd (P : List (OutPair Bd K)) {m : ℕ} (h : 2 * m + 1 < 2 * P.length) :
    outPairLink P ⟨2 * m + 1, h⟩ =
      (P[m]'(by omega)).link.map fun e => (Fin.castAdd 2 e.1, Fin.castAdd 2 e.2) := by
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  simp only [outPairLink, h1, h2]
  rfl

omit [Fintype K] [DecidableEq K] in
theorem outPairGate_even (P : List (OutPair Bd K)) {m : ℕ} (h : 2 * m < 2 * P.length) :
    outPairGate P ⟨2 * m, h⟩ = (P[m]'(by omega)).gate := by
  simp [outPairGate]

omit [Fintype K] [DecidableEq K] in
theorem outPairGate_odd (P : List (OutPair Bd K)) {m : ℕ} (h : 2 * m + 1 < 2 * P.length) :
    outPairGate P ⟨2 * m + 1, h⟩ = [] := by
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  simp [outPairGate, h1]

omit [Fintype K] [DecidableEq K] in
/-- **The links of the chain join two distinct data blocks**: the two blocks are distinct (the
hypothesis `link_ne` of a chain) and neither is a spare block. -/
theorem outPairLink_spec (P : List (OutPair Bd K)) {k : Fin (2 * P.length)}
    {e : Fin (Bd + 2) × Fin (Bd + 2)} (h : outPairLink P k = some e) :
    e.1 ≠ e.2 ∧ ¬ (e.1 = Fin.natAdd Bd 0 ∨ e.1 = Fin.natAdd Bd 1) ∧
      ¬ (e.2 = Fin.natAdd Bd 0 ∨ e.2 = Fin.natAdd Bd 1) := by
  unfold outPairLink at h
  split_ifs at h
  obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨fun h' => (P[(k : ℕ) / 2]'(by have := k.isLt; omega)).link_ne e' he'
    (Fin.castAdd_injective _ _ h'), castAdd_ne_spare _, castAdd_ne_spare _⟩

omit [DecidableEq K] in
/-- **The chain of the pairs teleports every gate out to a spare block and back**
(`CliffordWord.OutBack`, Gottesman arXiv:1310.2984, Section 6, l.441–447), for any gates that
are the identity at the odd steps. -/
theorem outBack_outPairs {T : ℕ} (P : List (OutPair Bd K))
    (C : TeleChain (Bd + 2) T (2 * P.length)) (hg : C.gate = outPairTele P)
    (hl : C.link = outPairLink P) {U : Fin (2 * P.length) → Matrix (K → F2) (K → F2) ℂ}
    (hU : ∀ m (h : 2 * m + 1 < 2 * P.length), U ⟨2 * m + 1, h⟩ = 1) :
    OutBack C U (Fin.natAdd Bd 0) (Fin.natAdd Bd 1) where
  out_anc₁ m h := by rw [hg, outPairTele_even]; rfl
  out_anc₂ m h := by rw [hg, outPairTele_even]; rfl
  out_link m h := by rw [hl, outPairLink_even]
  back_data m h := by rw [hg, outPairTele_odd]; rfl
  back_anc₁ m h := by rw [hg, outPairTele_odd]; rfl
  back_anc₂ m h := by rw [hg, outPairTele_odd, outPairTele_even]; rfl
  back_gate m h := hU m h

omit [DecidableEq K] in
/-- The unitary of the link of step `2 m + 1` of the chain of the pairs is the link of pair `m`,
tensored with the identity on the spare blocks. -/
theorem linkUni_outPairs {T : ℕ} (P : List (OutPair Bd K))
    (C : TeleChain (Bd + 2) T (2 * P.length)) (hl : C.link = outPairLink P) {m : ℕ}
    (h : 2 * m + 1 < 2 * P.length) :
    linkUni C (linkEquiv (K := K)) ⟨2 * m + 1, h⟩ =
      regTensor (optLinkMat (K := K) (P[m]'(by omega)).link) 1 := by
  unfold linkUni
  rw [hl, outPairLink_odd]
  rcases (P[m]'(by omega)).link with _ | e
  · simp [optLinkMat, regTensor_one_one]
  · simp [optLinkMat, permMat_linkEquiv_castAdd]

/-- **The word of the chain of the pairs** (Gottesman arXiv:1310.2984, Section 6, l.441–447):
if the gate of step `2 j` is `W j`, then after `m` pairs of steps the word of the gates and links
of the chain (`CliffordWord.outBackWord`) is the unitary `pairWord` of the first `m` pairs with
the gates `W` on the data blocks, tensored with the identity on the spare blocks. -/
theorem outBackWord_outPairs {T : ℕ} (P : List (OutPair Bd K))
    (C : TeleChain (Bd + 2) T (2 * P.length)) (hg : C.gate = outPairTele P)
    (hl : C.link = outPairLink P) {U : Fin (2 * P.length) → Matrix (K → F2) (K → F2) ℂ}
    {W : ℕ → Matrix (K → F2) (K → F2) ℂ}
    (hW : ∀ m (h : 2 * m < 2 * P.length), U ⟨2 * m, h⟩ = W m) :
    ∀ m, m ≤ P.length → outBackWord C U linkEquiv m = regTensor (pairWord (P.take m) W) 1 := by
  intro m
  induction m with
  | zero => intro _; simp [outBackWord, pairWord, regTensor_one_one]
  | succ m ih =>
    intro hm
    have h : 2 * m + 1 < 2 * P.length := by omega
    rw [outBackWord, dite_eq_left h, ih (by omega), List.take_succ_eq_append_getElem (by omega),
      pairWord_append, linkUni_outPairs P C hl h, hg, outPairTele_even, hW m (by omega),
      List.length_take_of_le (by omega)]
    simp only [pairWord, zero_add, Matrix.one_mul, outTele, blockGate_castAdd, regTensor_mul,
      Matrix.mul_one, Matrix.mul_assoc]

end Chain

/-! ### The logical law of the compiled chain -/

section Law

open SingleShotBlocks SingleShotBlocks.TeleChain

variable {Bd : ℕ} {K : Type} [Fintype K] [DecidableEq K]

/-- **The output law of the ideal state of the chain of the pairs** (Gottesman arXiv:1310.2984,
Section 6, l.441–447). Let `P` be a nonempty list of pairs and `C` a chain on the register of
`Bd + 2` blocks with the teleported gates `outPairTele P` and the links `outPairLink P`, with any
gates `U` that are the identity at the odd steps and `W j` at step `2 j`. Start from `σ ⊗ τ`, `σ`
a matrix on the data blocks and `τ` a matrix of trace one on the spare blocks. Then the Born law
of the ideal state after the chain gives probability `0` to every outcome not reading `0` on the
spare blocks, and on the others it is the Born law of `W σ W†` on the data blocks, `W` the unitary
`pairWord P W` of the pairs with the gates `W`. -/
theorem mixedBorn_idealState_outPairs {T : ℕ} (P : List (OutPair Bd K)) (hP : P ≠ [])
    (C : TeleChain (Bd + 2) T (2 * P.length)) (hg : C.gate = outPairTele P)
    (hl : C.link = outPairLink P) {U : Fin (2 * P.length) → Matrix (K → F2) (K → F2) ℂ}
    (hU : ∀ m (h : 2 * m + 1 < 2 * P.length), U ⟨2 * m + 1, h⟩ = 1)
    {W : ℕ → Matrix (K → F2) (K → F2) ℂ}
    (hW : ∀ m (h : 2 * m < 2 * P.length), U ⟨2 * m, h⟩ = W m)
    (σ : Matrix (Fin Bd × K → F2) (Fin Bd × K → F2) ℂ)
    {τ : Matrix (Fin 2 × K → F2) (Fin 2 × K → F2) ℂ} (hτ : trace τ = 1)
    (bas : Fin (Bd + 2) → Bool) (y : Fin (Bd + 2) → (K → F2) × (K → F2)) :
    mixedBorn (C.idealState U linkEquiv (regTensor σ τ) (2 * P.length)) bas y =
      if ∀ j : Fin 2, y (Fin.natAdd Bd j) = 0 then
        mixedBorn (pairWord P W * σ * (pairWord P W)ᴴ) (fun i => bas (Fin.castAdd 2 i))
          (fun i => y (Fin.castAdd 2 i))
      else 0 := by
  have hlk : ∀ k e, C.link k = some e → ∀ p,
      FTQCLean.Tower.blockFrame (LogicalTeleport.permFrame (linkEquiv (K := K) e) p) =
        linkSymp e (FTQCLean.Tower.blockFrame p) :=
    fun k e he p => blkOf_permFrame_linkEquiv (C.link_ne k e he) p
  have hcl : ∀ k e, C.link k = some e → ∀ F : Fin (Bd + 2) → Symp K F2,
      linkSymp e (clearPt (fun i => i = Fin.natAdd Bd 0 ∨ i = Fin.natAdd Bd 1) F) =
        clearPt (fun i => i = Fin.natAdd Bd 0 ∨ i = Fin.natAdd Bd 1) (linkSymp e F) := by
    intro k e he F
    rw [hl] at he
    obtain ⟨-, h1, h2⟩ := outPairLink_spec P he
    exact linkSymp_clearPt _ h1 h2 F
  obtain ⟨m, hm⟩ : ∃ m, P.length = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (fun h => hP (List.length_eq_zero_iff.1 h))
  have e : C.idealState U linkEquiv (regTensor σ τ) (2 * P.length) =
      C.idealState U linkEquiv (regTensor σ τ) (2 * m + 2) := by
    congr 1
    omega
  rw [e, idealState_outBack C hlk (outBack_outPairs P C hg hl hU) hcl _ m (by omega),
    outBackWord_outPairs P C hg hl hW (m + 1) (by omega), List.take_of_length_le (by omega),
    conjTranspose_regTensor, regTensor_mul, regTensor_mul, conjTranspose_one, Matrix.one_mul,
    Matrix.mul_one, mixedBorn_clearState_regTensor _ hτ]

/-- **The logical law of the chain of the pairs** (Gottesman arXiv:1310.2984, Section 6,
l.441–447). Let `P` be a nonempty list of pairs and `C` a chain on the register of `Bd + 2`
blocks with the teleported gates `outPairTele P` and the links `outPairLink P`. Start from
`σ ⊗ τ`, `σ` a matrix on the data blocks and `τ` a matrix of trace one on the spare blocks. Then
the signed pushforward of the products of the coefficients of `σ ⊗ τ` and of the vectorization
states of the gates, along the linked logical run of the chain with every block read in its basis
(`TeleChain.re_sum_readOut_eq_mixedBorn`), gives probability `0` to every outcome not reading `0`
on the spare blocks, and on the others it is the Born law of `W σ W†` on the data blocks, `W` the
unitary of the pairs. -/
theorem re_sum_readOut_outPairs {T : ℕ} (P : List (OutPair Bd K)) (hP : P ≠ [])
    (C : TeleChain (Bd + 2) T (2 * P.length)) (hg : C.gate = outPairTele P)
    (hl : C.link = outPairLink P) (σ : Matrix (Fin Bd × K → F2) (Fin Bd × K → F2) ℂ)
    {τ : Matrix (Fin 2 × K → F2) (Fin 2 × K → F2) ℂ} (hτ : trace τ = 1)
    (bas : Fin (Bd + 2) → Bool) (y : Fin (Bd + 2) → (K → F2) × (K → F2)) :
    (∑ x, ∑ z, ppCoef (regTensor σ τ) x z *
      ∑ u : Fin (2 * P.length) → (K ⊕ K → Bool) × (K ⊕ K → Bool),
        (∏ k, ppCoef (teleState (CliffordCircuit.toMatrix (outPairGate P k))) (u k).1 (u k).2) *
        if readOut bas (C.blockRun linkSymp (FTQCLean.Tower.blockFrame (bpt x z)) (fun k F =>
          pairPt (CliffordCircuit.frameLin (outPairGate P k)) (u k) +
            CliffordCircuit.frameLin (outPairGate P k) (F (C.gate k).data)) (2 * P.length)) = y
        then 1 else 0).re =
      if ∀ j : Fin 2, y (Fin.natAdd Bd j) = 0 then
        mixedBorn (outPairWord P * σ * (outPairWord P)ᴴ) (fun i => bas (Fin.castAdd 2 i))
          (fun i => y (Fin.castAdd 2 i))
      else 0 := by
  rw [C.re_sum_readOut_eq_mixedBorn (fun k p => CliffordCircuit.toMatrix_mul_pmat _ p)
      (fun _ p q => map_add _ p q)
      (fun k e he p => blkOf_permFrame_linkEquiv (C.link_ne k e he) p) (regTensor σ τ) bas y,
    mixedBorn_idealState_outPairs P hP C hg hl (fun m h => by rw [outPairGate_odd]; rfl)
      (W := fun j => if h : j < P.length then CliffordCircuit.toMatrix P[j].gate else 1)
      (fun m h => by rw [outPairGate_even, dite_eq_left (by omega)]) σ hτ bas y,
    outPairWord_eq_pairWord]

/-- **The logical compile theorem for Clifford circuits** (Gottesman arXiv:1310.2984, Theorem 1
and Section 6, l.441–447). Let `C` be a chain on the register of `Bd` data blocks and two spare
blocks whose teleported gates and links are those of the compiled pairs `compileCliff hBd Cl` of
a logical Clifford circuit `Cl` (Hadamard, phase and CNOT gates between any two logical qubits of
the data blocks). Start from any matrix `σ` on the data blocks, tensored with any matrix `τ` of
trace one on the spare blocks. Then the signed pushforward of the products of the phase-point
coefficients of the initial state and of the vectorization states `teleState (U k)` of the gates,
along the linked logical run of the chain with every block read in its basis `bas`, gives
probability `0` to every outcome not reading `0` on the spare blocks, and on the others it is the
law `cliffLawOn σ bas Cl` of the circuit on the data blocks. -/
theorem re_sum_readOut_compile {T : ℕ} (hBd : 0 < Bd) (Cl : List (CliffStep Bd K))
    (C : TeleChain (Bd + 2) T (2 * (compileCliff hBd Cl).length))
    (hg : C.gate = outPairTele (compileCliff hBd Cl))
    (hl : C.link = outPairLink (compileCliff hBd Cl))
    (σ : Matrix (Fin Bd × K → F2) (Fin Bd × K → F2) ℂ)
    {τ : Matrix (Fin 2 × K → F2) (Fin 2 × K → F2) ℂ} (hτ : trace τ = 1)
    (bas : Fin (Bd + 2) → Bool) (y : Fin (Bd + 2) → (K → F2) × (K → F2)) :
    (∑ x, ∑ z, ppCoef (regTensor σ τ) x z *
      ∑ u : Fin (2 * (compileCliff hBd Cl).length) → (K ⊕ K → Bool) × (K ⊕ K → Bool),
        (∏ k, ppCoef (teleState (CliffordCircuit.toMatrix (outPairGate (compileCliff hBd Cl) k)))
          (u k).1 (u k).2) *
        if readOut bas (C.blockRun linkSymp (FTQCLean.Tower.blockFrame (bpt x z)) (fun k F =>
          pairPt (CliffordCircuit.frameLin (outPairGate (compileCliff hBd Cl) k)) (u k) +
            CliffordCircuit.frameLin (outPairGate (compileCliff hBd Cl) k) (F (C.gate k).data))
          (2 * (compileCliff hBd Cl).length)) = y then 1 else 0).re =
      if ∀ j : Fin 2, y (Fin.natAdd Bd j) = 0 then
        cliffLawOn σ (fun i => bas (Fin.castAdd 2 i)) Cl (fun i => y (Fin.castAdd 2 i))
      else 0 := by
  rw [re_sum_readOut_outPairs _ (compileCliff_ne_nil hBd Cl) C hg hl _ hτ, outPairWord_compile]
  rfl

end Law

/-! ### The Born amplitude as `LogicalCSS.mixedAmp` -/

section Amp

variable {B : ℕ} {K : Type} [Fintype K] [DecidableEq K]

/-- The sign character of `F2` in the complex numbers is `F2.sign`. -/
theorem sg_eq_signF2 (a : F2) : F2.sign ℂ a = (F2.sign ℝ a : ℂ) := by
  rcases (show a = 0 ∨ a = 1 by revert a; decide) with rfl | rfl <;>
    simp [F2.sign_eq_ite]

/-- **The Born amplitude in the mixed basis is `LogicalCSS.mixedAmp`** with the dot product of
the bits of a block (Gottesman arXiv:1310.2984, Section 6, l.441–447: the blocks are read in the
`Z` or the `X` basis at the end): for an outcome `y` with no component that the bases do not
read, `⟨b_y|ψ⟩` is the amplitude `mixedAmp` of `ψ` on the bits of the blocks, `ψ` curried along
the blocks. -/
theorem star_mixedVec_dotProduct_eq_mixedAmp (bas : Fin B → Bool)
    {y : Fin B → (K → F2) × (K → F2)} (hy : LogicalCSS.selLin bas y = y)
    (ψ : (Fin B × K → F2) → ℂ) :
    star (mixedVec bas y) ⬝ᵥ ψ =
      LogicalCSS.mixedAmp (dotProductBilin F2 F2) bas (fun x => ψ fun p => x p.1 p.2) y := by
  have hy' := (LogicalCSS.selLin_eq_self_iff bas y).1 hy
  have hcard : #(univ.filter fun p : Fin B × K => bas p.1 = true) =
      #(univ.filter fun i => bas i = true) * Fintype.card K := by
    rw [show (univ.filter fun p : Fin B × K => bas p.1 = true) =
      (univ.filter fun i => bas i = true) ×ˢ univ by ext p; simp, Finset.card_product,
      Finset.card_univ]
  have hnorm : (2 : ℝ) ^ #(univ.filter fun p : Fin B × K => bas p.1 = true) =
      (Nat.card (K → F2) : ℝ) ^ #(univ.filter fun i => bas i = true) := by
    rw [hcard, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, pow_mul']
    push_cast
    rfl
  have hdot : ∀ u : Fin B × K → F2, readZ bas y ⬝ᵥ u =
      LogicalCSS.piPair (dotProductBilin F2 F2) (fun i k => u (i, k)) (LogicalCSS.zPart y) := by
    intro u
    rw [LogicalCSS.piPair_apply, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [readZ, dotProductBilin_apply_apply, LogicalCSS.zPart_apply, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases hb : bas i
    · rw [(hy' i).2 hb]
      simp
    · simp [mul_comm]
  unfold LogicalCSS.mixedAmp
  rw [ite_eq_left hy, dotProduct, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.curry (Fin B) K F2) _ _ fun u => ?_
  simp only [Equiv.curry_apply, Function.curry_apply, Pi.star_apply, mixedVec, hnorm, hdot,
    sg_eq_signF2]
  split_ifs with h1 h2 h2
  · rw [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
      mul_assoc]
    rfl
  · exact absurd (fun i hi => funext fun k => h1 (i, k) hi) h2
  · exact absurd (fun (p : Fin B × K) hp => congrFun (h2 p.1 hp) p.2) h1
  · simp

/-- **The Born law of a pure state as the squared amplitude `LogicalCSS.mixedAmp`** with the dot
product of the bits of a block, `ψ` curried along the blocks. -/
theorem mixedBorn_vecMulVec_eq_mixedAmp (ψ : (Fin B × K → F2) → ℂ) (bas : Fin B → Bool)
    (y : Fin B → (K → F2) × (K → F2)) :
    mixedBorn (vecMulVec ψ (star ψ)) bas y =
      ‖LogicalCSS.mixedAmp (dotProductBilin F2 F2) bas (fun x => ψ fun p => x p.1 p.2) y‖ ^ 2 := by
  rw [mixedBorn_vecMulVec]
  split_ifs with h
  · rw [star_mixedVec_dotProduct_eq_mixedAmp bas (funext h) ψ]
  · have h' : LogicalCSS.selLin bas y ≠ y := fun e => h fun i => congrFun e i
    simp [LogicalCSS.mixedAmp, h']

/-- **The law of a logical Clifford circuit in the form of the law of a logical CNOT circuit**:
the squared amplitude `LogicalCSS.mixedAmp` with the dot product of the bits of a block, of the
output state `cliffWord C *ᵥ inputVec inp` curried along the blocks. -/
theorem cliffLaw_eq_mixedAmp (inp : Fin B → K → Bool) (bas : Fin B → Bool)
    (C : List (CliffStep B K)) (y : Fin B → (K → F2) × (K → F2)) :
    cliffLaw inp bas C y = ‖LogicalCSS.mixedAmp (dotProductBilin F2 F2) bas
      (fun x => (cliffWord C *ᵥ inputVec inp) fun p => x p.1 p.2) y‖ ^ 2 :=
  mixedBorn_vecMulVec_eq_mixedAmp _ bas y

end Amp

end CliffordWord
