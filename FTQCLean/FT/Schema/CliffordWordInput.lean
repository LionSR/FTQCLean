/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Schema.CliffordWordCompile
import FTQCLean.FT.HGPSingleShotTeleportPrep
import FTQCLean.FT.Tower.EncGateState

/-!
# The input state of a logical Clifford circuit as initial pairs

Gottesman (arXiv:1310.2984, Section 6, l.441–447) prepares the input of a logical Clifford
circuit as encoded CSS states and performs the circuit by teleported gates on blocks. This file
writes the logical input state `⊗ |0⟩ ⊗ |+⟩` of `CliffordWord.inputVec` in the form that the
initial pairs of blocks supply.

* The input state is the CSS state of the code of the vectors vanishing on the qubits prepared in
  `|0⟩` (`CliffordWord.vecMulVec_inputVec`), and its phase-point coefficients are uniform on the
  points with `X` part in that code and `Z` part vanishing on the qubits prepared in `|+⟩`.
* With `2 Np` data blocks grouped in pairs, the first half of pair `j` on block `2 j` and the
  second on block `2 j + 1`, the coefficients of the input state are the products of the
  coefficients of the CSS states of the pairs (`CliffordWord.prod_ppCoef_pairInCode`).
* The tensor product `CliffordWord.pairTensor σin` of arbitrary matrices `σin j` of the pairs
  has coefficients the products of the coefficients of the pairs
  (`CliffordWord.ppCoef_pairTensor`); for the CSS states of the input codes it is the input
  state (`CliffordWord.pairTensor_cssRho_pairInCode`).
* The spare blocks start at the phase point `A(0, 0)`, which has trace one; then the logical
  compile theorem `CliffordWord.re_sum_readOut_compile` is a sum over the points of the initial
  pairs, the initial blocks being those of `SingleShotBlocks.initBlock`
  (`CliffordWord.re_sum_readOut_compile_pairTensor` for any matrices of the pairs, with the law
  `CliffordWord.cliffLawOn (pairTensor σin)`; `CliffordWord.re_sum_readOut_compile_pairs` for the
  input state).
* The law `CliffordWord.cliffLawOn σ` of a logical Clifford circuit on a density matrix `σ`, in
  particular the law `CliffordWord.cliffLaw`, is a probability distribution
  (`CliffordWord.isProbDist_cliffLawOn`, `CliffordWord.isProbDist_cliffLaw`).

## Main definitions

* `CliffordWord.inCode`, `CliffordWord.pairInCode`: the code of the input state, on all the data
  blocks and on the two blocks of one pair.
* `CliffordWord.pairBlockL`, `CliffordWord.pairBlockR`, `CliffordWord.pairSplit`,
  `CliffordWord.pairData`, `CliffordWord.pairSigma`: the blocks `2 j`, `2 j + 1` of pair `j`,
  and the relabelling of the qubits and the points of the data blocks by the pairs.
* `CliffordWord.pairTensor`: the tensor product of matrices of the pairs on the data blocks.
* `CliffordWord.pairInit`: the initial blocks of the register from points of the pairs.
-/

open Finset Matrix CSSTower CSSInput PhaseTeleport

namespace CliffordWord

/-! ### The CSS state of the vectors vanishing off a set of qubits -/

section Mask

variable {Q : Type} [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
/-- The number of vectors vanishing on the qubits `p` with `m p = false` is `2^n`, `n` the
number of the others. -/
theorem natCard_xBlocks (m : Q → Bool) :
    (Nat.card (LogicalCSS.xBlocks (Y := F2) m) : ℂ) = 2 ^ #(univ.filter fun p => m p = true) := by
  classical
  rw [natCard_code_eq_sum]
  simp only [LogicalCSS.mem_xBlocks]
  have e : ∀ u : Q → F2, (if ∀ p, m p = false → u p = 0 then (1 : ℂ) else 0) =
      ∏ p, if m p = false → u p = 0 then (1 : ℂ) else 0 := fun u => by
    rw [Fintype.prod_boole]
  simp only [e]
  rw [← Fintype.prod_sum (fun p (a : F2) => if m p = false → a = 0 then (1 : ℂ) else 0)]
  have e2 : ∀ p, (∑ a : F2, if m p = false → a = 0 then (1 : ℂ) else 0) =
      if m p = true then 2 else 1 := fun p => by
    cases m p <;> simp [Finset.sum_ite_eq']
  simp only [e2]
  rw [Finset.prod_ite, prod_const, prod_const_one, mul_one]

omit [DecidableEq Q] in
/-- The dual of the code of the vectors vanishing on the qubits with `m p = false` is the code
of the vectors vanishing on the qubits with `m p = true`. -/
theorem mem_dual_xBlocks (m : Q → Bool) (z : Q → F2) :
    z ∈ LinearCode.dual (LogicalCSS.xBlocks (Y := F2) m) ↔ ∀ p, m p = true → z p = 0 := by
  classical
  rw [LinearCode.mem_dual]
  constructor
  · intro h p hp
    have hs : Pi.single p (1 : F2) ∈ LogicalCSS.xBlocks (Y := F2) m := by
      rw [LogicalCSS.mem_xBlocks]
      intro q hq
      have : q ≠ p := fun e => by rw [e, hp] at hq; exact Bool.noConfusion hq
      simp [this]
    simpa using h _ hs
  · intro h u hu
    rw [LogicalCSS.mem_xBlocks] at hu
    refine Finset.sum_eq_zero fun p _ => ?_
    cases hp : m p
    · rw [hu p hp, zero_mul]
    · rw [h p hp, mul_zero]

/-- **The coefficients of the CSS state of the vectors vanishing off a set of qubits**: `2^-n`,
`n` the number of qubits, at the points whose `X` part vanishes on the qubits with
`m p = false` and whose `Z` part vanishes on the others, and `0` elsewhere. -/
theorem ppCoef_cssRho_xBlocks (m : Q → Bool) (x z : Q → Bool) :
    ppCoef (cssRho (LogicalCSS.xBlocks (Y := F2) m)) x z =
      if (∀ p, m p = false → x p = false) ∧ (∀ p, m p = true → z p = false) then
        ((2 : ℂ) ^ Fintype.card Q)⁻¹ else 0 := by
  classical
  rw [ppCoef_cssRho]
  refine if_congr ?_ rfl rfl
  rw [LogicalCSS.mem_xBlocks, mem_dual_xBlocks]
  have hb : ∀ b : Bool, bf b = 0 ↔ b = false := fun b => by cases b <;> decide
  simp only [toF_apply, hb]

/-- The trace of a phase-point operator is one. -/
theorem trace_ppoB (x z : Q → Bool) : trace (ppoB x z) = 1 :=
  trace_ppo _ _

end Mask

/-! ### The input state -/

section Input

variable {Bd : ℕ} {K : Type} [Fintype K] [DecidableEq K]

/-- **The code of the input state**: the vectors vanishing on the qubits `(i, k)` prepared in
`|0⟩` (`inp i k = false`). -/
def inCode (inp : Fin Bd → K → Bool) : LinearCode F2 (Fin Bd × K) :=
  LogicalCSS.xBlocks fun p => inp p.1 p.2

omit [DecidableEq K] in
/-- **The input state is a CSS state** (Gottesman arXiv:1310.2984, Theorem 1): `⊗ |0⟩ ⊗ |+⟩`
is the CSS state of the vectors vanishing on the qubits prepared in `|0⟩`. -/
theorem vecMulVec_inputVec (inp : Fin Bd → K → Bool) :
    vecMulVec (inputVec inp) (star (inputVec inp)) = cssRho (inCode inp) := by
  classical
  have key : ∀ n : ℕ, (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) *
      star (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) = ((2 : ℂ) ^ n)⁻¹ := fun n => by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  ext u v
  rw [vecMulVec_apply, cssRho_apply, inCode, natCard_xBlocks, Pi.star_apply]
  simp only [inputVec, LogicalCSS.mem_xBlocks]
  split_ifs with h1 h2 h3 h3 h2 <;> simp_all

/-- **The phase-point coefficients of a product state with the spare blocks at `A(0, 0)`**:
the coefficient of `σ` on the data blocks at the points vanishing on the spare blocks, and `0`
at the others. -/
theorem ppCoef_regTensor_ppoB (σ : Matrix (Fin Bd × K → F2) (Fin Bd × K → F2) ℂ)
    (x z : Fin (Bd + 2) × K → Bool) :
    ppCoef (regTensor σ (ppoB 0 0)) x z =
      if (∀ p : Fin 2 × K, x (Fin.natAdd Bd p.1, p.2) = false) ∧
          ∀ p : Fin 2 × K, z (Fin.natAdd Bd p.1, p.2) = false then
        ppCoef σ (fun p => x (Fin.castAdd 2 p.1, p.2)) (fun p => z (Fin.castAdd 2 p.1, p.2))
      else 0 := by
  have hs : ∀ w : Fin (Bd + 2) × K → Bool, w ∘ (spareSplit Bd K).symm =
      Sum.elim (fun p => w (Fin.castAdd 2 p.1, p.2)) (fun p => w (Fin.natAdd Bd p.1, p.2)) :=
    fun w => funext fun p => by rcases p with p | p <;> simp
  rw [regTensor, ppCoef_submatrix, hs, hs, ppCoef_sumTensor, ppCoef_ppoB]
  simp only [funext_iff, Pi.zero_apply]
  split_ifs with h1 h2 h2
  · rw [mul_one]
  · exact absurd ⟨fun p => (h1.1 p).symm, fun p => (h1.2 p).symm⟩ h2
  · exact absurd ⟨fun p => (h2.1 p).symm, fun p => (h2.2 p).symm⟩ h1
  · rw [mul_zero]

/-- **The weighted coefficients of a product state with the spare blocks at `A(0, 0)`**: only
the points vanishing on the spare blocks contribute, with the coefficients of `σ`. -/
theorem sum_ppCoef_regTensor_ppoB_mul (σ : Matrix (Fin Bd × K → F2) (Fin Bd × K → F2) ℂ)
    (f : (Fin (Bd + 2) × K → Bool) → (Fin (Bd + 2) × K → Bool) → ℂ) :
    ∑ x, ∑ z, ppCoef (regTensor σ (ppoB 0 0)) x z * f x z =
      ∑ x, ∑ z, ppCoef σ x z * f (Sum.elim x 0 ∘ spareSplit Bd K)
        (Sum.elim z 0 ∘ spareSplit Bd K) := by
  have hre : ∀ F : (Fin (Bd + 2) × K → Bool) → (Fin (Bd + 2) × K → Bool) → ℂ,
      ∑ x, ∑ z, F x z = ∑ x : (Fin Bd × K) ⊕ (Fin 2 × K) → Bool, ∑ z : _ → Bool,
        F (x ∘ spareSplit Bd K) (z ∘ spareSplit Bd K) := by
    intro F
    refine (Fintype.sum_equiv ((spareSplit Bd K).arrowCongr (Equiv.refl Bool)) _ _ fun x => ?_)
    refine Fintype.sum_equiv ((spareSplit Bd K).arrowCongr (Equiv.refl Bool)) _ _ fun z => ?_
    congr 1 <;> funext p <;> simp [Equiv.arrowCongr_apply]
  rw [hre]
  simp only [sum_sumArrow, ppCoef_regTensor_ppoB, Function.comp_apply, spareSplit_castAdd,
    spareSplit_natAdd, Sum.elim_inl, Sum.elim_inr, Prod.mk.eta]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_eq_single (0 : Fin 2 × K → Bool)]
  · refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [Finset.sum_eq_single (0 : Fin 2 × K → Bool)]
    · have h0 : ∀ p : Fin 2 × K, (0 : Fin 2 × K → Bool) p = false := fun _ => rfl
      simp only [h0, implies_true, and_self, ite_true]
    · intro z₂ _ hz
      have : ¬ ∀ p : Fin 2 × K, z₂ p = false := fun h => hz (funext h)
      simp only [this, and_false, ite_false, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  · intro x₂ _ hx
    have : ¬ ∀ p : Fin 2 × K, x₂ p = false := fun h => hx (funext h)
    simp only [this, false_and, ite_false, zero_mul, Finset.sum_const_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

end Input

/-! ### Data blocks in pairs -/

section Pairs

variable {Np : ℕ} {K : Type} [Fintype K] [DecidableEq K]

/-- The block `2 j` of the first half of pair `j`. -/
def pairBlockL (j : Fin Np) : Fin (2 * Np) :=
  ⟨2 * j.val, by omega⟩

/-- The block `2 j + 1` of the second half of pair `j`. -/
def pairBlockR (j : Fin Np) : Fin (2 * Np) :=
  ⟨2 * j.val + 1, by omega⟩

/-- Every data block is the first or the second block of a pair. -/
theorem exists_pairBlock (i : Fin (2 * Np)) : ∃ j, i = pairBlockL j ∨ i = pairBlockR j :=
  ⟨⟨i.val / 2, by omega⟩, by
    rcases Nat.even_or_odd i.val with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact Or.inl (Fin.ext (by simp only [pairBlockL]; omega))
    · exact Or.inr (Fin.ext (by simp only [pairBlockR]; omega))⟩

variable (Np K) in
/-- **The qubits of the data blocks by pairs**: qubit `q` of the first (second) half of pair `j`
is qubit `q` of block `2 j` (`2 j + 1`). -/
def pairSplit : Fin Np × (K ⊕ K) ≃ Fin (2 * Np) × K where
  toFun a := Sum.elim (fun q => (pairBlockL a.1, q)) (fun q => (pairBlockR a.1, q)) a.2
  invFun p := if p.1.val % 2 = 0 then (⟨p.1.val / 2, by omega⟩, Sum.inl p.2)
    else (⟨p.1.val / 2, by omega⟩, Sum.inr p.2)
  left_inv := by
    rintro ⟨j, q | q⟩
    · have h : 2 * j.val % 2 = 0 := by omega
      simp only [Sum.elim_inl, pairBlockL, h, ↓reduceIte, Prod.mk.injEq, and_true]
      exact Fin.ext (Nat.mul_div_cancel_left j.val two_pos)
    · have h : ¬ (2 * j.val + 1) % 2 = 0 := by omega
      simp only [Sum.elim_inr, pairBlockR, h, ↓reduceIte, Prod.mk.injEq, and_true]
      exact Fin.ext ((Nat.mul_add_div two_pos j.val 1).trans (by norm_num))
  right_inv := by
    rintro ⟨i, q⟩
    dsimp only
    split_ifs with h
    · exact Prod.ext (Fin.ext (by simp only [Sum.elim_inl, pairBlockL, Fin.val_mk]; omega)) rfl
    · exact Prod.ext (Fin.ext (by simp only [Sum.elim_inr, pairBlockR, Fin.val_mk]; omega)) rfl

omit [Fintype K] [DecidableEq K] in
@[simp] theorem pairSplit_inl (j : Fin Np) (q : K) :
    pairSplit Np K (j, Sum.inl q) = (pairBlockL j, q) :=
  rfl

omit [Fintype K] [DecidableEq K] in
@[simp] theorem pairSplit_inr (j : Fin Np) (q : K) :
    pairSplit Np K (j, Sum.inr q) = (pairBlockR j, q) :=
  rfl

/-- **The points of the data blocks from the points of the pairs**, along `pairSplit`. -/
def pairData : (Fin Np → K ⊕ K → Bool) ≃ (Fin (2 * Np) × K → Bool) :=
  (Equiv.curry _ _ _).symm.trans ((pairSplit Np K).arrowCongr (Equiv.refl Bool))

omit [Fintype K] [DecidableEq K] in
theorem pairData_pairSplit (x : Fin Np → K ⊕ K → Bool) (a : Fin Np × (K ⊕ K)) :
    pairData x (pairSplit Np K a) = x a.1 a.2 := by
  simp [pairData, Equiv.arrowCongr_apply, Function.uncurry_def]

omit [Fintype K] [DecidableEq K] in
@[simp] theorem pairData_pairBlockL (x : Fin Np → K ⊕ K → Bool) (j : Fin Np) (q : K) :
    pairData x (pairBlockL j, q) = x j (Sum.inl q) :=
  pairData_pairSplit x (j, Sum.inl q)

omit [Fintype K] [DecidableEq K] in
@[simp] theorem pairData_pairBlockR (x : Fin Np → K ⊕ K → Bool) (j : Fin Np) (q : K) :
    pairData x (pairBlockR j, q) = x j (Sum.inr q) :=
  pairData_pairSplit x (j, Sum.inr q)

variable (Np K) in
/-- The qubits of the data blocks as the qubits `Σ j, K ⊕ K` of the pairs, along `pairSplit`. -/
def pairSigma : Fin (2 * Np) × K ≃ (Σ _ : Fin Np, K ⊕ K) :=
  (pairSplit Np K).symm.trans (Equiv.sigmaEquivProd _ _).symm

/-- **The tensor product of states of the pairs** (Gottesman arXiv:1310.2984, Section 6,
l.441–447): the state `σin j` of pair `j` on the blocks `2 j` (first half) and `2 j + 1` (second
half), the tensor product `CSSInput.sigmaTensor` relabelled along `pairSplit`. -/
noncomputable def pairTensor (σin : Fin Np → Matrix (K ⊕ K → F2) (K ⊕ K → F2) ℂ) :
    Matrix (Fin (2 * Np) × K → F2) (Fin (2 * Np) × K → F2) ℂ :=
  (sigmaTensor (B := fun _ : Fin Np => K ⊕ K) σin).submatrix
    ((pairSigma Np K).arrowCongr (Equiv.refl F2)) ((pairSigma Np K).arrowCongr (Equiv.refl F2))

/-- **The coefficients of a tensor product of states of the pairs are products over the
pairs**: at the point of the data blocks assembled from the points `(x j, z j)` of the pairs, the
coefficient of `pairTensor σin` is the product of the coefficients of `σin j` at `(x j, z j)`. -/
theorem ppCoef_pairTensor (σin : Fin Np → Matrix (K ⊕ K → F2) (K ⊕ K → F2) ℂ)
    (x z : Fin Np → K ⊕ K → Bool) :
    ppCoef (pairTensor σin) (pairData x) (pairData z) = ∏ j, ppCoef (σin j) (x j) (z j) := by
  rw [pairTensor, ppCoef_submatrix, ppCoef_sigmaTensor]
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 1 <;> funext q <;> exact pairData_pairSplit _ (j, q)

/-- **The input code of pair `j`**: the vectors on the two blocks of the pair vanishing on the
qubits prepared in `|0⟩`. -/
def pairInCode (inp : Fin (2 * Np) → K → Bool) (j : Fin Np) : LinearCode F2 (K ⊕ K) :=
  LogicalCSS.xBlocks (Sum.elim (inp (pairBlockL j)) (inp (pairBlockR j)))

/-- **The input coefficients are products over the pairs** (Gottesman arXiv:1310.2984,
Section 6, l.441–447): the coefficient of the input state at the point of the data blocks
assembled from the points `(x j, z j)` of the pairs is the product of the coefficients of the
CSS states of the input codes of the pairs. -/
theorem prod_ppCoef_pairInCode (inp : Fin (2 * Np) → K → Bool)
    (x z : Fin Np → K ⊕ K → Bool) :
    ∏ j, ppCoef (cssRho (pairInCode inp j)) (x j) (z j) =
      ppCoef (cssRho (inCode inp)) (pairData x) (pairData z) := by
  simp only [pairInCode, inCode, ppCoef_cssRho_xBlocks]
  simp only [Fintype.prod_ite_zero]
  have hc : (∀ j : Fin Np,
      (∀ o, Sum.elim (inp (pairBlockL j)) (inp (pairBlockR j)) o = false → x j o = false) ∧
        ∀ o, Sum.elim (inp (pairBlockL j)) (inp (pairBlockR j)) o = true → z j o = false) ↔
      (∀ p : Fin (2 * Np) × K, inp p.1 p.2 = false → pairData x p = false) ∧
        ∀ p : Fin (2 * Np) × K, inp p.1 p.2 = true → pairData z p = false := by
    rw [(pairSplit Np K).symm.forall_congr_left, (pairSplit Np K).symm.forall_congr_left]
    simp only [Equiv.symm_symm, pairData_pairSplit, Prod.forall, Sum.forall, pairSplit_inl,
      pairSplit_inr, Sum.elim_inl, Sum.elim_inr, forall_and]
  split_ifs with h1 h2 h2
  · rw [prod_const, card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin, inv_pow, ← pow_mul]
    congr 2
    ring
  · exact absurd (hc.1 h1) h2
  · exact absurd (hc.2 h2) h1
  · rfl

/-- **The initial blocks of the register from the points of the pairs** `a j`: block `2 j`
holds the first half and block `2 j + 1` the second half of the point of pair `j`, as in
`SingleShotBlocks.initBlock`; the two spare blocks hold `0`. -/
def pairInit (a : Fin Np → (K ⊕ K → Bool) × (K ⊕ K → Bool)) :
    Fin (2 * Np + 2) → Symp K F2 :=
  SingleShotBlocks.initBlock (fun j => Fin.castAdd 2 (pairBlockL j))
    (fun j => Fin.castAdd 2 (pairBlockR j))
    (fun j => bpt ((a j).1 ∘ Sum.inl) ((a j).2 ∘ Sum.inl))
    (fun j => bpt ((a j).1 ∘ Sum.inr) ((a j).2 ∘ Sum.inr))

omit [Fintype K] [DecidableEq K] in
/-- The blocks of the register at the point assembled from the points of the pairs, `0` on the
spare blocks, are the initial blocks `pairInit`. -/
theorem blkOf_bpt_pairInit (a : Fin Np → (K ⊕ K → Bool) × (K ⊕ K → Bool)) :
    blkOf (bpt (Sum.elim (pairData fun j => (a j).1) 0 ∘ spareSplit (2 * Np) K)
      (Sum.elim (pairData fun j => (a j).2) 0 ∘ spareSplit (2 * Np) K)) = pairInit a := by
  have hinj : Function.Injective (Sum.elim (fun j : Fin Np => Fin.castAdd 2 (pairBlockL j))
      (fun j => Fin.castAdd 2 (pairBlockR j))) := by
    rintro (j | j) (j' | j') h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Fin.ext_iff, Fin.val_castAdd, pairBlockL,
        pairBlockR, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h ⊢ <;> omega
  funext i
  refine Fin.addCases (fun i => ?_) (fun s => ?_) i
  · obtain ⟨j, rfl | rfl⟩ := exists_pairBlock i
    · rw [pairInit, SingleShotBlocks.initBlock_left hinj]
      funext o
      rcases o with q | q <;>
        simp [blkOf, bpt, Symp.x, Symp.z, pairData_pairBlockL]
    · rw [pairInit, SingleShotBlocks.initBlock_right hinj]
      funext o
      rcases o with q | q <;>
        simp [blkOf, bpt, Symp.x, Symp.z, pairData_pairBlockR]
  · rw [pairInit, SingleShotBlocks.initBlock_of_forall_ne]
    · funext o
      rcases o with q | q <;> simp [blkOf, bpt, Symp.x, Symp.z]
    · intro j
      refine ⟨fun h => ?_, fun h => ?_⟩ <;> have := congrArg Fin.val h <;>
        simp [pairBlockL, pairBlockR] at this <;> omega

omit [DecidableEq K] in
/-- **The input state is the tensor product of the CSS states of the input codes of the
pairs** (Gottesman arXiv:1310.2984, Section 6, l.441–447). -/
theorem pairTensor_cssRho_pairInCode (inp : Fin (2 * Np) → K → Bool) :
    pairTensor (fun j => cssRho (pairInCode inp j)) =
      vecMulVec (inputVec inp) (star (inputVec inp)) := by
  classical
  have h : ∀ x z, ppCoef (pairTensor fun j => cssRho (pairInCode inp j)) x z =
      ppCoef (cssRho (inCode inp)) x z := by
    intro x z
    obtain ⟨x, rfl⟩ := pairData.surjective x
    obtain ⟨z, rfl⟩ := pairData.surjective z
    rw [ppCoef_pairTensor, prod_ppCoef_pairInCode]
  rw [vecMulVec_inputVec, ← sum_ppCoef_smul (pairTensor fun j => cssRho (pairInCode inp j)),
    ← sum_ppCoef_smul (cssRho (inCode inp))]
  simp only [h]

/-- **The weighted coefficients of a tensor product of states of the pairs as a sum over the
initial pairs**: with the spare blocks at `A(0, 0)`, summing the coefficients of
`pairTensor σin` against a weight of the blocks is summing over the points `a j` of the pairs,
weighted by the products of the coefficients of the states `σin j`, the blocks being
`pairInit a`. -/
theorem sum_ppCoef_pairTensor_mul (σin : Fin Np → Matrix (K ⊕ K → F2) (K ⊕ K → F2) ℂ)
    (G : (Fin (2 * Np + 2) → Symp K F2) → ℂ) :
    ∑ x, ∑ z, ppCoef (regTensor (pairTensor σin) (ppoB 0 0)) x z * G (blkOf (bpt x z)) =
      ∑ a : Fin Np → (K ⊕ K → Bool) × (K ⊕ K → Bool),
        (∏ j, ppCoef (σin j) (a j).1 (a j).2) * G (pairInit a) := by
  rw [sum_ppCoef_regTensor_ppoB_mul _ fun x z => G (blkOf (bpt x z))]
  symm
  refine (Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _) _
    (fun p => (∏ j, ppCoef (σin j) (p.1 j) (p.2 j)) *
      G (pairInit fun j => (p.1 j, p.2 j))) fun a => rfl).trans ?_
  rw [Fintype.sum_prod_type]
  refine Fintype.sum_equiv pairData _ _ fun x => ?_
  refine Fintype.sum_equiv pairData _ _ fun z => ?_
  rw [← ppCoef_pairTensor, ← blkOf_bpt_pairInit]

end Pairs

/-! ### The compile theorem over the initial pairs -/

section Law

open SingleShotBlocks SingleShotBlocks.TeleChain

variable {Np : ℕ} {K : Type} [Fintype K] [DecidableEq K]

/-- **The logical compile theorem over the initial pairs** (Gottesman arXiv:1310.2984,
Theorem 1 and Section 6, l.441–447). Let `C` be a chain on the register of `2 Np` data blocks and
two spare blocks whose teleported gates and links are those of the compiled pairs of a logical
Clifford circuit `Cl`. Start the spare blocks at the phase point `A(0, 0)` and the data blocks in
the tensor product `pairTensor σin` of matrices `σin j` of the `Np` initial pairs, pair `j` on the
blocks `2 j` and `2 j + 1`. Then the signed pushforward, over the points `a j` of the pairs and
the points `u k` of the vectorization states of the gates, of the products of their phase-point
coefficients, along the linked logical run of the chain from the initial blocks `pairInit a` with
every block read in its basis `bas`, gives probability `0` to every outcome not reading `0` on the
spare blocks, and on the others it is the law `cliffLawOn (pairTensor σin) bas Cl` of the circuit
on the data blocks. No condition on the matrices `σin j` is needed: both sides are linear in each
of them. -/
theorem re_sum_readOut_compile_pairTensor {T : ℕ} (hBd : 0 < 2 * Np)
    (Cl : List (CliffStep (2 * Np) K))
    (C : TeleChain (2 * Np + 2) T (2 * (compileCliff hBd Cl).length))
    (hg : C.gate = outPairTele (compileCliff hBd Cl))
    (hl : C.link = outPairLink (compileCliff hBd Cl))
    (σin : Fin Np → Matrix (K ⊕ K → F2) (K ⊕ K → F2) ℂ)
    (bas : Fin (2 * Np + 2) → Bool) (y : Fin (2 * Np + 2) → (K → F2) × (K → F2)) :
    (∑ a : Fin Np → (K ⊕ K → Bool) × (K ⊕ K → Bool),
      (∏ j, ppCoef (σin j) (a j).1 (a j).2) *
      ∑ u : Fin (2 * (compileCliff hBd Cl).length) → (K ⊕ K → Bool) × (K ⊕ K → Bool),
        (∏ k, ppCoef (teleState (CliffordCircuit.toMatrix (outPairGate (compileCliff hBd Cl) k)))
          (u k).1 (u k).2) *
        if readOut bas (C.blockRun linkSymp (pairInit a) (fun k F =>
          pairPt (CliffordCircuit.frameLin (outPairGate (compileCliff hBd Cl) k)) (u k) +
            CliffordCircuit.frameLin (outPairGate (compileCliff hBd Cl) k) (F (C.gate k).data))
          (2 * (compileCliff hBd Cl).length)) = y then 1 else 0).re =
      if ∀ j : Fin 2, y (Fin.natAdd (2 * Np) j) = 0 then
        cliffLawOn (pairTensor σin) (fun i => bas (Fin.castAdd 2 i)) Cl
          (fun i => y (Fin.castAdd 2 i))
      else 0 := by
  refine Eq.trans ?_
    (re_sum_readOut_compile hBd Cl C hg hl (pairTensor σin) (trace_ppoB 0 0) bas y)
  congr 1
  exact (sum_ppCoef_pairTensor_mul σin fun F =>
    ∑ u : Fin (2 * (compileCliff hBd Cl).length) → (K ⊕ K → Bool) × (K ⊕ K → Bool),
      (∏ k, ppCoef (teleState (CliffordCircuit.toMatrix (outPairGate (compileCliff hBd Cl) k)))
        (u k).1 (u k).2) *
      if readOut bas (C.blockRun linkSymp F (fun k F =>
        pairPt (CliffordCircuit.frameLin (outPairGate (compileCliff hBd Cl) k)) (u k) +
          CliffordCircuit.frameLin (outPairGate (compileCliff hBd Cl) k) (F (C.gate k).data))
        (2 * (compileCliff hBd Cl).length)) = y then 1 else 0).symm

/-- **The logical compile theorem over the initial pairs of the input state** (Gottesman
arXiv:1310.2984, Theorem 1 and Section 6, l.441–447): `re_sum_readOut_compile_pairTensor` with
pair `j` in the CSS state of its input code, whose tensor product is the input state
`inputVec inp`; on the outcomes reading `0` on the spare blocks the law is
`cliffLaw inp bas Cl`. -/
theorem re_sum_readOut_compile_pairs {T : ℕ} (hBd : 0 < 2 * Np)
    (Cl : List (CliffStep (2 * Np) K))
    (C : TeleChain (2 * Np + 2) T (2 * (compileCliff hBd Cl).length))
    (hg : C.gate = outPairTele (compileCliff hBd Cl))
    (hl : C.link = outPairLink (compileCliff hBd Cl)) (inp : Fin (2 * Np) → K → Bool)
    (bas : Fin (2 * Np + 2) → Bool) (y : Fin (2 * Np + 2) → (K → F2) × (K → F2)) :
    (∑ a : Fin Np → (K ⊕ K → Bool) × (K ⊕ K → Bool),
      (∏ j, ppCoef (cssRho (pairInCode inp j)) (a j).1 (a j).2) *
      ∑ u : Fin (2 * (compileCliff hBd Cl).length) → (K ⊕ K → Bool) × (K ⊕ K → Bool),
        (∏ k, ppCoef (teleState (CliffordCircuit.toMatrix (outPairGate (compileCliff hBd Cl) k)))
          (u k).1 (u k).2) *
        if readOut bas (C.blockRun linkSymp (pairInit a) (fun k F =>
          pairPt (CliffordCircuit.frameLin (outPairGate (compileCliff hBd Cl) k)) (u k) +
            CliffordCircuit.frameLin (outPairGate (compileCliff hBd Cl) k) (F (C.gate k).data))
          (2 * (compileCliff hBd Cl).length)) = y then 1 else 0).re =
      if ∀ j : Fin 2, y (Fin.natAdd (2 * Np) j) = 0 then
        cliffLaw inp (fun i => bas (Fin.castAdd 2 i)) Cl (fun i => y (Fin.castAdd 2 i))
      else 0 := by
  rw [cliffLaw_eq_cliffLawOn, ← pairTensor_cssRho_pairInCode]
  exact re_sum_readOut_compile_pairTensor hBd Cl C hg hl _ bas y

end Law

/-! ### The law of a logical Clifford circuit is a probability distribution -/

section Prob

variable {B : ℕ} {K : Type} [Fintype K] [DecidableEq K]

open scoped ComplexOrder

/-- **The law of a logical Clifford circuit on a density matrix is a probability
distribution** (Gottesman arXiv:1310.2984, Theorem 1): `U σ U†` is positive semidefinite, so the
probabilities are nonnegative, and they sum to the trace of `U σ U†`, which is the trace one of
`σ` since `U` is unitary. -/
theorem isProbDist_cliffLawOn {σ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ}
    (hσ : MTower.IsDensity σ) (bas : Fin B → Bool) (C : List (CliffStep B K)) :
    IsProbDist (cliffLawOn σ bas C) where
  nonneg y := by
    unfold cliffLawOn mixedBorn
    split_ifs
    · exact (Complex.nonneg_iff.mp
        ((hσ.psd.mul_mul_conjTranspose_same (cliffWord C)).dotProduct_mulVec_nonneg _)).1
    · exact le_rfl
  sum_eq_one := by
    unfold cliffLawOn
    rw [← ppPush_readOut, ppPush_sum, trace_mul_cycle, ← star_eq_conjTranspose,
      mem_unitaryGroup_iff'.1 (show cliffWord C ∈ unitaryGroup _ ℂ from
        CliffordCircuit.toMatrix_mem_unitaryGroup _), Matrix.one_mul, hσ.trace_eq,
      Complex.one_re]

/-- **The law of a logical Clifford circuit is a probability distribution** (Gottesman
arXiv:1310.2984, Theorem 1): the input state `|in⟩⟨in|` is a density matrix, a CSS state. -/
theorem isProbDist_cliffLaw (inp : Fin B → K → Bool) (bas : Fin B → Bool)
    (C : List (CliffStep B K)) : IsProbDist (cliffLaw inp bas C) := by
  rw [cliffLaw_eq_cliffLawOn]
  refine isProbDist_cliffLawOn ⟨posSemidef_vecMulVec_self_star _, ?_⟩ bas C
  rw [vecMulVec_inputVec, FTQCLean.Tower.EncGateState.trace_cssRho]

end Prob

end CliffordWord
