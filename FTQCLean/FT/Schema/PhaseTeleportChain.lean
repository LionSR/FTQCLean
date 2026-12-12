/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Schema.PhaseTeleport
import FTQCLean.FT.Tower.CSSInputDensity

/-!
# Gate teleportation on a register of blocks

Gottesman (arXiv:1310.2984, Section 6, l.441–445) performs a logical gate `U` on one block by
teleporting the block through the state `(I ⊗ U)|Φ⟩` onto a fresh block, and joins blocks by
transversal CNOTs. This file sets up the phase-point calculus of `CSSInput.ppCoef` for a register
of `B` blocks of `K` qubits each, the qubits `Fin B × K`, whose phase points are read block by
block (`PhaseTeleport.blkOf`):

* the gate `U` on block `d` (`PhaseTeleport.blockGate`) teleports, with the other blocks as
  spectators: the weighted coefficients of the conjugated state are those of the state and of the
  vectorization state `Φ_U`, the point of block `d` replaced by `Γ u₁ + u₂ + Γ d`
  (`PhaseTeleport.sum_ppCoef_blockGate_conj_mul`); for any gate, keeping the Bell outcome `m`,
  the block is conjugated by `X^{Γ m} U X^m` (`PhaseTeleport.sum_ppCoef_blockGate_bell_mul`);
* moving block `d` onto block `a₂` and clearing the blocks `d` and `a₁`
  (`PhaseTeleport.moveState`) moves the points (`PhaseTeleport.sum_ppCoef_moveState_mul`). It is
  the linear map that sends the phase-point operator `A(P)` to `A(P')`, `P'` the moved point: it
  discards the old contents of `a₁` and `a₂` (every phase-point operator has trace one), carries
  `d` to `a₂`, and leaves the operator `A(0, 0)` on `d` and on `a₁`. This operator is not a
  state, but it has trace one and reads `0` in both bases;
* the Born probability of reading every block in the `Z` or `X` basis
  (`PhaseTeleport.mixedBorn`) is the total coefficient of the points with that read-out
  (`PhaseTeleport.ppPush_readOut`), for every matrix `ρ`.

## Main definitions

* `PhaseTeleport.blkOf`, `PhaseTeleport.blockGate`, `PhaseTeleport.moveState`,
  `PhaseTeleport.readOut`, `PhaseTeleport.mixedBorn`.

## Main statements

* `PhaseTeleport.ppCoef_submatrix`: the coefficients are covariant under relabelling the qubits.
* `PhaseTeleport.sum_ppCoef_blockGate_conj_mul_eq`: the expansion of a gate on one block.
* `PhaseTeleport.sum_ppCoef_blockGate_conj_mul`, `PhaseTeleport.sum_ppCoef_blockGate_bell_mul`,
  `PhaseTeleport.sum_ppCoef_moveState_mul`, `PhaseTeleport.ppPush_readOut`.

The transversal CNOT of a link and its action on the blocks are in
`FTQCLean.FT.HGPSingleShotCliffordLaw` (`SingleShotBlocks.TeleChain.linkEquiv`).
-/

open Matrix Finset CSSTower CSSInput

namespace PhaseTeleport

/-! ### Relabelling the qubits -/

section Relabel

variable {Q Q' : Type} [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q']

/-- **The coefficients are covariant under relabelling the qubits**: relabelling a matrix along
`e : Q ≃ Q'` relabels its coefficients. -/
theorem ppCoef_submatrix (e : Q ≃ Q') (M : Matrix (Q' → F2) (Q' → F2) ℂ) (x z : Q → Bool) :
    ppCoef (M.submatrix (e.arrowCongr (Equiv.refl F2)) (e.arrowCongr (Equiv.refl F2))) x z =
      ppCoef M (x ∘ e.symm) (z ∘ e.symm) := by
  unfold ppCoef
  rw [Fintype.card_congr e]
  congr 1
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl F2)) _ _ fun u => ?_
  simp only [submatrix_apply]
  congr 2
  have e' : toF (z ∘ e.symm) ⬝ᵥ ((e.arrowCongr (Equiv.refl F2)) u + toF (x ∘ e.symm)) =
      (toF z ∘ e.symm) ⬝ᵥ ((u + toF x) ∘ e.symm) := rfl
  rw [e', comp_equiv_symm_dotProduct, Function.comp_assoc, Equiv.symm_comp_self,
    Function.comp_id]

end Relabel

/-! ### Registers of blocks -/

section Blocks

variable {B : ℕ} {K : Type}

/-- **The points of the blocks** of a point of the register `Fin B × K`: block `i` carries the
point of its qubits `(i, q)`. -/
def blkOf (p : Symp (Fin B × K) F2) (i : Fin B) : Symp K F2 :=
  Symp.mk (fun q => Symp.x p (i, q)) fun q => Symp.z p (i, q)

/-- The qubits of the register with block `d` split off. -/
def blockSplit (d : Fin B) : Fin B × K ≃ K ⊕ ({i : Fin B // i ≠ d} × K) where
  toFun p := if h : p.1 = d then Sum.inl p.2 else Sum.inr (⟨p.1, h⟩, p.2)
  invFun := Sum.elim (fun q => (d, q)) fun r => (r.1.1, r.2)
  left_inv p := by
    obtain ⟨i, q⟩ := p
    by_cases h : i = d
    · subst h
      simp
    · simp [h]
  right_inv s := by
    rcases s with q | ⟨⟨i, h⟩, q⟩
    · simp
    · simp [h]

/-- **The gate `U` on block `d`** of the register `Fin B × K`, the identity on the other
blocks. -/
noncomputable def blockGate [Fintype K] [DecidableEq K] (d : Fin B)
    (U : Matrix (K → F2) (K → F2) ℂ) :
    Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ :=
  (sumTensor U (1 : Matrix ({i : Fin B // i ≠ d} × K → F2) _ ℂ)).submatrix
    ((blockSplit d).arrowCongr (Equiv.refl F2)) ((blockSplit d).arrowCongr (Equiv.refl F2))

/-- The point of the pair halves `(u₁, u₂)` of the pair point `a`, moved by the frame map `Γ`:
`Γ u₁ + u₂`. -/
def pairPt (Γ : Symp K F2 → Symp K F2) (a : (K ⊕ K → Bool) × (K ⊕ K → Bool)) : Symp K F2 :=
  Γ (bpt (a.1 ∘ Sum.inl) (a.2 ∘ Sum.inl)) + bpt (a.1 ∘ Sum.inr) (a.2 ∘ Sum.inr)

/-- The blocks of the register assembled from the point `p` of block `d` and the point `s` of
the other blocks. -/
def assemble (d : Fin B) (p : Symp K F2) (s : Symp ({i : Fin B // i ≠ d} × K) F2) (i : Fin B) :
    Symp K F2 :=
  if h : i = d then p else Symp.mk (fun q => Symp.x s (⟨i, h⟩, q)) fun q => Symp.z s (⟨i, h⟩, q)

theorem blkOf_bpt_comp_blockSplit (d : Fin B) (x z : K ⊕ ({i : Fin B // i ≠ d} × K) → Bool) :
    blkOf (bpt (x ∘ blockSplit d) (z ∘ blockSplit d)) =
      assemble d (bpt (x ∘ Sum.inl) (z ∘ Sum.inl)) (bpt (x ∘ Sum.inr) (z ∘ Sum.inr)) := by
  funext i o
  by_cases h : i = d
  · subst h
    rcases o with q | q <;> simp [assemble, blkOf, bpt, blockSplit]
  · rcases o with q | q <;> simp [assemble, blkOf, bpt, blockSplit, h]

theorem assemble_update (d : Fin B) (p w : Symp K F2) (s : Symp ({i : Fin B // i ≠ d} × K) F2) :
    assemble d w s = Function.update (assemble d p s) d w := by
  funext i
  by_cases h : i = d
  · subst h
    simp [assemble]
  · simp [assemble, h]

end Blocks

section BlockTeleport

variable {B : ℕ} {K : Type} [Fintype K] [DecidableEq K]

omit [Fintype K] [DecidableEq K] in
/-- The point of block `d` is the bit point of the bits of block `d`. -/
theorem blkOf_bpt_apply (x z : Fin B × K → Bool) (d : Fin B) :
    blkOf (bpt x z) d = bpt (fun q => x (d, q)) fun q => z (d, q) :=
  rfl

/-- **Expansion of a gate on one block in the phase-point operators**: for any matrix `V` on
block `d`, the coefficients of `σ` conjugated by `V` on block `d`, weighted by `G` at the points of
the blocks, are the sum over the points `P` of `σ` of the coefficient of `σ` at `P` times the
coefficients of `V A(P_d) V†`, weighted by `G` at `P` with the point of block `d` replaced; the
other blocks are spectators. -/
theorem sum_ppCoef_blockGate_conj_mul_eq (d : Fin B) (V : Matrix (K → F2) (K → F2) ℂ)
    (σ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ) (G : (Fin B → Symp K F2) → ℂ) :
    ∑ x, ∑ z, ppCoef (blockGate d V * σ * (blockGate d V)ᴴ) x z * G (blkOf (bpt x z)) =
      ∑ x, ∑ z, ppCoef σ x z * ∑ x', ∑ z',
        ppCoef (V * ppoB (fun q => x (d, q)) (fun q => z (d, q)) * Vᴴ) x' z' *
          G (Function.update (blkOf (bpt x z)) d (bpt x' z')) := by
  set σ' := σ.submatrix ((blockSplit d).symm.arrowCongr (Equiv.refl F2))
    ((blockSplit d).symm.arrowCongr (Equiv.refl F2))
  have hσ : σ = σ'.submatrix ((blockSplit d).arrowCongr (Equiv.refl F2))
      ((blockSplit d).arrowCongr (Equiv.refl F2)) := by
    ext u v
    simp only [σ', submatrix_apply]
    congr 1 <;> funext q <;> simp
  have hM : blockGate d V * σ * (blockGate d V)ᴴ =
      (sumTensor V 1 * σ' * (sumTensor V 1)ᴴ).submatrix ((blockSplit d).arrowCongr (Equiv.refl F2))
        ((blockSplit d).arrowCongr (Equiv.refl F2)) := by
    rw [hσ, blockGate, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
  have hre : ∀ F : (Fin B × K → Bool) → (Fin B × K → Bool) → ℂ,
      ∑ x, ∑ z, F x z = ∑ x : K ⊕ ({i : Fin B // i ≠ d} × K) → Bool, ∑ z : K ⊕ _ → Bool,
        F (x ∘ blockSplit d) (z ∘ blockSplit d) := by
    intro F
    refine (Fintype.sum_equiv ((blockSplit d).arrowCongr (Equiv.refl Bool)) _ _ fun x => ?_)
    refine Fintype.sum_equiv ((blockSplit d).arrowCongr (Equiv.refl Bool)) _ _ fun z => ?_
    congr 1 <;> funext p <;> simp [Equiv.arrowCongr_apply]
  rw [hM, hre, hre]
  simp only [ppCoef_submatrix, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id,
    blkOf_bpt_comp_blockSplit]
  rw [sum_ppCoef_conj_spectator_mul_eq V σ' fun p s => G (assemble d p s)]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  have hc : ppCoef σ (x ∘ blockSplit d) (z ∘ blockSplit d) = ppCoef σ' x z := by
    rw [ppCoef_submatrix, Equiv.symm_symm]
  have hb : ∀ w : K ⊕ ({i : Fin B // i ≠ d} × K) → Bool,
      (fun q => (w ∘ blockSplit d) (d, q)) = w ∘ Sum.inl := fun w => by
    funext q
    simp [blockSplit]
  rw [hc, hb, hb]
  refine congrArg _ (Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun z' _ => ?_)
  rw [← assemble_update]

variable {U : Matrix (K → F2) (K → F2) ℂ} {Γ : Symp K F2 → Symp K F2}

/-- **Gate teleportation on one block of a register** (Gottesman arXiv:1310.2984, Section 6,
l.441). Let `U` normalize the Pauli operators with the frame map `Γ`. Then the coefficients of the
state `σ` conjugated by the gate `U` on block `d`, weighted by `G` at the points of the blocks,
are the products of the coefficients of `σ` at its point `P` and of the vectorization state
`Φ_U` at the pair point `a`, weighted by `G` at `P` with the point of block `d` replaced by
`Γ u₁ + u₂ + Γ P_d`; the other blocks are spectators. -/
theorem sum_ppCoef_blockGate_conj_mul
    (hU : ∀ p, ∃ c : ℂ, ‖c‖ = 1 ∧ U * pmat (Symp.x p) (Symp.z p) =
      c • (pmat (Symp.x (Γ p)) (Symp.z (Γ p)) * U))
    (d : Fin B) (σ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ)
    (G : (Fin B → Symp K F2) → ℂ) :
    ∑ x, ∑ z, ppCoef (blockGate d U * σ * (blockGate d U)ᴴ) x z * G (blkOf (bpt x z)) =
      ∑ x, ∑ z, ppCoef σ x z * ∑ a : (K ⊕ K → Bool) × (K ⊕ K → Bool),
        ppCoef (teleState U) a.1 a.2 *
          G (Function.update (blkOf (bpt x z)) d (pairPt Γ a + Γ (blkOf (bpt x z) d))) := by
  rw [sum_ppCoef_blockGate_conj_mul_eq]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => congrArg _ ?_
  rw [sum_ppCoef_conj_ppoB_mul hU _ _ fun p => G (Function.update (blkOf (bpt x z)) d p),
    Fintype.sum_prod_type, sum_sumArrow]
  simp only [sum_sumArrow, pairPt, Sum.elim_comp_inl, Sum.elim_comp_inr, blkOf_bpt_apply]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_comm]

/-- **Gate teleportation on one block with its Bell outcome**, for any gate `U` and any additive
frame map `Γ` (Gottesman arXiv:1310.2984, Section 6, l.441). The products of the coefficients of
`σ` at its point `P` and of the vectorization state `Φ_U` at the pair point `a = (u₁, u₂)`,
weighted by `G` at the Bell outcome `u₁ + P_d` and at `P` with the point of block `d` replaced by
`Γ u₁ + u₂ + Γ P_d`, are `4^{-n}` times the sum over the Bell outcomes `m` of the coefficients of
`σ` conjugated by `V_m = X^{Γ m} U X^m` (`PhaseTeleport.bellGate`) on block `d`, weighted by `G`
at `m` and at the points of the blocks. -/
theorem sum_ppCoef_blockGate_bell_mul (U : Matrix (K → F2) (K → F2) ℂ)
    (Γ : Symp K F2 → Symp K F2) (hΓ : ∀ p q, Γ (p + q) = Γ p + Γ q) (d : Fin B)
    (σ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ)
    (G : Symp K F2 → (Fin B → Symp K F2) → ℂ) :
    ∑ x, ∑ z, ppCoef σ x z * ∑ a : (K ⊕ K → Bool) × (K ⊕ K → Bool),
        ppCoef (teleState U) a.1 a.2 *
          G (bpt (a.1 ∘ Sum.inl) (a.2 ∘ Sum.inl) + blkOf (bpt x z) d)
            (Function.update (blkOf (bpt x z)) d (pairPt Γ a + Γ (blkOf (bpt x z) d))) =
      ((2 : ℂ) ^ Fintype.card K)⁻¹ ^ 2 * ∑ m : (K → Bool) × (K → Bool), ∑ x, ∑ z,
        ppCoef (blockGate d (bellGate U Γ (bpt m.1 m.2)) * σ *
          (blockGate d (bellGate U Γ (bpt m.1 m.2)))ᴴ) x z * G (bpt m.1 m.2) (blkOf (bpt x z)) := by
  have key : ∀ x z : Fin B × K → Bool, ∑ a : (K ⊕ K → Bool) × (K ⊕ K → Bool),
      ppCoef (teleState U) a.1 a.2 *
        G (bpt (a.1 ∘ Sum.inl) (a.2 ∘ Sum.inl) + blkOf (bpt x z) d)
          (Function.update (blkOf (bpt x z)) d (pairPt Γ a + Γ (blkOf (bpt x z) d))) =
      ((2 : ℂ) ^ Fintype.card K)⁻¹ ^ 2 * ∑ a, ∑ b, ∑ x', ∑ z',
        ppCoef (bellGate U Γ (bpt a b) * ppoB (fun q => x (d, q)) (fun q => z (d, q)) *
          (bellGate U Γ (bpt a b))ᴴ) x' z' *
          G (bpt a b) (Function.update (blkOf (bpt x z)) d (bpt x' z')) := by
    intro x z
    rw [Fintype.sum_prod_type, sum_sumArrow]
    simp only [sum_sumArrow, pairPt, Sum.elim_comp_inl, Sum.elim_comp_inr, blkOf_bpt_apply]
    refine Eq.trans ?_ (sum_ppCoef_teleState_bell U Γ hΓ _ _ fun p q =>
      G p (Function.update (blkOf (bpt x z)) d q))
    exact Finset.sum_congr rfl fun x₁ _ => Finset.sum_comm
  simp only [key, Fintype.sum_prod_type, sum_ppCoef_blockGate_conj_mul_eq, Finset.mul_sum]
  calc _ = ∑ x, ∑ a, ∑ z, ∑ b, ∑ x', ∑ z', ((2 : ℂ) ^ Fintype.card K)⁻¹ ^ 2 * (ppCoef σ x z *
        (ppCoef (bellGate U Γ (bpt a b) * ppoB (fun q => x (d, q)) (fun q => z (d, q)) *
          (bellGate U Γ (bpt a b))ᴴ) x' z' *
          G (bpt a b) (Function.update (blkOf (bpt x z)) d (bpt x' z')))) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ =>
          Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x' _ =>
            Finset.sum_congr rfl fun z' _ => by ring
    _ = ∑ a, ∑ x, ∑ z, ∑ b, ∑ x', ∑ z', ((2 : ℂ) ^ Fintype.card K)⁻¹ ^ 2 * (ppCoef σ x z *
        (ppCoef (bellGate U Γ (bpt a b) * ppoB (fun q => x (d, q)) (fun q => z (d, q)) *
          (bellGate U Γ (bpt a b))ᴴ) x' z' *
          G (bpt a b) (Function.update (blkOf (bpt x z)) d (bpt x' z')))) := Finset.sum_comm
    _ = _ := by
        exact Finset.sum_congr rfl fun a _ =>
          (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans Finset.sum_comm

end BlockTeleport

/-! ### Moving a block -/

section Move

variable {B : ℕ} {K : Type} [Fintype K] [DecidableEq K]

/-- **The bits after moving block `d` onto block `a₂`**: block `a₂` carries the bits of `d`, the
blocks `d` and `a₁` are cleared, and the other blocks keep their bits. -/
def moveBits (d a₁ a₂ : Fin B) (x : Fin B × K → Bool) : Fin B × K → Bool :=
  fun p => if p.1 = a₂ then x (d, p.2) else if p.1 = d ∨ p.1 = a₁ then false else x p

/-- **Moving block `d` onto block `a₂` and clearing `d` and `a₁`** (the output of a teleported
gate, Gottesman arXiv:1310.2984, Section 6, l.441–445): the linear map sending the phase-point
operator `A(x, z)` to `A(x', z')`, `(x', z')` the moved point (`PhaseTeleport.moveBits`). As
every phase-point operator has trace one, it discards the old contents of `a₁` and `a₂`, carries
the content of `d` to `a₂`, and leaves the operator `A(0, 0)` on `d` and on `a₁`. -/
noncomputable def moveState (d a₁ a₂ : Fin B) (τ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ) :
    Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ :=
  ∑ x, ∑ z, ppCoef τ x z • ppoB (moveBits d a₁ a₂ x) (moveBits d a₁ a₂ z)

omit [Fintype K] [DecidableEq K] in
theorem blkOf_bpt_moveBits (d a₁ a₂ : Fin B) (x z : Fin B × K → Bool) :
    blkOf (bpt (moveBits d a₁ a₂ x) (moveBits d a₁ a₂ z)) = fun i =>
      if i = a₂ then blkOf (bpt x z) d else if i = d ∨ i = a₁ then 0 else blkOf (bpt x z) i := by
  funext i o
  rcases o with q | q <;> by_cases h₂ : i = a₂ <;> by_cases h : i = d ∨ i = a₁ <;>
    simp [blkOf, bpt, moveBits, h₂, h]

/-- **Moving a block moves the points**: the coefficients of the moved state, weighted by `G` at
the points of the blocks, are those of `τ` weighted by `G` at the moved points, in which block
`a₂` carries the point of `d` and the blocks `d` and `a₁` carry `0`. -/
theorem sum_ppCoef_moveState_mul (d a₁ a₂ : Fin B)
    (τ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ) (G : (Fin B → Symp K F2) → ℂ) :
    ∑ x, ∑ z, ppCoef (moveState d a₁ a₂ τ) x z * G (blkOf (bpt x z)) =
      ∑ x, ∑ z, ppCoef τ x z * G (fun i => if i = a₂ then blkOf (bpt x z) d
        else if i = d ∨ i = a₁ then 0 else blkOf (bpt x z) i) := by
  have h4 : ∀ f : (Fin B × K → Bool) → (Fin B × K → Bool) → (Fin B × K → Bool) →
      (Fin B × K → Bool) → ℂ, ∑ a, ∑ b, ∑ c, ∑ e, f a b c e = ∑ c, ∑ e, ∑ a, ∑ b, f a b c e := by
    intro f
    calc _ = ∑ a, ∑ c, ∑ b, ∑ e, f a b c e :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ c, ∑ a, ∑ b, ∑ e, f a b c e := Finset.sum_comm
      _ = ∑ c, ∑ a, ∑ e, ∑ b, f a b c e :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp only [moveState, ppCoef_sum, ppCoef_smul, ppCoef_ppoB, mul_ite, mul_one, mul_zero,
    Finset.sum_mul, ite_mul, zero_mul]
  rw [h4]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  simp [ite_and, blkOf_bpt_moveBits]

end Move

/-! ### Reading the blocks in the `Z` and `X` bases -/

section Readout

variable {B : ℕ} {K : Type} [Fintype K] [DecidableEq K]

/-- **The read-out of the blocks** in the bases `bas`: block `i` is read in the `Z` basis
(`bas i = false`, the `X` part of its point) or in the `X` basis (`bas i = true`, the `Z` part),
by `LogicalCSS.selPair`. -/
def readOut (bas : Fin B → Bool) (F : Fin B → Symp K F2) : Fin B → (K → F2) × (K → F2) :=
  fun i => LogicalCSS.selPair (bas i) (Symp.x (F i), Symp.z (F i))

/-- The `Z` bits read on the blocks measured in the `X` basis, as a vector on the qubits. -/
def readZ (bas : Fin B → Bool) (y : Fin B → (K → F2) × (K → F2)) : Fin B × K → F2 :=
  fun p => if bas p.1 then (y p.1).2 p.2 else 0

/-- **The basis vector of a mixed-basis outcome**: on the blocks read in the `Z` basis the
computational basis vector of the outcome, on the blocks read in the `X` basis the Hadamard basis
vector `2^(-k/2) ∑_u (-1)^(z · u) |u⟩` of the outcome. -/
noncomputable def mixedVec (bas : Fin B → Bool) (y : Fin B → (K → F2) × (K → F2)) :
    (Fin B × K → F2) → ℂ :=
  fun u => if ∀ p : Fin B × K, bas p.1 = false → u p = (y p.1).1 p.2 then
    (((Real.sqrt ((2 : ℝ) ^ #(univ.filter fun p : Fin B × K => bas p.1 = true)))⁻¹ : ℝ) : ℂ) *
      sg (readZ bas y ⬝ᵥ u)
    else 0

/-- **The character sum over the vectors supported on `S`**: `∑_w (-1)^(c · w)` over the
vectors `w` vanishing off `S` is `2^|S|` if `c` vanishes on `S` and `0` otherwise. -/
theorem sum_sg_dot_support {Q : Type} [Fintype Q] [DecidableEq Q] (S : Q → Prop) [DecidablePred S]
    (c : Q → F2) :
    ∑ w : Q → F2, (if ∀ q, ¬ S q → w q = 0 then sg (c ⬝ᵥ w) else 0) =
      if ∀ q, S q → c q = 0 then (2 : ℂ) ^ #(univ.filter S) else 0 := by
  have hterm : ∀ w : Q → F2, (if ∀ q, ¬ S q → w q = 0 then sg (c ⬝ᵥ w) else 0) =
      ∏ q, ((if S q then 1 else if w q = 0 then 1 else 0) * sg (c q * w q)) := by
    intro w
    rw [Finset.prod_mul_distrib, dotProduct, sg_sum]
    by_cases h : ∀ q, ¬ S q → w q = 0
    · have h1 : ∏ q, (if S q then (1 : ℂ) else if w q = 0 then 1 else 0) = 1 :=
        Finset.prod_eq_one fun q _ => by by_cases hq : S q <;> simp [hq, h q]
      rw [ite_eq_left h, h1, one_mul]
    · simp only [not_forall] at h
      obtain ⟨q, hq, hw⟩ := h
      have h0 : ∏ q, (if S q then (1 : ℂ) else if w q = 0 then 1 else 0) = 0 :=
        Finset.prod_eq_zero (mem_univ q) (by simp [hq, hw])
      rw [h0, zero_mul, ite_eq_right_iff]
      exact fun hall => absurd (hall q hq) hw
  simp only [hterm]
  rw [← Fintype.prod_sum fun (q : Q) (a : F2) =>
    (if S q then (1 : ℂ) else if a = 0 then 1 else 0) * sg (c q * a)]
  have hq : ∀ q, ∑ a : F2, (if S q then 1 else if a = 0 then 1 else 0) * sg (c q * a) =
      if S q then (if c q = 0 then 2 else 0) else 1 := by
    intro q
    rw [F2.sum_univ_two]
    by_cases hS : S q
    · simp only [hS, ite_true, one_mul, mul_zero, sg_zero, mul_one]
      exact one_add_sg (c q)
    · simp [hS]
  simp only [hq]
  rw [← Finset.prod_filter, Finset.prod_ite_zero, Finset.prod_const]
  simp [Finset.mem_filter]

/-- **The Born probability of a mixed-basis outcome** of a matrix `ρ` on the blocks: the outcome
`y` of reading block `i` in the `Z` basis (`bas i = false`) or the `X` basis (`bas i = true`) has
the probability `⟨b_y|ρ|b_y⟩`, `b_y = PhaseTeleport.mixedVec bas y`; outcomes with a nonzero
component that the basis does not read have probability `0`. -/
noncomputable def mixedBorn (ρ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ)
    (bas : Fin B → Bool) (y : Fin B → (K → F2) × (K → F2)) : ℝ :=
  if ∀ i, LogicalCSS.selPair (bas i) (y i) = y i then
    (star (mixedVec bas y) ⬝ᵥ (ρ *ᵥ mixedVec bas y)).re
  else 0

omit [Fintype K] [DecidableEq K] in
/-- **The read-out of a point**, for an outcome `y` with no component that the bases do not read:
the `X` bits agree with `y` on the blocks read in the `Z` basis and the `Z` bits on the blocks
read in the `X` basis. -/
theorem readOut_eq_iff {bas : Fin B → Bool} {y : Fin B → (K → F2) × (K → F2)}
    (hy : ∀ i, LogicalCSS.selPair (bas i) (y i) = y i) (x z : Fin B × K → Bool) :
    readOut bas (blkOf (bpt x z)) = y ↔
      (∀ p : Fin B × K, bas p.1 = false → toF x p = (y p.1).1 p.2) ∧
        ∀ p : Fin B × K, bas p.1 = true → toF z p = (y p.1).2 p.2 := by
  rw [funext_iff]
  constructor
  · intro h
    constructor
    · intro p hp
      have h1 := congrArg (fun w => w.1 p.2) ((h p.1).trans (hy p.1).symm)
      simpa [readOut, LogicalCSS.selPair, hp, blkOf, bpt] using h1
    · intro p hp
      have h1 := congrArg (fun w => w.2 p.2) ((h p.1).trans (hy p.1).symm)
      simpa [readOut, LogicalCSS.selPair, hp, blkOf, bpt] using h1
  · rintro ⟨hx, hz⟩ i
    rw [← hy i]
    cases hb : bas i
    · simp only [readOut, LogicalCSS.selPair, hb, Bool.false_eq_true, ite_false, Prod.mk.injEq,
        and_true]
      funext q
      exact hx (i, q) hb
    · simp only [readOut, LogicalCSS.selPair, hb, ite_true, Prod.mk.injEq, true_and]
      funext q
      exact hz (i, q) hb

/-- **The Born probabilities of a phase-point operator**: for an outcome `y` with no component
that the bases do not read, `⟨b_y|A(x, z)|b_y⟩` is `1` if the read-out of the point `(x, z)` is
`y` and `0` otherwise. -/
theorem mixedVec_ppoB {bas : Fin B → Bool} {y : Fin B → (K → F2) × (K → F2)}
    (hy : ∀ i, LogicalCSS.selPair (bas i) (y i) = y i) (x z : Fin B × K → Bool) :
    star (mixedVec bas y) ⬝ᵥ (ppoB x z *ᵥ mixedVec bas y) =
      if readOut bas (blkOf (bpt x z)) = y then 1 else 0 := by
  set n := #(univ.filter fun p : Fin B × K => bas p.1 = true)
  set r : ℂ := (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ)
  have hr : r * r * (2 : ℂ) ^ n = 1 := by
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    have : ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * (Real.sqrt ((2 : ℝ) ^ n))⁻¹) * (2 : ℝ) ^ n = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt h2, inv_mul_cancel₀ (by positivity)]
    simp only [r]
    exact_mod_cast this
  have hstar : ∀ u, star (mixedVec bas y u) = mixedVec bas y u := by
    intro u
    unfold mixedVec
    split_ifs
    · rw [star_mul', star_sg, Complex.star_def, Complex.conj_ofReal]
    · exact star_zero _
  have hmul : ∀ u, (ppoB x z *ᵥ mixedVec bas y) u =
      sg (toF z ⬝ᵥ (u + toF x)) * mixedVec bas y (toF x) := by
    intro u
    simp only [mulVec, dotProduct, ppoB, ppo_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  rw [dotProduct]
  simp only [Pi.star_apply, hstar, hmul]
  simp only [readOut_eq_iff hy]
  by_cases hX : ∀ p : Fin B × K, bas p.1 = false → toF x p = (y p.1).1 p.2
  · have hbX : mixedVec bas y (toF x) = r * sg (readZ bas y ⬝ᵥ toF x) := by
      unfold mixedVec
      rw [ite_eq_left hX]
    have hsum : ∑ u, mixedVec bas y u *
        (sg (toF z ⬝ᵥ (u + toF x)) * (r * sg (readZ bas y ⬝ᵥ toF x))) =
        r * r * ∑ w : Fin B × K → F2, (if ∀ p : Fin B × K, ¬ bas p.1 = true → w p = 0 then
          sg ((readZ bas y + toF z) ⬝ᵥ w) else 0) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight (toF x)) _ _ fun w => ?_
      rw [Equiv.coe_addRight]
      unfold mixedVec
      have hc : (∀ p : Fin B × K, bas p.1 = false → w p = (y p.1).1 p.2) ↔
          ∀ p : Fin B × K, ¬ bas p.1 = true → (w + toF x) p = 0 := by
        refine forall_congr' fun p => ?_
        rw [Bool.not_eq_true]
        refine imp_congr_right fun hp => ?_
        rw [Pi.add_apply, hX p hp, CharTwo.add_eq_zero]
      by_cases hw : ∀ p : Fin B × K, bas p.1 = false → w p = (y p.1).1 p.2
      · rw [ite_eq_left hw, ite_eq_left (hc.1 hw), add_dotProduct, sg_add]
        have hs := sg_mul_self (readZ bas y ⬝ᵥ toF x)
        have hw' : readZ bas y ⬝ᵥ w = readZ bas y ⬝ᵥ (w + toF x) + readZ bas y ⬝ᵥ toF x := by
          rw [dotProduct_add, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        rw [hw', sg_add]
        linear_combination (r * r * sg (readZ bas y ⬝ᵥ (w + toF x)) *
          sg (toF z ⬝ᵥ (w + toF x))) * hs
      · rw [ite_eq_right hw, ite_eq_right (fun h => hw (hc.2 h)), zero_mul, mul_zero]
    rw [hbX, hsum, sum_sg_dot_support (fun p : Fin B × K => bas p.1 = true)]
    by_cases hZ : ∀ p : Fin B × K, bas p.1 = true → toF z p = (y p.1).2 p.2
    · have hc : ∀ q : Fin B × K, bas q.1 = true → (readZ bas y + toF z) q = 0 := by
        intro q hq
        rw [Pi.add_apply, readZ, ite_eq_left hq, hZ q hq, CharTwo.add_self_eq_zero]
      rw [ite_eq_left hc, ite_eq_left ⟨hX, hZ⟩, hr]
    · have hc : ¬ ∀ q : Fin B × K, bas q.1 = true → (readZ bas y + toF z) q = 0 := by
        refine fun h => hZ fun q hq => ?_
        have := h q hq
        rw [Pi.add_apply, readZ, ite_eq_left hq, CharTwo.add_eq_zero] at this
        exact this.symm
      rw [ite_eq_right hc, ite_eq_right fun h => hZ h.2, mul_zero]
  · have hbX : mixedVec bas y (toF x) = 0 := by
      unfold mixedVec
      rw [ite_eq_right hX]
    rw [ite_eq_right fun h => hX h.1]
    simp only [hbX, mul_zero, Finset.sum_const_zero]

omit [Fintype K] [DecidableEq K] in
/-- The read-out of the blocks has no component that the bases do not read. -/
theorem selPair_readOut (bas : Fin B → Bool) (F : Fin B → Symp K F2) (i : Fin B) :
    LogicalCSS.selPair (bas i) (readOut bas F i) = readOut bas F i := by
  unfold readOut LogicalCSS.selPair
  cases bas i <;> simp

/-- **The mixed-basis read-out of the phase-point coefficients is the Born law**: for every
matrix `ρ` on the blocks, the signed pushforward of its coefficients along the read-out of the
blocks in the bases `bas` is the Born probability `⟨b_y|ρ|b_y⟩` of every outcome `y`
(Gottesman arXiv:1310.2984, Section 6, l.441–445: the blocks are measured in the `Z` or the `X`
basis at the end). -/
theorem ppPush_readOut (ρ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ) (bas : Fin B → Bool) :
    ppPush ρ (fun x z => readOut bas (blkOf (bpt x z))) = mixedBorn ρ bas := by
  funext y
  unfold ppPush mixedBorn
  by_cases hy : ∀ i, LogicalCSS.selPair (bas i) (y i) = y i
  · rw [ite_eq_left hy]
    congr 1
    conv_rhs => rw [← sum_ppCoef_smul ρ]
    simp only [sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul, mixedVec_ppoB hy,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
  · rw [ite_eq_right hy]
    refine (congrArg Complex.re (Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun z _ =>
      ite_eq_right fun h => hy fun i => ?_)).trans Complex.zero_re
    rw [← h]
    exact selPair_readOut bas _ i

end Readout

end PhaseTeleport
