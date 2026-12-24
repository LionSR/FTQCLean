/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneThreeRoundRectangle
import FTQCLean.FT.Threshold.SteaneFactoryCircuit

/-!
# Fixed-transcript operations on the two Steane data blocks

The data space is the existing CSS two-block code. Equalities on encoded product
kets extend linearly to its entire code space, including entangled logical inputs.
-/

open Finset Matrix Steane713.Ancilla
open GateTeleportation (tensorBlock)

namespace Steane713.Syndrome.CNOT

noncomputable abbrev Encoded := css.twoBlock.toStabCode.codeSpace
abbrev EndBlock := Ket →ₗ[ℂ] Ket
abbrev EndPair := State →ₗ[ℂ] State
abbrev U := Clifford.transversalCNOT Wire

def pack (x y : Word) : Registers := fun p => if p.1 then y p.2 else x p.2

def columns : Joint ≃ Registers where
  toFun p := pack (fun i => (p i).1) (fun i => (p i).2)
  invFun s := config (fun i => s (false, i)) (fun i => s (true, i))
  left_inv _ := rfl
  right_inv s := by funext ⟨b, i⟩; cases b <;> rfl

/-- Apply two independent physical maps, even to a ket entangled across the banks. -/
def blocks (L R : EndBlock) : EndPair where
  toFun d s := L (fun x => R (fun y => d (pack x y)) (fun i => s (true, i))) (fun i => s (false, i))
  map_add' d e := by
    funext s
    change L (fun x => R ((fun y => d (pack x y)) + (fun y => e (pack x y))) _) _ = _
    simp only [map_add, Pi.add_apply]
    exact congrFun (L.map_add _ _) _
  map_smul' c d := by
    funext s
    change L (fun x => R (c • (fun y => d (pack x y))) _) _ = _
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply]
    exact congrFun (L.map_smul c _) _

@[simp] theorem blocks_product (L R : EndBlock) (x y : Ket) :
    blocks L R (tensorBlock x y) = tensorBlock (L x) (R y) := by
  funext s
  change L (fun u => R (x u • y) _) _ = _
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_comm (x _)]
  exact congrFun (L.map_smul (R y _) x) _ |>.trans (mul_comm ..)

/-- Computational product kets span the entire register, including unencoded inputs. -/
theorem product_ext {V : Type*} [AddCommGroup V] [Module ℂ V] (L R : State →ₗ[ℂ] V)
    (prod : ∀ x y, L (tensorBlock x y) = R (tensorBlock x y)) :
    L = R := by
  apply LinearMap.ext
  intro d
  rw [L.pi_apply_eq_sum_univ, R.pi_apply_eq_sum_univ]
  apply sum_congr rfl
  intro s _
  let word (b : Bool) (u : Registers) : Word := fun i => u (b, i)
  have basis : (fun j => if s = j then (1 : ℂ) else 0) = tensorBlock
      (fun x => if word false s = x then 1 else 0) (fun y => if word true s = y then 1 else 0) := by
    funext t
    have eq : s = t ↔ word false s = word false t ∧ word true s = word true t := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨hx, hy⟩
        funext ⟨b, i⟩
        cases b
        · exact congrFun hx i
        · exact congrFun hy i
    change (if s = t then _ else _) =
      (if word false s = word false t then _ else _) * (if word true s = word true t then _ else _)
    split_ifs <;> simp_all
  rw [basis, prod]

theorem coset_product (s : Registers) :
    css.twoBlock.cosetState s =
      tensorBlock (css.cosetState fun i => s (false, i)) (css.cosetState fun i => s (true, i)) := by
  classical
  funext t
  simp only [CSSCode.cosetState, CSSCode.mem_twoBlock_C_X, Pi.sub_def, tensorBlock]
  split_ifs <;> simp_all

theorem dual_parts {s : Registers} (h : s ∈ css.twoBlock.C_Z.dual) :
    (fun i => s (false, i)) ∈ css.C_Z.dual ∧ (fun i => s (true, i)) ∈ css.C_Z.dual := by
  constructor
  · apply LinearCode.mem_dual.mpr
    intro z hz
    have eq := LinearCode.mem_dual.mp h (pack z 0) ⟨hz, css.C_Z.zero_mem⟩
    simpa [pack, dotProduct, Fintype.sum_prod_type] using eq
  · apply LinearCode.mem_dual.mpr
    intro z hz
    have eq := LinearCode.mem_dual.mp h (pack 0 z) ⟨css.C_Z.zero_mem, hz⟩
    simpa [pack, dotProduct, Fintype.sum_prod_type] using eq

theorem encoded_ext (L R : EndPair)
    (prod : ∀ x ∈ code.codeSpace, ∀ y ∈ code.codeSpace, L (tensorBlock x y) = R (tensorBlock x y))
    {d : State} (hd : d ∈ Encoded) : L d = R d := by
  have inc : Encoded ≤ LinearMap.ker (L - R) := by
    rw [Encoded, ← CSSCode.span_cosetState_eq_codeSpace]
    apply Submodule.span_le.mpr
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨h₀, h₁⟩ := dual_parts hs
    change L (css.twoBlock.cosetState s) - R _ = 0
    rw [sub_eq_zero, coset_product]
    exact prod _ (css.cosetState_mem_codeSpace h₀) _ (css.cosetState_mem_codeSpace h₁)
  exact sub_eq_zero.mp (inc hd)

theorem logical_encoded {d : State} (hd : d ∈ Encoded) : U *ᵥ d ∈ Encoded := by
  rw [Encoded, ← css.map_codeSpace_transversalCNOT]
  exact Submodule.mem_map_of_mem hd

theorem logical_basis (u v : Word) :
    U *ᵥ css.twoBlock.cosetState (pack u v) = css.twoBlock.cosetState (pack u (v + u)) :=
  css.transversalCNOT_mulVec_cosetState u v

/-- Simultaneous Pauli errors on the two output banks. -/
noncomputable abbrev errorOp (P Q : Pauli Wire) : EndPair :=
  (Pauli.toMatrix (Gadget.twoBlockPauli (P, Q))).mulVecLin

theorem error_product (P Q : Pauli Wire) (x y : Ket) :
    errorOp P Q (tensorBlock x y) = tensorBlock (act P x) (act Q y) :=
  Gadget.toMatrix_twoBlockPauli_mulVec_tensorBlock P Q x y

theorem propagate (x z u v : Word) (d : State) :
    U *ᵥ errorOp (xz x z) (xz u v) d = errorOp (xz x (z + v)) (xz (u + x) v) (U *ᵥ d) := by
  change U *ᵥ (Pauli.toMatrix _ *ᵥ d) = Pauli.toMatrix _ *ᵥ (U *ᵥ d)
  rw [mulVec_mulVec, Clifford.transversalCNOT_mul_toMatrix, Gadget.steaneEC_X_propagation,
    ← mulVec_mulVec]

end Steane713.Syndrome.CNOT
