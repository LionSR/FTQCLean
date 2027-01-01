/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Inputs.Pauli
import FTQCLean.FT.Tower.Gadgets.Noiseless.OutJoint

/-!
# The reduced state of a tensor product over blocks

A tensor product of matrices on blocks of qubits `Σ i, B i` (`CSSInput.sigmaTensor`) is the joint
state of independent systems, such as the towers of Gottesman (`arXiv:1310.2984v3`, Sections 6–7),
each run on its own qubits. This file computes its partial trace onto some qubits of some of the
blocks: for an injective choice `π : J ↪ ι` of blocks and embeddings `g j : O j ↪ B (π j)`, the
partial trace onto the qubits `g j o` of the blocks `π j` is the tensor product over `j` of the
partial traces of the factors `π j` onto the images of `g j`, times the traces of the factors of
the blocks not chosen (`CSSInput.outTrace_sigmaMap_sigmaTensor`).

## Main statements

* `CSSInput.outTrace_apply_eq_sum`: an entry of a partial trace as a sum over the configurations
  of all qubits with the given values on the kept qubits.
* `CSSInput.outTrace_sigmaMap_sigmaTensor`: the reduced state of a tensor product over blocks on
  some qubits of some of the blocks.
* `CSSInput.outExt_smul`: the extension by `|0⟩` is linear.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Sections 6–7.
-/

open Matrix Finset FTQCLean.Tower

namespace CSSInput

section Entry

variable {Q O : Type} [Fintype Q] [DecidableEq Q] [Fintype O] (out : O ↪ Q)

/-- **An entry of a partial trace** as a sum over the configurations `u` of all qubits that take
the values `a` on the kept qubits: `⟨a| tr_rest A |b⟩ = ∑_u A u (u + δ)`, where `δ` is `a + b` on
the kept qubits and `0` on the others. -/
theorem outTrace_apply_eq_sum (A : Matrix (Q → F2) (Q → F2) ℂ) (a b : O → F2) :
    outTrace out A a b = ∑ u : Q → F2,
      if ∀ o, u (out o) = a o then A u (u + outJoin out (a + b) 0) else 0 := by
  classical
  rw [← (Noiseless.outJoinEquiv out).sum_comp, Fintype.sum_prod_type]
  have e : ∀ (x : O → F2) (c : OutRest out → F2),
      (∀ o, outJoin out x c (out o) = a o) ↔ x = a := fun x c => by
    simp only [outJoin_out]
    exact ⟨funext, fun h o => congrFun h o⟩
  simp only [Noiseless.outJoinEquiv, Equiv.coe_fn_mk, e]
  rw [Finset.sum_eq_single a (fun x _ hx => Finset.sum_eq_zero fun c _ => ite_eq_right hx)
    (fun h => absurd (mem_univ a) h)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ite_eq_left rfl, outJoin_add, add_zero]
  congr 2
  funext o
  simp only [Pi.add_apply, ← add_assoc, F2.add_self, zero_add]

/-- **The extension by `|0⟩` is linear**: `(c σ) ⊗ |0…0⟩⟨0…0| = c (σ ⊗ |0…0⟩⟨0…0|)`. -/
theorem outExt_smul (c : ℂ) (σ : Matrix (O → F2) (O → F2) ℂ) :
    outExt out (c • σ) = c • outExt out σ := by
  ext u v
  simp only [outExt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

omit [Fintype Q] in
/-- Off the image of `out`, a configuration joined with `0` vanishes. -/
theorem outJoin_zero_of_notMem (a : O → F2) {q : Q} (hq : ¬∃ o, out o = q) :
    outJoin out a 0 q = 0 := by
  rw [outJoin, dite_eq_right hq]
  rfl

end Entry

section Sigma

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] {B : ι → Type}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)] {O : J → Type} [∀ j, Fintype (O j)]
  [∀ j, DecidableEq (O j)] (π : J ↪ ι) (g : ∀ j, O j ↪ B (π j))

omit [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (B i)] [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] in
/-- A qubit of the block `π j` hit by `sigmaMap π g` is the image under `g j` of a qubit of
`O j`. -/
theorem exists_of_sigmaMap_eq {o : Σ j, O j} {j : J} {x : B (π j)}
    (h : Function.Embedding.sigmaMap π g o = ⟨π j, x⟩) : ∃ o' : O j, o = ⟨j, o'⟩ ∧ g j o' = x := by
  obtain ⟨j', o'⟩ := o
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := π.injective h₁
  exact ⟨o', rfl, eq_of_heq h₂⟩

omit [DecidableEq J] [∀ j, DecidableEq (O j)] in
/-- **The reduced state of a tensor product over blocks** (Gottesman `arXiv:1310.2984v3`,
Sections 6–7: towers run on disjoint qubits): the partial trace of `⊗_i M i` onto the qubits
`g j o` of the blocks `π j` is the tensor product over `j` of the partial traces of `M (π j)`
onto the images of `g j`, times the product of the traces of the factors `M t` of the blocks not
chosen. -/
theorem outTrace_sigmaMap_sigmaTensor (M : ∀ i, Matrix (B i → F2) (B i → F2) ℂ) :
    outTrace (Function.Embedding.sigmaMap π g) (sigmaTensor M) =
      (∏ t ∈ (univ.map π)ᶜ, (M t).trace) •
        sigmaTensor fun j => outTrace (g j) (M (π j)) := by
  classical
  ext a b
  set e := Function.Embedding.sigmaMap π g with he
  set δ := outJoin e (a + b) 0 with hδ
  rw [outTrace_apply_eq_sum, Matrix.smul_apply, smul_eq_mul]
  simp only [sigmaTensor, Matrix.of_apply]
  -- the block `i` of the summand
  let f : ∀ i, (B i → F2) → ℂ := fun i w =>
    if ∀ (o : Σ j, O j) (x : B i), e o = ⟨i, x⟩ → w x = a o then
      M i w (w + fun q => δ ⟨i, q⟩) else 0
  have hsum : (∑ u : (Σ i, B i) → F2, if ∀ o, u (e o) = a o then
      ∏ i, M i (fun q => u ⟨i, q⟩) (fun q => (u + δ) ⟨i, q⟩) else 0) =
      ∏ i, ∑ w, f i w := by
    rw [Fintype.prod_sum]
    refine Fintype.sum_equiv (Equiv.piCurry fun _ _ => F2) _ _ fun u => ?_
    simp only [f, Fintype.prod_ite_zero]
    refine if_congr ⟨fun h i o x hx => (congrArg u hx).symm.trans (h o),
      fun h o => h (e o).1 o (e o).2 rfl⟩ rfl rfl
  rw [hsum, ← Finset.prod_mul_prod_compl (univ.map π), Finset.prod_map, mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun t ht => ?_
    have ht' : ∀ j, π j ≠ t := fun j hj => by simp [← hj] at ht
    have hne : ∀ (o : Σ j, O j) (x : B t), e o ≠ ⟨t, x⟩ := fun o x h =>
      ht' o.1 (congrArg Sigma.fst h)
    have hδt : (fun q => δ ⟨t, q⟩) = 0 := funext fun q =>
      outJoin_zero_of_notMem e (a + b) fun ⟨o, ho⟩ => hne o q ho
    simp only [f, hδt, add_zero, Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun w _ => ite_eq_left fun o x h => absurd h (hne o x)
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [outTrace_apply_eq_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hc : (∀ (o : Σ j, O j) (x : B (π j)), e o = ⟨π j, x⟩ → w x = a o) ↔
        ∀ o, w (g j o) = a ⟨j, o⟩ := by
      refine ⟨fun h o => h ⟨j, o⟩ (g j o) rfl, fun h o x hx => ?_⟩
      obtain ⟨o', rfl, rfl⟩ := exists_of_sigmaMap_eq π g hx
      exact h o'
    have hd : (fun q => δ ⟨π j, q⟩) =
        outJoin (g j) ((fun q => a ⟨j, q⟩) + fun q => b ⟨j, q⟩) 0 := by
      funext x
      by_cases hx : ∃ o, g j o = x
      · obtain ⟨o, rfl⟩ := hx
        have h₁ : (⟨π j, g j o⟩ : Σ i, B i) = e ⟨j, o⟩ := rfl
        rw [h₁, hδ, outJoin_out, outJoin_out]
        rfl
      · rw [outJoin_zero_of_notMem (g j) _ hx]
        refine outJoin_zero_of_notMem e (a + b) fun ⟨o, ho⟩ => hx ?_
        obtain ⟨o', -, ho'⟩ := exists_of_sigmaMap_eq π g ho
        exact ⟨o', ho'⟩
    simp only [f, hc, hd]

end Sigma

end CSSInput
