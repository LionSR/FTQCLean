/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.CoherentNoise.Run
import FTQCLean.FT.Generic.Scheduling.RegisterSharing

/-!
# The fault runs of a circuit placed on registers

Gottesman, Sections 13.5, 15.8.2 and 15.8.3, eqs. (15.59)-(15.63), with Definition 10.1. The
systems of a circuit are placed at places of registers (`Kit.KSpec.place`). If the systems of the
faulty locations are alone in their registers, a fault run of the circuit on registers is, at every
basis state of the free places, a combination of fault runs of the given circuit with the same
fault path: the free places are a part of the bath.

## Main definitions

* `Kit.slice`: a vector of two registers at a basis state of the second one.

## Main statements

* `Kit.slice_ops_place`: the runs through the circuit on registers, at fixed basis states of the
  free places, are combinations of runs through the given circuit.
* `Kit.KSpec.eq_zero_of_place`: **if the fault runs on `Φ` give the outcome `o`, so do those of
  the circuit on registers.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Sections 13.5, 15.8.2 and 15.8.3, Lemma 15.7.
-/

open Finset Matrix

namespace HilbertMB

namespace Kit

open HilbertStrip CMCircuit Compile

/-! ### The slices of a vector of two registers -/

section Slice

variable {L L' U : Type} (φ : L' ≃ L × U)

/-- **The vector on `L`** at the basis state `z` of the other register. -/
def slice (z : U) : (L' → ℂ) →ₗ[ℂ] (L → ℂ) where
  toFun v x := v (φ.symm (x, z))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The blocks of an operator. -/
def block (N : Matrix L' L' ℂ) (z z' : U) : Matrix L L ℂ :=
  N.submatrix (fun x => φ.symm (x, z)) fun x => φ.symm (x, z')

/-- The slices after an operator. -/
theorem slice_mulVec [Fintype L] [Fintype L'] [Fintype U] (z : U) (N : Matrix L' L' ℂ)
    (v : L' → ℂ) : slice φ z (N *ᵥ v) = ∑ z', block φ N z z' *ᵥ slice φ z' v := by
  funext x
  rw [Finset.sum_apply]
  change ∑ y, N _ y * v y = _
  rw [← φ.symm.sum_comp, Fintype.sum_prod_type_right]
  rfl

/-- The blocks of an operator on `L`. -/
theorem block_idleOp [DecidableEq U] (N : Matrix L L ℂ) (z z' : U) :
    block φ (idleOp φ N) z z' = if z = z' then N else 0 := by
  ext x y
  simp only [block, idleOp, submatrix_apply, Equiv.apply_symm_apply, kroneckerMap_apply]
  rw [Matrix.one_apply]
  split_ifs <;> simp

/-- **One step**: the slices of a vector obtained from `ψ` with the operators `W`, after an operator
with blocks in `S`, are obtained from `ψ` with the operators `S * W`. -/
theorem slice_mulVec_mem [Fintype L] [Fintype L'] [Finite U] [DecidableEq L]
    {S W : Submodule ℂ (Matrix L L ℂ)} {ψ : L → ℂ} {w : L' → ℂ}
    (hw : ∀ z, slice φ z w ∈ W.map ((Matrix.mulVecBilin ℂ ℂ).flip ψ)) {N : Matrix L' L' ℂ}
    (hN : ∀ z z', block φ N z z' ∈ S) (z : U) :
    slice φ z (N *ᵥ w) ∈ (S * W).map ((Matrix.mulVecBilin ℂ ℂ).flip ψ) := by
  have := Fintype.ofFinite U
  rw [slice_mulVec]
  refine Submodule.sum_mem _ fun z' _ => ?_
  obtain ⟨K, hK, hKe⟩ := hw z'
  refine ⟨block φ N z z' * K, Submodule.mul_mem_mul (hN z z') hK, ?_⟩
  rw [← hKe]
  exact (mulVec_mulVec ψ _ K).symm

end Slice

/-! ### The runs -/

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] [Inhabited Lb] {A : Alphabet Lb}
  {lam : Type} [Fintype lam] [DecidableEq lam] {B V : Type} [Fintype B] [DecidableEq B] [Fintype V]
  [DecidableEq V]

/-- **The blocks of the operators of a location on registers** are operators of the location of the
given circuit, if a faulty location shares its registers with no other system. -/
theorem block_mem_locSp {M : Type} {n : ℕ} (P : Prog A B M n) (e : B ↪ V × lam) {F : Prop}
    {i : Fin (n + 2)} (h : F → ∀ b, b ∈ P.blk i ↔ (e b).1 ∈ (P.place e).blk i) (m : M)
    (v : A.Ov (P.sh i)) {N : Matrix (V → lam → Lb) (V → lam → Lb) ℂ}
    (hN : N ∈ (locSp (A := A.reg lam) ((P.place e).sh i) F ((P.place e).sel i m) v).map
      (liftA ((P.place e).pos i)).toLinearMap) (z z' : Free e → Lb) :
    block (splitAt e Lb) N z z' ∈
      (locSp (P.sh i) F (P.sel i m) v).map (liftA (P.pos i)).toLinearMap := by
  by_cases hF : F
  · have h1 := (mem_locSp_map_iff_of_fault (A := A.reg lam) ((P.place e).pos i) hF _ v N).1 hN
    exact (mem_locSp_map_iff_of_fault (P.pos i) hF _ v _).2
      (isSupportedOn_splitAt e (h hF) h1 z z')
  · obtain ⟨G, hG, rfl⟩ := hN
    refine Submodule.span_induction (p := fun G _ => block (splitAt e Lb)
      ((liftA (Lb := lam → Lb) ((P.place e).pos i)).toLinearMap G) z z' ∈
        (locSp (P.sh i) F (P.sel i m) v).map (liftA (P.pos i)).toLinearMap) (fun G hG => ?_) ?_
      (fun G G' _ _ h h' => ?_) (fun c G _ h => ?_) hG
    · obtain ⟨o, ho, rfl⟩ := hG.resolve_left hF
      have h1 : (liftA (Lb := lam → Lb) ((P.place e).pos i)).toLinearMap
          ((A.reg lam).gate ((P.place e).sh i) ((P.place e).sel i m) o) =
            idleOp (splitAt e Lb) (lift (P.pos i) (A.gate (P.sh i) (P.sel i m) o)) :=
        lift_place e (P.pos i) (A.gate (P.sh i) (P.sel i m) o)
      rw [h1, block_idleOp]
      split_ifs
      · exact ⟨_, Submodule.subset_span (Or.inr ⟨o, ho, rfl⟩), rfl⟩
      · exact Submodule.zero_mem _
    · rw [map_zero]
      exact Submodule.zero_mem _
    · rw [map_add]
      exact Submodule.add_mem _ h h'
    · rw [map_smul]
      exact Submodule.smul_mem _ c h

/-- **The runs through the circuit on registers** (Gottesman, eqs. (15.59), (15.60)): if the slices
of a vector are obtained from `ψ` with the operators `W`, the slices after a run are obtained from
`ψ` with the runs through the given circuit after `W`. -/
theorem slice_ops_place {M : Type} {n : ℕ} (P : Prog A B M n) (e : B ↪ V × lam)
    {F : Fin (n + 2) → Prop} (h : ∀ i, F i → ∀ b, b ∈ P.blk i ↔ (e b).1 ∈ (P.place e).blk i)
    (v : ∀ i, A.Ov (P.sh i)) (ψ : (B → Lb) → ℂ) : ∀ (l : List (Fin (n + 2))) (m : M)
      (W : Submodule ℂ (Matrix (B → Lb) (B → Lb) ℂ)) (w : (V → lam → Lb) → ℂ),
      (∀ z, slice (splitAt e Lb) z w ∈ W.map ((Matrix.mulVecBilin ℂ ℂ).flip ψ)) →
      ∀ N ∈ (P.place e).data.ops F v l m, ∀ z, slice (splitAt e Lb) z (N *ᵥ w) ∈
        (P.data.ops F v l m * W).map ((Matrix.mulVecBilin ℂ ℂ).flip ψ)
  | [], m, W, w, hw, N, hN, z => by
    obtain ⟨c, rfl⟩ := Submodule.mem_one.mp (show N ∈ (1 : Submodule ℂ _) from hN)
    rw [show P.data.ops F v [] m = 1 from rfl, one_mul, Algebra.algebraMap_eq_smul_one,
      smul_mulVec, one_mulVec, map_smul]
    exact Submodule.smul_mem _ c (hw z)
  | i :: l, m, W, w, hw, N, hN, z => by
    rw [show P.data.ops F v (i :: l) m = _ from LocData.ops_cons P.data F v i l m, mul_assoc]
    refine Submodule.mul_induction_on
      ((LocData.ops_cons (P.place e).data F v i l m).le hN) (fun N₁ hN₁ N₂ hN₂ => ?_)
      fun N₁ N₂ h₁ h₂ => ?_
    · rw [← mulVec_mulVec]
      exact slice_ops_place P e h v ψ l (P.upd i m (v i)) _ (N₂ *ᵥ w)
        (slice_mulVec_mem _ hw fun z z' => block_mem_locSp P e (h i) m (v i) hN₂ z z') N₁ hN₁ z
    · rw [add_mulVec, map_add]
      exact Submodule.add_mem _ h₁ h₂

namespace KSpec

variable {Out : Type} {s : KSpec A Out} {e : s.B ↪ V × lam} {Φ : Finset (Fin (s.n + 2))}

/-- **The fault runs of the circuit on registers at a basis state of the free places** are
combinations of fault runs of the given circuit with the same fault path. -/
theorem slice_mem_runSpan
    (h : ∀ i ∈ Φ, ∀ b, b ∈ s.circ.prog.blk i ↔ (e b).1 ∈ (s.place e).circ.prog.blk i)
    {ψ : (s.B → Lb) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    {ξ : (s.place e).circ.Rec × (V → lam → Lb) → ℂ}
    (hξ : ξ ∈ ((s.place e).circ.withInput (placeInput e ψ) (placeInput_norm e hψ)).runSpan Φ)
    (z : Free e → Lb) : (fun q : s.circ.Rec × (s.B → Lb) =>
      ξ (q.1, (splitAt e Lb).symm (q.2, z))) ∈ (s.circ.withInput ψ hψ).runSpan Φ := by
  intro o
  obtain ⟨N, hN, hNe⟩ := hξ o
  have h1 := slice_ops_place s.circ.prog e (F := (· ∈ Φ)) h (s.circ.visR o) ψ
    (List.finRange (s.n + 2)) s.circ.m0 1 (placeInput e ψ) (fun z => ?_) N hN z
  · have h2 : slice (splitAt e Lb) z (N *ᵥ placeInput e ψ) =
        fun x => ξ (o, (splitAt e Lb).symm (x, z)) := congrArg (slice (splitAt e Lb) z) hNe
    rw [mul_one] at h1
    obtain ⟨K, hK, hKe⟩ := h1
    exact ⟨K, hK, hKe.trans h2⟩
  · refine ⟨algebraMap ℂ _ (if z = fun _ => default then 1 else 0),
      Submodule.algebraMap_mem _, funext fun x => ?_⟩
    change ((algebraMap ℂ (Matrix (s.B → Lb) (s.B → Lb) ℂ) _) *ᵥ ψ) x =
      ψ (splitAt e Lb ((splitAt e Lb).symm (x, z))).1 *
        if (splitAt e Lb ((splitAt e Lb).symm (x, z))).2 = fun _ => default then 1 else 0
    rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, Equiv.apply_symm_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm]

/-- **If the fault runs on `Φ` give the outcome `o`, so do the fault runs on `Φ` of the circuit on
registers**, for fault paths of locations whose systems are alone in their registers. -/
theorem eq_zero_of_place
    (h : ∀ i ∈ Φ, ∀ b, b ∈ s.circ.prog.blk i ↔ (e b).1 ∈ (s.place e).circ.prog.blk i)
    {ψ : (s.B → Lb) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {o : Out}
    (hG : ∀ ξ ∈ (s.circ.withInput ψ hψ).runSpan Φ, ∀ p, s.circ.readR p ≠ o → ξ p = 0)
    {ξ : (s.place e).circ.Rec × (V → lam → Lb) → ℂ}
    (hξ : ξ ∈ ((s.place e).circ.withInput (placeInput e ψ) (placeInput_norm e hψ)).runSpan Φ)
    (p : (s.place e).circ.Rec × (V → lam → Lb)) (hp : (s.place e).circ.readR p ≠ o) :
    ξ p = 0 := by
  have h1 := hG _ (slice_mem_runSpan h hψ hξ (splitAt e Lb p.2).2) (p.1, (splitAt e Lb p.2).1) hp
  change ξ (p.1, (splitAt e Lb).symm (splitAt e Lb p.2)) = 0 at h1
  rwa [Equiv.symm_apply_apply] at h1

end KSpec

end Kit

end HilbertMB
