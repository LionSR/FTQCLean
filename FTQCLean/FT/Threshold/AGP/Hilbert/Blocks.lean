/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Hilbert.Code
import FTQCLean.FT.ExRec.Hilbert.Memory.RectsMeas

/-!
# Gadgets on several padded Steane blocks

A gadget of a level of the AGP tower acts on several blocks, each holding the seven data qubits of
a Steane block and further systems `X` (`HilbertMB.MemTower.sCodeF.padded`). This file transports
the multi-block GPP and GCP (Definitions 10.10, 10.11, `HilbertMB.BlockCode.IsGaMB`) from the
Steane code of the data qubits to the padded code: an operator on the padded blocks has them as
soon as every slice of it between two configurations of the systems `X` has them for the Steane
code (`HilbertMB.MemTower.isGaMB_padded`), the systems `X` being carried in the syndrome register
(Theorem 10.1 with environments, `HilbertMB.BlockCode.isGaMB_envExt`).

## Main definitions

* `HilbertMB.MemTower.padSlice`: the slice of an operator on padded blocks between two
  configurations of the padding systems.
* `HilbertMB.MemTower.padKron`: an operator on the data qubits of padded blocks, the identity on
  the padding systems.
* `HilbertMB.Compile.colSys`, `HilbertMB.Compile.colOp`: the physical systems of the column `i` of
  the blocks `S`, and the column operator of an operator acting on them.

## Main statements

* `HilbertMB.BlockCode.IsGaMB.reindexY`: the multi-block properties pass to a code whose physical
  configurations are relabelled.
* `HilbertMB.MemTower.isGaMB_padded`: **the multi-block properties of an operator on padded
  blocks from those of its slices.**
* `HilbertMB.MemTower.isGaMB_padded_of_mem_span_partG`: **Proposition 11.1 on padded blocks**:
  the transversal gadgets with unitary column gates and anything on the faulty columns.
* `HilbertMB.Compile.submatrix_cur_eq_column`: an operator acting on the column `i` of the blocks
  `S`, read block by block, is a transversal operator with the single nontrivial column `i`.
* `HilbertMB.Compile.exists_mem_partG_of_mem_branchSet`,
  `HilbertMB.Compile.isGaMB_padded_of_mem_branchSet`: **the Pauli branches of a transversal gadget
  on padded blocks** (Proposition 11.1 with Corollary 10.2): seven locations on the successive
  columns, each faulty one with a Pauli operator on its column; every branch, read block by block,
  is a transversal gadget with anything on the faulty columns, so it satisfies the multi-block GPP
  and GCP of the padded code with its number of faults.
* `HilbertMB.MemTower.meas_sCode`: **a transversal `Z` measurement of a Steane block in decoded
  coordinates**, with at most one faulty column, acts on the filtered inputs as the projector on
  the Hamming decoding of the reported word times a syndrome operator.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.10, 10.11, Theorem 10.1, Corollary 10.2, Proposition 11.1,
Sections 12.3, 14.4.2.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

namespace BlockCode

section ReindexY

variable {B Y Y' Lb Rb : Type} [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y]
  [Fintype Y'] [DecidableEq Y'] [Fintype Lb] [DecidableEq Lb] [Fintype Rb] [DecidableEq Rb]
  (Q : BlockCode Y Lb Rb)

/-- The configurations of all the blocks, relabelled block by block. -/
abbrev blkArr (B : Type) (e : Y' ≃ Y) : (B → Y') ≃ (B → Y) :=
  Equiv.piCongrRight fun _ : B => e

omit [DecidableEq B] in
/-- The \*-decoder of all the blocks of a code with relabelled physical configurations. -/
theorem gDec_reindexY (e : Y' ≃ Y) :
    (Q.reindexY e).gDec B = (Q.gDec B).submatrix id (blkArr B e) := by
  ext x σ
  rfl

/-- The decoded operators of a code with relabelled physical configurations. -/
theorem gDec_conj_reindexY (e : Y' ≃ Y) (M : Matrix (B → Y) (B → Y) ℂ) :
    (Q.reindexY e).gDec B * M.submatrix (blkArr B e) (blkArr B e) *
        ((Q.reindexY e).gDec B)ᴴ = Q.gDec B * M * (Q.gDec B)ᴴ := by
  rw [gDec_reindexY, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    submatrix_id_id]

/-- The filters of all the blocks are those of the code before relabelling. -/
theorem gFilt_reindexY (e : Y' ≃ Y) (S : Finset B) (r : B → ℕ) :
    (Q.reindexY e).gFilt S r = Q.gFilt S r :=
  rfl

omit [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] in
/-- An operator supported on `S` stays supported on `S` when the configurations of every block are
relabelled. -/
theorem isSupportedOn_submatrix_blkArr {M : Matrix (B → Y) (B → Y) ℂ} {S : Finset B}
    (h : Matrix.IsSupportedOn (X := fun _ : B => Y) M S) (e : Y' ≃ Y) :
    Matrix.IsSupportedOn (X := fun _ : B => Y') (M.submatrix (blkArr B e) (blkArr B e)) S := by
  refine ⟨fun σ τ ⟨v, hv, hne⟩ => h.1 _ _ ⟨v, hv, fun h' => hne (e.injective h')⟩,
    fun σ τ σ' τ' h1 h2 h3 h4 => h.2 _ _ _ _ (fun v hv => ?_) (fun v hv => ?_)
      (fun v hv => ?_) fun v hv => ?_⟩
  · exact congrArg e (h1 v hv)
  · exact congrArg e (h2 v hv)
  · exact congrArg e (h3 v hv)
  · exact congrArg e (h4 v hv)

variable {Q}

/-- **The multi-block properties pass to a code with relabelled physical configurations**
(Definitions 10.10, 10.11). -/
theorem IsGaMB.reindexY {t s : ℕ} {S : Finset B} {U : Matrix (B → Lb) (B → Lb) ℂ}
    {M : Matrix (B → Y) (B → Y) ℂ} (h : Q.IsGaMB t S U M s) (e : Y' ≃ Y) :
    (Q.reindexY e).IsGaMB t S U (M.submatrix (blkArr B e) (blkArr B e)) s := by
  refine ⟨isSupportedOn_submatrix_blkArr h.supp e, fun r hr => ?_, fun r hr => ?_⟩
  · rw [gDec_conj_reindexY, gFilt_reindexY, gFilt_reindexY]
    exact h.gpp r hr
  · rw [gDec_conj_reindexY, gFilt_reindexY]
    exact h.gcp r hr

end ReindexY

end BlockCode

namespace MemTower

open BlockCode

section Padded

variable {B : Type} [Fintype B] [DecidableEq B] (X : Type) [Fintype X] [DecidableEq X]

/-- **The slice of an operator on padded blocks** between the configurations `u` and `u'` of the
padding systems: an operator on the data qubits of the blocks. -/
def padSlice (u u' : B → X → F2) (M : Matrix (B → Fin 7 ⊕ X → F2) (B → Fin 7 ⊕ X → F2) ℂ) :
    Matrix (B → Fin 7 → F2) (B → Fin 7 → F2) ℂ :=
  of fun σ τ => M (fun b => Sum.elim (σ b) (u b)) (fun b => Sum.elim (τ b) (u' b))

/-- **The multi-block properties of an operator on padded blocks from those of its slices**
(Definitions 10.10, 10.11, Theorem 10.1, Section 14.4.2): an operator supported on the blocks `S`
whose slices between configurations of the padding systems all have the properties for the
Steane code has them for the padded code. -/
theorem isGaMB_padded {t s : ℕ} {S : Finset B} {U : Matrix (B → F2) (B → F2) ℂ}
    {M : Matrix (B → Fin 7 ⊕ X → F2) (B → Fin 7 ⊕ X → F2) ℂ}
    (hsupp : Matrix.IsSupportedOn (X := fun _ : B => Fin 7 ⊕ X → F2) M S)
    (h : ∀ u u' : B → X → F2, sCodeF.IsGaMB t S U (padSlice X u u' M) s) :
    (sCodeF.padded X).IsGaMB t S U M s := by
  have hM : M = (M.submatrix (blkArr B (padE X)).symm (blkArr B (padE X)).symm).submatrix
      (blkArr B (padE X)) (blkArr B (padE X)) := by
    rw [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  rw [hM]
  refine IsGaMB.reindexY (isGaMB_envExt sCodeF 0 ?_ fun u u' => ?_) (padE X)
  · exact isSupportedOn_submatrix_blkArr hsupp _
  · exact h u u'

/-- The configurations of padded blocks, split into the data qubits and the padding systems of
all the blocks. -/
abbrev padSplit (B : Type) : (B → Fin 7 ⊕ X → F2) ≃ (B → Fin 7 → F2) × (B → X → F2) :=
  (blkArr B (padE X)).trans (BlockCode.pairEquiv B (Fin 7 → F2) (X → F2))

/-- **An operator on the data qubits of padded blocks**, the identity on the padding systems. -/
noncomputable def padKron (D : Matrix (B → Fin 7 → F2) (B → Fin 7 → F2) ℂ) :
    Matrix (B → Fin 7 ⊕ X → F2) (B → Fin 7 ⊕ X → F2) ℂ :=
  (D ⊗ₖ (1 : Matrix (B → X → F2) (B → X → F2) ℂ)).submatrix (padSplit X B) (padSplit X B)

omit [DecidableEq B] [DecidableEq X] in
theorem padKron_apply (D : Matrix (B → Fin 7 → F2) (B → Fin 7 → F2) ℂ)
    (σ τ : B → Fin 7 ⊕ X → F2) :
    padKron X D σ τ = D (fun b => σ b ∘ Sum.inl) (fun b => τ b ∘ Sum.inl) *
      if (fun b => σ b ∘ Sum.inr) = fun b => τ b ∘ Sum.inr then 1 else 0 := by
  rw [padKron, submatrix_apply, kroneckerMap_apply, Matrix.one_apply]
  rfl

omit [DecidableEq B] [DecidableEq X] in
theorem padKron_one : padKron X (1 : Matrix (B → Fin 7 → F2) (B → Fin 7 → F2) ℂ) = 1 := by
  rw [padKron, one_kronecker_one, submatrix_one_equiv]

theorem padKron_mul (D D' : Matrix (B → Fin 7 → F2) (B → Fin 7 → F2) ℂ) :
    padKron X (D * D') = padKron X D * padKron X D' := by
  rw [padKron, padKron, padKron, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]

omit [DecidableEq B] [DecidableEq X] in
/-- The slices of an operator on the data qubits of padded blocks. -/
theorem padSlice_padKron (u u' : B → X → F2) (D : Matrix (B → Fin 7 → F2) (B → Fin 7 → F2) ℂ) :
    padSlice X u u' (padKron X D) =
      (1 : Matrix (B → X → F2) (B → X → F2) ℂ) u u' • D := by
  ext σ τ
  rw [padSlice, of_apply, padKron, submatrix_apply, kroneckerMap_apply, Matrix.smul_apply,
    smul_eq_mul, mul_comm]
  rfl

omit [DecidableEq B] [DecidableEq X] in
/-- An operator on the data qubits of the blocks `S` is supported on `S` as an operator on the
padded blocks. -/
theorem isSupportedOn_padKron {S : Finset B} {D : Matrix (B → Fin 7 → F2) (B → Fin 7 → F2) ℂ}
    (hD : Matrix.IsSupportedOn (X := fun _ : B => Fin 7 → F2) D S) :
    Matrix.IsSupportedOn (X := fun _ : B => Fin 7 ⊕ X → F2) (padKron X D) S := by
  refine ⟨fun σ τ ⟨v, hv, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · rw [padKron_apply]
    obtain ⟨w, hw⟩ := Function.ne_iff.1 hne
    rcases w with i | x
    · rw [hD.1 _ _ ⟨v, hv, fun h => hw (congrFun h i)⟩, zero_mul]
    · rw [ite_eq_right fun h => hw (congrFun (congrFun h v) x), mul_zero]
  · rw [padKron_apply, padKron_apply]
    congr 1
    · exact hD.2 _ _ _ _ (fun v hv => by rw [h1 v hv]) (fun v hv => by rw [h2 v hv])
        (fun v hv => by rw [h3 v hv]) fun v hv => by rw [h4 v hv]
    · have key : ((fun b => σ b ∘ Sum.inr) = fun b => τ b ∘ Sum.inr) ↔
          ((fun b => σ' b ∘ Sum.inr) = fun b => τ' b ∘ Sum.inr) := by
        simp only [funext_iff, Function.comp_apply]
        refine forall_congr' fun b => forall_congr' fun x => ?_
        by_cases hb : b ∈ S
        · rw [h1 b hb, h2 b hb]
        · rw [h3 b hb, h4 b hb]
          exact iff_of_true rfl rfl
      by_cases h : (fun b => σ b ∘ Sum.inr) = fun b => τ b ∘ Sum.inr
      · rw [ite_eq_left h, ite_eq_left (key.1 h)]
      · rw [ite_eq_right h, ite_eq_right (mt key.2 h)]

/-- **The multi-block properties of an operator on the data qubits of padded blocks**
(Definitions 10.10, 10.11, Section 14.4.2): those of the operator for the Steane code. -/
theorem isGaMB_padded_padKron {t s : ℕ} {S : Finset B} {U : Matrix (B → F2) (B → F2) ℂ}
    {D : Matrix (B → Fin 7 → F2) (B → Fin 7 → F2) ℂ} (h : sCodeF.IsGaMB t S U D s) :
    (sCodeF.padded X).IsGaMB t S U (padKron X D) s := by
  refine isGaMB_padded X (isSupportedOn_padKron X h.supp) fun u u' => ?_
  rw [padSlice_padKron]
  exact h.smul _

/-- **Proposition 11.1 on padded blocks**: an operator on the data qubits of the padded blocks in
the span of the transversal gadgets with unitary column gates `V` implementing `U`, with
anything on the faulty columns `Fs`, satisfies the multi-block GPP and GCP of the padded code
with `t = 1` and `#Fs` faults. -/
theorem isGaMB_padded_of_mem_span_partG (S : Finset B)
    (V : Fin 7 → Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ) (hV : ∀ i, (V i)ᴴ * V i = 1)
    {U : Matrix ({c // c ∈ S} → Fin 1 → F2) ({c // c ∈ S} → Fin 1 → F2) ℂ}
    (hU : QCode.transversalOp (X := fun _ : Fin 7 => F2) V *
      piKron (fun _ : {c // c ∈ S} => DepthOne.sFrame.encoderMatrix DepthOne.sZero) =
      piKron (fun _ : {c // c ∈ S} => DepthOne.sFrame.encoderMatrix DepthOne.sZero) * U)
    (Fs : Finset (Fin 7)) {D : Matrix (B → Fin 7 → F2) (B → Fin 7 → F2) ℂ}
    (hD : D ∈ Submodule.span ℂ (partG S V Fs 7)) :
    (sCodeF.padded X).IsGaMB 1 S
      ((Matrix.placeOn (X := fun _ => Fin 1 → F2) S U).submatrix (eFQ B) (eFQ B))
      (padKron X D) Fs.card :=
  isGaMB_padded_padKron X (isGaMB_sCodeF (isGaMB_of_mem_span_partG S V hV hU Fs hD))

end Padded

end MemTower

namespace Compile

open MemTower

section Column

variable {B B' X : Type} [Fintype B] [DecidableEq B] [Fintype B'] [Fintype X] [DecidableEq X]
  (eb : B' ≃ B × (Fin 7 ⊕ X))

/-- **The column `i` of the blocks `S`**: the physical systems placed on the data qubit `i` of a
block of `S`. -/
def colSys (S : Finset B) (i : Fin 7) : Finset B' :=
  univ.filter fun p => (eb p).1 ∈ S ∧ (eb p).2 = Sum.inl i

variable (X) in
/-- The configuration of padded blocks with the values `x` on the column `i` of the blocks of `S`
and `0` elsewhere. -/
def extW (S : Finset B) (i : Fin 7) (x : {c // c ∈ S} → F2) : B → Fin 7 ⊕ X → F2 :=
  fun b w => if h : b ∈ S ∧ w = Sum.inl i then x ⟨b, h.1⟩ else 0

/-- **The column operator** of an operator on the physical systems: its entries between
configurations supported on the column `i` of the blocks of `S`. -/
def colOp (G : Matrix (B' → F2) (B' → F2) ℂ) (S : Finset B) (i : Fin 7) :
    Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ :=
  of fun x x' => G (cur eb F2 (extW X S i x)) (cur eb F2 (extW X S i x'))

omit [Fintype B] [Fintype X] in
theorem cur_extW_of_mem {S : Finset B} {i : Fin 7} (x : {c // c ∈ S} → F2) {p : B'}
    (hp : p ∈ colSys eb S i) (σ : B → Fin 7 ⊕ X → F2) (hσ : σ (eb p).1 (eb p).2 =
      x ⟨(eb p).1, (mem_filter.1 hp).2.1⟩) :
    cur eb F2 (extW X S i x) p = cur eb F2 σ p := by
  rw [cur_apply, cur_apply, hσ, extW, dite_eq_left (mem_filter.1 hp).2]

omit [Fintype B] [Fintype X] in
theorem cur_extW_of_notMem {S : Finset B} {i : Fin 7} (x : {c // c ∈ S} → F2) {p : B'}
    (hp : p ∉ colSys eb S i) : cur eb F2 (extW X S i x) p = 0 := by
  rw [cur_apply, extW, dite_eq_right fun h => hp (mem_filter.2 ⟨mem_univ _, h⟩)]

/-- **An operator on the column `i` of the blocks `S`**, read block by block, is a transversal
operator of the data qubits with the single nontrivial column `i`, the identity on the padding
systems. -/
theorem submatrix_cur_eq_column {G : Matrix (B' → F2) (B' → F2) ℂ} {S : Finset B} {i : Fin 7}
    (hG : Matrix.IsSupportedOn (X := fun _ : B' => F2) G (colSys eb S i)) :
    G.submatrix (cur eb F2) (cur eb F2) = padKron X (Matrix.placeOn (X := fun _ => Fin 7 → F2) S
      (QCode.transversalOp (X := fun _ : Fin 7 => F2)
        (Function.update (fun _ => 1) i (colOp eb G S i)))) := by
  ext σ τ
  rw [submatrix_apply, padKron_apply, placeOn_apply, DepthOne.transversalOp_update_apply]
  by_cases hag : ∀ b w, ¬(b ∈ S ∧ w = Sum.inl i) → σ b w = τ b w
  · have h1 : ∀ v ∉ S, σ v ∘ Sum.inl = τ v ∘ Sum.inl :=
      fun v hv => funext fun k => hag v _ fun h => hv h.1
    have h2 : ∀ k ≠ i, (fun a : {c // c ∈ S} => (σ a ∘ Sum.inl) k) =
        fun a : {c // c ∈ S} => (τ a ∘ Sum.inl) k :=
      fun k hk => funext fun a => hag a _ fun h => hk (Sum.inl_injective h.2)
    have h3 : (fun b => σ b ∘ Sum.inr) = fun b => τ b ∘ Sum.inr :=
      funext fun b => funext fun x => hag b _ fun h => Sum.inr_ne_inl h.2
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, mul_one, colOp, of_apply]
    refine hG.2 _ _ _ _ (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_) fun p hp => ?_
    · obtain ⟨hb, hw⟩ := (mem_filter.1 hp).2
      exact (cur_extW_of_mem eb _ hp σ (by simp only [Function.comp_apply, hw])).symm
    · obtain ⟨hb, hw⟩ := (mem_filter.1 hp).2
      exact (cur_extW_of_mem eb _ hp τ (by simp only [Function.comp_apply, hw])).symm
    · rw [cur_apply, cur_apply]
      exact hag _ _ fun h => hp (mem_filter.2 ⟨mem_univ _, h⟩)
    · rw [cur_extW_of_notMem eb _ hp, cur_extW_of_notMem eb _ hp]
  · obtain ⟨b, w, hbw, hne⟩ : ∃ b w, ¬(b ∈ S ∧ w = Sum.inl i) ∧ σ b w ≠ τ b w := by
      simpa only [not_forall, exists_prop] using hag
    have h0 : G (cur eb F2 σ) (cur eb F2 τ) = 0 := by
      refine hG.1 _ _ ⟨eb.symm (b, w), fun hp => hbw ?_, fun h => hne ?_⟩
      · simpa only [colSys, mem_filter, Equiv.apply_symm_apply, mem_univ, true_and] using hp
      · simpa only [cur_apply, Equiv.apply_symm_apply] using h
    rw [h0]
    symm
    rcases w with k | x
    · by_cases hb : b ∈ S
      · have hk : k ≠ i := fun h => hbw ⟨hb, by rw [h]⟩
        have h2 : ¬∀ k' ≠ i, (fun a : {c // c ∈ S} => (σ a ∘ Sum.inl) k') =
            fun a : {c // c ∈ S} => (τ a ∘ Sum.inl) k' :=
          fun h => hne (congrFun (h k hk) ⟨b, hb⟩)
        rw [ite_eq_right h2, ite_self, zero_mul]
      · have h1 : ¬∀ v ∉ S, σ v ∘ Sum.inl = τ v ∘ Sum.inl :=
          fun h => hne (congrFun (h b hb) k)
        rw [ite_eq_right h1, zero_mul]
    · have h3 : ¬(fun b => σ b ∘ Sum.inr) = fun b => τ b ∘ Sum.inr :=
        fun h => hne (congrFun (congrFun h b) x)
      rw [ite_eq_right h3, mul_zero]

end Column

section Branch

open HilbertStrip
open scoped Pointwise

variable {B B' X : Type} [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B'] [Fintype X]
  [DecidableEq X] (eb : B' ≃ B × (Fin 7 ⊕ X)) {n' : ℕ} {M' Out : Type}
  (C' : CMCircuit n' (B' → F2) M' Out) (F' : Finset (Fin (n' + 2)))
  (blk' : Fin (n' + 2) → Finset B') (S : Finset B)
  (V : Fin 7 → Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ) (Fs : Finset (Fin 7))
  (col : Fin (n' + 2) → Fin 7)

/-- **The Pauli branches of a transversal gadget, column by column** (Proposition 11.1 with
Corollary 10.2): along a list of locations acting on the successive columns `c, c + 1, …, 6` of
the blocks `S`, with the column gates `V` at the locations outside `F'` and the faulty
locations on the columns `Fs`, a branch followed by a partial transversal gadget of the first
`c` columns is a complete transversal gadget, read block by block. -/
theorem exists_mem_partG_of_mem_branchSet (l : List (Fin (n' + 2))) :
    ∀ (c : ℕ) (m : M') (o : C'.OPath l),
    (∀ k (hk : k < l.length), (col l[k]).val = c + k) → c + l.length = 7 →
    (∀ x ∈ l, ∀ m q, Matrix.IsSupportedOn (X := fun _ : B' => F2) (C'.gate x m q)
      (colSys eb S (col x))) →
    (∀ x ∈ l, blk' x ⊆ colSys eb S (col x)) → (∀ x ∈ l, x ∈ F' → col x ∈ Fs) →
    (∀ x ∈ l, x ∉ F' → ∀ m q, colOp eb (C'.gate x m q) S (col x) = V (col x)) →
    ∀ T ∈ C'.branchSet F' (fun x _ => PauliLift.pauliMats (blk' x)) l m o,
    ∀ (Mt : Matrix (B' → F2) (B' → F2) ℂ), ∀ D ∈ partG S V Fs c,
    Mt.submatrix (cur eb F2) (cur eb F2) = padKron X D →
    ∃ D' ∈ partG S V Fs 7, (T * Mt).submatrix (cur eb F2) (cur eb F2) = padKron X D' := by
  induction l with
  | nil =>
    intro c m o _ hlen _ _ _ _ T hT Mt D hD hM
    have hc : c = 7 := by simpa using hlen
    subst hc
    have hT1 : T = 1 := hT
    rw [hT1, Matrix.one_mul]
    exact ⟨D, hD, hM⟩
  | cons x l ih =>
    intro c m o hcol hlen hsupp hblk hF hV T hT Mt D hD hM
    obtain ⟨t, ht, hx⟩ := hT
    have hc : (col x).val = c := by
      have h0 := hcol 0 (by simp)
      simpa only [List.getElem_cons_zero, Nat.add_zero] using h0
    have hG : ∃ G : Matrix (B' → F2) (B' → F2) ℂ, T = t * G ∧
        Matrix.IsSupportedOn (X := fun _ : B' => F2) G (colSys eb S (col x)) ∧
        (col x ∈ Fs ∨ colOp eb G S (col x) = V (col x)) := by
      rcases hx with ⟨hxF, Y, hY, q, hTq⟩ | ⟨hxF, hTo⟩
      · obtain ⟨P, hP, hPY⟩ := hY
        refine ⟨Y * C'.gate x m q, hTq, ?_, Or.inl (hF x (by simp) hxF)⟩
        rw [← hPY]
        exact ((Pauli.isSupportedOn_toMatrix P).mono (hP.trans (hblk x (by simp)))).mul
          (hsupp x (by simp) m q)
      · exact ⟨C'.gate x m o.1, hTo, hsupp x (by simp) m o.1, Or.inr (hV x (by simp) hxF m o.1)⟩
    obtain ⟨G, hTG, hGs, hGV⟩ := hG
    have hGD : placeOn (X := fun _ => Fin 7 → F2) S (QCode.transversalOp
        (X := fun _ : Fin 7 => F2) (Function.update (fun _ => 1) (col x) (colOp eb G S (col x))))
        * D ∈ partG S V Fs (c + 1) := by
      have hD' : D ∈ partG S V Fs (col x).val := by rw [hc]; exact hD
      have := colG_mul_partG S V Fs (col x) (Set.mul_mem_mul ⟨_, hGV, rfl⟩ hD')
      rwa [hc] at this
    have hGM : (G * Mt).submatrix (cur eb F2) (cur eb F2) = padKron X
        (placeOn (X := fun _ => Fin 7 → F2) S (QCode.transversalOp (X := fun _ : Fin 7 => F2)
          (Function.update (fun _ => 1) (col x) (colOp eb G S (col x)))) * D) := by
      rw [← submatrix_mul_equiv _ _ _ (cur eb F2), hM, submatrix_cur_eq_column eb hGs,
        padKron_mul]
    have hcol' : ∀ k (hk : k < l.length), (col l[k]).val = c + 1 + k := by
      intro k hk
      have h1 := hcol (k + 1) (by simpa using hk)
      simp only [List.getElem_cons_succ] at h1
      omega
    have hlen' : c + 1 + l.length = 7 := by
      simp only [List.length_cons] at hlen
      omega
    rw [hTG, Matrix.mul_assoc]
    exact ih (c + 1) (C'.upd x m o.1) o.2 hcol' hlen'
      (fun y hy => hsupp y (List.mem_cons_of_mem x hy))
      (fun y hy => hblk y (List.mem_cons_of_mem x hy))
      (fun y hy => hF y (List.mem_cons_of_mem x hy))
      (fun y hy => hV y (List.mem_cons_of_mem x hy)) t ht (G * Mt) _ hGD hGM

/-- **Proposition 11.1 for the Pauli branches of a transversal gadget on padded blocks**: the
seven locations of `l` act on the columns `0, …, 6` of the blocks `S`, as the unitary column gates
`V` implementing `U` when they are not faulty; every Pauli branch, read block by block, satisfies
the multi-block GPP and GCP of the padded code with `t = 1` and its number of faults. -/
theorem isGaMB_padded_of_mem_branchSet (hVu : ∀ i, (V i)ᴴ * V i = 1)
    {U : Matrix ({c // c ∈ S} → Fin 1 → F2) ({c // c ∈ S} → Fin 1 → F2) ℂ}
    (hU : QCode.transversalOp (X := fun _ : Fin 7 => F2) V *
      piKron (fun _ : {c // c ∈ S} => DepthOne.sFrame.encoderMatrix DepthOne.sZero) =
      piKron (fun _ : {c // c ∈ S} => DepthOne.sFrame.encoderMatrix DepthOne.sZero) * U)
    (l : List (Fin (n' + 2))) (hcol : ∀ k (hk : k < l.length), (col l[k]).val = k)
    (hlen : l.length = 7)
    (hsupp : ∀ x ∈ l, ∀ m q, Matrix.IsSupportedOn (X := fun _ : B' => F2) (C'.gate x m q)
      (colSys eb S (col x)))
    (hblk : ∀ x ∈ l, blk' x ⊆ colSys eb S (col x))
    (hV : ∀ x ∈ l, x ∉ F' → ∀ m q, colOp eb (C'.gate x m q) S (col x) = V (col x))
    (m : M') (o : C'.OPath l) {T : Matrix (B' → F2) (B' → F2) ℂ}
    (hT : T ∈ C'.branchSet F' (fun x _ => PauliLift.pauliMats (blk' x)) l m o) :
    (sCodeF.padded X).IsGaMB 1 S
      ((Matrix.placeOn (X := fun _ => Fin 1 → F2) S U).submatrix (eFQ B) (eFQ B))
      (T.submatrix (cur eb F2) (cur eb F2)) (nFaults F' l) := by
  classical
  set Fs : Finset (Fin 7) := (F'.filter fun x => x ∈ l).image col with hFs
  obtain ⟨D, hD, hTD⟩ := exists_mem_partG_of_mem_branchSet eb C' F' blk' S V Fs col l 0 m o
    (fun k hk => by rw [hcol k hk, Nat.zero_add]) (by rw [hlen]) hsupp hblk
    (fun x hx hxF => mem_image_of_mem col (mem_filter.2 ⟨hxF, hx⟩)) hV T hT 1 1
    (one_mem_partG S V Fs) (by rw [submatrix_one_equiv, ← padKron_one X])
  rw [Matrix.mul_one] at hTD
  rw [hTD]
  exact (isGaMB_padded_of_mem_span_partG X S V hVu hU Fs (Submodule.subset_span hD)).mono
    card_image_le

end Branch

end Compile

namespace MemTower

/-! ### Transversal measurements of one Steane block -/

section MeasBlock

open HilbertStrip MemEC BlockCode EnvSlice EnvCode PauliFrame.TInjection SteaneCh
open Steane713 Hamming743 AdaptiveCM

/-- **A transversal measurement of a Steane block in decoded coordinates** (Gottesman,
Section 12.3, Definitions 10.13–10.15): an operator on the seven qubits of a block whose good
columns are supported on the raw bit `w i` on both sides (a `Z` measurement reporting `w i`),
with at most one other column, acts on the inputs passing the `r`-filter, `r + #Fs ≤ 1`, as the
projector of the logical qubit on the Hamming decoding `decodeBit w` times an operator on the
syndrome register. -/
theorem meas_sCode {W : Fin 7 → Matrix F2 F2 ℂ} {w : Fin 7 → F2} {Fs : Finset (Fin 7)} {r : ℕ}
    (hr : r + Fs.card ≤ 1) (hW : ∀ i ∉ Fs, ∀ z z', W i z z' ≠ 0 → z = w i ∧ z' = w i) :
    ∃ A : Matrix (κS → F2) (κS → F2) ℂ,
      DepthOne.sCode.D * piKron W * DepthOne.sCode.Dᴴ *
          ((1 : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) ⊗ₖ DepthOne.sCode.filt r) =
        projL (decodeBit w) ⊗ₖ A := by
  have hin := rp_sCode hr fun i hi z z' h => (hW i hi z z' h).2
  set M := DepthOne.sCode.D * piKron W * DepthOne.sCode.Dᴴ *
    ((1 : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) ⊗ₖ DepthOne.sCode.filt r) with hM
  have key_in : ∀ x s x' s', M (x, s) (x', s') ≠ 0 → x' 0 = decodeBit w := by
    intro x s x' s' hne
    by_contra h
    apply hne
    rw [hin, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun p _ => ?_
    have hp : ¬(p.1 = x' ∧ p.1 0 = decodeBit w) := fun h' => h (h'.1 ▸ h'.2)
    rw [kroneckerMap_apply, projL_apply, ite_eq_right hp, zero_mul, mul_zero]
  have key_out : ∀ x s x' s', M (x, s) (x', s') ≠ 0 → x 0 = decodeBit w := by
    intro x s x' s' hne
    have hb := key_in x s x' s' hne
    rw [hM, Matrix.mul_apply, Fintype.sum_prod_type] at hne
    obtain ⟨x'', hx''⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨s'', hs''⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx''.2
    have h1 := left_ne_zero_of_mul hs''.2
    have h2 := right_ne_zero_of_mul hs''.2
    rw [kroneckerMap_apply] at h2
    have hxx : x'' = x' := by
      by_contra h
      exact h2 (by rw [one_apply_ne h, zero_mul])
    subst hxx
    have hF := right_ne_zero_of_mul h2
    rw [Matrix.mul_apply] at h1
    obtain ⟨y', hy'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    have he := right_ne_zero_of_mul hy'.2
    rw [conjTranspose_apply, sCode_D_apply, star_star] at he
    rw [Matrix.mul_apply] at hy'
    obtain ⟨y, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hy'.2)
    have hDy := left_ne_zero_of_mul hy.2
    have hWyy := right_ne_zero_of_mul hy.2
    rw [piKron_apply] at hWyy
    have hag : ∀ i ∉ Fs, y i = w i ∧ y' i = w i := fun i hi =>
      hW i hi _ _ (Finset.prod_ne_zero_iff.1 hWyy i (mem_univ i))
    rw [sCode_D_apply] at hDy
    have hdy : decodeBit y = x 0 := by
      by_contra hc
      exact hDy (by rw [Stab.embed_apply_eq_zero DepthOne.sFrame_zbar DepthOne.sFrame_xbar
        DepthOne.sFrame_dec DepthOne.sZero s hc, star_zero])
    by_cases hFs : Fs = ∅
    · subst hFs
      have hyw : y = w := funext fun i => (hag i (Finset.notMem_empty i)).1
      rw [← hdy, hyw]
    · have hr0 : r = 0 := by
        have := Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1 hFs)
        omega
      subst hr0
      rw [sCode_filt_zero_apply] at hF
      have hs0 : s'' = 0 := by
        by_contra hc
        exact hF (by rw [ite_eq_right_iff.2 fun h => absurd h.2 hc])
      subst hs0
      rw [embed_zero_apply] at he
      have hc : checkMatrix *ᵥ y' = 0 ∧ parity y' = x'' 0 := by
        by_contra hc
        rw [ite_eq_right hc, mul_zero] at he
        exact he rfl
      rw [← hdy, decodeBit_of_agree (by omega) hc.1 fun i hi =>
        (hag i hi).1.trans (hag i hi).2.symm, hc.2, hb]
  refine ⟨of fun s s' => M (fun _ => decodeBit w, s) (fun _ => decodeBit w, s'), ?_⟩
  ext ⟨x, s⟩ ⟨x', s'⟩
  rw [kroneckerMap_apply, projL_apply, of_apply]
  by_cases hx : x 0 = decodeBit w ∧ x' 0 = decodeBit w
  · have e1 : x = fun _ => decodeBit w := funext fun i => by rw [Subsingleton.elim i 0, hx.1]
    have e2 : x' = fun _ => decodeBit w := funext fun i => by rw [Subsingleton.elim i 0, hx.2]
    subst e1 e2
    rw [ite_eq_left ⟨rfl, rfl⟩, one_mul]
  · have h0 : M (x, s) (x', s') = 0 := by
      by_contra hne
      exact hx ⟨key_out x s x' s' hne, key_in x s x' s' hne⟩
    have hp : ¬(x = x' ∧ x 0 = decodeBit w) := fun h => hx ⟨h.2, h.1 ▸ h.2⟩
    rw [h0, ite_eq_right hp, zero_mul]

end MeasBlock

end MemTower

end HilbertMB
