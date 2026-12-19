/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.ExRec.Shared146KitCut
import FTQCLean.FT.Generic.KitEmbed

/-!
# The levels compiled from a fault-tolerant kit are fault tolerant with environment blocks

For a kit of gadgets that is fault tolerant in the sense of Definition 10.5 for the gadgets
alone (`HilbertMB.Kit.IsFT`: in every realization of a gadget with any persistent
environment), the level compiled from the kit, extended by environment blocks
(`SegLevel.addEnv`), has fault-tolerant gadgets inside every realization that reaches the
environment blocks through their environments only (`SegLevel.IsFTE`): the gadget of a
location is a realization of the gadget alone whose environment contains the shared one.

## Main statement

* `Kit.isFTE_level_addEnv`: `K.IsFT t` gives `IsFTE t` for the level with environment blocks.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.2, 10.3, 10.5, 10.10–10.18, 14.1, Section 14.4.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace Kit

/-! ### Operators on the systems of one block, in decoded coordinates -/

section OneBlock

variable {Lb Rb W Eb : Type} [Fintype Lb] [DecidableEq Lb] [Fintype Rb] [DecidableEq Rb]
  [Fintype W] [DecidableEq W] [Fintype Eb] [DecidableEq Eb]
  {B B' : Type} [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']

/-- **The decoded operator of the compiled circuit** is the product decoder of the blocks
conjugating the operator regrouped block by block. -/
private theorem dconj_eq (Q : BlockCode (W → Lb) Lb Rb) (eb : B' ≃ B × W) (e₀ : W → Eb)
    (X : Matrix ((B' → Lb) × (B' → Eb)) ((B' → Lb) × (B' → Eb)) ℂ) :
    dconj Q eb e₀ X = ((piKron fun _ : B => (Q.envExt (W → Eb) e₀).D) *
        X.submatrix (regE eb Lb Eb) (regE eb Lb Eb) *
        (piKron fun _ : B => (Q.envExt (W → Eb) e₀).D)ᴴ).submatrix
      (BlockCode.pairEquiv B Lb (Rb × (W → Eb))).symm
      (BlockCode.pairEquiv B Lb (Rb × (W → Eb))).symm := by
  have hw : wd Q eb e₀ = (piKron fun _ : B => (Q.envExt (W → Eb) e₀).D).submatrix
      (BlockCode.pairEquiv B Lb (Rb × (W → Eb))).symm (regE eb Lb Eb).symm := rfl
  rw [dconj, hw, conjTranspose_submatrix]
  conv_lhs => rw [show X = (X.submatrix (regE eb Lb Eb) (regE eb Lb Eb)).submatrix
    (regE eb Lb Eb).symm (regE eb Lb Eb).symm by simp]
  rw [submatrix_mul_equiv, submatrix_mul_equiv]

omit [Fintype Lb] [Fintype Rb] [DecidableEq Rb] [DecidableEq W] [Fintype Eb] in
/-- **An operator on the systems of the block `b` placed on them**, regrouped block by block,
is the operator on the block `b`. -/
private theorem place_regE (eb : B' ≃ B × W) (ι : W ↪ B') (b : B)
    (hι : ∀ w, eb (ι w) = (b, w)) (N : Matrix ((W → Lb) × (W → Eb)) ((W → Lb) × (W → Eb)) ℂ) :
    (place ι N).submatrix (regE eb Lb Eb) (regE eb Lb Eb) = BlockCode.place1 b N := by
  have hι' : ∀ w, ι w = eb.symm (b, w) := fun w => by rw [← hι w, Equiv.symm_apply_apply]
  ext f g
  simp only [submatrix_apply, place, lift_apply, BlockCode.place1, piKron_update_apply,
    Matrix.one_apply, Finset.prod_boole]
  have hc : (∀ q : B', (∀ w, ι w ≠ q) →
        (BlockCode.pairEquiv B' Lb Eb).symm (regE eb Lb Eb f) q =
          (BlockCode.pairEquiv B' Lb Eb).symm (regE eb Lb Eb g) q) ↔
      ∀ c ∈ ({b} : Finset B)ᶜ, f c = g c := by
    constructor
    · intro h c hc
      have hw : ∀ w, ((f c).1 w, (f c).2 w) = ((g c).1 w, (g c).2 w) := fun w => by
        have := h (eb.symm (c, w)) fun w' he => by
          rw [hι', eb.symm_apply_eq, Equiv.apply_symm_apply] at he
          simp_all
        simpa [regE, cur, BlockCode.pairEquiv] using this
      exact Prod.ext (funext fun w => congrArg Prod.fst (hw w))
        (funext fun w => congrArg Prod.snd (hw w))
    · intro h q hq
      have hb : (eb q).1 ≠ b := fun he => hq (eb q).2 (by
        rw [hι', eb.symm_apply_eq, ← he])
      have hfg := h (eb q).1 (by simpa using hb)
      simp only [regE, cur, BlockCode.pairEquiv]
      exact Prod.ext (congrFun (congrArg Prod.fst hfg) _) (congrFun (congrArg Prod.snd hfg) _)
  by_cases h : ∀ c ∈ ({b} : Finset B)ᶜ, f c = g c
  · rw [ite_eq_left (hc.2 h), ite_eq_left h, mul_one]
    simp [regE, cur, BlockCode.pairEquiv, hι, Function.comp_def]
  · rw [ite_eq_right (mt hc.1 h), ite_eq_right h, mul_zero]

/-- **An operator on the systems of the block `b`, placed, in decoded coordinates**, is its
decoded operator on the block `b`. -/
private theorem dconj_place_single (Q : BlockCode (W → Lb) Lb Rb) (eb : B' ≃ B × W)
    (e₀ : W → Eb) (ι : W ↪ B') (b : B) (hι : ∀ w, eb (ι w) = (b, w))
    (N : Matrix ((W → Lb) × (W → Eb)) ((W → Lb) × (W → Eb)) ℂ) :
    dconj Q eb e₀ (place ι N) =
      (BlockCode.place1 b ((Q.envExt (W → Eb) e₀).D * N * (Q.envExt (W → Eb) e₀).Dᴴ)).submatrix
        (BlockCode.pairEquiv B Lb (Rb × (W → Eb))).symm
        (BlockCode.pairEquiv B Lb (Rb × (W → Eb))).symm := by
  rw [dconj_eq, place_regE eb ι b hι,
    BlockCode.piKron_place1_conj (Q.envExt (W → Eb) e₀).D_unitary]

omit [Fintype Lb] [Fintype Rb] [Fintype W] [DecidableEq W] [Fintype Eb] [Fintype B']
  [DecidableEq B'] [DecidableEq Eb] in
/-- The identity on the logical register times an operator on the syndromes of one block, as
the operator `1 ⊗ A` on the block, regrouped. -/
private theorem one_kronecker_place1 {R : Type} [DecidableEq R] (b : B) (A : Matrix R R ℂ) :
    (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.place1 b A =
      (BlockCode.place1 b ((1 : Matrix Lb Lb ℂ) ⊗ₖ A)).submatrix
        (BlockCode.pairEquiv B Lb R).symm (BlockCode.pairEquiv B Lb R).symm := by
  rw [BlockCode.place1, BlockCode.place1, BlockCode.one_kronecker_piKron]
  congr 2
  funext c
  by_cases hc : c = b
  · subst hc
    simp
  · simp [hc]

omit [Fintype Lb] [DecidableEq Lb] [Fintype Rb] [DecidableEq Rb] [Fintype W] [DecidableEq W]
  [Fintype Eb] [DecidableEq Eb] [Fintype B'] [DecidableEq B'] in
/-- Operators on one block multiply, regrouped. -/
private theorem place1_submatrix_mul {R Y : Type} [Fintype R] [Fintype Y] [DecidableEq Y]
    (e : (B → Y) ≃ R) (b : B) (N N' : Matrix Y Y ℂ) :
    (BlockCode.place1 b N).submatrix e.symm e.symm * (BlockCode.place1 b N').submatrix e.symm
      e.symm = (BlockCode.place1 b (N * N')).submatrix e.symm e.symm := by
  rw [submatrix_mul_equiv, BlockCode.place1_mul]

end OneBlock

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] (K : Kit A W Sc Rb) [Inhabited Lb]
  {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] [DecidableEq Out]
  (C : ACircuit A n B M Out) (X : Type) [Fintype X] [DecidableEq X] (φ : (X → Lb) → ℂ)
  (hφ : star φ ⬝ᵥ φ = 1) (T : Finset (Fin (n + 2)))

-- SKEL unit=g14.s6_kfte size=L route=exists_alone_ec_env, exists_alone_gad_env; as Kit.level_ec
/-- **A fault-tolerant kit compiles every circuit into a level that is fault tolerant with
environment blocks** (Gottesman, Definitions 10.5, 10.6, with the environment of
Definition 14.1 shared by the gadgets): the gadget properties of Definitions 10.10–10.18 for
the gadgets alone, in every realization with a persistent environment, give them inside every
realization of the compiled circuit that reaches the physical systems of the environment
blocks through their environments only. -/
theorem isFTE_level_addEnv {t : ℕ} (hK : K.IsFT t) :
    ((K.level C).addEnv X φ hφ T).IsFTE t (univ.map Function.Embedding.inr) where
  ec := by
    intro Eb _ _ F' r e₀ k hk m
    rcases k with k | p
    swap
    · exact absurd (mem_map_of_mem _ (mem_univ p.val.2)) hk
    rw [show ecList ((K.level C).addEnv X φ hφ T).e (Sum.inl k) = ecList (K.ce C) k from
      (K.level C).ecList_envE k]
    intro p
    have hblk : ∀ x ∈ ecList (K.ce C) k, envBlk (X × W) (K.compile C).blk (gadT (K.ce C) T) x ⊆
        ((K.compile C).blk x).map Function.Embedding.inl := by
      intro x hx
      have hx' : IsEC (K.ce C) x k := by
        simpa [ecList] using hx
      have hg : x ∉ gadT (K.ce C) T := fun hg => by
        obtain ⟨j, -, a, ha⟩ := (mem_filter.mp hg).2
        obtain ⟨b, hb⟩ := hx'
        exact DagExRec.Site.ec_ne_gad _ _ _ _ (hb.symm.trans ha)
      unfold envBlk
      simp only [hg, ↓reduceIte, union_empty, subset_refl]
    obtain ⟨F, rs, f, hF, hloc, hop⟩ := K.exists_alone_ec_env C r.toViewLocalRealization k hblk m
    have hec := hK.ec rs hloc e₀ (m.2 k.val.2) (f p)
    rw [hF] at hec
    have hd : dconj K.code ((K.level C).envEb X) e₀
        (r.toViewRealization.pOp (ecList (K.ce C) k) m p) =
        (BlockCode.place1 (Sum.inl k.val.2 : B ⊕ X) ((K.code.envExt (W → Eb) e₀).D *
          rs.pOp (List.finRange (K.ne + 2)) (m.2 k.val.2) (f p) *
          (K.code.envExt (W → Eb) e₀).Dᴴ)).submatrix
          (BlockCode.pairEquiv (B ⊕ X) Lb (Rb × (W → Eb))).symm
          (BlockCode.pairEquiv (B ⊕ X) Lb (Rb × (W → Eb))).symm := by
      rw [show r.toViewRealization.pOp (ecList (K.ce C) k) m p = _ from hop p,
        dconj_place_single K.code ((K.level C).envEb X) e₀ (ecEmb (Y := X × W) C k)
          (Sum.inl k.val.2) fun _ => rfl]
    erw [hd, show (C.layout.addEnv X T).lblk (Sum.inl k) = Sum.inl k.val.2 from rfl]
    refine ⟨fun hs => ?_, fun r₀ hr₀ => ?_⟩
    · erw [one_kronecker_place1, place1_submatrix_mul, hec.ecrp hs]
    · obtain ⟨A, hA⟩ := hec.eccp r₀ hr₀
      refine ⟨BlockCode.place1 (Sum.inl k.val.2) A, ?_⟩
      erw [one_kronecker_place1, place1_submatrix_mul, hA, one_kronecker_place1]
  gad := by
    sorry

end Kit

end HilbertMB
