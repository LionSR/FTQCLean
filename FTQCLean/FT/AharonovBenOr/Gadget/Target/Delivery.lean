/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.HistorySpace
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.ResourceBoundary
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.BranchSupport

/-!
# Wiring one independently prepared target to each physical report

The tensors below describe distinct quantum registers within a fixed
draw. No factorization of the physical fault law is used. Even the
nonzero scalar of each clean preparation record is kept. Each affected
copy can contain a coherent sum of errors on different digits.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.RecoveryFaultSets

open AddressedFaultSupport RecoveryResourceBoundary RecoveryFaultLocations
open JointExtractionFault PreparedFactory
open RepeatedExtraction (wordBasis)

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] {s : Schedule I}

local notation "W" => JointExtractionFault.Word I p
local notation "In" => JointExtractionFault.Input I p
local notation "Op" => Matrix In In ℂ
local notation "Row" => Matrix In W ℂ

/-- Raw amplitude preparation on the named sites of the extraction. -/
def install (τ : I → W → ℂ) : Row := Matrix.of fun y x =>
  (1 : Matrix W W ℂ) (wordBasis y).1 x * ∏ j, τ j ((wordBasis y).2 j)

def stock (C : LinearCode (ZMod p) I) : I → W → ℂ :=
  fun _ => syndromeTarget C.toAddSubgroup

omit [DecidableEq I] in
theorem install_ideal (C : LinearCode (ZMod p) I) (x : W) (u : In) :
    install (stock C) u x = (1 : Matrix W W ℂ) (wordBasis u).1 x *
      uniformBank C (wordBasis u).2 := rfl

omit [Fact p.Prime] in
theorem install_apply (τ : I → W → ℂ) (x : W) (y : In) (j : I) (v : W → ℂ) :
    install (Function.update τ j v) y x =
      (1 : Matrix W W ℂ) (wordBasis y).1 x *
        (v ((wordBasis y).2 j) * ∏ k ∈ univ.erase j, τ k ((wordBasis y).2 k)) := by
  rw [install, Matrix.of_apply, ← mul_prod_erase _ _ (mem_univ j), Function.update_self]
  congr 2
  exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (mem_erase.mp hk).1]

def vary (τ : I → W → ℂ) (j : I) : Matrix W W ℂ →ₗ[ℂ] Row where
  toFun E := install (Function.update τ j (E *ᵥ τ j))
  map_add' E F := by
    ext y x
    simp only [install_apply, Matrix.add_mulVec, Pi.add_apply, add_mul, mul_add, Matrix.add_apply]
  map_smul' c E := by
    ext y x
    simp only [install_apply, Matrix.smul_mulVec, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

theorem vary_site (τ : I → W → ℂ) (j i : I) (K : Matrix (ZMod p) (ZMod p) ℂ) :
    vary τ j (ManyBody.placeAt i K) =
      (LoadFault.target j i K).inputOp * install τ := by
  ext y u
  obtain ⟨⟨x, t⟩, rfl⟩ := (wordBasis (I := I) (J := I) (p := p)).symm.surjective y
  let ψ : Unit × W → ℂ := fun a => (1 : Matrix W W ℂ) a.2 u
  let bank := fun t : Raw I p => ∏ k, τ k (t k)
  change install (Function.update τ j (ManyBody.placeAt i K *ᵥ τ j)) _ u =
    ((LoadFault.target j i K).inputOp *ᵥ
      (fun z => loadTargets ψ bank ((), z))) (wordBasis.symm (x, t))
  rw [targetLoad_apply, install_apply, Equiv.apply_symm_apply, ManyBody.placeAt_mulVec_apply,
    sum_mul]
  apply congrArg ((1 : Matrix W W ℂ) x u * ·)
  apply sum_congr rfl
  intro a _
  rw [mul_assoc]
  apply congrArg (K (t j i) a * ·)
  unfold bank
  rw [← mul_prod_erase (univ : Finset I) (fun k =>
    τ k (Function.update t j (Function.update (t j) i a) k)) (mem_univ j), Function.update_self]
  congr 1
  exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (mem_erase.mp hk).1]

section Product

variable {X Y Z : Type} [Fintype X] [Fintype Y]

def post (M : Matrix Z Y ℂ) : Matrix Y X ℂ →ₗ[ℂ] Matrix Z X ℂ where
  toFun A := M * A
  map_add' _ _ := Matrix.mul_add _ _ _
  map_smul' _ _ := Matrix.mul_smul _ _ _

def pre (M : Matrix Y X ℂ) : Matrix Z Y ℂ →ₗ[ℂ] Matrix Z X ℂ where
  toFun A := A * M
  map_add' _ _ := Matrix.add_mul _ _ _
  map_smul' _ _ := Matrix.smul_mul _ _ _

end Product

/-- The subspace of physical operators after actual target preparation
and extraction, before appending the reserve and private work wires. -/
def deliverySpace (s : Schedule I) (C : LinearCode (ZMod p) I) (n : ℕ) :
    Submodule ℂ Row :=
  (extractionSpace s p n).map (pre (install (stock C)))

private theorem digit {i : I} {E : Matrix W W ℂ} (hE : E.IsSupportedOn {i}) :
    ∃ B : Matrix (ZMod p) (ZMod p) ℂ, E = ManyBody.placeAt i B := by
  obtain ⟨B, hB⟩ := ManyBody.exists_eq_place_of_mem_supportedOperators
    (X := fun _ : I => ZMod p) hE
  let e := ManyBody.siteEquiv (fun _ : I => ZMod p) i
  refine ⟨B.submatrix e.symm e.symm, hB.trans ?_⟩
  rw [← ManyBody.place_siteEquiv_eq_placeAt]
  congr 1
  ext x y
  simp [Matrix.submatrix_apply, e]

/-- The budget counts damaged copies. Their error positions can vary
between coherent terms. The original noisy extraction is retained. -/
theorem deliver (C : LinearCode (ZMod p) I) (D : Finset I) (τ : I → W → ℂ)
    (clean : ∀ j ∉ D, ∃ a : ℂ, τ j = a • stock C j)
    (fault : ∀ j ∈ D, SelectedSupport p (stock C j) (τ j))
    {n : ℕ} {A : Op} (hA : A ∈ extractionSpace s p n) :
    A * install τ ∈ deliverySpace s C (n + D.card) := by
  induction D using Finset.induction_on generalizing τ A n with
  | empty =>
    choose a ha using fun i => clean i (notMem_empty i)
    have he : install τ = (∏ i, a i) • install (stock C) := by
      ext y x
      simp only [install, Matrix.of_apply, ha, Pi.smul_apply, smul_eq_mul, prod_mul_distrib,
        Matrix.smul_apply]
      ring
    rw [he, Matrix.mul_smul]
    exact Submodule.smul_mem _ _ ⟨A, hA, rfl⟩
  | @insert j D hj ih =>
    let σ := Function.update τ j (stock C j)
    have hs : ∀ i ∉ D, ∃ a : ℂ, σ i = a • stock C i := by
      intro i hi
      by_cases h : i = j
      · subst i
        exact ⟨1, by simp [σ]⟩
      · rw [show σ i = τ i from Function.update_of_ne h _ _]
        exact clean i (by simp [h, hi])
    have hf : ∀ i ∈ D, SelectedSupport p (stock C i) (σ i) := by
      intro i hi
      rw [show σ i = τ i from Function.update_of_ne (ne_of_mem_of_not_mem hi hj) _ _]
      exact fault i (mem_insert_of_mem hi)
    obtain ⟨E, hE, hτ⟩ := fault j (mem_insert_self _ _)
    have ht : vary σ j E = install τ := by
      change install (Function.update σ j (E *ᵥ σ j)) = _
      rw [show σ j = stock C j from Function.update_self .., ← hτ]
      simp [σ]
    rw [← ht, card_insert_of_notMem hj, show n + (D.card + 1) = n + 1 + D.card by omega]
    change E ∈ (deliverySpace s C (n + 1 + D.card)).comap ((post A).comp (vary σ j))
    rw [siteErrors_eq_span] at hE
    refine (Submodule.span_le.mpr ?_) hE
    intro B hB
    have : Nonempty I := ⟨j⟩
    obtain ⟨i, hi⟩ := card_le_one_iff_subset_singleton.mp (show B.opSupport.card ≤ 1 from hB)
    obtain ⟨K, rfl⟩ := digit ((isSupportedOn_opSupport B).mono hi)
    change A * vary σ j (ManyBody.placeAt i K) ∈ deliverySpace s C (n + 1 + D.card)
    rw [vary_site, ← Matrix.mul_assoc]
    apply ih σ hs hf
    apply extractionSpace_one hA
    have hl : (LoadFault.target j i K).inputOp.IsSupportedOn {(some j, i)} :=
      ManyBody.placeAt_mem_supportedOperators (X := fun _ : RepeatedExtraction.Site I I =>
        ZMod p) (some j, i) K
    exact hl.mem_siteErrors (by simp)

end

end FTQCLean.AharonovBenOr.RecoveryFaultSets
