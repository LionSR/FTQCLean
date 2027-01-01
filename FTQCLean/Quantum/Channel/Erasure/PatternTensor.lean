/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Pattern.Parallel
import FTQCLean.FT.Erasure.Capacity.CoherentGain
import FTQCLean.Quantum.Channel.Capacity.FlaggedMixtureConverse

/-!
# Independent uses of a correlated erasure channel

Flattening the input and output registers of a tensor product
gives the flagged channel with the parallel pattern law. The identity
holds as a linear map, so it includes all entangled input states and
arbitrary reference systems.
-/

open Finset Matrix Capacity IndependentNoise
open scoped ComplexOrder

namespace PatternLoss

variable {ι κ Ω α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype Ω] [Fintype α] [DecidableEq α] {X : Ω → Finset ι} {u : Ω → ℝ}

/-- An array of registers as a single register with one site per pair. -/
def flatten (ι κ α : Type) : (κ → ι → α) ≃ (ι × κ → α) where
  toFun x p := x p.2 p.1
  invFun x k i := x (i, k)
  left_inv _ := rfl
  right_inv _ := rfl

private def compatible (E : Finset ι) (x x' : ι → α) (y y' : ι → Option α) : Prop :=
  ∀ i, (i ∈ E → x i = x' i) ∧ (if i ∈ E then none else some (x i)) = y i ∧
    (if i ∈ E then none else some (x' i)) = y' i

open Classical in
private theorem flagged_single (E : Finset ι) (x x' : ι → α) (y y' : ι → Option α) :
    (flaggedErasure E).map (Matrix.single x x' 1) y y' =
      if compatible E x x' y y' then 1 else 0 := by
  have h (z : ι → α) (w : ι → Option α) :
      flagConfig E (Register.cut (fun _ : ι => α) E z).2 = w ↔
        ∀ i, (if i ∈ E then none else some (z i)) = w i := by
    rw [funext_iff]
    refine forall_congr' fun i => ?_
    by_cases hi : i ∈ E <;> simp [flagConfig, hi]
  have he : (Register.cut (fun _ : ι => α) E x).1 = (Register.cut (fun _ : ι => α) E x').1 ↔
      ∀ i ∈ E, x i = x' i := by
    rw [funext_iff]
    simp only [Subtype.forall, Register.cut_apply_fst]
  rw [map_flaggedErasure, traceOut_single]
  by_cases hs : ∀ i ∈ E, x i = x' i
  · rw [ite_eq_left (he.mpr hs), flagEmbed_mul_single_mul, Matrix.single_apply]
    simp only [compatible, forall_and, h, and_iff_right hs]
  rw [ite_eq_right (mt he.mp hs), Matrix.mul_zero, Matrix.zero_mul]
  simp only [compatible, forall_and, hs, false_and, ite_false, Matrix.zero_apply]

omit [Fintype α] [DecidableEq α] [Fintype Ω] in
private theorem compatible_parallel (X : Ω → Finset ι) (a : κ → Ω) (x x' : κ → ι → α)
    (y y' : κ → ι → Option α) :
    compatible (parallel κ X a) (flatten ι κ α x) (flatten ι κ α x')
      (flatten ι κ (Option α) y) (flatten ι κ (Option α) y') ↔
      ∀ k, compatible (X (a k)) (x k) (x' k) (y k) (y' k) := by
  simp only [compatible, Prod.forall, mem_parallel]
  exact forall_comm

omit [DecidableEq ι] [DecidableEq κ] [Fintype α] in
private theorem single_flatten (x x' : κ → ι → α) :
    reindex (flatten ι κ α) (flatten ι κ α) (Matrix.single x x' (1 : ℂ)) =
      Matrix.single (flatten ι κ α x) (flatten ι κ α x') 1 := by
  ext
  simp [Matrix.single_apply, Equiv.eq_symm_apply]

/-- The product channel is the flattened loss channel up to input
and output relabellings. No product assumption on input states. -/
theorem map_pi_channel (κ : Type) [Fintype κ] [DecidableEq κ] (X : Ω → Finset ι)
    (hu : ∀ a, 0 ≤ u a) :
    (KrausFamily.pi fun _ : κ => channel (α := α) X u).map =
      reindexConj (flatten ι κ α) (flatten ι κ (Option α))
        (channel (parallel κ X) (DiscreteEntropy.iid (M := κ) u)).map := by
  classical
  refine linearMap_ext_single fun x x' => ?_
  have hL : (KrausFamily.pi fun _ : κ => channel (α := α) X u).map (Matrix.single x x' 1) =
      piKron fun k => (channel X u).map (Matrix.single (x k) (x' k) 1) := by
    rw [Matrix.single_one_eq_piKron, KrausFamily.map_pi_piKron]
  rw [hL, reindexConj_apply, single_flatten]
  ext y y'
  simp only [piKron_apply, reindex_apply, submatrix_apply, Equiv.symm_symm,
    channel_map X hu, channel_map (parallel κ X) (DiscreteEntropy.iid_nonneg hu),
    LinearMap.sum_apply, LinearMap.smul_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, flagged_single]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [prod_mul_distrib, Fintype.prod_boole, DiscreteEntropy.iid, Complex.ofReal_prod]
  simp only [compatible_parallel]

section Information

variable {R : Type} [Fintype R] [DecidableEq R]

/-- Coherent information of the actual product channel on any joint
state with a reference. -/
theorem outCohInfo_pi_channel (X : Ω → Finset ι) (hu : ∀ a, 0 ≤ u a)
    {τ : Matrix ((κ → ι → α) × R) ((κ → ι → α) × R) ℂ} (ht : τ.PosSemidef) :
    let e := (flatten ι κ α).symm.prodCongr (Equiv.refl R)
    outCohInfo (KrausFamily.pi fun _ : κ => channel X u) τ =
      outCohInfo (channel (parallel κ X) (DiscreteEntropy.iid (M := κ) u)) (τ.submatrix e e) := by
  let e := flatten ι κ α
  let f := flatten ι κ (Option α)
  have hm (σ) :
      (KrausFamily.pi fun _ : κ => channel (α := α) X u).map σ =
      ((channel (parallel κ X) (DiscreteEntropy.iid (M := κ) u)).map
        (σ.submatrix e.symm e.symm)).submatrix f f :=
    congrArg (· σ) (map_pi_channel (α := α) κ X hu)
  dsimp only
  rw [outCohInfo, blockExt_of_reindex e f hm, refCondEntropy_submatrix f
    (IndependentNoise.posSemidef_blockExt _ (ht.submatrix _))]
  rfl

/-- For a purification only the reduced input, with the two site
coordinates flattened, is needed. -/
theorem outCohInfo_pi_pure (X : Ω → Finset ι) (hu : ∀ a, 0 ≤ u a)
    (ψ : (κ → ι → F2) × R → ℂ) (ht : (vecMulVec ψ (star ψ)).trace = 1) :
    let e := (flatten ι κ F2).symm
    let ρ := ConditionalMovement.QuantumSSA.ptrR (vecMulVec ψ (star ψ))
    outCohInfo (KrausFamily.pi fun _ : κ => channel X u) (vecMulVec ψ (star ψ)) =
      inputInfo (parallel κ X) (DiscreteEntropy.iid (M := κ) u) (ρ.submatrix e e) := by
  let f := (flatten ι κ F2).symm.prodCongr (Equiv.refl R)
  have he : (vecMulVec (ψ ∘ f) (star (ψ ∘ f))).trace = 1 :=
    (Matrix.trace_submatrix_equiv f (vecMulVec ψ (star ψ))).trans ht
  exact (outCohInfo_pi_channel X hu (posSemidef_vecMulVec_self_star ψ)).trans
    (outCohInfo_eq _ (DiscreteEntropy.iid_nonneg hu) (ψ ∘ f) he)

/-- The set of channel objectives is invariant under flattening,
including mixed references in the one-shot optimization. -/
theorem cohInfoValues_pi_channel (κ : Type) [Fintype κ] [DecidableEq κ]
    (X : Ω → Finset ι) (hu : ∀ a, 0 ≤ u a) :
    cohInfoValues (KrausFamily.pi fun _ : κ => channel (α := α) X u) =
      cohInfoValues (channel (α := α) (parallel κ X) (DiscreteEntropy.iid (M := κ) u)) := by
  ext I
  constructor
  · rintro ⟨M, τ, ht, ht', rfl⟩
    let f := (flatten ι κ α).symm.prodCongr (Equiv.refl (Fin M))
    exact ⟨M, _, ht.submatrix f, (Matrix.trace_submatrix_equiv f τ).trans ht',
      (outCohInfo_pi_channel X hu ht).symm⟩
  rintro ⟨M, τ, ht, ht', rfl⟩
  let f := (flatten ι κ α).symm.prodCongr (Equiv.refl (Fin M))
  refine ⟨M, _, ht.submatrix f.symm, (Matrix.trace_submatrix_equiv f.symm τ).trans ht', ?_⟩
  refine (outCohInfo_pi_channel X hu (ht.submatrix f.symm)).trans ?_
  change outCohInfo _ ((τ.submatrix f.symm f.symm).submatrix f f) = _
  rw [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]

end Information

end PatternLoss
