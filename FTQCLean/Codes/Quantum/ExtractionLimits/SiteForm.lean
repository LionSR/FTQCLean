/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ExtractionLimits.PairDynamics
import FTQCLean.Stabilizer.CodeFamilies.EAQECC

/-!
# A wire count from local commutators

A label at the start of a measurement trajectory can have many
representatives at a later time. The choice of representatives need
not be linear. The only data we need are the pairwise commutation
relations and which wires contribute to them.
-/

open Finset Module

namespace Symp

variable {A : Type} [Fintype A]

/-- Contribution of one qubit to the commutator of two Pauli labels. -/
def siteForm (i : A) (v w : Symp A F2) : F2 := z v i * x w i - x v i * z w i

theorem form_eq_sum_siteForm (v w : Symp A F2) :
    form v w = ∑ i, siteForm i v w := by
  rw [form_apply, dotProduct, dotProduct, ← sum_sub_distrib]
  rfl

/-- If all the pairwise commutators can be recovered from a set of
qubits, there are at most that many independent anticommuting pairs.
This factors the linear form through a subspace of dimension `2 |S|`,
even when `f` itself is an arbitrary choice function. -/
theorem pairCount_le_sites {I : Type} [Fintype I] (V : Submodule F2 (Symp I F2))
    (f : V → Symp A F2)
    (S : Finset A) (hf : ∀ v w : V, form v.val w.val = form (f v) (f w))
    (hs : ∀ i ∉ S, ∀ v w, siteForm i (f v) (f w) = 0) :
    pairCount V ≤ S.card := by
  classical
  let T : V →ₗ[F2] (V → F2) := LinearMap.pi (fun v => (form v.val).comp V.subtype)
  let B : Symp A F2 →ₗ[F2] (V → F2) := LinearMap.pi fun v => form (f v)
  have he : (LinearMap.ker T).map V.subtype = V ⊓ dual V := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.property, mem_dual.mpr fun u hu => congrFun (LinearMap.mem_ker.mp hv) ⟨u, hu⟩⟩
    intro hw
    exact ⟨⟨w, hw.1⟩, LinearMap.mem_ker.mpr (funext fun v =>
      mem_dual.mp hw.2 v.val v.property), rfl⟩
  have hk : finrank F2 (LinearMap.ker T) = finrank F2 ↥(V ⊓ dual V) := by
    rw [← he]
    exact (Submodule.equivMapOfInjective V.subtype V.subtype_injective _).finrank_eq
  have hb : LinearMap.range T ≤ (supported (S : Set A)).map B := by
    rintro _ ⟨w, rfl⟩
    refine ⟨_, restrict_mem_supported (S : Set A) (f w), funext fun v => ?_⟩
    change form (f v) (Symp.restrict (S : Set A) (f w)) = form v.val w.val
    rw [hf, form_eq_sum_siteForm, form_eq_sum_siteForm]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [siteForm, hi]
    rw [hs i hi]
    simp [siteForm, hi]
  have h := (Submodule.finrank_mono hb).trans (Submodule.finrank_map_le _ _)
  rw [finrank_supported] at h
  have hr := T.finrank_range_add_finrank_ker
  rw [hk] at hr
  unfold pairCount
  omega

/-- Losing `t` directions before a restriction costs at most `t`
noncommuting pairs on the restricted set. This follows by monotonicity
on the *duals*, then rank–nullity on the original spaces. -/
theorem pairCount_map_loss {I : Type} [Finite I] {U V : Submodule F2 (Symp I F2)}
    (h : U ≤ V) (r : Symp I F2 →ₗ[F2] Symp A F2) :
    pairCount (V.map r) + finrank F2 U ≤ pairCount (U.map r) + finrank F2 V := by
  let := Fintype.ofFinite I
  have hm := pairCount_mono (dual_le_dual (Submodule.map_mono (f := r) h))
  unfold pairCount at *
  rw [dual_dual, dual_dual, inf_comm (dual (V.map r)), inf_comm (dual (U.map r))] at hm
  have := finrank_add_finrank_dual (U.map r)
  have := finrank_add_finrank_dual (V.map r)
  have := Submodule.finrank_mono (inf_le_right : U.map r ⊓ dual (U.map r) ≤ dual (U.map r))
  have := Submodule.finrank_mono (inf_le_right : V.map r ⊓ dual (V.map r) ≤ dual (V.map r))
  have := Submodule.finrank_mono h
  have := Submodule.finrank_mono (inf_le_left : U.map r ⊓ dual (U.map r) ≤ U.map r)
  have := Submodule.finrank_mono (inf_le_left : V.map r ⊓ dual (V.map r) ≤ V.map r)
  have := U.finrank_map_add_finrank_inf_ker r
  have := V.finrank_map_add_finrank_inf_ker r
  have := Submodule.finrank_mono (inf_le_inf_right (LinearMap.ker r) h)
  omega

end Symp
