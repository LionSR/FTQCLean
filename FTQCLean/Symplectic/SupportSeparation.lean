/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Symplectic.CommutingPacking
import FTQCLean.Symplectic.Weight
import FTQCLean.ForMathlib.LinearAlgebra.FinrankMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Separating all labels on a family of supports

Neither the commuting packing bound nor the support elimination
step requires that the rows commute. In particular these tests
can be applied again after an arbitrary restriction of the rows.
-/

open Finset Module

namespace Symp

variable {ι K : Type*} [Fintype ι] [Field K] [DecidableEq K]
  {U : Submodule K (Symp ι K)} {G : Finset (Finset ι)}

/-- Collisions of the selected errors must differ by a check word. -/
def SeparatesSupports (U : Submodule K (Symp ι K)) (G : Finset (Finset ι)) : Prop :=
  ∀ v : Symp ι K, v.support ∈ G → ∀ w : Symp ι K, w.support ∈ G →
    v - w ∈ dual U → v - w ∈ U

/-- No collision at all, even by a nonzero check. -/
def SeparatesLabels (U : Submodule K (Symp ι K)) (G : Finset (Finset ι)) : Prop :=
  ∀ v : Symp ι K, v.support ∈ G → ∀ w : Symp ι K, w.support ∈ G →
    v - w ∈ dual U → v = w

variable [DecidableEq ι]

/-- One pure X error per support. -/
def testWord (A : Finset ι) : Symp ι K := mk (fun i => if i ∈ A then 1 else 0) 0

@[simp] theorem support_testWord (A : Finset ι) : (testWord (K := K) A).support = A := by
  ext i
  by_cases hi : i ∈ A <;> simp [mem_support, testWord, hi]

omit [DecidableEq ι] in
theorem SeparatesSupports.packing [Fintype K] (h : SeparatesSupports U G) :
    #G ≤ Fintype.card K ^ finrank K U := by
  classical
  let e : G → Symp ι K := fun p => testWord p.val
  have hi : Function.Injective e := by
    intro i j he
    exact Subtype.ext (by simpa [e] using congrArg support he)
  have hc (i j) : form (e i) (e j) = 0 := by simp [e, testWord]
  have hm (i) : (e i).support ∈ G := by simpa only [e, support_testWord] using i.property
  simpa only [Fintype.card_coe] using
    commuting_packing hi hc (fun i j => h _ (hm i) _ (hm j))

omit [DecidableEq ι] [DecidableEq K] in
/-- Any set of labels without syndrome collisions. -/
theorem packing_of_labels [Fintype K] {X : Finset (Symp ι K)}
    (h : ∀ v ∈ X, ∀ w ∈ X, v - w ∈ dual U → v = w) :
    #X ≤ Fintype.card K ^ finrank K U := by
  classical
  let f : X → (Symp ι K ⧸ dual U) := fun v => (dual U).mkQ v.val
  have hi : Function.Injective f := by
    intro v w he
    exact Subtype.ext (h _ v.property _ w.property
      ((Submodule.Quotient.eq _).mp he))
  have he : finrank K (Symp ι K ⧸ dual U) = finrank K U := by
    have h₁ := (dual U).finrank_quotient_add_finrank
    change _ = finrank K (ι ⊕ ι → K) at h₁
    rw [finrank_pi, Fintype.card_sum] at h₁
    have := finrank_add_finrank_dual U
    omega
  have hh := Nat.card_le_card_of_injective f hi
  rw [Module.natCard_eq_pow_finrank (K := K) (V := Symp ι K ⧸ dual U), he,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe] at hh
  exact hh

theorem SeparatesLabels.packing [Fintype K] (h : SeparatesLabels U G) :
    #{v : Symp ι K | v.support ∈ G} ≤ Fintype.card K ^ finrank K U := by
  classical
  exact packing_of_labels (U := U) fun v hv w hw =>
    h v (mem_filter.mp hv).2 w (mem_filter.mp hw).2

/-- Erase the coordinates in `R` in both halves of all the checks. -/
def away (R : Finset ι) : Symp ι K →ₗ[K] Symp ι K := restrict (R : Set ι)ᶜ

theorem away_eq {v : Symp ι K} {R : Finset ι} (h : Disjoint v.support R) : away R v = v := by
  apply restrict_eq_self_iff.mpr
  exact mem_supported_iff.mpr fun _ hv hr => disjoint_left.mp h hv hr

theorem away_rank {v : Symp ι K} (hv : v ∈ U) (hn : v ≠ 0) :
    finrank K (U.map (away v.support)) < finrank K U := by
  let f : Symp ι K →ₗ[K] Symp ι K := away v.support
  have h : v ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker]
    have he (i) (hi : i ∉ v.support) := notMem_support.mp hi
    funext j
    rcases j with i | i <;> by_cases hi : i ∈ v.support
    · simp [f, away, hi]
    · simp [f, away, hi, (he i hi).1]
    · simp [f, away, hi]
    · simp [f, away, hi, (he i hi).2]
  have hp : 1 ≤ finrank K (U ⊓ LinearMap.ker f : Submodule K (Symp ι K)) := by
    apply Submodule.one_le_finrank_iff.mpr
    intro he
    have hx : v ∈ (U ⊓ LinearMap.ker f : Submodule K (Symp ι K)) := ⟨hv, h⟩
    rw [he] at hx
    exact hn (by simpa using hx)
  change finrank K (U.map f) < _
  have := U.finrank_map_add_finrank_inf_ker f
  omega

/-- Keep only the errors missing `R`. Their differences are fixed
by restriction, so correctability survives. -/
theorem SeparatesSupports.away (h : SeparatesSupports U G) (R : Finset ι) :
    SeparatesSupports (U.map (Symp.away R)) (G.filter (Disjoint · R)) := by
  intro v hv w hw hd
  obtain ⟨hv, ha⟩ := mem_filter.mp hv
  obtain ⟨hw, hb⟩ := mem_filter.mp hw
  have he : Symp.away R (v - w) = v - w := by rw [map_sub, away_eq ha, away_eq hb]
  refine Submodule.mem_map.mpr ⟨v - w, h _ hv _ hw (mem_dual.mpr ?_), he⟩
  intro u hu
  have h₁ := mem_dual.mp hd _ (Submodule.mem_map.mpr ⟨u, hu, rfl⟩)
  rw [Symp.away, form_restrict_left] at h₁
  rwa [← he]

end Symp
