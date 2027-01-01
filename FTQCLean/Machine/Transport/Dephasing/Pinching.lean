/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Array.BrokenSites
import FTQCLean.Quantum.Channel.Operations

/-!
# Resolving a phase-noise flag as local measurement

When the marked sites `S` are measured in the computational basis,
forgetting the outcomes deletes exactly the entries that disagree
on `S`. On every refined history each marked wire loses its quantum
memory. The same measurement is harmless to the other sites.
-/

open Matrix Finset ManyBody

namespace AtomArray.Transport.PhaseNoise

variable {A : Type} [Fintype A] [DecidableEq A]

local notation "Bits" => A → F2
local notation "Mat" => Matrix (A → F2) (A → F2) ℂ

/-- Resolve all measured bits on a set of atoms. -/
noncomputable def pinch (S : Finset A) : KrausFamily (A → F2) (A → F2) :=
  ⟨↥S → F2, fun b => diagonal fun x => if (fun i : S => x i) = b then 1 else 0⟩

namespace pinch

theorem map_apply (S : Finset A) (ρ : Mat) (x y : Bits) :
    (pinch S).map ρ x y = if (fun i : S => x i) = (fun i : S => y i) then ρ x y else 0 := by
  rw [KrausFamily.map_apply, Matrix.sum_apply]
  change (∑ b : ↥S → F2, ((pinch S).op b * ρ * ((pinch S).op b)ᴴ) x y) = _
  rw [sum_eq_single (fun i : S => x i)]
  · simp [pinch, diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul, eq_comm]
  · intro b _ hb
    simp [pinch, diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul, Ne.symm hb]
  simp

theorem tp (S : Finset A) : (pinch S).IsTP := by
  have he : (pinch S).effect = (pinch S).map 1 := by
    rw [KrausFamily.effect, KrausFamily.map_apply]
    refine sum_congr rfl fun b _ => ?_
    have hh : ((pinch S).op b)ᴴ = (pinch S).op b := by
      simp [pinch, diagonal_conjTranspose, Pi.star_def]
    rw [hh, Matrix.mul_one]
  rw [KrausFamily.isTP_iff_effect_eq_one, he]
  ext x y
  by_cases h : x = y <;> simp [map_apply, Matrix.one_apply, h]

private theorem act (S : Finset A) (b : ↥S → F2) (ψ : Bits → ℂ) (x : Bits) :
    ((pinch S).op b *ᵥ ψ) x = if (fun i : S => x i) = b then ψ x else 0 := by
  simp [pinch, Matrix.mulVec_diagonal]

omit [Fintype A] in
private theorem step [Finite A] (i : A) (a : F2) (ψ : Bits → ℂ) :
    SiteStep (Pi.single i 1) ψ (fun x => if x i = a then ψ x else 0) := by
  let := Fintype.ofFinite A
  let D : Finset A := {i}
  let f : RegionConfig (fun _ : A => F2) D → ℂ :=
    fun y => if y ⟨i, mem_singleton_self _⟩ = a then 1 else 0
  have hr : (diagonal f).rank ≤ 1 := by
    classical
    rw [rank_diagonal, Fintype.card_le_one_iff]
    intro u v
    have hu : u.val ⟨i, mem_singleton_self _⟩ = a := by simpa [f] using u.property
    have hv : v.val ⟨i, mem_singleton_self _⟩ = a := by simpa [f] using v.property
    refine Subtype.ext (funext fun j => ?_)
    rw [show j = ⟨i, mem_singleton_self _⟩ from Subtype.ext (mem_singleton.mp j.property)]
    exact hu.trans hv.symm
  have he : place D (diagonal f) *ᵥ ψ = fun x => if x i = a then ψ x else 0 := by
    funext x
    rw [place_diagonal_mulVec]
    simp [f]
  rw [← he]
  exact .refresh i hr ψ

/-- Each recorded bit breaks one site. Additional marked sites beyond
the required mask are allowed. -/
theorem breaks (S : Finset A) (b : ↥S → F2) (ψ : Bits → ℂ)
    (j : Bits) (h : ∀ i, j i ≠ 0 → i ∈ S) :
    SiteStep j ψ ((pinch S).op b *ᵥ ψ) := by
  induction S using Finset.induction_on generalizing j with
  | empty =>
    have hj : j = 0 := funext fun i => by simpa using mt (h i) (notMem_empty _)
    have he : (pinch ∅).op b *ᵥ ψ = ψ := by
      funext x
      rw [act, ite_eq_left (Subsingleton.elim _ _)]
    rw [hj, he]
    exact .refl _
  | @insert i S hi ih =>
    let a := b ⟨i, mem_insert_self _ _⟩
    let b' : ↥S → F2 := fun t => b ⟨t, mem_insert_of_mem t.property⟩
    let k : Bits := fun t => if t = i then 0 else j t
    have hk : ∀ t, k t ≠ 0 → t ∈ S := by
      intro t ht
      by_cases hti : t = i
      · exact False.elim (ht (by simp [k, hti]))
      exact (mem_insert.mp (h t (by simpa [k, hti] using ht))).resolve_left hti
    have he : (pinch (insert i S)).op b *ᵥ ψ =
        fun x => if x i = a then ((pinch S).op b' *ᵥ ψ) x else 0 := by
      funext x
      have hh : ((fun t : ↥(insert i S) => x t) = b) ↔
          x i = a ∧ (fun t : S => x t) = b' := by
        constructor
        · exact fun e => ⟨congrFun e ⟨i, mem_insert_self _ _⟩,
            funext fun t => congrFun e ⟨t, mem_insert_of_mem t.property⟩⟩
        rintro ⟨ha, hb⟩
        funext t
        obtain ⟨t, ht⟩ := t
        rcases mem_insert.mp ht with rfl | ht
        · exact ha
        exact congrFun hb ⟨t, ht⟩
      simp only [act, hh, ite_and]
    rw [he]
    apply (ih b' k hk).trans (step i a _)
    intro t ht
    by_cases hti : t = i
    · right; simp [hti]
    exact Or.inl (by simpa [k, hti] using ht)

end pinch

end AtomArray.Transport.PhaseNoise
