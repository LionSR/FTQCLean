/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceSyndromeColor

/-!
# The native CNOT matching and its idle wires

The native layer has one two-site cell per occupied edge and one identity
on every free data or ancilla wire. Its matrix is the permutation adding
the mask times the data into the live targets.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

namespace Scan

variable {P C : Type} [Fintype P] [Fintype C] [DecidableEq P] [DecidableEq C]

variable (S : Scan P C)

def footprint (b : S.Edge) : Finset (C ⊕ P) := {Sum.inl b.val.1, Sum.inr b.val.2}

def grid : Geometry (C ⊕ P) where
  Cell := S.Edge
  cell := S.footprint
  cost _ := 1

noncomputable def gates (t : Color) : Finset S.Edge := univ.filter (S.color · = t)

omit [DecidableEq P] [DecidableEq C] in
theorem occupied {t : Color} {b : S.Edge} (h : b ∈ S.gates t) : S.color b = t :=
  (mem_filter.mp h).2

theorem disjoint_gates {t : Color} {a b : S.Edge} (ha : a ∈ S.gates t) (hb : b ∈ S.gates t)
    (ne : a ≠ b) : Disjoint (S.footprint a) (S.footprint b) := by
  have same := (S.occupied ha).trans (S.occupied hb).symm
  rw [disjoint_left]
  rintro (j|q) h k
  · simp only [footprint, mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at h k
    exact ne (S.unique_edge same (.inl (h.symm.trans k)))
  · simp only [footprint, mem_insert, mem_singleton, Sum.inr.injEq, reduceCtorEq, false_or] at h k
    exact ne (S.unique_edge same (.inr (h.symm.trans k)))

abbrev Live (P C : Type) : C ⊕ P → Type := fun _ => F2

private def cnot (b : S.Edge) : KrausGate (S.footprint b) (Live P C) (Live P C) :=
  .single fun y x =>
    let j := ⟨Sum.inl b.val.1, by simp [footprint]⟩
    let q := ⟨Sum.inr b.val.2, by simp [footprint]⟩
    if y j = x j + x q ∧ y q = x q then 1 else 0

noncomputable def stage (t : Color) :
    Layer S.grid KrausGate (Live P C) (Live P C) where
  cells := S.gates t
  pairwiseDisjoint _ ha _ hb ne := S.disjoint_gates ha hb ne
  gate b := S.cnot b.val
  onsite _ := .single 1

noncomputable def action (t : Color) (x : C ⊕ P → F2) : C ⊕ P → F2 :=
  Sum.elim ((x ∘ Sum.inl) + S.mask t *ᵥ (x ∘ Sum.inr)) (x ∘ Sum.inr)

omit [DecidableEq P] [DecidableEq C] in
private theorem increment_at (t : Color) (x : P → F2) (b : S.Edge) (hb : b ∈ S.gates t) :
    (S.mask t *ᵥ x) b.val.1 = x b.val.2 := by
  have h : S.mask t b.val.1 b.val.2 = 1 := (S.occupied hb) ▸ S.mask_one b
  rw [Matrix.mulVec, dotProduct, sum_eq_single b.val.2, h, one_mul]
  · intro q _ ne
    have z : S.mask t b.val.1 q = 0 := by
      by_contra k
      exact ne (S.row_unique k (by rw [h]; exact one_ne_zero))
    rw [z, zero_mul]
  · simp

private theorem step_free (t : Color) (x : C ⊕ P → F2) (w : (S.stage t).Free) :
    S.action t x w = x w := by
  rcases w with ⟨r|q, h⟩
  · change x (.inl r) + (S.mask t *ᵥ _) r = _
    rw [Matrix.mulVec, dotProduct, sum_eq_zero, add_zero]
    intro v _
    have z : S.mask t r v = 0 := by
      by_contra a
      obtain ⟨e, k⟩ := S.mask_edge t a
      have hb : (⟨(r, v), e⟩ : S.Edge) ∈ S.gates t := mem_filter.mpr ⟨mem_univ _, k⟩
      exact h (mem_biUnion.mpr ⟨⟨(r, v), e⟩, hb, by simp [grid, footprint]⟩)
    rw [z, zero_mul]
  · rfl

private abbrev gateOK (x y : C ⊕ P → F2) (b : S.Edge) :=
  y (.inl b.val.1) = x (.inl b.val.1) + x (.inr b.val.2) ∧
    y (.inr b.val.2) = x (.inr b.val.2)

private theorem step_iff (d : Color) (x y : C ⊕ P → F2) :
    y = S.action d x ↔ (∀ b : S.gates d, S.gateOK x y b.val) ∧
      (∀ w : (S.stage d).Free, y w = x w) := by
  constructor
  · rintro rfl
    exact ⟨fun b => ⟨congrArg (_ + ·) (S.increment_at d _ _ b.property), rfl⟩, S.step_free d x⟩
  · rintro ⟨g, f⟩
    funext w
    by_cases h : w ∈ (S.stage d).cells.biUnion (S.grid).cell
    · obtain ⟨b, hb, hw⟩ := mem_biUnion.mp h
      change w ∈ S.footprint b at hw
      rcases mem_insert.mp hw with rfl | hw
      · exact (g ⟨b, hb⟩).1.trans (congrArg (x (.inl b.val.1) + ·)
          (S.increment_at d (x ∘ Sum.inr) b hb)).symm
      · obtain rfl := mem_singleton.mp hw
        exact (g ⟨b, hb⟩).2
    · exact (f ⟨w, h⟩).trans (S.step_free d x ⟨w, h⟩).symm

theorem stage_kraus (d : Color) (i : (S.stage d).Index) (y x : C ⊕ P → F2) :
    (S.stage d).kraus KrausGate.ev i y x = if y = S.action d x then 1 else 0 := by
  rw [Layer.kraus_apply]
  change (∏ b : (S.gates d : Finset (S.Edge)), if S.gateOK x y b.val then (1 : ℂ) else 0) *
    (∏ w : (S.stage d).Free, (1 : Matrix F2 F2 ℂ) (y w) (x w)) = _
  simp only [Matrix.one_apply, Fintype.prod_boole]
  by_cases h : y = S.action d x
  · obtain ⟨g, f⟩ := (S.step_iff d x y).mp h
    simp only [ite_eq_left g, ite_eq_left f, ite_eq_left h, one_mul]
  · have bad := mt (S.step_iff d x y).mpr h
    rw [ite_eq_right h]
    by_cases g : ∀ b : (S.gates d : Finset (S.Edge)), S.gateOK x y b.val
    · rw [ite_eq_left g, ite_eq_right (fun f => bad ⟨g, f⟩), one_mul]
    · rw [ite_eq_right g, zero_mul]


noncomputable def couple (t : Color) : Matrix (C ⊕ P → F2) (C ⊕ P → F2) ℂ :=
  (S.stage t).kraus KrausGate.ev ⟨fun _ => (), fun _ => ()⟩

theorem couple_apply (t : Color) (y x : C ⊕ P → F2) :
    S.couple t y x = if y = S.action t x then 1 else 0 := S.stage_kraus _ _ _ _

end Scan

end LatticeSurgery.Seam.Parallel.Memory.Extraction
