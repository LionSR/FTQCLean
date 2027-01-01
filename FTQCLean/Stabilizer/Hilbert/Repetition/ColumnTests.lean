/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Repetition.SplitBounds

/-!
# Testing individual restricted columns

A spanning family of binary columns has the minimum possible number
of distinct nonzero elements precisely when each one can be identified
by a linear functional. These tests can be propagated from projections
onto smaller sets of rows.
-/

open Matrix Finset Module

namespace HGP.RepBasis

variable {I S : Type} [Fintype S] {X : Matrix I S F2} {D : Finset I} {v : D → F2}

/-- An individual test takes value one exactly on the requested column. -/
def Tests (X : Matrix I S F2) (D : Finset I) (v : D → F2) : Prop :=
  ∃ f : (D → F2) →ₗ[F2] F2, ∀ w ∈ traces X D, f w = if w = v then 1 else 0

/-- Every nonzero vector can be tested on this family. A vector not in
the family is tested by the zero functional. -/
def Testable (X : Matrix I S F2) (D : Finset I) : Prop :=
  ∀ v : D → F2, v ≠ 0 → Tests X D v

theorem mem_of_not_tests (h : ¬ Tests X D v) : v ∈ traces X D := by
  by_contra hn
  refine h ⟨0, fun w hw => ?_⟩
  rw [ite_eq_right (show w ≠ v from ne_of_mem_of_not_mem hw hn)]
  rfl

theorem Testable.card_le (h : Testable X D) : (traces X D).card ≤ D.card := by
  have hi : LinearIndependent F2 (fun w : traces X D => w.val) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    obtain ⟨f, hf⟩ := h i.val (mem_erase.mp i.property).1
    have he := congrArg f hg
    rw [map_sum, map_zero] at he
    have ha (w : traces X D) : f w.val = if w = i then 1 else 0 := by
      simp only [hf w.val w.property, Subtype.val_inj]
    simpa only [map_smul, ha, smul_eq_mul, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq'] using he
  simpa only [finrank_pi, Fintype.card_coe] using hi.fintype_card_le_finrank

theorem testable_of_card (hs : Function.Surjective (X.submatrix (fun i : D => i.val) id).mulVec)
    (he : (traces X D).card = D.card) : Testable X D := by
  let V := traces X D
  let M := Matrix.of fun w : V => w.val
  let L := X.submatrix (fun i : D => i.val) id
  have hh : Set.range M.row = Set.range L.col \ {0} := by
    change Set.range (fun w : V => w.val) = _
    ext w
    simp [V, traces, L, and_comm, Set.mem_range]
  have hr : Function.Surjective M.mulVec := by
    rw [mulVec_surjective_iff_rank_eq_card, ← finrank_span_range_row, hh,
      Submodule.span_sdiff_singleton_zero, finrank_span_range_col,
      mulVec_surjective_iff_rank_eq_card.mp hs, Fintype.card_coe, Fintype.card_coe]
    exact he.symm
  intro v _
  obtain ⟨u, hu⟩ := hr fun w => if w.val = v then 1 else 0
  refine ⟨dotProductBilin F2 F2 u, fun w hw => ?_⟩
  change u ⬝ᵥ w = _
  rw [dotProduct_comm]
  exact congrFun hu (⟨w, hw⟩ : V)

variable [DecidableEq I]

/-- Restrict a vector by deleting coordinate `i`. -/
def project (i : D) : (D → F2) →ₗ[F2] ((D.erase i.val) → F2) where
  toFun v j := v ⟨j.val, (mem_erase.mp j.property).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem project_ne {i k : D} (hne : k ≠ i) (h : v k ≠ 0) : project i v ≠ 0 := by
  let j : D.erase i.val := ⟨k.val, mem_erase.mpr ⟨fun e => hne (Subtype.ext e), k.property⟩⟩
  intro he
  exact h (congrFun he j)

theorem project_eq_iff (i : D) (w v : D → F2) :
    project i w = project i v ↔ w = v ∨ w = v + Pi.single i 1 := by
  constructor
  · intro he
    have hh (j : D) (hj : j ≠ i) : w j = v j :=
      congrFun he ⟨j.val, mem_erase.mpr ⟨fun e => hj (Subtype.ext e), j.property⟩⟩
    by_cases hi : w i = v i
    · left
      exact funext fun j => if h : j = i then h ▸ hi else hh j h
    right
    funext j
    rcases eq_or_ne j i with rfl | h
    · rw [Pi.add_apply, Pi.single_eq_same]
      rcases F2.eq_zero_or_eq_one (w j) with e | e <;>
        rcases F2.eq_zero_or_eq_one (v j) with f | f <;>
        simp [e, f, F2.add_self] at hi ⊢
    · rw [hh j h, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
  · rintro (rfl | rfl)
    · rfl
    · funext j
      let k : D := ⟨j.val, (mem_erase.mp j.property).2⟩
      have hn : k ≠ i := fun e => (mem_erase.mp j.property).1 (congrArg Subtype.val e)
      change (v + Pi.single i 1 : D → F2) k = v k
      rw [Pi.add_apply, Pi.single_eq_of_ne hn, add_zero]

theorem Testable.project_test {i : D} (hp : Testable X (D.erase i.val))
    (hn : project i v ≠ 0) :
    ∃ f : (D → F2) →ₗ[F2] F2, ∀ w ∈ traces X D,
      f w = if project i w = project i v then 1 else 0 := by
  obtain ⟨g, hg⟩ := hp _ hn
  refine ⟨g.comp (project i), fun w hw => ?_⟩
  rw [LinearMap.comp_apply]
  rcases eq_or_ne (project i w) 0 with e | e
  · rw [e, map_zero, ite_eq_right (Ne.symm hn)]
  apply hg
  obtain ⟨s, _, rfl⟩ := mem_image.mp (mem_erase.mp hw).2
  exact mem_erase.mpr ⟨e, mem_image.mpr ⟨s, mem_univ _, rfl⟩⟩

theorem Testable.translate {i : D} (hp : Testable X (D.erase i.val))
    (hn : project i v ≠ 0) (h : ¬ Tests X D v) :
    ¬ Tests X D (v + Pi.single i 1) := by
  rintro ⟨g, hg⟩
  obtain ⟨f, hf⟩ := hp.project_test hn
  refine h ⟨f - g, fun w hw => ?_⟩
  have he : v ≠ v + Pi.single i 1 := by
    intro h'
    have hh := congrFun h' i
    rw [Pi.add_apply, Pi.single_eq_same, left_eq_add] at hh
    exact one_ne_zero hh
  rw [LinearMap.sub_apply, hf _ hw, hg _ hw]
  simp only [project_eq_iff]
  by_cases h₁ : w = v
  · simp [h₁, he]
  by_cases h₂ : w = v + Pi.single i 1 <;> simp [h₁, h₂]

private theorem project_ne_of_ne {i k : D} (hne : i ≠ k) {w : D → F2}
    (h : w i ≠ v i) : project k w ≠ project k v := by
  let j : D.erase k.val := ⟨i.val, mem_erase.mpr ⟨fun e => hne (Subtype.ext e), i.property⟩⟩
  intro he
  exact h (congrFun he j)

private theorem square {i j k : D} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hp : ∀ r : D, Testable X (D.erase r.val)) (hk : v k ≠ 0) (hi : v i ≠ 0) :
    Tests X D v := by
  by_contra hh
  let u := (Pi.single i 1 : D → F2)
  let w := (Pi.single j 1 : D → F2)
  have hu : ¬ Tests X D (v + u) := (hp i).translate (project_ne hik.symm hk) hh
  have hw : ¬ Tests X D (v + w) := (hp j).translate (project_ne hjk.symm hk) hh
  have h' : (v + u) k ≠ 0 := by
    rw [Pi.add_apply, show u k = 0 from Pi.single_eq_of_ne hik.symm _, add_zero]
    exact hk
  have huw : ¬ Tests X D (v + u + w) := (hp j).translate (project_ne hjk.symm h') hu
  obtain ⟨f, hf⟩ := (hp k).project_test (project_ne hik hi)
  have h₀ := hf _ (mem_of_not_tests hh)
  have h₁ := hf _ (mem_of_not_tests hu)
  have h₂ := hf _ (mem_of_not_tests hw)
  have h₃ := hf _ (mem_of_not_tests huw)
  have h₁' : (v + u) i ≠ v i := by simp [u]
  have h₂' : (v + w) j ≠ v j := by simp [w]
  have h₃' : (v + u + w) i ≠ v i := by
    rw [Pi.add_apply, show w i = 0 from Pi.single_eq_of_ne hij _, add_zero]
    exact h₁'
  rw [ite_eq_left rfl] at h₀
  rw [ite_eq_right (project_ne_of_ne hik h₁')] at h₁
  rw [ite_eq_right (project_ne_of_ne hjk h₂')] at h₂
  rw [ite_eq_right (project_ne_of_ne hik h₃'), map_add, h₁, zero_add] at h₃
  rw [map_add, h₀, h₃, add_zero] at h₂
  exact one_ne_zero h₂

/-- **Propagation of linear tests.** Projecting away each coordinate
separately is sufficient once at least three coordinates are present.
A failed test would persist under single-bit flips, forcing an affine
square that survives a projection to two coordinates. -/
theorem testable_of_erase (hc : 3 ≤ D.card) (hp : ∀ r : D, Testable X (D.erase r.val)) :
    Testable X D := by
  intro v hv
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  change v k ≠ 0 at hk
  have hh : 1 < (univ.erase k).card := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_coe]
    omega
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hh
  have hik := (mem_erase.mp hi).1
  have hjk := (mem_erase.mp hj).1
  rcases eq_or_ne (v i) 0 with he | he
  · by_contra hn
    refine (hp i).translate (project_ne hik.symm hk) hn
      (square hij hik hjk hp ?_ ?_)
    · rw [Pi.add_apply, Pi.single_eq_of_ne hik.symm, add_zero]
      exact hk
    · rw [Pi.add_apply, he, Pi.single_eq_same, zero_add]
      exact one_ne_zero
  · exact square hij hik hjk hp hk he

omit [DecidableEq I] in
theorem testable_of_card_subsets {a : I} {r : ℕ} (hr : 2 ≤ r)
    (h : ∀ B : Finset I, a ∉ B → B.card = r → Testable X B)
    (ha : a ∉ D) (hd : r ≤ D.card) : Testable X D := by
  classical
  induction D using Finset.strongInductionOn
  · rename_i D ih
    rcases hd.eq_or_lt with he | hl
    · exact h D ha he.symm
    refine testable_of_erase (by omega) fun i => ?_
    refine ih (D.erase i.val) (erase_ssubset i.property) (fun h' => ha (mem_of_mem_erase h')) ?_
    rw [card_erase_of_mem i.property]
    omega

end HGP.RepBasis
