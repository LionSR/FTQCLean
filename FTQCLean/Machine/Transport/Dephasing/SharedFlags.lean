/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Dephasing.MarginalFlags

/-!
# A common survival threshold

Use the classical comonotone coupling (the Fréchet upper bound) to
make all simultaneous survival probabilities as large as possible,
without changing a single site's visibility. This finite construction
does not require atom visibilities to be identical or rational.
-/

open Finset

namespace AtomArray.Transport.PhaseNoise

private theorem thresholds (S : Finset ℝ) (h : ∀ x ∈ S, 0 ≤ x) :
    ∃ p : ℝ → ℝ, (∀ x ∈ S, 0 ≤ p x) ∧
      ∀ x ∈ S, (∑ t ∈ S, if t ≤ x then p t else 0) = x := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨0, by simp⟩
  | insert a S ha ih =>
    have he : a ∉ S := fun hm => lt_irrefl _ (ha _ hm)
    obtain ⟨p, hp, ht⟩ := ih fun x hx => h _ (mem_insert_of_mem hx)
    have hs : ∑ x ∈ S, p x ≤ a := by
      rcases S.eq_empty_or_nonempty with rfl | hh
      · rw [sum_empty]
        exact h _ (mem_insert_self _ _)
      have hb := ht _ (S.max'_mem hh)
      rw [sum_congr rfl (fun t h => ite_eq_left (S.le_max' t h))] at hb
      exact hb.trans_le (ha _ (S.max'_mem hh)).le
    let q (x : ℝ) := if x = a then a - ∑ y ∈ S, p y else p x
    have hq (x : ℝ) (hx : x ∈ S) : q x = p x := ite_eq_right (ha _ hx).ne
    refine ⟨q, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · simpa only [q, ↓reduceIte] using sub_nonneg.mpr hs
      rw [hq x hx]
      exact hp x hx
    intro x hx
    rw [sum_insert he]
    rcases mem_insert.mp hx with rfl | hx
    · rw [sum_congr rfl fun t ht => (ite_eq_left (ha _ ht).le).trans (hq t ht)]
      simp [q]
    rw [ite_eq_right (not_le.mpr (ha _ hx)), zero_add]
    refine Eq.trans ?_ (ht x hx)
    refine sum_congr rfl fun t hm => ?_
    rw [hq t hm]


variable {A : Type} [Fintype A] [DecidableEq A]

private theorem common_mask (q : A → ℝ) (hn : ∀ i, 0 ≤ q i) (ht : ∀ i, q i ≤ 1) :
    ∃ μ : (A → F2) → ℝ, (∀ j, 0 ≤ μ j) ∧ (∑ j, μ j = 1) ∧
      ∀ (U : Finset A) (i : A), i ∈ U → (∀ k ∈ U, q i ≤ q k) → intactMass μ U = q i := by
  classical
  let S := insert 1 (univ.image q)
  have hs : ∀ x ∈ S, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨zero_le_one, le_rfl⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact ⟨hn i, ht i⟩
  obtain ⟨p, hp, hc⟩ := thresholds S fun x hx => (hs x hx).1
  let mask (t : ℝ) (i : A) : F2 := if t ≤ q i then 0 else 1
  let μ (j : A → F2) := ∑ t ∈ S, if mask t = j then p t else 0
  refine ⟨μ, fun j => sum_nonneg fun t hm => ?_, ?_, ?_⟩
  · split <;> first | exact hp _ hm | exact le_rfl
  · refine Eq.trans ?_ (hc 1 (mem_insert_self _ _))
    unfold μ
    rw [sum_comm]
    exact sum_congr rfl fun t hm => by simp [(hs t hm).2]
  intro U i hi hmin
  refine Eq.trans ?_ (hc (q i) (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))))
  unfold intactMass μ
  rw [← sum_filter, sum_comm]
  refine sum_congr rfl fun t _ => ?_
  have he : (∀ k ∈ U, mask t k = 0) ↔ t ≤ q i := by
    constructor
    · intro h
      simpa [mask] using h i hi
    exact fun h k hk => ite_eq_left (h.trans (hmin k hk))
  simp [he]

namespace SiteLaw

/-- A single random threshold per command. Conditional on its mask the channel
pinches the marked sites in the product basis, as in the independent model. -/
noncomputable def shared (κ : SiteLaw A) : JointLaw A :=
  JointLaw.unrestricted
    (fun c o => (common_mask _ (κ.nonneg c o) (κ.le_one c o)).choose)
    (fun c o => (common_mask _ (κ.nonneg c o) (κ.le_one c o)).choose_spec.1)
    (fun c o => (common_mask _ (κ.nonneg c o) (κ.le_one c o)).choose_spec.2.1)

/-- Every nonempty subset achieves its largest possible joint survival. -/
theorem shared_intact (κ : SiteLaw A) (c : Conf A) (o : Op A) (S : Finset A)
    (i : A) (hi : i ∈ S) (hmin : ∀ k ∈ S, κ.keep c o i ≤ κ.keep c o k) :
    intactMass (κ.shared.masks c o) S = κ.keep c o i :=
  (common_mask _ (κ.nonneg c o) (κ.le_one c o)).choose_spec.2.2 S i hi hmin

@[simp] theorem shared_marginal (κ : SiteLaw A) : κ.shared.marginal = κ := by
  have he : κ.shared.marginal.keep = κ.keep :=
    funext fun c => funext fun o => funext fun i =>
      κ.shared_intact c o {i} i (mem_singleton_self _) (by simp)
  generalize κ.shared.marginal = ν at *
  cases ν
  cases κ
  congr

end SiteLaw

end AtomArray.Transport.PhaseNoise
