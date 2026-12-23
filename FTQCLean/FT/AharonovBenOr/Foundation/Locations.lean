/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Foundation.Probability
import FTQCLean.FT.Noise.LocalStochastic

/-!
# Relating hierarchical rectangles to physical fault paths

An embedding of the rectangle's addresses into the original circuit's
location type is enough. An entire circuit uses the same law on fault
sets; this module does not replace it by independently sampled rectangles.
-/

open Finset
open scoped BigOperators

namespace FTQCLean.AharonovBenOr

/-- An address in the rectangle with its sequence of branch indices. -/
def Address (m : Nat) : Nat → Type
  | 0 => Unit
  | r + 1 => Fin m × Address m r

namespace Address

instance {m : Nat} (r : Nat) : Fintype (Address m r) := by
  induction r with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ r ih => exact inferInstanceAs (Fintype (Fin m × Address m r))

/-- Read the final flag associated with one physical address. -/
def get {m : Nat} : {r : Nat} → Labels m r → Address m r → Bool
  | 0, x, _ => x
  | _r + 1, x, (i, a) => get (x i) a

/-- Build the hierarchy from a fault flag on each physical address. -/
def label {m : Nat} : {r : Nat} → (Address m r → Bool) → Labels m r
  | 0, f => f ()
  | _r + 1, f => fun i => label (fun a => f (i, a))

@[simp] theorem get_label {m r : Nat} (f : Address m r → Bool) (a : Address m r) :
    get (label f) a = f a := by
  induction r with
  | zero =>
      cases a
      rfl
  | succ r ih =>
      obtain ⟨i, a⟩ := a
      exact ih (fun b => f (i, b)) a

theorem contained_iff {m r : Nat} (x y : Labels m r) :
    Labels.Contained x y ↔ ∀ a : Address m r, get x a = true → get y a = true := by
  induction r with
  | zero =>
      exact ⟨fun h _ => h, fun h => h ()⟩
  | succ r ih =>
      constructor
      · intro h a
        obtain ⟨i, a⟩ := a
        exact (ih (x i) (y i)).mp (h i) a
      · intro h i
        exact (ih (x i) (y i)).mpr (fun a => h (i, a))

/-- Number of flagged physical addresses agrees with recursive weight. -/
theorem card_support {m r : Nat} (x : Labels m r) :
    (univ.filter (fun a : Address m r => get x a = true)).card = Labels.weight x := by
  classical
  induction r with
  | zero =>
      have hunit : Fintype.card (Address m 0) = 1 := Fintype.card_unit
      cases x <;> simp [get, Labels.weight, hunit]
  | succ r ih =>
      have h := Finset.sum_boole (R := ℕ) (fun a : Address m (r + 1) =>
        get x a = true) univ
      rw [Nat.cast_id] at h
      rw [← h]
      change (∑ a : Fin m × Address m r, if get (x a.1) a.2 = true then 1 else 0) = _
      rw [Fintype.sum_prod_type, Labels.weight, sumNat_eq_sum]
      congr 1
      funext i
      rw [← ih (x i)]
      simp

/-- Pull a set of faults back along the chosen rectangle embedding. -/
def faultLabels {L : Type} [DecidableEq L] {m r : Nat}
    (loc : Address m r ↪ L) (φ : Finset L) : Labels m r :=
  label (fun a => decide (loc a ∈ φ))

noncomputable def support {L : Type} {m r : Nat}
    (loc : Address m r ↪ L) (s : Labels m r) : Finset L :=
  (univ.filter (fun a : Address m r => get s a = true)).map loc

@[simp] theorem support_card {L : Type} {m r : Nat} (loc : Address m r ↪ L)
    (s : Labels m r) : (support loc s).card = Labels.weight s := by
  classical
  rw [support, Finset.card_map, card_support]

theorem support_subset_iff {L : Type} [DecidableEq L] {m r : Nat}
    (loc : Address m r ↪ L) (s : Labels m r) (φ : Finset L) :
    support loc s ⊆ φ ↔ Labels.Contained s (faultLabels loc φ) := by
  classical
  rw [contained_iff]
  simp only [faultLabels, get_label, decide_eq_true_eq]
  constructor
  · intro h a ha
    exact h (Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩)
  · intro h l hl
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hl
    exact h a (Finset.mem_filter.mp ha).2

end Address

theorem hasLocalBound_of_stochastic {L : Type} [Fintype L] [DecidableEq L]
    {m r : Nat} (loc : Address m r ↪ L) {w : Finset L → ℝ} {η : ℝ}
    (h : IsLocalStochastic w (fun _ => η)) :
    HasLocalBound w (Address.faultLabels loc) η := by
  classical
  intro s
  simpa [eventMass, ← Address.support_subset_iff loc s] using
    h.sum_superset_le (Address.support loc s)

/-- The circuit bound uses the original fault set law directly and applies
to a correlated family of rectangles. -/
theorem badMass_of_stochastic {L ι : Type} [Fintype L] [DecidableEq L] [Fintype ι]
    {m k r : Nat} (loc : ι → Address m r ↪ L) {w : Finset L → ℝ} {η : ℝ}
    (h : IsLocalStochastic w (fun _ => η)) :
    eventMass w (fun φ => ∃ i, Labels.bad k (Address.faultLabels (loc i) φ) = true) ≤
      Fintype.card ι * bound m k η r :=
  circuitBadMass_le h.nonneg (fun i => hasLocalBound_of_stochastic (loc i) h)

end FTQCLean.AharonovBenOr
