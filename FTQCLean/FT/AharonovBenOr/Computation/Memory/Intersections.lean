/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Charge

/-!
# Multiplying bounds on disjoint tests without independent noise
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Stored

variable {x a : Q}

open SignedClock RecordChronology

variable {Z : Type} [AddCommGroup Z] {g : Gauge Z} {c δ ρ σ : ℝ}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {W : Finset I → Z} {P : Finset J → Prop}

open Classical in
theorem Charge.request (h : Charge P δ ρ) (f : J ↪ I) (a : Finset I)
    (hd : ∀ j, f j ∉ a) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hw : Bounded g W c δ) :
    g.size (∑ F with P (cut f F) ∧ a ⊆ F, W F) ≤ δ ^ a.card * (ρ * c) := by
  rw [mul_left_comm]
  apply h.on_key (cut f) (fun F => a ⊆ F) (by positivity)
  intro S
  simp_rw [cut_iff, ← union_subset_iff]
  apply (hw _).trans
  rw [cut_card _ _ _ hd, pow_add, mul_assoc]

open Classical in
theorem Charge.single (h : Charge P δ ρ) (f : J ↪ I)
    (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hw : Bounded g W c δ) :
    g.size (∑ F with P (cut f F), W F) ≤ ρ * c := by
  simpa only [empty_subset, and_true, card_empty, pow_zero, one_mul] using
    h.request f ∅ (fun _ => notMem_empty _) hc hδ hw

open Classical in
theorem Charge.pair [Fintype L] [DecidableEq L] {R : Finset L → Prop}
    (h : Charge P δ ρ) (r : Charge R δ σ) (f : J ↪ I) (e : L ↪ I)
    (hd : ∀ i j, f i ≠ e j)
    (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hσ : 0 ≤ σ) (hw : Bounded g W c δ) :
    g.size (∑ F with P (cut f F) ∧ R (cut e F), W F) ≤ ρ * (σ * c) := by
  apply h.on_key (cut f) (fun F => R (cut e F)) (by positivity)
  intro S
  have he (j : L) : e j ∉ S.map f := fun hj => by
    obtain ⟨i, _, hi⟩ := mem_map.mp hj
    exact hd i j hi
  simp_rw [cut_iff, show ∀ F, S.map f ⊆ F ∧ R (cut e F) ↔ R (cut e F) ∧ S.map f ⊆ F
    from fun _ => and_comm]
  simpa only [card_map] using r.request e _ he hc hδ hw

end Stored

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
