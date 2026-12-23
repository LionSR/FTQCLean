/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Pulse.Filter
import FTQCLean.FT.AharonovBenOr.Computation.Code.ReadOutput

/-!
# Retaining each terminal radius in the vote
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {R : Reader G S m}

variable {a : A → ℕ} {b : B → ℕ} {U : Space Q B A}
    {V : Space (words S Q) B A} {Z : B → Space Q S S} {β : B → Bool}

theorem visible_term (h : Fit c a b U V)
    {x : Wire B (words S Q)} (hx : Populated (serial (bankSpan Z) V) x) :
    ∃ (H : B → Mat (words S Q) (words S Q)) (R : B → Mat (words S Q) Q) (a : Wire B Q),
      (∀ i, H i ∈ Z i) ∧ Output c b h.output R ∧ Populated U a ∧
      ∀ i, (H i * R i) (x i) (a i) ≠ 0 := by
  obtain ⟨M, N, z, hm, hn, he⟩ := contributing_pair hx
  obtain ⟨_, ⟨H, hh, rfl⟩, he'⟩ := contributing hm (entryAfter x z N) he
  obtain ⟨_, ⟨L, R, G, _, hr, hg, rfl⟩, hf⟩ :=
    contributing (h.inside hn) (entryBefore x z (bank H)) he'
  change (bank H * (bank R * G * bank L)) x z ≠ 0 at hf
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, bank_mul, Matrix.mul_apply] at hf
  obtain ⟨b, _, hb⟩ := exists_ne_zero_of_sum_ne_zero hf
  have h₁ := left_ne_zero_of_mul hb
  rw [Matrix.mul_apply] at h₁
  obtain ⟨a, _, ha⟩ := exists_ne_zero_of_sum_ne_zero h₁
  exact ⟨H, R, a, hh, hr, ⟨G, hg, b, right_ne_zero_of_mul ha⟩,
    bank_nonzero (left_ne_zero_of_mul ha)⟩

theorem contract (h : Fit c a b U V) {vote : Wire S Q → Q}
    {δ : grid B S → Bool} {x y : Wire (grid B S) Q}
    (hd : ∀ i, β i = false → ReadsBlock c (b i) vote (fun j => δ (i, j)) (Z i))
    (hx : Populated (serial (bankSpan Z) V) (collect B S Q x)) (hy : Off δ x y) :
    ∃ a, Populated U a ∧ Off β a (voted vote y) := by
  obtain ⟨H, R, a, hh, hr, ha, hn⟩ := visible_term h hx
  refine ⟨fun i => if h.output i then voted vote y i else a i,
    LeftClosed.populate h.after ha ?_, ?_⟩
  · intro i hi
    simp [hi]
  intro i hi
  change (if h.output i then voted vote y i else a i) = voted vote y i
  split
  · rfl
  rename_i he
  have he' : h.output i = false := Bool.eq_false_iff.mpr he
  exact (hd i hi _ (hh i) _ (hr i he') _ _ (hn i) (collect B S Q y i)
      (fun j hj => hy (i, j) hj)).symm

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
