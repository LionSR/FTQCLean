/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.ReductionReadTerms

/-!
# Contracting a bank of terminal decoders

A fine record determines an occupied coarse basis vector. If a
wire arrives from a damaged block its value can be changed using
left closure. The decoder is constrained only for healthy inputs.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open SupportedChannel

variable {α : A → Bool} {β : B → Bool} {δ : C → Bool}
    {U : Space Q B A} {V : Space (words S Q) B A}

def bankSpan (W : B → Space Q S S) : Space (words S Q) B B :=
  Submodule.span ℂ {T | ∃ H : B → Mat (words S Q) (words S Q),
    (∀ i, H i ∈ W i) ∧ T = bank (Q := words S Q) (X := words S Q) H}

variable {W : B → Space Q S S}

theorem Fits.contributing_word (h : Fits c.cut U V)
    {x : Wire B (words S Q)} (hx : Populated (serial (bankSpan W) V) x) :
    ∃ (H : B → Mat (words S Q) (words S Q)) (R : B → Mat (words S Q) Q) (a : Wire B Q),
      (∀ i, H i ∈ W i) ∧ Allows c.cut.write h.output R ∧ Populated U a ∧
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

def Decodes (c : Coding Q S) (vote : Wire S Q → Q)
    (child : S → Bool) (W : Space Q S S) : Prop :=
  ∀ H ∈ W, ∀ R : Matrix (Wire S Q) Q ℂ, c.cut.write R → ∀ x a, (H * R) x a ≠ 0 →
    ∀ y : Wire S Q, Off child x y → vote y = a

def voted (vote : Wire S Q → Q) (x : Wire (grid B S) Q) : Wire B Q :=
  fun i => vote (collect B S Q x i)

theorem Fits.contract_readout (h : Fits c.cut U V) {vote : Wire S Q → Q}
    {δ : grid B S → Bool} {x y : Wire (grid B S) Q}
    (hd : ∀ i, β i = false → Decodes c vote (fun j => δ (i, j)) (W i))
    (hx : Populated (serial (bankSpan W) V) (collect B S Q x)) (hy : Off δ x y) :
    ∃ a, Populated U a ∧ Off β a (voted vote y) := by
  obtain ⟨H, R, a, hh, hr, ha, hn⟩ := h.contributing_word hx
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

end

end FTQCLean.AharonovBenOr.LevelReduction
