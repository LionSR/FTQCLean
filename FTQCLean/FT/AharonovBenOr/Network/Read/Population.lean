/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Read.Adjacent

/-!
# Reports at a populated block interface

A healthy write determines its classical label even after changing
one additional coordinate. The actual choice of a damaged output
matrix is otherwise unrestricted.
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


/-- The code has one more unit of classical readout margin beyond
the support of an admissible write. -/
structure Coding.Margin (c : Coding Q S) : Prop where
  same : ∀ R, c.cut.write R → ∀ x a, R x a ≠ 0 → c.report x = a
  extra : ∀ R, c.cut.write R → ∀ x a, R x a ≠ 0 → ∀ y : Wire S Q,
    Adjacent x y → c.report y = a

def Insensitive (U : Space Q B A) (β : B → Bool) (f : Wire B Q → O) : Prop :=
  ∀ x y, Populated U x → Off β x y → f x = f y

theorem insensitive_clean (U : Space Q B A) (f : Wire B Q → O) :
    Insensitive U (Clean B) f := by
  intro x y _ h
  rw [show x = y from funext fun i => h i rfl]

theorem Fits.population (h : Fits c.cut U V) {x : Wire B (words S Q)}
    (hx : Populated V x) :
    ∃ (R : B → Mat (words S Q) Q) (a : Wire B Q),
      Allows c.cut.write h.output R ∧ Populated U a ∧ bank R x a ≠ 0 := by
  obtain ⟨M, hm, z, hz⟩ := hx
  suffices step : ∀ T ∈ c.cut.through h.input h.output U, T x z ≠ 0 →
      ∃ (R : B → Mat (words S Q) Q) (a : Wire B Q),
      Allows c.cut.write h.output R ∧ Populated U a ∧ bank R x a ≠ 0 from
    step M (h.inside hm) hz
  intro T ht
  induction ht using Submodule.span_induction with
  | mem T ht =>
    obtain ⟨L, R, G, _, hr, hg, rfl⟩ := ht
    intro hn
    rw [Matrix.mul_apply] at hn
    obtain ⟨b, _, hb⟩ := exists_ne_zero_of_sum_ne_zero hn
    have he := left_ne_zero_of_mul hb
    rw [Matrix.mul_apply] at he
    obtain ⟨a, _, ha⟩ := exists_ne_zero_of_sum_ne_zero he
    exact ⟨R, a, hr, ⟨G, hg, b, right_ne_zero_of_mul ha⟩, left_ne_zero_of_mul ha⟩
  | zero => simp
  | add T W _ _ ih jh =>
    intro he
    by_cases hx : T x z = 0
    · apply jh
      simpa only [Matrix.add_apply, hx, zero_add] using he
    exact ih hx
  | smul a T _ ih =>
    intro he
    exact ih (right_ne_zero_of_mul (show a * T x z ≠ 0 from he))

end

end FTQCLean.AharonovBenOr.LevelReduction
