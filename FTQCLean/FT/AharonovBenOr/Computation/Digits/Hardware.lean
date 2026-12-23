/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Digits.Registers
import FTQCLean.FT.AharonovBenOr.Computation.Supply.Hardware

/-!
# Resource bounds for the second physical compilation
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {L R : Reader G S m}

open Entrance Target

variable {E : Ports} {V : Alphabet T}

attribute [local irreducible] SignedClock.limit

theorem hardware (Y : InputCompiler W S 1)
    (h : Definition20 (alphabet W) W S q ℓ) (hc : Valid Y h k)
    (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q)
    (V : Alphabet T) (ht : Nontrivial T) (hw : Script.Complete V) :
    ∃ (g : Adapter Q (words Q T)) (a : Adapter T (words T Q)) (μ : ℝ), 0 < μ ∧
      ∀ b : ℕ, ∃ (C : Budget) (E : Polylog),
      ∀ K : Alphabet T, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows V I
        (grid (region S r (grid A T)) Q) (grid (region S r (grid B T)) Q)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net u.space ε ∧
        (Fintype.card (grid (region S r (grid A T)) Q) : ℝ) ≤
          Fintype.card A * E.cost u.events.length ε ∧
        (Fintype.card (grid (region S r (grid B T)) Q) : ℝ) ≤
          Fintype.card B * E.cost u.events.length ε ∧
        ∀ (x : Wire A T) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B T → O),
          let x' := Entrance.copies S T Q r x
          let f' := f ∘ a.read ∘ Y.reader.ballot r (grid B T) ∘ g.read
          z.Accurate x' f' (expected u x f) μ (ε / 2) ∧
          z.net.LocalOutput x' f' (expected u x f) μ (ε / 2) := by
  let _ := h.universal.alphabet_size
  let _ := h.sites
  let _ : Nonempty T := @Nontrivial.to_nonempty T ht
  obtain ⟨g⟩ := TwoBlockSumBoundary.PolynomialFrame.Thirteen.indicator_adapter Q T ht
  obtain ⟨Z, hz, hs⟩ := registers Y h hc hl hq V inferInstance hw g
  obtain ⟨a⟩ := TwoBlockSumBoundary.PolynomialFrame.Thirteen.indicator_adapter T Q
    h.universal.alphabet_size
  refine ⟨g, a, Z.threshold, hz, fun b => ?_⟩
  obtain ⟨n, d, hall⟩ := hs T a b
  let l := Fintype.card T * (Fintype.card Q * Z.width)
  let e := charge n d (Fintype.card S) (Fintype.card T * Fintype.card Q)
  refine ⟨(charges n d Y.columns Y.cycle Y.slots l Z.ticks Z.slots).increase, e.increase, ?_⟩
  intro K hk J A B _ _ u hu ε he
  have hp : 0 < ε / 2 := by positivity
  obtain ⟨r, I, z, hr⟩ := hall K hk J A B u hu (ε / 2) hp
  have ha (X : Ports) := (absorb u.events_pos hp n d (Fintype.card S)
    (Fintype.card T * Fintype.card Q) (Fintype.card X)).trans
      (mul_le_mul_of_nonneg_left (e.half u.events_pos he) (by positivity))
  exact ⟨r, I, z, hr.once, hr.timed, (hr.cost.budget hp).half he,
    hr.cost.input.trans (ha A), hr.cost.output.trans (ha B), hr.robust⟩

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
