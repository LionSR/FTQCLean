/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bridge.Checked

/-!
# One threshold for all bounded sources on a second hardware alphabet
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Transit

open Selector PhysicalClock SupportedChannel

open Seam

variable {c : Code Q S} {v : Script H S S} {P : Book G S m} {R : Reader G S m}
    {E : Ports}

open Target

variable {W : SetUp Q} {Y : Alphabet T} {ε μ : ℝ} {g : Adapter Q (words E T)}
    {a : Adapter T (words X Q)} {Z : Installation W S H}
    {h : Definition20 (alphabet W) W S q ℓ}

theorem backend [Nonempty E] (Z : Installation W S H)
    (h : Definition20 (alphabet W) W S q ℓ) (g : Adapter Q (words E T))
    (ht : Nonempty T) (hw : Script.Complete Y) :
    Nonempty (Backend Z g Y) :=
  JointBackend.exists_of_complete ht hw
    (InputMap.bounded (g.bounded (menu_bound W.blank (clocked_arity h.universal)))) Z.accuracy

theorem family [Nonempty S] [Nonempty X] (hz : Z.Ready h)
    (D : Backend Z g Y) (a : Adapter T (words X Q)) (b : ℕ) :
    ∃ (w d : ℕ) (C : Launch.Cost), ∀ V : Alphabet T, V.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net V J A B),
        u.Timed → ∀ ε : ℝ, 0 < ε →
        (∃ z, Built D a b w d u ε z) ∧ ∀ z, Built D a b w d u ε z →
          C.Holds u z ε ∧ Launch.Physical z u D.threshold ε := by
  let k := b * Fintype.card X
  obtain ⟨w, d, _, hl⟩ := (clocked_complete h.universal).libraries (max k (Fintype.card Q))
  refine ⟨w, d, (bill D X k w d).increase, ?_⟩
  intro V hv J A B _ _ u ht ε he
  refine ⟨build D a b (hl _ (Launch.bounded W.blank (a.bounded hv))) ht he, ?_⟩
  intro z hr
  obtain ⟨hc, hh⟩ := hr.checked hz hv ht he
  exact ⟨hc.half he, hh.physical⟩

theorem adapters [Nonempty S] (hz : Z.Ready h) (hw : Y.UniversalFamily) :
    let _ := @Nontrivial.to_nonempty T hw.dimension
    ∃ (g : Adapter Q (words Q T)) (a : Adapter T (words T Q))
      (D : Backend Z g Y), 0 < D.threshold ∧
        ∀ b : ℕ, ∃ (w d : ℕ) (C : Launch.Cost), ∀ V : Alphabet T, V.Bounded b →
          ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net V J A B),
            u.Timed → ∀ ε : ℝ, 0 < ε →
            (∃ z, Built D a b w d u ε z) ∧ ∀ z, Built D a b w d u ε z →
              C.Holds u z ε ∧ Launch.Physical z u D.threshold ε := by
  let _ := h.universal.alphabet_size
  let _ : Nonempty T := @Nontrivial.to_nonempty T hw.dimension
  obtain ⟨g⟩ := TwoBlockSumBoundary.PolynomialFrame.Thirteen.indicator_adapter Q T hw.dimension
  obtain ⟨a⟩ := TwoBlockSumBoundary.PolynomialFrame.Thirteen.indicator_adapter T Q
    h.universal.alphabet_size
  obtain ⟨D⟩ := backend Z h g inferInstance hw.complete
  exact ⟨g, a, D, D.positive, family hz D a⟩

end Transit

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
