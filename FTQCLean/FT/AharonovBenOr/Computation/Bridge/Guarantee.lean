/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bridge.Layout

/-!
# Every installed layout obeys the two noise estimates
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

variable {D : Backend Z g Y}
    [Nonempty S] [Nonempty A] [Nonempty B] [Nonempty X] [Fintype J]
    (u : Net (alphabet W).clocked J start (grid Q (grid A X)))
    (p : Net (alphabet W).clocked J (grid Q (grid A X)) (grid B X))

theorem OnHardware.guarantee (hz : Z.Ready h)
    (hn : (u.thenDo p).events.Nodup) (ht : (u.thenDo p).Timed) (he : 0 < ε)
    {z : Seam.Panel Y A B}
    (ha : OnHardware D a (depth 1 (Fintype.card (J ⊕ grid B X)) (precision ε)) u p z) :
    Costed D (depth 1 (Fintype.card (J ⊕ grid B X)) (precision ε)) u p z ∧
      ∀ (b : Wire A T) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B T → O),
        z.Gives b f ((chosenRun u W.blank (a.load b) p).expected (f ∘ a.read))
          D.threshold (ε / 2) := by
  classical
  let r := depth 1 (Fintype.card (J ⊕ grid B X)) (precision ε)
  let P := Z.code.book
  let R := Z.code.reader
  obtain ⟨d', ha, b, rfl⟩ := ha
  obtain ⟨ho, _⟩ := prepare_cost P R r u p Z.code.schedule hn ht ha
  refine ⟨panel_cost g a P R u p W.blank Z.code.schedule hn ht ha D b, ?_⟩
  intro y O _ _ f
  have hc := hz.1 _ _ _ (chosenRun u W.blank (a.load y) p) hn ht r
  have hp := hz.1 _ _ _ p (List.nodup_append.mp hn).2.1 ht.2 r
  have hh := panel_report g a P R u p W.blank h.range (clocked_arity h.universal) hz.2
    ho ha D b y f hc hp
  refine hh.transfer (δ := 0) ?_ ?_
  · simp [statDist]
  rw [add_zero]
  exact amount_at_depth _ _ _ he

end Transit

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
