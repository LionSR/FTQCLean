/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Interface.Resources

/-!
# Compose logical synthesis, the recursive book and actual replacement slots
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

open Entrance

variable {P : Book G S m} {c : Coding Q S} {D : Companion G}
    {ε : ℝ} {a p : ℕ} {u : Net K J A B} {Z : Alphabet T}

theorem synthesize_backend [Nonempty S] (h : P.LocalRule c.cut 1)
    (hp : P.Aligned D) (hs : P.Schedule a p) (hw : 1 ≤ a) (hb : 1 ≤ p) (hm : 1 ≤ m)
    (complete : ∀ (I : Type) (X Y : Ports) (z : Net G I X Y), Completed D z)
    (g : Adapter Q (words X T))
    (Y : JointBackend (g.gates G) Z (accuracyIndex m 1))
    (hl : Script.Library K G w d) (ht : u.Timed) (hε : 0 < ε) :
    ∃ (r : ℕ) (I : Ports) (z : Rows Z I
        (grid (region S r A) X) (grid (region S r B) X)),
      (expandBill (charges w d p a m 1 1 1).increase
        (Fintype.card X * Y.width) Y.ticks Y.slots).Holds u z.net u.space ε ∧
      (∀ U : Ports, (Fintype.card (region S r U) : ℝ) ≤
        Fintype.card U * (charge w d (Fintype.card S) 1).increase.cost u.events.length ε) ∧
      Implemented ((injectDigits g _).comp (c.load r A))
        ((c.unpack r B).comp (readDigits g _)) z u Y.threshold ε := by
  classical
  obtain ⟨I, y, he⟩ := Entrance.translate hl u ht (by positivity : 0 < min (ε / 2) 1)
  have he' : 0 < ε / 2 := by positivity
  let r := PhysicalClock.depth 1 y.events.length (precision (ε / 2))
  have ho := hs.overhead hw hb hm Nat.one_pos (precision (ε / 2)) y he.numbered he.timed
  obtain ⟨L, z, _, hv, htt, hz, hh⟩ := deploy_open (r := r) h hp (complete I A B y)
    ho.timed ho.once g Y
  have hc := (source_bill he he' hw hb hm ho).half hε
  refine ⟨r, L, z, target_bill hc hε hv htt hz, fun U => open_registers he hε S U,
    hh.move he.close ?_⟩
  rw [← he.numbered.count]
  linarith [min_le_left (ε / 2) (1 : ℝ), amount_at_depth m 1 y.events.length he']

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
