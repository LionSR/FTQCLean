/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Backend.DigitAccuracy

/-!
# One deployment for both noise guarantees

The clock and all locations precede the input, readout and hardware
faults. The recorded joint law and location-specific diamond channels
are separate alternatives with a common strictly positive threshold.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X Y Z : Ports}

namespace Entrance

structure JointCompiled {T : Ports} {V : Alphabet T} {I : Type} [DecidableEq I]
    (u : Net K J A B) (z : Rows V I C D)
    (load : Wire A Q → Wire C T) (read : Wire D T → Wire B Q)
    (w d s m t p a k r b : ℕ) (q ε : ℝ) : Prop where
  once : z.net.events.Nodup
  timed : z.net.Timed
  cost : Estimate u z.net w d s m t p a k r b (min ε 1)
  robust : ∀ (x : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
    z.Accurate (load x) (f ∘ read) (expected u x f) q ε ∧
    z.net.LocalOutput (load x) (f ∘ read) (expected u x f) q ε

section

variable {U : Alphabet X} {V : Alphabet T} {I : Type}
    {p : ℕ} {a : Adapter X (words E Q)} {g : Adapter Q (words F T)}

variable {u : Net U J A B} {z : Net G I C D}

theorem joint_bill (Y : JointBackend (g.gates G) V m)
    (P : Y.compiler.Schedule (g.expand z) true)
    (hn : z.events.Nodup) (ht : z.Timed)
    (h : Resources (a.expand u) z w d s m t p ε) :
    P.rows.net.events.Nodup ∧ P.rows.net.Timed ∧
      Estimate u P.rows.net w d s m t p
        (Fintype.card E * Fintype.card F) Y.slots Y.ticks
        (Fintype.card E * (Fintype.card F * Y.width)) ε := by
  obtain ⟨hn', ht', he, hs, hv⟩ := Y.costs P (by rw [g.events]; exact hn)
    ((g.timed z).mpr ht)
  refine ⟨hn', ht', change_bill h (grid_card _ _) (grid_card _ _)
    (congrArg List.length (a.events u)) (a.ticks u) (a.space u)
    (grid_card _ _).le (grid_card _ _).le ?_ ?_ ?_⟩
  · rw [g.events] at hv
    exact hv
  · rw [g.ticks] at he
    exact he.le
  rw [g.space, Nat.mul_assoc] at hs
  exact hs

end

variable {U : Alphabet X} {V : Alphabet T} {I : Type} [Fintype I] [DecidableEq I]
    {p : ℕ} {a : Adapter X (words E Q)} {g : Adapter Q (words F T)}

variable {P : Book G S m} {L R : Reader G S m} {c : Coding Q S} {Z : Companion G}
    [Nonempty S] [Nonempty E] [Nonempty A] [Nonempty B]

theorem Simulation.deploy_both {u : Net U J A B} {v : Net G I (grid A E) (grid B E)}
    (h : Simulation P L R (a.expand u) v w d t p r q η ε)
    (l : P.LocalRule c.cut 1) (hc : c.Margin) (hl : L.Writes c 1) (hr : R.Correct c 1)
    (ha : P.Aligned Z) (hv : Completed Z (front v)) (he : 0 < ε)
    (Y : JointBackend (g.gates G) V m)
    (P' : Y.compiler.Schedule (g.expand (physical P L R r v)) true) :
    JointCompiled u P'.rows
      (g.load ∘ repetition S r ∘ a.load)
      (a.read ∘ R.ballot r (grid B E) ∘ g.read)
      w d (Fintype.card S) m (cycleTime L R t) (workspace L R p)
      (Fintype.card E * Fintype.card F) Y.slots Y.ticks
      (Fintype.card E * (Fintype.card F * Y.width)) Y.threshold ε := by
  obtain ⟨hn, ht, hs⟩ := joint_bill Y P' h.packed.once h.clock h.cost
  refine ⟨hn, ht, hs, ?_⟩
  intro x O _ _ f
  have hg := h.joint_digits l hc hl hr ha hv he Y P' (a.load x) (f ∘ a.read)
  have hx := h.guarded g l hc hl hr ha hv (a.load x) (f ∘ a.read) he
  rw [a.expected] at hg hx
  exact ⟨hg, Y.coherent P' (Net.LocalOutput.unroll (L := G.guard g) hx)⟩

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
