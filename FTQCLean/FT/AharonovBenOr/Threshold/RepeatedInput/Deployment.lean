/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.Signed
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.Stochastic
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.Ports
import FTQCLean.FT.AharonovBenOr.Threshold.Backend.Deployment

/-!
# One physical schedule on repeated qudit letters

The plan precedes the input. Both the joint stochastic and local
signed arguments use the same timed circuit. The hardware count
includes the conversion performed within the first transitions.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X Y Z : Ports}

namespace Entrance

section

variable {U : Alphabet X} {V : Alphabet T} {I : Type}
    {p : ℕ} {a : Adapter X (words E Q)} {g : Adapter Q (words F T)}

variable {u : Net U J A B} {z : Net G I C D}

theorem primed_bill (j : InputMap.Plan T (grid C F))
    (Y : JointBackend (InputMap.alphabet (g.gates G)) V m)
    (P : Y.compiler.Schedule ((g.expand z).primeInputs j) true)
    (hn : z.events.Nodup) (ht : z.Timed)
    (h : Resources (a.expand u) z w d s m t p ε) :
    P.rows.net.events.Nodup ∧ P.rows.net.Timed ∧
      Estimate u P.rows.net w d s m t p
        (Fintype.card E * Fintype.card F) Y.slots Y.ticks
        (Fintype.card E * (Fintype.card F * Y.width)) ε := by
  obtain ⟨hn', ht', he, hs, hv⟩ := Y.costs P (by rw [Net.prime_events, g.events]; exact hn)
    ((Net.prime_timed _ _).mpr ((g.timed z).mpr ht))
  refine ⟨hn', ht', change_bill h (grid_card _ _) (grid_card _ _)
    (congrArg List.length (a.events u)) (a.ticks u) (a.space u)
    (grid_card _ _).le (grid_card _ _).le ?_ ?_ ?_⟩
  · rw [Net.prime_events, g.events] at hv
    exact hv
  · rw [Net.prime_ticks, g.ticks] at he
    exact he.le
  rw [Net.prime_space, g.space, Nat.mul_assoc] at hs
  exact hs

end

variable {U : Alphabet T} {V : Alphabet T} {I : Type} [Fintype I] [DecidableEq I]
    {p : ℕ} {a : Adapter T (words E Q)} {g : Adapter Q (words F T)}

variable {P : Book G S m} {L R : Reader G S m} {c : Coding Q S} {Z : Companion G}
    [Nonempty S] [Nonempty E] [Nonempty A] [Nonempty B]

theorem Simulation.deploy_copies {u : Net U J A B} {v : Net G I (grid A E) (grid B E)}
    (h : Simulation P L R (a.expand u) v w d t p r q η ε)
    (l : P.LocalRule c.cut 1) (hc : c.Margin) (hl : L.Writes c 1) (hr : R.Correct c 1)
    (ha : P.Aligned Z) (hv : Completed Z (front v)) (he : 0 < ε)
    (Y : JointBackend (InputMap.alphabet (g.gates G)) V m)
    (P' : Y.compiler.Schedule
      ((g.expand (physical P L R r v)).primeInputs (selection S r A a g)) true) :
    JointCompiled u P'.rows
      (copies S E F r)
      (a.read ∘ R.ballot r (grid B E) ∘ g.read)
      w d (Fintype.card S) m (cycleTime L R t) (workspace L R p)
      (Fintype.card E * Fintype.card F) Y.slots Y.ticks
      (Fintype.card E * (Fintype.card F * Y.width)) Y.threshold ε := by
  obtain ⟨hn, ht, hs⟩ := primed_bill _ Y P' h.packed.once h.clock h.cost
  refine ⟨hn, ht, hs, ?_⟩
  intro x O _ _ f
  have hh := selected S r a g x
  have hg := h.joint_inputs l hc hl hr ha hv he Y _ _ P' (a.load x) (f ∘ a.read) hh
  have hx := h.local_inputs g l hc hl hr ha hv (a.load x) (f ∘ a.read) _ _ hh he
  rw [a.expected] at hg hx
  exact ⟨hg, Y.coherent P' hx⟩

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
