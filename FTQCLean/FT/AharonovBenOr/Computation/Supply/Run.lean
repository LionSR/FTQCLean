/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Supply.Joint
import FTQCLean.FT.AharonovBenOr.Computation.Supply.Local
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.Deployment

/-!
# One complete timed schedule for the two physical noise experiments
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q radius : ℕ}

open scoped ComplexOrder

open PhysicalClock Entrance

variable {E : Ports} {V : Alphabet T} {p : ℕ} {ε : ℝ}
    {P : Book G S m} {L R : Reader G S m} {c : Code Q S} {Z : Companion G}
    {ρ : Script H S S} [Nonempty Q] [Nonempty S] [Nonempty A] [Nonempty B]
    [Fintype I] [DecidableEq I]
    {U : Alphabet T} {a : Adapter T (words E Q)} {g : Adapter Q (words F T)} [Nonempty E]

theorem SupplyPlan.deploy_copies {u : Net U J A B} {v : Net G I (grid A E) (grid B E)}
    (h : SupplyPlan P L R (a.expand u) v w d t p n r ε)
    (hc : Corrects c q ρ) (hr : RecoveryRange c ρ) (hb : radius + 1 ≤ q)
    (l : P.LocalRule (cut c radius) 1) (hl : Loads L c 1 radius) (hd : Consistent R c 1 radius)
    (ha : P.Aligned Z) (hv : Completed Z (front v)) (he : 0 < ε)
    (Y : JointBackend (InputMap.alphabet (g.gates G)) V m)
    (P' : Y.compiler.Schedule
      ((g.expand (physical P L R r v)).primeInputs (selection S r A a g)) true) :
    JointCompiled u P'.rows
      (copies S E F r)
      (a.read ∘ R.ballot r (grid B E) ∘ g.read)
      n d (Fintype.card S) m (cycleTime L R t) (workspace L R p)
      (Fintype.card E * Fintype.card F) Y.slots Y.ticks
      (Fintype.card E * (Fintype.card F * Y.width)) Y.threshold ε := by
  obtain ⟨hn, ht, hs⟩ := primed_bill _ Y P' h.packed.once h.clock h.cost
  refine ⟨hn, ht, hs, ?_⟩
  intro x O _ _ f
  have hh := Entrance.selected S r a g x
  have hg := h.joint_inputs hc hr hb l hl hd ha hv he Y _ _ P' (a.load x) (f ∘ a.read) hh
  have hx := h.local_inputs g hc hr hb l hl hd ha hv (a.load x) (f ∘ a.read) _ _ hh he
  rw [a.expected] at hg hx
  exact ⟨hg, Y.coherent P' hx⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
