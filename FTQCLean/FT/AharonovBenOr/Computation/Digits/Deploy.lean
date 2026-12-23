/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Digits.Price

/-!
# One timed execution for the source word and both hardware noise models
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

open Entrance

variable {E : Ports} {V : Alphabet T} {p l : ℕ} {ε : ℝ} {ρ : Script H S S}
    [Nonempty Q] [Nonempty S] [Nonempty A] [Nonempty B]
    [Fintype I] [DecidableEq I]
    {U : Alphabet T} {a : Adapter T (words E Q)} {g : Adapter Q (words F T)} [Nonempty E]

theorem compiled_copies {u : Net U J A B} {v : Net G I (grid A E) (grid B E)}
    (h : SupplyPlan P L R (a.expand u) v w d t p n r ε) (hr : RecoveryRange c ρ)
    {t₁ : Chain m l r (gates (initial I (grid A E) (grid B E)))}
    {t₂ : Chain m l r (gates (final I (grid A E) (grid B E)))}
    (h₁ : Retains c ρ P L (front v) (initial I (grid A E) (grid B E)) t₁)
    (h₂ : Observed c ρ P R (front v) (Terminal.root _ (final I (grid A E) (grid B E))) t₂)
    (he : 0 < ε)
    (Y : JointBackend (InputMap.alphabet (g.gates G)) V (accuracyIndex m l))
    (P' : Y.compiler.Schedule
      ((g.expand (physical P L R r v)).primeInputs (selection S r A a g)) true) :
    JointCompiled u P'.rows
      (copies S E F r)
      (a.read ∘ R.ballot r (grid B E) ∘ g.read)
      n d (Fintype.card S) m (cycleTime L R t) (workspace L R p)
      (Fintype.card E * Fintype.card F) Y.slots Y.ticks
      (Fintype.card E * (Fintype.card F * Y.width)) Y.threshold ε := by
  obtain ⟨hn, ht, hs⟩ := charged_bill _ Y P' h.packed.once h.clock h.cost
  refine ⟨hn, ht, hs, ?_⟩
  intro x O _ _ f
  have hh := Entrance.selected S r a g x
  have hg := compiled_joint h hr h₁ h₂ he Y _ _ P' (a.load x) (f ∘ a.read) hh
  have hx := compiled_local g h hr h₁ h₂ (a.load x) (f ∘ a.read) _ _ hh he
  rw [a.expected] at hg hx
  exact ⟨hg, Y.coherent P' hx⟩

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
