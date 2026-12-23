/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.StateMeasurement
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.NoisyBlank

/-!
# The hypotheses and the limits of the Definition 20 rectangle lemmas
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable {W : Target.SetUp Q}

-- Two disjoint sets of q sites cannot each suffice to erase their complements.
example (h : Definition20 G W S q ℓ) (he : Fintype.card S ≤ 2 * q) : False :=
  (Nat.not_lt_of_le he) h.margin

example : 2 * 1 * 2 ≤ (4 : ℕ) ∧ ¬ insertion 4 2 1 := larger_budget_gap

example (hq : 2 * k ≤ q) : insertion q 1 k := unit_budget hq

variable (h : Definition20 G W S q 1)

-- The printed schedule and the guarded one have distinct costs.
example (g : W.letters) (hk : 0 < k) :
    (h.step g).ticks ≠ (h.guarded k g).ticks := (h.passes_cost g hk).ne

-- One pass with the literal incoming floor(q/2), and any reference.
example (g : W.letters) (hq : 2 * k ≤ q)
    {ρ : Act Q (side W.arity R) (side W.arity R)}
    {σ : Act Q (side (grid W.arity S) R) (side (grid W.arity S) R)}
    (hp : ρ.PosSemidef) (hs : σ.PosSemidef)
    (hin : Deviation (blocksOf W.arity S) (fun _ => q / 2) σ
      (withReference (KrausFamily.single (h.code.columns W.arity)) ρ)) :
    let z := h.stepRows g
    ∀ F : Finset z.net.Live, F.card ≤ k →
    ∀ d : z.Fault F, withReference ((compareBlocks h.code h.recovery W.arity).comp
      (z.operate (z.flags F) d)) σ = withReference (KrausFamily.single g.val.val) ρ := by
  intro z F hn d
  exact h.one_pass_state g hp hs hin F (by omega) d

-- Guarded reduction as a matrix identity without an input promise.
example (g : W.letters) (hq : 2 * k ≤ q)
    {Y : Space Q W.arity W.arity} (hg : g.val.val ∈ Y) :
    let z := h.gateRows k g
    ∀ F : Finset z.net.Live, F.card ≤ k →
    ∀ (d : z.Fault F) (i : (z.operate (z.flags F) d).Index),
      blocks ((z.operate (z.flags F) d).op i) ∈
        (cut h.code k).through (Clean W.arity) (Clean W.arity) Y :=
  h.physical_gate g le_rfl hq hg

open SupportedChannel

-- Adversarial report positions can depend on the whole word.
example {ρ : Act Q (side one R) (side one R)}
    {σ : Act Q (side S R) (side S R)} (hp : ρ.PosSemidef) (hs : σ.PosSemidef)
    (hin : Deviation (oneBlock S) (fun _ => k) σ
      (withReference (KrausFamily.single h.code.embed) ρ)) :
    let z := h.finishRows
    ∀ (F : Finset z.net.Live), k + F.card ≤ q →
    ∀ (d : z.Fault F) (report : Wire S Q → Wire S Q),
    (∀ x, ∃ t : Finset S, F.card + t.card ≤ q ∧ ∀ i ∉ t, x i = report x i) →
    cq (Reader.voteRow S W.blank ∘ report)
      (view (withReference (z.operate (z.flags F) d) σ)) = cq (oneBasis Q) (view ρ) :=
  h.state_readout hp hs hin

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
