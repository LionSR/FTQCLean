/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Exposure.Native

/-!
# Universal source synthesis before the charged physical schedule
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open PhysicalClock Entrance Target

variable {W : SetUp Q}

/-- The local hardware alphabet is fixed. Each bounded source gate is
approximated by the actual finite universal-library construction. -/
theorem Definition20.theorem14_spread
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q)
    (D : Control (alphabet W).clocked) (hd : D.Acts h.code W.blank) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ b : ℕ, ∃ (C : Budget) (E : Polylog),
    ∀ (K : Alphabet Q), K.Bounded b →
    ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B]
      (u : Net K J A B), u.Timed → ∀ ε : ℝ, 0 < ε →
    ∃ z : LoadedRun W S A B,
      z.rows.net.events.Nodup ∧ z.rows.net.Timed ∧ C.Holds u z.rows.net u.space ε ∧
      (Fintype.card (region S z.level A) : ℝ) ≤ Fintype.card A * E.cost u.events.length ε ∧
      (Fintype.card (region S z.level B) : ℝ) ≤ Fintype.card B * E.cost u.events.length ε ∧
      ∀ (x : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
        (∀ (Ω : Type) [Fintype Ω] (law : FaultRecordLaw z.rows.net.Live Ω),
          (∀ i, law.rates i ≤ μ) → ∀ d : ∀ F, Ω → z.rows.Fault F,
          let out := z.rows.law (repetition S z.level x) (f ∘ z.vote) law d
          IsProbDist out ∧ variation out (expected u x f) ≤ ε) ∧
        (∀ η : ℝ, 0 ≤ η → η < μ →
          ∀ d : PostGate (alphabet W).clocked z.names, d.Within η →
          let out := z.rows.net.noisy d.after (density (repetition S z.level x)) (f ∘ z.vote)
          IsProbDist out ∧ variation out (expected u x f) ≤ ε) := by
  let _ := h.sites
  obtain ⟨Y, μ, hp, _, hy⟩ := h.paired_compiler hf hq D hd
  refine ⟨μ, hp, ?_⟩
  intro b
  obtain ⟨w, d, _, all⟩ := (clocked_complete h.universal).libraries b
  let C := (Y.budget w d).increase
  let E := (InputCompiler.copies W S w d).increase
  refine ⟨C, E, ?_⟩
  intro K hK J A B _ _ u ht ε hε
  obtain ⟨I, y, he⟩ := translate (all K hK) u ht (by positivity : 0 < min (ε / 2) 1)
  have he' : 0 < ε / 2 := by positivity
  let z := Y.issue Nat.one_pos y he.numbered he.timed (ε / 2)
  have hs : z.Simulates u C E μ ε :=
    ⟨(Y.issue_costed Nat.one_pos y he.numbered he.timed he' (price_translation he)).half hε,
      (hy I A B y he.numbered he.timed _ he').transfer he hε⟩
  refine ⟨z, hs.once, hs.timed, hs.cost, hs.registers A, hs.registers B, ?_⟩
  intro x O _ _ f
  obtain ⟨hr, hl⟩ := hs.output x O f
  exact ⟨fun _ _ law => hr.recorded law, fun _ => hl.physical⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
