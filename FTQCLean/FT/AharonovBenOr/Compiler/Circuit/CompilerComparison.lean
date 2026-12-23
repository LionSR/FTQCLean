/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.Circuit.CompilerResources
import FTQCLean.FT.AharonovBenOr.Network.Basis.Coherent

/-!
# Comparing noisy compiled outputs to the original source

The convergence budgets include all input labels and classical
postprocessing maps. The local and joint models have distinct rates.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

namespace Net

variable [Fintype O] [DecidableEq O]

/-- An arbitrary local CPTP replacement may depend on the occurrence.
The input is a specified computational basis vector. -/
def LocalOutput (z : Net G J A B) (x : Wire A Q) (f : Wire B Q → O)
    (p : O → ℝ) (q ε : ℝ) : Prop :=
  ∀ η : ℝ, 0 ≤ η → η < q → ∀ d : Hardware G J, d.Close η →
    IsProbDist (z.noisy d (Entrance.density x) f) ∧
      statDist (z.noisy d (Entrance.density x) f) p ≤ ε

theorem LocalOutput.transfer {z : Net G J A B} {x : Wire A Q}
    {f : Wire B Q → O} {p p' : O → ℝ}
    (h : z.LocalOutput x f p q ε) (hp : statDist p p' ≤ δ) (he : ε + δ ≤ μ) :
    z.LocalOutput x f p' q μ := by
  intro η hη hr d hd
  obtain ⟨ht, hs⟩ := h η hη hr d hd
  exact ⟨ht, (statDist_triangle _ p p').trans ((add_le_add hs hp).trans he)⟩

end Net

open PhysicalClock

namespace Entrance

variable (P : Book G S m) (L R : Reader G S m) [Nonempty S] [Nonempty A] [Nonempty B]
    {I : Type} [Fintype I] [DecidableEq I] [DecidableEq O] [Fintype O]

def JointOutput (r : ℕ) (v : Net G I A B)
    (ht : (executed P L R r v).Timed) (a : Wire A Q) (f : Wire B Q → O)
    (p : O → ℝ) (q ε : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (law : FaultRecordLaw (Occurrence P L R r v) Ω),
    (∀ i, law.rates i ≤ q) →
    ∀ d, IsProbDist (mixture P L R r v ht a f law d) ∧
      statDist (mixture P L R r v ht a f law d) p ≤ ε

variable {u : Net K J A B} {v : Net G I A B} {a : Wire A Q} {f : Wire B Q → O}

theorem joint_output (tr : Translation u v w d ε) (hp : 0 < ε) (he : ε ≤ μ)
    {ht : (executed P L R r v).Timed}
    (h : Accuracy P L R r v ht a f q (ε / 2 / 2)) :
    JointOutput P L R r v ht a f (expected u a f) q μ := by
  intro Ω _ law hq d
  obtain ⟨ht', hs⟩ := h Ω law hq d
  refine ⟨ht', (statDist_triangle _ (expected v a f) _).trans ?_⟩
  exact (add_le_add hs (source_error u v tr.close hp.le a f)).trans (by linarith)

theorem local_output (tr : Translation u v w d ε) (hp : 0 < ε) (he : ε ≤ μ)
    (h : Coherent P L R r v a f q (ε / 2)) :
    (physical P L R r v).LocalOutput (repetition S r a) (f ∘ R.ballot r B)
      (expected u a f) q μ := by
  exact Net.LocalOutput.transfer (p := expected v a f) h (source_error u v tr.close hp.le a f)
    (by linarith)

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
