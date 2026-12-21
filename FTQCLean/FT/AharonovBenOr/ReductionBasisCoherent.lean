/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.ReductionBasisMasked

/-!
# The signed fault expansion for externally supplied words

The input to the diamond-norm estimate is a rank-one projector of
trace norm one. The conclusion concerns the executed channel. A
signed summand does not define a probability distribution.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open PhysicalClock

namespace Entrance

variable (P : Book G S m) (L R : Reader G S m) [Nonempty S] [Nonempty A] [Nonempty B]

open SignedClock
open scoped ComplexOrder

variable [DecidableEq J] [DecidableEq O] [Fintype O]

def measured (r : ℕ) (u : Net G J A B) (a : Wire A Q) (f : Wire B Q → O)
    (d : Hardware G (Occurrence P L R r u)) : O → ℝ :=
  (physical P L R r u).noisy d (density (repetition S r a)) (f ∘ R.ballot r B)

def Coherent (r : ℕ) (u : Net G J A B) (a : Wire A Q) (f : Wire B Q → O) (q ε : ℝ) : Prop :=
  ∀ η : ℝ, 0 ≤ η → η < q →
    ∀ d : Hardware G (Occurrence P L R r u), d.Close η →
    IsProbDist (measured P L R r u a f d) ∧
      statDist (measured P L R r u a f d) (expected u a f) ≤ ε

variable [Fintype J] {D : Companion G} {w p : ℕ}

theorem coherent_error (l : P.LocalRule c.cut k) (hc : c.Margin)
    (hl : L.Writes c k) (hr : R.Correct c k) (ha : P.Aligned D)
    (hk : 0 < k) (u : Net G J A B) (hu : Completed D (front u))
    (hn : (executed P L R r u).events.Nodup) (a : Wire A Q) (f : Wire B Q → O)
    (d : Hardware G (Occurrence P L R r u)) (hd : d.Close (limit m)) :
    statDist (measured P L R r u a f d) (expected u a f) ≤
      (1 / 2) * ((1 + rate m k (limit m) r) ^ Fintype.card ((J ⊕ A) ⊕ B) - 1) := by
  refine Net.noisy_error (locate P L R r u) (once P L R r u) hk (physical P L R r u)
    (physical_numbered P L R hn).once d hd (density (repetition S r a)) ?_ _ (expected u a f)
    (masked P L R l hc hl hr ha u hu a f d)
  rw [rectangularTraceNorm_eq_re_trace_of_posSemidef (density_psd _),
    density_trace, Complex.one_re]

theorem coherent_threshold (l : P.LocalRule c.cut k) (hc : c.Margin)
    (hl : L.Writes c k) (hr : R.Correct c k) (ha : P.Aligned D)
    (hs : P.Schedule w p) (hw : 1 ≤ w) (hp : 1 ≤ p) (hm : 1 ≤ m) (hk : 0 < k)
    (u : Net G J A B) (hu : Completed D (front u)) (hn : u.Numbered) (ht : u.Timed)
    (a : Wire A Q) (f : Wire B Q → O) {ε : ℝ} (hε : 0 < ε) :
    let r := SignedClock.depth k (volume u) ε
    Cost P L R w p k (min (ε / 2) (1 / 2)) r u ∧
      (physical P L R r u).Numbered ∧ (physical P L R r u).Timed ∧
      Coherent P L R r u a f (limit m) ε := by
  intro r
  have ho := cost P L R hs hw hp hm hk (min (ε / 2) (1 / 2)) u hn ht
  refine ⟨ho, physical_numbered P L R ho.once,
    (physical_resources P L R r u).2.2.2.mpr ho.timed, ?_⟩
  intro η _ hη d hd
  refine ⟨Net.noisy_dist _ _ (density_psd _) ?_ _, ?_⟩
  · rw [density_trace, Complex.one_re]
  refine (coherent_error P L R l hc hl hr ha hk u hu ho.once a f d (hd.mono hη.le)).trans ?_
  rw [← volume_eq u hn]
  exact (mul_le_mul_of_nonneg_left (rate_at_depth m _ hk hε) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
    (by linarith)

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
