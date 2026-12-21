/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.ReductionReleaseMasked

/-!
# A signed threshold including the noisy decoding circuit

The signed expansion uses the whole released network. The positive
probability assertion concerns the executed CPTP circuit, never an
individual signed term.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open PhysicalClock

namespace Release

variable (P : Book G S m) (R : Reader G S m) [Nonempty S] [Nonempty B]

open SignedClock
open scoped ComplexOrder

variable [DecidableEq J] [DecidableEq O] [Fintype O]

def measured (r : ℕ) (u : Net G J start B) (f : Wire B Q → O)
    (d : Hardware G (Occurrence P R r u)) : O → ℝ :=
  (physical P R r u).noisy d 1 (f ∘ R.ballot r B)

def Coherent (r : ℕ) (u : Net G J start B) (f : Wire B Q → O) (q ε : ℝ) : Prop :=
  ∀ η : ℝ, 0 ≤ η → η < q →
    ∀ d : Hardware G (Occurrence P R r u), d.Close η →
    IsProbDist (measured P R r u f d) ∧
      statDist (measured P R r u f d) (u.expected f) ≤ ε

variable [Fintype J] {D : Companion G} {w p : ℕ}

theorem coherent_error (l : P.LocalRule c.cut k) (hc : c.Margin) (hr : R.Correct c k)
    (hk : 0 < k) (u : Net G J start B) (hu : Completed D (front u))
    (hn : (executed P R r u).events.Nodup) (f : Wire B Q → O)
    (d : Hardware G (Occurrence P R r u)) (hd : d.Close (limit m)) :
    statDist (measured P R r u f d) (u.expected f) ≤
      (1 / 2) * ((1 + rate m k (limit m) r) ^ Fintype.card (J ⊕ B) - 1) := by
  refine Net.noisy_error (locate P R r u) (once P R r u) hk (physical P R r u)
    (physical_numbered P R hn).once d hd 1 ?_ _ (u.expected f) (masked P R l hc hr u hu f d)
  rw [rectangularTraceNorm_eq_re_trace_of_posSemidef Matrix.PosSemidef.one,
    region_identity, Complex.one_re]

theorem coherent_threshold (l : P.LocalRule c.cut k) (hc : c.Margin) (hr : R.Correct c k)
    (hs : P.Schedule w p) (hw : 1 ≤ w) (hp : 1 ≤ p) (hm : 1 ≤ m) (hk : 0 < k)
    (u : Net G J start B) (hu : Completed D (front u)) (hn : u.Numbered) (ht : u.Timed)
    (f : Wire B Q → O) {ε : ℝ} (hε : 0 < ε) :
    let r := SignedClock.depth k (volume u) ε
    Cost P R w p k (min (ε / 2) (1 / 2)) r u ∧
      (physical P R r u).Numbered ∧ (physical P R r u).Timed ∧
      Coherent P R r u f (limit m) ε := by
  intro r
  have ho := cost P R hs hw hp hm hk (min (ε / 2) (1 / 2)) u hn ht
  refine ⟨ho, physical_numbered P R ho.once, (physical_resources P R r u).2.2.2.mpr ho.timed, ?_⟩
  intro η _ hη d hd
  refine ⟨Net.noisy_dist _ _ Matrix.PosSemidef.one ?_ _, ?_⟩
  · rw [region_identity, Complex.one_re]
  refine (coherent_error P R l hc hr hk u hu ho.once f d (hd.mono hη.le)).trans ?_
  rw [← volume_eq u hn]
  exact (mul_le_mul_of_nonneg_left (rate_at_depth m _ hk hε) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
    (by linarith)

end Release

end

end FTQCLean.AharonovBenOr.LevelReduction
