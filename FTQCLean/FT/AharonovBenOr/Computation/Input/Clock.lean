/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Input.Random
import FTQCLean.FT.AharonovBenOr.Computation.Input.Signed
import FTQCLean.FT.AharonovBenOr.Computation.Run.TimedLocal

/-!
# Local hardware noise in the same row representation as the stochastic law
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q radius : ℕ}

open scoped ComplexOrder

open PhysicalClock Entrance

variable {P : Book G S m} {c : Code Q S} {v : Script H S S} {L R : Reader G S m}
    {D : Companion G} [Nonempty Q] [Nonempty S] [Nonempty A] [Nonempty B]
    [DecidableEq J] [Fintype O] [DecidableEq O]

open SignedClock

omit [Nonempty Q] in
theorem input_on_rows {u : Net G J A B} (ht : (executed P L R r u).Timed)
    (x : Wire A Q) {f : Wire B Q → O} {η ε : ℝ}
    (h : Coherent P L R r u x f η ε) :
    (fullTimeline P L R r u ht).net.LocalOutput (repetition S r x)
      (f ∘ R.ballot r B) (expected u x f) η ε := by
  intro μ hμ hm d hd
  let a := address m r ((J ⊕ A) ⊕ B)
  let j : Occurrence P L R r u → sites m r ((J ⊕ A) ⊕ B) := a.symm ∘ Subtype.val
  have ha := h μ hμ hm (d.via j) (hd.via j)
  have he : measured P L R r u x f (d.via j) =
      (fullTimeline P L R r u ht).net.noisy d (density (repetition S r x)) (f ∘ R.ballot r B) := by
    rw [measured, Net.noisy, Net.noisy, (fullTimeline_spec P L R r u ht).run d]
    exact congrArg (fun K => SupportedChannel.born (f ∘ R.ballot r B)
      (KrausFamily.map K (density (repetition S r x))))
      (packed_hardware (executed P L R r u) a d)
  rwa [he] at ha

variable [Fintype J]

theorem Corrects.input_coherent
    (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hb : radius + 1 ≤ q) (hp : P.LocalRule (cut c radius) k) (hl : Loads L c k radius)
    (hv : Consistent R c k radius) (ha : P.Aligned D)
    (hs : P.Schedule w d) (hw : 1 ≤ w) (hw' : 1 ≤ d) (hm : 1 ≤ m) (hk : 0 < k)
    (u : Net G J A B) (hu : Completed D (front u)) (hn : u.Numbered) (ht : u.Timed)
    (a : Wire A Q) (f : Wire B Q → O) {ε : ℝ} (hε : 0 < ε) :
    let r := SignedClock.depth k (volume u) ε
    Cost P L R w d k (min (ε / 2) (1 / 2)) r u ∧
      (physical P L R r u).Numbered ∧ (physical P L R r u).Timed ∧
      Coherent P L R r u a f (limit m) ε := by
  intro r
  have ho := cost P L R hs hw hw' hm hk (min (ε / 2) (1 / 2)) u hn ht
  refine ⟨ho, physical_numbered P L R ho.once,
    (physical_resources P L R r u).2.2.2.mpr ho.timed, ?_⟩
  intro η _ hη d hd
  refine ⟨Net.noisy_dist _ _ (density_psd _) ?_ _, ?_⟩
  · rw [density_trace, Complex.one_re]
  refine (hc.input_error hr hb hp hl hv ha hk u hu ho.once a f d (hd.mono hη.le)).trans ?_
  rw [← volume_eq u hn]
  exact (mul_le_mul_of_nonneg_left (rate_at_depth m _ hk hε) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
    (by linarith)

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
