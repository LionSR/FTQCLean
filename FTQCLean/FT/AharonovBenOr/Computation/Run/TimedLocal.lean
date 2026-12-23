/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Response.SignedThreshold
import FTQCLean.FT.AharonovBenOr.Computation.Run.TimedLaw
import FTQCLean.FT.AharonovBenOr.Threshold.Backend.ClockCoherence
import FTQCLean.FT.AharonovBenOr.Network.Induction.Install

/-!
# The same timed circuit supports the local diamond-norm experiment
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

theorem packed_hardware [DecidableEq I] (u : Net G J A B) (a : J ≃ I) (d : Hardware G J) :
    let j : (u.index a).Live → J := a.symm ∘ Subtype.val
    ((u.index a).packed.run (fun _ => true) (d.via j)) = u.run (fun _ => true) d := by
  intro j
  rw [Net.packed_run, Net.run_index _ _ _ (fun _ => true) _ (fun _ _ => rfl)]
  apply Net.run_congr
  intro i hi g
  have h : a i ∈ (u.index a).events := by
    rw [Net.events_index]
    exact List.mem_map.mpr ⟨i, hi, rfl⟩
  change d.replace (a.symm ((u.index a).enumerate (a i)).val) g = d.replace i g
  rw [Net.enumerate_val h, Equiv.symm_apply_apply]

open Release

variable {P : Book G S m} {R : Reader G S m} [Nonempty B] [Nonempty S]
    [Fintype O] [DecidableEq O] [DecidableEq J]

theorem coherent_on_rows {u : Net G J start B} (ht : (executed P R r u).Timed)
    (x : Wire (region S r start) Q) {f : Wire B Q → O} {η ε : ℝ}
    (h : Coherent P R r u f η ε) :
    (fullTimeline P R r u ht).net.LocalOutput x (f ∘ R.ballot r B) (u.expected f) η ε := by
  intro μ hμ hm d hd
  let a := address m r (J ⊕ B)
  let j : Occurrence P R r u → sites m r (J ⊕ B) := a.symm ∘ Subtype.val
  have ha := h μ hμ hm (d.via j) (hd.via j)
  have he : measured P R r u f (d.via j) =
      (fullTimeline P R r u ht).net.noisy d (Entrance.density x) (f ∘ R.ballot r B) := by
    rw [measured, Net.noisy, Net.noisy, empty_density, (fullTimeline_spec P R r u ht).run d]
    exact congrArg (fun K => SupportedChannel.born (f ∘ R.ballot r B) (KrausFamily.map K 1))
      (packed_hardware (executed P R r u) a d)
  rwa [he] at ha

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
