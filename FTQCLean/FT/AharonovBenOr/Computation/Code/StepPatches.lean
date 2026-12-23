/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.StepChannel
import FTQCLean.FT.AharonovBenOr.Computation.Code.ReferenceRecovery

/-!
# Correctable erasures through the actual one-pass circuit
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

theorem patches_of_channels {E : Act Q A X} {V : Act Q B X} {s : Finset A}
    {N : Device Q A B}
    (h : ∀ a : BadPart Q s, (N.comp ((overwrite s a).comp (KrausFamily.single E))).map =
      (KrausFamily.single V).map) :
    CorrectsOn (siteSplit Q s) E V N := by
  intro a b i
  let Y := Submodule.span ℂ ({V} : Set (Act Q B X))
  have hv : V ∈ Y := Submodule.subset_span (Set.mem_singleton _)
  have hy := channel_span (h a) (fun _ => hv) (i, (b, ()), ())
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hy
  refine ⟨t, ?_⟩
  rw [← overwrite_action]
  exact ht.symm

variable {W : Target.SetUp Q}

namespace Definition20

variable (h : Definition20 G W S q ℓ)

theorem step_patches (g : W.letters) {s : Finset (grid W.arity S)}
    (hs : Limited (blocksOf W.arity S) k s) :
    let z := h.stepRows g
    ∀ (F : Finset z.net.Live), (k + F.card) * ℓ ≤ q →
    ∀ d : z.Fault F, CorrectsOn (siteSplit Q s) (h.code.columns W.arity) g.val.val
      ((compareBlocks h.code h.recovery W.arity).comp (z.operate (z.flags F) d)) := by
  let _ := h.universal.alphabet_size
  intro z F hn d
  refine patches_of_channels fun a => ?_
  have hd := (overwrite_tp s a).comp (h.code.columns_tp W.arity)
  have hin := overwrite_deviation hs a (h.code.columns W.arity)
  refine Eq.trans ?_ (h.one_pass_channel g hd hin F hn d)
  apply LinearMap.ext
  intro M
  simp only [z, KrausFamily.map_comp]

theorem clean_patches (g : W.letters) {s : Finset (grid W.arity S)}
    (hs : Limited (blocksOf W.arity S) k s) (hk : k ≤ q) :
    CorrectsOn (siteSplit Q s) (h.code.columns W.arity)
      (h.code.columns W.arity * g.val.val) (h.step g).ideal := by
  let _ := h.universal.alphabet_size
  refine patches_of_channels fun a => ?_
  have hd := (overwrite_tp s a).comp (h.code.columns_tp W.arity)
  have hin := overwrite_deviation hs a (h.code.columns W.arity)
  exact h.step_channel g hk hd (h.probe_blocks hin)

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
