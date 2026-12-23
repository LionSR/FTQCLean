/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.CleanParallel

/-!
# The single recovery and gate of the published rectangle
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

theorem Code.columns_tp (c : Code Q S) (A : Ports) :
    (KrausFamily.single (c.columns A)).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, c.columns_gram]

variable {W : Target.SetUp Q}

namespace Definition20

variable (h : Definition20 G W S q ℓ)

def step (g : W.letters) :=
  rectangle h.recovery (h.procedure g) h.universal.fan_in

theorem step_timed (g : W.letters) : (h.step g).Timed := by
  let _ := h.universal.fan_in
  exact ⟨parallel_timed h.repairTime W.arity, h.timed g⟩

def stepRows (g : W.letters) := schedule (h.step g) (h.step_timed g)

theorem step_channel (g : W.letters) (hk : k ≤ q)
    {D : Device Q W.arity (grid W.arity S)} (hd : D.IsTP)
    (hs : ∀ i, groupOutputs (D.op i) ∈ correlated h.code k W.arity) :
    ((h.step g).ideal.comp D).map =
      (KrausFamily.single (h.code.columns W.arity * g.val.val)).map := by
  let _ := h.universal.fan_in
  let _ := h.universal.alphabet_size
  let E := KrausFamily.single (h.code.columns W.arity)
  let K := (parallelRecovery h.recovery W.arity).ideal
  have he : (K.comp D).map = E.map := h.corrects.parallel_channel hk hd hs
  apply LinearMap.ext
  intro M
  change (((h.procedure g).ideal.comp K).comp D).map M = _
  rw [KrausFamily.map_comp, KrausFamily.map_comp, ← KrausFamily.map_comp K D,
    he, ← KrausFamily.map_comp]
  exact LinearMap.congr_fun (h.realizes g).channel M

theorem step_encoded (g : W.letters) :
    ((h.step g).ideal.comp (KrausFamily.single (h.code.columns W.arity))).map =
      (KrausFamily.single (h.code.columns W.arity * g.val.val)).map :=
  h.step_channel g (Nat.zero_le _) (h.code.columns_tp _)
    (fun _ => columns_correlated _ _ _)

theorem probe_blocks [Nonempty Q] {D : Device Q W.arity (grid W.arity S)}
    (hin : Deviation (blocksOf W.arity S) (fun _ => k)
      (probe D) (probe (KrausFamily.single (h.code.columns W.arity)))) :
    ∀ i, groupOutputs (D.op i) ∈ correlated h.code k W.arity :=
  fun i => group_correlated h.code (probe_support hin i)

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
