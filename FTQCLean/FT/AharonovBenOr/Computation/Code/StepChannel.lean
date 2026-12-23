/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.StepOutput

/-!
# Exact logical output of the original one-pass circuit under the insertion bound
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable {W : Target.SetUp Q}

namespace Definition20

variable (h : Definition20 G W S q ℓ)

theorem step_output (g : W.letters) {Y : Space Q W.arity W.arity} (hg : g.val.val ∈ Y)
    {D : Device Q W.arity (grid W.arity S)} (hd : D.IsTP)
    (hin : Deviation (blocksOf W.arity S) (fun _ => k)
      (probe D) (probe (KrausFamily.single (h.code.columns W.arity)))) :
    let z := h.stepRows g
    ∀ (F : Finset z.net.Live), (k + F.card) * ℓ ≤ q →
    ∀ (d : z.Fault F) (i : ((z.operate (z.flags F) d).comp D).Index),
      groupOutputs (((z.operate (z.flags F) d).comp D).op i) ∈
        (cut h.code (F.card * ℓ)).sent Y := by
  let _ := h.universal.alphabet_size
  rcases Nat.eq_or_lt_of_le h.positive with e | hl
  · subst ℓ
    intro z F hn d i
    have hk : k + F.card ≤ q := by omega
    have hc : F.card * Nat.succ 0 = F.card := by omega
    rw [hc]
    exact h.single_gate g hg hk (operated_branch (h.step g) (h.step_timed g) F d i.1)
      (h.probe_blocks hin i.2)
  intro z F hn d i
  exact grouped_neighborhood h.code hg (probe_support (h.larger_spread g hl hd hin F hn d) i)

theorem one_pass_channel (g : W.letters)
    {D : Device Q W.arity (grid W.arity S)} (hd : D.IsTP)
    (hin : Deviation (blocksOf W.arity S) (fun _ => k)
      (probe D) (probe (KrausFamily.single (h.code.columns W.arity)))) :
    let z := h.stepRows g
    ∀ (F : Finset z.net.Live), (k + F.card) * ℓ ≤ q →
    ∀ d : z.Fault F, let K := z.operate (z.flags F) d
    ((compareBlocks h.code h.recovery W.arity).comp (K.comp D)).map =
      (KrausFamily.single g.val.val).map := by
  let _ := h.universal.alphabet_size
  intro z F hn d K
  have ht : (KrausFamily.single g.val.val).IsTP :=
    Target.Instruction.tp (T := W) (.apply g)
  refine line_agreement (fun _ => W.blank)
    ((h.range.compare_tp _).comp ((z.operate_tp _ d).comp hd)) ht g.val.val
    (fun i => ?_) (fun _ => ⟨1, (one_smul _ _).symm⟩)
  let Y := Submodule.span ℂ ({g.val.val} : Set (Act Q W.arity W.arity))
  have hg : g.val.val ∈ Y := Submodule.subset_span (Set.mem_singleton _)
  have hb : F.card * ℓ ≤ q := (Nat.mul_le_mul_right ℓ (Nat.le_add_left _ _)).trans hn
  have he := h.corrects.remove_output hb (h.step_output g hg hd hin F hn d i.2) i.1
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp he
  exact ⟨a, ha.symm⟩

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
