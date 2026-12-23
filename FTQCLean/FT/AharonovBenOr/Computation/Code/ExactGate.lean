/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.CorrelatedInput

/-!
# Exact logical action of the scheduled noisy gate on a reference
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

variable (h : Definition20 G W S q 1)

theorem gate_channel (g : W.letters) (hr : k ≤ r) (hq : 2 * k ≤ q)
    {D : Device Q W.arity (grid W.arity S)} (hd : D.IsTP)
    (hs : ∀ i, groupOutputs (D.op i) ∈ correlated h.code k W.arity) :
    let z := h.gateRows r g
    ∀ (F : Finset z.net.Live), F.card ≤ k →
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
  have he := h.corrects.correlated_cut (show k ≤ q by omega)
    (h.physical_gate g hr hq hg F hn d i.2.1) i.1 (hs i.2.2)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp he
  rw [Matrix.mul_assoc] at ha
  exact ⟨a, ha.symm⟩

theorem gate_reference (g : W.letters) (hr : k ≤ r) (hq : 2 * k ≤ q)
    {D : Device Q W.arity (grid W.arity S)} (hd : D.IsTP)
    (hs : ∀ i, groupOutputs (D.op i) ∈ correlated h.code k W.arity) :
    let z := h.gateRows r g
    ∀ (F : Finset z.net.Live), F.card ≤ k →
    ∀ (d : z.Fault F) (ρ : Act Q (side W.arity R) (side W.arity R)),
    let K := z.operate (z.flags F) d
    withReference ((compareBlocks h.code h.recovery W.arity).comp (K.comp D)) ρ =
      withReference (KrausFamily.single g.val.val) ρ := by
  intro z F hn d ρ K
  rw [withReference, withReference, ← forward_product, ← forward_product,
    h.gate_channel g hr hq hd hs F hn d]

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
