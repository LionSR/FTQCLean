/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.FrameGadgets

/-!
# Filter and decoding radius below the distance

For a code of distance `d`, a frame that passes the `s`-filter and decodes to a target space `T`
(with `V ≤ T ≤ V^⊥`) within `t` errors, where `s + t < d`, decodes to `T` within `s` errors
(`PauliFrame.Decodes.of_passesFilter`): two corrections of weights `s` and `t` differ by an
element of the normalizer of weight less than `d`, which is a stabilizer.

This is the step that lets a distance-`5` error-correction gadget built from verified ancilla
preparations be checked from the preparations: the ancilla leaving a preparation gadget with
`k ≤ 2` faults passes the `k`-filter and decodes to `|0̄⟩` (or `|+̄⟩`) within `2` errors, so it is
`k` errors away from the ideal ancilla. For a preparation gadget with PPP and PCP for `t` errors
the same conclusion is `PauliFrame.PrepGadget.decodes_of_isPPP_of_isPCP` (through
`PauliFrame.Decodes.sharpen`), which `PauliFrame.steaneEC_isFTEC` uses; the lemma here states it
for one frame, with the radii `s` and `t` separate.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definitions 10.7 and
10.8 (the `t`-filter and the ideal decoder) and Section 14.2 (distance-`5` codes); Aliferis,
Gottesman, Preskill, arXiv:quant-ph/0504218, Section 5.
-/

namespace PauliFrame

variable {ι : Type*} [Fintype ι] {V T : Submodule F2 (Symp ι F2)}

/-- **Filter radius below the distance.** If `V` has distance at least `d`, `V ≤ T ≤ V^⊥` and
`s + t < d`, a frame that passes the `s`-filter of `V` and decodes to `T` within `t` errors
decodes to `T` within `s` errors. -/
theorem Decodes.of_passesFilter {d s t : ℕ} (hd : DistGE V d) (hVT : V ≤ T)
    (hT : T ≤ Symp.dual V) (hst : s + t < d) {e : Symp ι F2} (hP : PassesFilter V s e)
    (hD : Decodes T t e 0) : Decodes T s e 0 := by
  obtain ⟨f, hf, hfm⟩ := hP
  obtain ⟨g, hg, hgm⟩ := hD
  rw [add_zero] at hgm
  have hfg : f + g ∈ Symp.dual V := by
    have : f + g = (e + f) + (e + g) := by f2_abel
    rw [this]
    exact (Symp.dual V).add_mem hfm (hT hgm)
  have hw : Symp.weight (f + g) < d :=
    lt_of_le_of_lt ((Symp.weight_add_le f g).trans (Nat.add_le_add hf hg)) hst
  refine ⟨f, hf, ?_⟩
  have : e + f + 0 = (e + g) + (f + g) := by f2_abel
  rw [this]
  exact T.add_mem hgm (hVT (hd _ hfg hw))

end PauliFrame
