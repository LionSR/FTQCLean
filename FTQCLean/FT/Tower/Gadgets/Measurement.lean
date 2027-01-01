/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Gadgets.SingleFault

/-!
# Measurements read by a classical decoder

A destructive measurement of a block of a stabilizer code is a fragment that measures the qubits
of the block in a fixed Pauli basis, and a readout that applies a classical decoder to the string
of outcomes (Gottesman, Section 13.1: measure every qubit of the Steane code in the `Z` basis,
decode the string with the Hamming decoder and take its parity). In the frame model the string
of outcomes is a sum of three parts:

* the measured part `part e` of the error `e` on the block (the `X` part for a measurement of
  `Z`, the `Z` part for a measurement of `X`), which the fault-free fragment reads (`hflip`);
* the flips `str (flipIn 0 F)` of the faults `F` of the fragment;
* the tracked frame, added by the readout (`hread`).

Assume that the decoder `dec` ignores the measured parts of the stabilizer space and corrects
`t` errors on the measured part of a logical frame: `dec (part n + u) = dec u` for `n ∈ V`, and
`dec (part l + d) = dec (part l)` for `l` in the normalizer and `d` of Hamming weight at most `t`.
Assume also that the measured part of an error has no more nonzero entries than its weight and
that a single fault flips at most one outcome. The string is additive in the faults, so `s`
faults flip at most `s` outcomes. Then MCP holds on the record `0` with the ideal outcome
`readout l 0` of the logical frame `l` (`Gadgets.meas_of_decoder`): with `r + s ≤ t`, the string
of outcomes is the measured part of a stabilizer, of the logical frame and of at most `t`
errors, which the decoder removes. For `t = 1` this is Gottesman's Section 13.1.

The readout of such a measurement is frame-aware (`Gadgets.readout_frame_of_decoder`): the tracked
frame enters it as the record of the frame.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.15 (MCP)
and Section 13.1 (transversal measurement of a CSS code with a classical decoder);
Aliferis–Gottesman–Preskill, quant-ph/0504218, §3.

**Scope restriction:** one measured block (the measurement kinds have arity `1`) and a decoder of
the string of outcomes of that block.

## Main statements

* `FTQCLean.Tower.hammingNorm_x_le`, `FTQCLean.Tower.hammingNorm_z_le`: the parts of an error
  have no more nonzero entries than its weight.
* `FTQCLean.Tower.Gadgets.readout_frame_of_decoder`: the readout is frame-aware.
* `FTQCLean.Tower.Gadgets.meas_of_decoder`: MCP on the record `0` from a decoder correcting `t`
  errors.
-/

open Finset PauliFrame

namespace FTQCLean.Tower

section Parts

variable {ι : Type} [Fintype ι]

theorem hammingNorm_x_le (v : Symp ι F2) : hammingNorm (Symp.x v) ≤ Symp.weight v :=
  card_le_card fun _ hi => Symp.mem_support.2 (Or.inl (Finset.mem_filter.1 hi).2)

theorem hammingNorm_z_le (v : Symp ι F2) : hammingNorm (Symp.z v) ≤ Symp.weight v :=
  card_le_card fun _ hi => Symp.mem_support.2 (Or.inr (Finset.mem_filter.1 hi).2)

end Parts

namespace Gadgets

variable (G : Gadgets)

/-- **The readout of a measurement read by a decoder is frame-aware**: if the readout applies a
decoder to the string of outcomes plus the measured part of the tracked frame, and the fault-free
fragment reads the measured part of its input error, the tracked frame enters the readout as the
record of the frame. -/
theorem readout_frame_of_decoder (k : Kind) (str : ((G.gate k).Loc → F2) →+ (G.B → F2))
    (part : Symp G.B F2 →+ (G.B → F2)) (dec : (G.B → F2) → F2)
    (hread : ∀ f ρ, G.readout k f ρ = dec (str ρ + part (blockFrame f ⟨0, k.arity_pos⟩)))
    (hflip : ∀ e, str ((G.gate k).flipIn (extendInl e) 0) = part (blockFrame e ⟨0, k.arity_pos⟩))
    (f : Symp (Fin k.arity × G.B) F2) (ρ : (G.gate k).Loc → F2) :
    G.readout k f ρ = G.readout k 0 (ρ + (G.gate k).flipIn (extendInl f) 0) := by
  rw [hread, hread, map_add, hflip, blockFrame_zero, map_zero, add_zero]

/-- **MCP of a measurement read by a decoder that corrects `t` errors** (Gottesman,
Definition 10.15 and Section 13.1; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §9): the field
`Gadgets.IsFT.meas` with the ideal outcome `G.readout k l 0` of the logical frame `l`. The
hypotheses are on the decoder `dec` (it ignores the stabilizers and corrects `t` errors on a
logical string), on the measured part `part` of an error and on the single faults of the
fragment (each flips at most one outcome of the string). Since the string is additive in the
faults, `s` faults flip at most `s` outcomes (`Frag.additive_of_single`), for every `t`. -/
theorem meas_of_decoder (V : Submodule F2 (Symp G.B F2)) (t : ℕ) (k : Kind)
    (str : ((G.gate k).Loc → F2) →+ (G.B → F2)) (part : Symp G.B F2 →+ (G.B → F2))
    (dec : (G.B → F2) → F2)
    (hread : ∀ f ρ, G.readout k f ρ = dec (str ρ + part (blockFrame f ⟨0, k.arity_pos⟩)))
    (hflip : ∀ e, str ((G.gate k).flipIn (extendInl e) 0) = part (blockFrame e ⟨0, k.arity_pos⟩))
    (hpart : ∀ v, hammingNorm (part v) ≤ Symp.weight v)
    (hV : ∀ n ∈ V, ∀ u, dec (part n + u) = dec u)
    (hD : ∀ l ∈ Symp.dual V, ∀ d, hammingNorm d ≤ t → dec (part l + d) = dec (part l))
    (h1 : ∀ l p, p ≠ 0 → Symp.support p ⊆ ((G.gate k).op l).support →
      hammingNorm (str ((G.gate k).flipIn 0 (Pi.single l p))) ≤ 1)
    (r : ℕ) (e l : Symp (Fin k.arity × G.B) F2) (φ : (G.gate k).Branch)
    (hl : l ∈ Symp.dual (blockHat k.arity V)) (hd : Decodes (blockHat k.arity V) r e l)
    (hrs : r + (G.measGadget k).faults φ ≤ t) :
    (G.measGadget k).outcome 0 e φ = G.readout k l 0 := by
  set j : Fin k.arity := ⟨0, k.arity_pos⟩
  change r + (G.gate k).nFaults φ.val ≤ t at hrs
  change G.readout k 0 (0 + (G.gate k).flipIn (extendInl e) φ.val) = G.readout k l 0
  obtain ⟨f, hf, hm⟩ := hd
  rw [zero_add, Frag.flipIn_split, hread, hread, map_add, hflip, blockFrame_zero,
    map_zero, add_zero, map_zero, zero_add]
  have hn : blockFrame (e + f + l) j ∈ V := mem_blockHat.1 hm j
  have he : blockFrame e j =
      blockFrame (e + f + l) j + blockFrame l j + blockFrame f j := by
    simp only [blockFrame_add]; f2_abel
  have hs : hammingNorm (str ((G.gate k).flipIn 0 φ.val)) ≤ (G.gate k).nFaults φ.val :=
    (G.gate k).additive_of_single (str.comp (G.gate k).faultFlipHom) (fun r a => hammingNorm a ≤ r)
      (by simp) (fun r s a b ha hb => (hammingNorm_add_le a b).trans (add_le_add ha hb))
      h1 φ.val φ.property
  have hsmall : hammingNorm (part (blockFrame f j) + str ((G.gate k).flipIn 0 φ.val)) ≤ t :=
    (hammingNorm_add_le _ _).trans (by
      have := (hpart _).trans ((weight_blockFrame_le f j).trans hf)
      omega)
  rw [he, map_add, map_add, add_assoc, add_assoc, hV _ hn,
    hD _ (mem_dual_blockHat.1 hl j) _ hsmall]

end Gadgets

end FTQCLean.Tower
