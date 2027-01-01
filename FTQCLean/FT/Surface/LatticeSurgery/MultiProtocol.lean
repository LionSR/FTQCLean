/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.PatchRotation

/-!
# A certified multi-patch Pauli product measurement on planar patches

Litinski (§2, Fig. 5; App. A) measures a product `Z̄₁ ⋯ Z̄_r` of logical operators of `r`
surface-code patches in one step: an ancilla region along the `Z̄` boundaries of the patches is
initialized in `|+⟩`, the checks of the merged patch are measured (the product of the new checks
is the measured operator), and the ancilla qubits are measured in the `X` basis to split the
patches off again. `FTQCLean.FT.Surface.LatticeSurgery.Multi` treats this at the level of the
checks. This file builds the protocol on the planar region model of
`FTQCLean.FT.Surface.LatticeSurgery.PatchRotation` and certifies it with the round checker of
`FTQCLean.FT.Gadget.CodeSurgery.CodeDeformation`.

## Layout

On the doubled square lattice (qubits at `x + y` odd, vertex `X` checks at even–even sites, face
`Z` checks at odd–odd sites), patch `k < r` is the box
`[1 + 2 L k, 2 L k + 2 L - 1] × [4, 2 L + 2]`: rough left and right sides, smooth top and
bottom, distance `L`, with `Z̄_k` the bottom row of qubits and `X̄_k` the left column.
Below the patches lies the ancilla: the seam row `y = 3` and the strip
`[1, 2 L r - 1] × [1, 2]` (rough left, right and bottom, smooth top, so it encodes nothing).

## The protocol (two rounds)

1. **Merge.** Starting from the patches and the ancilla qubits in `|+⟩` (the `X` operators of
   the single ancilla qubits are generators), measure all face checks of the merged region.
2. **Split.** Measure `X` on every ancilla qubit.

The stages: initially the checks of the patches and `X` on the ancilla qubits; after the merge
the checks of the merged region; after the split the checks of the patches, `X` on the ancilla
qubits and the extra generator `Z̄₀ Z̄₁ ⋯ Z̄_{r-1}`, the product of the new face checks of the
ancilla (`MultiPatch.zProd_eq_xor_ancillaFaces`). The tracked logical pair is `X̄₀ X̄₁`
(represented during the merge by a string through the strip) and `Z̄₁`.

## Main results

* `MultiPatch.rounds_check`: the kernel check of the two rounds for `r = 3`, `L = 3`
  (`64` qubits), and `MultiPatch.rounds_check_four` for `r = 4`, `L = 2`.
* `MultiPatch.stages_commute`: in every stage, every `X` generator commutes with every `Z`
  generator (`r = 3`, `L = 3`).
* `MultiPatch.encodesNone_ancilla`: the ancilla region (strip and seam), as a patch of its own,
  encodes no qubit, so its initialization in `|+⟩` fixes no logical information. Each patch has
  the shape of `PatchRotation.patchDRot` (rough left and right, smooth top and bottom), which
  encodes one qubit with distance `3` (`PatchRotation.encodesOne_stages`).
* `MultiPatch.zProd_eq_xor_ancillaFaces`: the product of the new face checks on the ancilla is
  `Z̄₀ Z̄₁ Z̄₂`.
* `MultiPatch.multiPatch_measurement`: **the certified measurement**: for every frame of the
  initial stage and every record of outcomes there are signs of the final stage and frame
  bits, computed classically, such that every state of the initial stage is taken to a state on
  which every final generator, in particular `Z̄₀ Z̄₁ Z̄₂`, acts by its sign (the outcome of the
  measurement), and `X̄₀ X̄₁`, `Z̄₁` act after the protocol as before it, up to the frame.
  `MultiPatch.multiPatch_measurement_nonvacuous`: some branch survives on every nonzero input.

Source: D. Litinski, *A Game of Surface Codes*, Quantum 3 (2019) 128, arXiv:1808.02892, §2
(Fig. 5, "Pauli product measurements") and App. A; C. Horsman et al., arXiv:1111.4022, §3.

## Scope

**Scope restriction (concrete sizes, two tracked logical operators):** the certificates are
checked here for `r = 3`, `L = 3` and `r = 4`, `L = 2`; for every number of patches and every
distance the stacked layout is proved in `FTQCLean/FT/Surface/LatticeSurgery/MultiLayout.lean`
(`stripProtocol_ok`).
The deformation framework tracks one logical pair (`X̄₀ X̄₁`, `Z̄₁`), the other
logical operators commuting with the measurement are not tracked; faults are not modelled.
-/

open Matrix FTQCLean.Cert CodeDeformation PatchRotation

namespace MultiPatch

section Layout

variable (r L : ℕ)

/-- The left column of patch `k`: `1 + 2 L k` (odd, a rough side). -/
def x0 (k : ℕ) : ℕ := 1 + 2 * L * k

/-- The right end of the ancilla strip: `2 L r - 1` (odd, a rough side). -/
def xEnd : ℕ := 2 * L * r - 1

/-- The width of the bounding box. -/
def W : ℕ := 2 * L * r + 1

/-- The height of the bounding box. -/
def H : ℕ := 2 * L + 4

/-- Patch `k`: the box `[x0 k, x0 k + 2 L - 2] × [4, 2 L + 2]` (rough left and right, smooth
top and bottom). -/
def patch (k : ℕ) : Region := box (x0 L k) (x0 L k + 2 * L - 2) 4 (2 * L + 2)

/-- The union of the `r` patches. -/
def patches : Region := fun x y => (List.range r).any fun k => patch L k x y

/-- The ancilla: the strip `[1, xEnd] × [1, 2]` and the seam row `y = 3` below the patches. -/
def anc : Region := box 1 (xEnd r L) 1 3

/-- The merged region. -/
def merged : Region := uni (patches r L) (anc r L)

/-- The global indexing of all qubits. -/
def gq : List Site := qubits (W r L) (H L) (merged r L)

/-- The number of qubits. -/
def N : ℕ := (gq r L).length

/-- The checks of a region against the global indexing. -/
def gens (R : Region) (t : Bool) : List ℕ := checks (W r L) (H L) R (gq r L) t

/-- The `X` operators of the single ancilla qubits. -/
def ancSingles : List ℕ := singles (W r L) (H L) (anc r L) (gq r L)

/-- The mask of a set of sites. -/
def gmask (Q : List Site) : ℕ := maskOf (gq r L) Q

/-- `X̄_k`: the left column of qubits of patch `k` (smooth bottom to smooth top). -/
def xBar (k : ℕ) : List Site := (List.range L).map fun i => (x0 L k, 4 + 2 * i)

/-- `Z̄_k`: the bottom row of qubits of patch `k` (rough left to rough right). -/
def zBar (k : ℕ) : List Site := (List.range L).map fun i => (x0 L k + 2 * i, 4)

/-- The string joining `X̄₀` and `X̄₁` through the strip: down from the bottom of the left
columns of patches `0` and `1` and along the bottom row of the strip. -/
def xPath : List Site :=
  [(x0 L 0, 2), (x0 L 1, 2)] ++ (List.range L).map fun i => (x0 L 0 + 1 + 2 * i, 1)

/-- The measured product `Z̄₀ ⋯ Z̄_{r-1}`. -/
def zProd : List Site := (List.range r).flatMap fun k => zBar L k

/-- The initial stage: the checks of the patches, `X` on every ancilla qubit, and the logical
pair `X̄₀ X̄₁`, `Z̄₁`. -/
def stage0 : MStage where
  gens t := if t then gens r L (patches r L) true ++ ancSingles r L
    else gens r L (patches r L) false
  logical t := if t then gmask r L (xBar L 0 ++ xBar L 1) else gmask r L (zBar L 1)

/-- The stage after the merge: the checks of the merged region; `X̄₀ X̄₁` is represented by the
string through the strip. -/
def stage1 : MStage where
  gens t := gens r L (merged r L) t
  logical t := if t then gmask r L (xBar L 0 ++ xBar L 1 ++ xPath L) else gmask r L (zBar L 1)

/-- The stage after the split: the checks of the patches, `X` on every ancilla qubit, and the
measured product `Z̄₀ ⋯ Z̄_{r-1}` as the last `Z` generator. -/
def stage2 : MStage where
  gens t := if t then gens r L (patches r L) true ++ ancSingles r L
    else gens r L (patches r L) false ++ [gmask r L (zProd r L)]
  logical t := if t then gmask r L (xBar L 0 ++ xBar L 1) else gmask r L (zBar L 1)

/-- The two rounds: measure the face checks of the merged region, then `X` on every ancilla
qubit. -/
def rounds : List (MRound × MStage) :=
  [(⟨false, gens r L (merged r L) false⟩, stage1 r L),
    (⟨true, ancSingles r L⟩, stage2 r L)]

/-- Every `X` generator of a stage commutes with every `Z` generator. -/
def stageCommutes (n : ℕ) (s : MStage) : Bool :=
  (s.gens true).all fun g => (s.gens false).all fun h => !dotNat n g h

end Layout

/-! ### The certificates -/

theorem N_three : N 3 3 = 64 := by decide +kernel

/-- **The two rounds are certified (`r = 3`, `L = 3`).** -/
theorem rounds_check : checkProtocol (N 3 3) (stage0 3 3) (rounds 3 3) = true := by
  decide +kernel

/-- **The two rounds are certified (`r = 4`, `L = 2`).** -/
theorem rounds_check_four : checkProtocol (N 4 2) (stage0 4 2) (rounds 4 2) = true := by
  decide +kernel

/-- **Every stage is a commuting set of checks (`r = 3`, `L = 3`).** -/
theorem stages_commute :
    stageCommutes (N 3 3) (stage0 3 3) = true ∧ stageCommutes (N 3 3) (stage1 3 3) = true ∧
      stageCommutes (N 3 3) (stage2 3 3) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- **The measured operator is the product of the new checks** (Litinski, arXiv:1808.02892,
§2, Fig. 5): the sum of the face checks of the merged region that are not checks of the patches
(those touching the ancilla) is `Z̄₀ Z̄₁ Z̄₂` (`r = 3`, `L = 3`). -/
theorem zProd_eq_xor_ancillaFaces :
    ((gens 3 3 (merged 3 3) false).filter fun g => !(gens 3 3 (patches 3 3) false).contains g
      ).foldl (· ^^^ ·) 0 = gmask 3 3 (zProd 3 3) := by
  decide +kernel

/-- **The ancilla encodes nothing** (`r = 3`, `L = 3`): the strip with its seam row has rough
left, right and bottom sides and a smooth top. -/
theorem encodesNone_ancilla : EncodesNone (anc 3 3) := certZero_sound (by decide +kernel)

/-! ### The logical action -/

/-- The branch of the protocol for the outcome words `o i` of its two rounds. -/
noncomputable def branch3 (o : ℕ → ℕ → F2) : Matrix (Fin (N 3 3) → F2) (Fin (N 3 3) → F2) ℂ :=
  protoBranch (toProtocol (N 3 3) (stage0 3 3) (rounds 3 3)) o

/-- The final stage has the measured product `Z̄₀ Z̄₁ Z̄₂` as its last `Z` generator. -/
theorem stage2_zProd :
    (mFinal (stage0 3 3) (rounds 3 3)).gens false =
      gens 3 3 (patches 3 3) false ++ [gmask 3 3 (zProd 3 3)] := rfl

/-- **A certified multi-patch Pauli product measurement** (Litinski, arXiv:1808.02892, §2,
Fig. 5 and App. A, `r = 3` patches of distance `3`). Start with any state of the three patches
and of the ancilla qubits in `|±⟩`, with any signs `σ`. For every record of outcomes `o` there
are signs `σ'` of the final stage and two frame bits `ε`, computed from `σ` and `o` alone, such
that every state of the initial stage is taken to a state of the final stage with signs `σ'`
(in particular `Z̄₀ Z̄₁ Z̄₂`, the last `Z` generator, acts by the sign `σ' false 18`: this is the
measured value), and the tracked logical operators `X̄₀ X̄₁`, `Z̄₁`, which commute with the
measured product, act after the protocol as before it, up to the frame. -/
theorem multiPatch_measurement (σ : Bool → ℕ → F2) (o : ℕ → ℕ → F2) :
    ∃ (σ' : Bool → ℕ → F2) (ε : Bool → F2), ∀ ψ : (Fin (N 3 3) → F2) → ℂ,
      InStage ((stage0 3 3).toStage (N 3 3)) σ ψ →
        InStage ((stage2 3 3).toStage (N 3 3)) σ' (branch3 o *ᵥ ψ) ∧
        op false (vecOfMask (N 3 3) (gmask 3 3 (zProd 3 3))) *ᵥ (branch3 o *ᵥ ψ) =
          F2.sign ℂ (σ' false 18) • (branch3 o *ᵥ ψ) ∧
        op true (vecOfMask (N 3 3) (gmask 3 3 (xBar 3 0 ++ xBar 3 1))) *ᵥ (branch3 o *ᵥ ψ) =
          F2.sign ℂ (ε true) • (branch3 o *ᵥ
            (op true (vecOfMask (N 3 3) (gmask 3 3 (xBar 3 0 ++ xBar 3 1))) *ᵥ ψ)) ∧
        op false (vecOfMask (N 3 3) (gmask 3 3 (zBar 3 1))) *ᵥ (branch3 o *ᵥ ψ) =
          F2.sign ℂ (ε false) • (branch3 o *ᵥ
            (op false (vecOfMask (N 3 3) (gmask 3 3 (zBar 3 1))) *ᵥ ψ)) := by
  obtain ⟨σ', ε, h⟩ := protocol_sound _ _
    (checkProtocol_sound (N 3 3) (stage0 3 3) (rounds 3 3) rounds_check) σ o
  rw [finalStage_toProtocol] at h
  refine ⟨σ', ε, fun ψ hψ => ⟨(h ψ hψ).1, ?_, (h ψ hψ).2 true, (h ψ hψ).2 false⟩⟩
  have hg := (h ψ hψ).1 false 18 (by decide +kernel)
  have hidx : ∀ h18 : 18 < (((mFinal (stage0 3 3) (rounds 3 3)).toStage (N 3 3)).gens
      false).length, (((mFinal (stage0 3 3) (rounds 3 3)).toStage (N 3 3)).gens false)[18] =
        vecOfMask (N 3 3) (gmask 3 3 (zProd 3 3)) := by
    intro h18
    simp only [MStage.toStage, List.getElem_map]
    congr 1
  rw [hidx] at hg
  exact hg

/-- Every nonzero input has a surviving branch, and every round is a complete projective
measurement (`CodeDeformation.sum_mass_branch`), so `multiPatch_measurement` describes the
actual output. -/
theorem multiPatch_measurement_nonvacuous {ψ : (Fin (N 3 3) → F2) → ℂ} (hψ : ψ ≠ 0) :
    ∃ o : ℕ → ℕ → F2, branch3 o *ᵥ ψ ≠ 0 :=
  exists_protoBranch_ne_zero _ hψ

end MultiPatch
