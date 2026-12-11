/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceUniversalLogic

/-!
# Noisy preparation of the encoded `|0̄⟩` and `|+̄⟩` on surface-code patches

Gottesman, *Surviving as a Quantum Computer in a Classical World*, §17.3.2 (state preparation
for surface codes) and §17.3.5. A readout with delivery (`SurfaceComputation.readStep`) assumes
that the delivered patch state is the intended one (`needs`). Here the delivered state is
*produced* by a noisy preparation, and the assumption is replaced by a witnessed failure event.

## The preparation

Two patches are prepared together: all physical qubits start in `|0⟩` (the vector
`Pi.single 0 1`), then one noisy memory step of the two patches is run
(`SurfaceComputation.memoryStepXZ`: `T + 1` rounds of data `X` and `Z` errors and noisy
measurements of all checks, a perfect readout, and the corrections of the two spacetime
decoders). The first round of `X` checks projects `|0…0⟩` onto a random `X` syndrome, that is,
onto the encoded `|0̄ 0̄⟩` up to a `Z` frame; the `Z` decoder removes the frame up to an operator
with trivial `X` syndrome, which fixes `|0̄ 0̄⟩`. So the preparation fails only if the `X`
decoder fails (`SurfaceComputation.MemFails`), an event with a cluster witness
(`witnessed_memoryStepFT`); the `Z` decoder need only be consistent.

## Main definitions and statements

* `Step.discharge`: a step whose requirement is implied by the complement of an event becomes a
  step with no requirement that also fails on that event.
* `prepZeroPair`, `prepZeroPair_law`: the prepared pair is a multiple of `|0̄ 0̄⟩` unless the
  `X` decoder fails.
* `prepZero`, `prepPlus`: the state of the left patch after a destructive `Z` readout of the
  partner (outcome `r`), and its image under the transversal Hadamard with transposition
  (the same protocol with the roles of `X` and `Z` exchanged on the transposed patch).
* `prepZeroStep`, `prepPlusStep`: **reset of a patch** to `|0̄⟩`, `|+̄⟩` as a two-patch step with
  no requirement; `witnessed_prepZeroStep`, `witnessed_prepPlusStep`.

## Restrictions

The preparation is that of a pair of patches under the two-patch phenomenological model of
`memoryStepXZ` (data errors, report flips, a perfect final readout); the partner patch is
measured out. A reset first reads the old content of the patch, and fails if that readout
fails, although its outcome is discarded.
-/

open Finset Matrix

namespace SurfaceComputation

namespace Step

variable {Ω V : Type*} [Fintype V] [DecidableEq V] {S : Submodule ℂ (V → ℂ)}

/-- **Discharging a requirement.** If the requirement of the step `g` holds whenever the event
`F` does not occur, then `g` with the failure event `g.fails ∨ F` is a step with no
requirement. -/
def discharge (g : Step Ω V S) (F : Ω → Prop) (h : ∀ ω, ¬ F ω → g.needs ω) : Step Ω V S where
  op := g.op
  ideal := g.ideal
  fails ω := g.fails ω ∨ F ω
  needs _ := True
  law ω hf _ := g.law ω (fun h' => hf (Or.inl h')) (h ω fun h' => hf (Or.inr h'))
  maps := g.maps

@[simp] theorem discharge_ideal (g : Step Ω V S) (F : Ω → Prop) (h : ∀ ω, ¬ F ω → g.needs ω) :
    (g.discharge F h).ideal = g.ideal := rfl

@[simp] theorem discharge_op (g : Step Ω V S) (F : Ω → Prop) (h : ∀ ω, ¬ F ω → g.needs ω) :
    (g.discharge F h).op = g.op := rfl

end Step

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Noise LatticeSurgery.Seam.Time
  LatticeSurgery.Seam.Time.Detector ZFrame SurfaceUniversal PatchRegister

variable {m T : ℕ} {Ω : Type*}

/-- The encoded state `|0̄ 0̄⟩` of two patches (not normalized). -/
noncomputable def zeroPair (m : ℕ) : Early.Word m → ℂ :=
  tensorSum ((surfaceLogicalBlock m).ket 0) ((surfaceLogicalBlock m).ket 0)

-- SKEL unit=g17.surface_prep size=S route=mem_sumBlock_iff, slices, ket_mem_codeSpace
/-- `|0̄ 0̄⟩` is a code state of the two patches. -/
theorem zeroPair_mem (m : ℕ) : zeroPair m ∈ (incoming m).codeSpace := by
  sorry

-- SKEL unit=g17.surface_prep size=M route=xMeas_zph; xSynProj 0 of the zero word vs ket_eq_coset
/-- **The physical zero word in the `X`-syndrome basis.** The component of `|0…0⟩` with
`X` syndrome `w` is a multiple of `|0̄ 0̄⟩` with a `Z` frame (the multiple is `0` when `w` is not
a syndrome). -/
theorem xSynProj_single_zero (w : SurfaceMergeXCheck m → F2) :
    ∃ (κ : ℂ) (a : Early.Word m),
      xSynProj w *ᵥ (Pi.single 0 1 : Early.Word m → ℂ) = κ • (zph a *ᵥ zeroPair m) := by
  sorry

-- SKEL unit=g17.surface_prep size=S route=zph is diagonal; support of zeroPair is a row space
/-- A `Z` operator with trivial `X` syndrome fixes `|0̄ 0̄⟩`. -/
theorem zph_zeroPair {c : Early.Word m} (hc : mergePatchHX m *ᵥ c = 0) :
    zph c *ᵥ zeroPair m = zeroPair m := by
  sorry

-- SKEL unit=g17.surface_prep size=L route=law of memoryStepXZ with a added to the round-0 Z error
/-- **Noisy memory on a code state with a `Z` frame.** If the `Z` decoder is consistent and the
`X` decoder does not fail, a memory step maps `Z^a ψ`, for a code state `ψ` of the two patches
and any `a`, to a multiple of `Z^c ψ` for some `c` with trivial `X` syndrome. -/
theorem memoryStepXZ_op_zph (dec : Decoder (memProblem m T)) {decZ : Decoder (memZProblem m T)}
    (hdecZ : decZ.IsConsistent)
    (loc : Ω → Finset (MemSlot m T)) (zloc : Ω → Finset (MemZSlot m T))
    (o : Ω → Fin (T + 1) → Early.OldWord m) (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2) (ω : Ω)
    (hf : ¬ MemFails dec (F2.indicator (loc ω))) (a : Early.Word m)
    {ψ : Early.Word m → ℂ} (hψ : ψ ∈ (incoming m).codeSpace) :
    ∃ (κ : ℂ) (c : Early.Word m), mergePatchHX m *ᵥ c = 0 ∧
      (memoryStepXZ dec decZ loc zloc o xo w wx).op ω *ᵥ (zph a *ᵥ ψ) = κ • (zph c *ᵥ ψ) := by
  sorry

/-- **The noisy preparation of a pair of patches in `|0̄ 0̄⟩`**: one noisy memory step applied to
the physical state `|0…0⟩`. -/
noncomputable def prepZeroPair (dec : Decoder (memProblem m T)) (decZ : Decoder (memZProblem m T))
    (loc : Ω → Finset (MemSlot m T)) (zloc : Ω → Finset (MemZSlot m T))
    (o : Ω → Fin (T + 1) → Early.OldWord m) (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2) (ω : Ω) :
    Early.Word m → ℂ :=
  (memoryStepXZ dec decZ loc zloc o xo w wx).op ω *ᵥ Pi.single 0 1

-- SKEL unit=g17.surface_prep size=S route=sum_xMeas, then the three lemmas above on each term
/-- **Soundness of the preparation.** With a consistent `Z` decoder, the prepared pair is a
multiple of `|0̄ 0̄⟩` on every run on which the `X` decoder does not fail. -/
theorem prepZeroPair_law (dec : Decoder (memProblem m T)) {decZ : Decoder (memZProblem m T)}
    (hdecZ : decZ.IsConsistent)
    (loc : Ω → Finset (MemSlot m T)) (zloc : Ω → Finset (MemZSlot m T))
    (o : Ω → Fin (T + 1) → Early.OldWord m) (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2) (ω : Ω)
    (hf : ¬ MemFails dec (F2.indicator (loc ω))) :
    ∃ κ : ℂ, prepZeroPair dec decZ loc zloc o xo w wx ω = κ • zeroPair m := by
  sorry

/-- **The prepared patch**: the left patch of the prepared pair after a destructive `Z` readout
of the right one with outcome `r ω`. -/
noncomputable def prepZero (dec : Decoder (memProblem m T)) (decZ : Decoder (memZProblem m T))
    (loc : Ω → Finset (MemSlot m T)) (zloc : Ω → Finset (MemZSlot m T))
    (o : Ω → Fin (T + 1) → Early.OldWord m) (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2)
    (r : Ω → SurfaceQubit m → F2) (ω : Ω) : (SurfaceQubit m → F2) → ℂ :=
  lslice (prepZeroPair dec decZ loc zloc o xo w wx ω) (r ω)

/-- The prepared patch is a multiple of `|0̄⟩` unless the `X` decoder fails. -/
theorem prepZero_law (dec : Decoder (memProblem m T)) {decZ : Decoder (memZProblem m T)}
    (hdecZ : decZ.IsConsistent)
    (loc : Ω → Finset (MemSlot m T)) (zloc : Ω → Finset (MemZSlot m T))
    (o : Ω → Fin (T + 1) → Early.OldWord m) (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2)
    (r : Ω → SurfaceQubit m → F2) (ω : Ω) (hf : ¬ MemFails dec (F2.indicator (loc ω))) :
    ∃ κ : ℂ, prepZero dec decZ loc zloc o xo w wx r ω = κ • (surfaceLogicalBlock m).ket 0 := by
  obtain ⟨κ, h⟩ := prepZeroPair_law dec hdecZ loc zloc o xo w wx ω hf
  refine ⟨κ * (surfaceLogicalBlock m).ket 0 (r ω), ?_⟩
  funext v
  simp only [prepZero, lslice, h, zeroPair, tensorSum, Pi.smul_apply, smul_eq_mul]
  have e1 : (Sum.elim v (r ω) : SurfaceQubit m ⊕ SurfaceQubit m → F2) ∘ Sum.inl = v := rfl
  have e2 : (Sum.elim v (r ω) : SurfaceQubit m ⊕ SurfaceQubit m → F2) ∘ Sum.inr = r ω := rfl
  rw [e1, e2]
  ring

/-- **The prepared `|+̄⟩` patch**: the prepared `|0̄⟩` patch followed by the transversal Hadamard
with transposition, i.e. the same preparation with the roles of `X` and `Z` exchanged on the
transposed patch. -/
noncomputable def prepPlus (dec : Decoder (memProblem m T)) (decZ : Decoder (memZProblem m T))
    (loc : Ω → Finset (MemSlot m T)) (zloc : Ω → Finset (MemZSlot m T))
    (o : Ω → Fin (T + 1) → Early.OldWord m) (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2)
    (r : Ω → SurfaceQubit m → F2) (ω : Ω) : (SurfaceQubit m → F2) → ℂ :=
  hadT m *ᵥ prepZero dec decZ loc zloc o xo w wx r ω

/-- The prepared `|+̄⟩` patch is a multiple of `|+̄⟩` unless the decoder fails. -/
theorem prepPlus_law (dec : Decoder (memProblem m T)) {decZ : Decoder (memZProblem m T)}
    (hdecZ : decZ.IsConsistent)
    (loc : Ω → Finset (MemSlot m T)) (zloc : Ω → Finset (MemZSlot m T))
    (o : Ω → Fin (T + 1) → Early.OldWord m) (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2)
    (r : Ω → SurfaceQubit m → F2) (ω : Ω) (hf : ¬ MemFails dec (F2.indicator (loc ω))) :
    ∃ κ : ℂ, prepPlus dec decZ loc zloc o xo w wx r ω = κ • (surfaceLogicalBlock m).ketPlus := by
  obtain ⟨κ, h⟩ := prepZero_law dec hdecZ loc zloc o xo w wx r ω hf
  exact ⟨κ, by rw [prepPlus, h, Matrix.mulVec_smul, hadT_ket_zero]⟩

/-- `|+̄⟩` is a code state. -/
theorem ketPlus_mem (m : ℕ) :
    (surfaceLogicalBlock m).ketPlus ∈ (surfaceCode m).toStabCode.codeSpace := by
  rw [← hadT_ket_zero]
  exact hadT_mem ((surfaceLogicalBlock m).ket_mem_codeSpace 0)

/-- **Reset of a patch to `|0̄⟩`**, as a two-patch step with no requirement: a destructive `Z`
readout of the left patch (faulty qubits `rloc ω`, bits `y ω`) followed by the delivery of a
noisily prepared `|0̄⟩`. It fails if the readout decoder or the `X` decoder of the preparation
fails. -/
noncomputable def prepZeroStep (rdec : Decoder (readProblem m)) (hrdec : rdec.IsConsistent)
    (dec : Decoder (memProblem m T)) {decZ : Decoder (memZProblem m T)}
    (hdecZ : decZ.IsConsistent) (rloc : Ω → Finset (SurfaceQubit m))
    (y : Ω → SurfaceQubit m → F2)
    (loc : Ω → Finset (MemSlot m T)) (zloc : Ω → Finset (MemZSlot m T))
    (o : Ω → Fin (T + 1) → Early.OldWord m) (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2)
    (r : Ω → SurfaceQubit m → F2) : Step Ω (Early.Word m) (incoming m).codeSpace :=
  (readStep rdec hrdec ((surfaceLogicalBlock m).ket 0)
    ((surfaceLogicalBlock m).ket_mem_codeSpace 0) rloc y
    (prepZero dec decZ loc zloc o xo w wx r)).discharge
    (fun ω => MemFails dec (F2.indicator (loc ω)))
    (fun ω hf => prepZero_law dec hdecZ loc zloc o xo w wx r ω hf)

/-- **Reset of a patch to `|+̄⟩`**, as a two-patch step with no requirement. -/
noncomputable def prepPlusStep (rdec : Decoder (readProblem m)) (hrdec : rdec.IsConsistent)
    (dec : Decoder (memProblem m T)) {decZ : Decoder (memZProblem m T)}
    (hdecZ : decZ.IsConsistent) (rloc : Ω → Finset (SurfaceQubit m))
    (y : Ω → SurfaceQubit m → F2)
    (loc : Ω → Finset (MemSlot m T)) (zloc : Ω → Finset (MemZSlot m T))
    (o : Ω → Fin (T + 1) → Early.OldWord m) (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2)
    (r : Ω → SurfaceQubit m → F2) : Step Ω (Early.Word m) (incoming m).codeSpace :=
  (readStep rdec hrdec (surfaceLogicalBlock m).ketPlus (ketPlus_mem m) rloc y
    (prepPlus dec decZ loc zloc o xo w wx r)).discharge
    (fun ω => MemFails dec (F2.indicator (loc ω)))
    (fun ω hf => prepPlus_law dec hdecZ loc zloc o xo w wx r ω hf)

variable {Loc : Type*} {path : Ω → Finset Loc}

/-- **A reset to `|0̄⟩` has a cluster witness**: with cluster-halving readout and `X` decoders
it fails with weight `clusterBound |patch| 6 (m + 1) p + clusterBound |MemSlot m T| 10 (m + 1) p`
on the locations of the readout and of the `X` history of the preparation. -/
theorem witnessed_prepZeroStep [DecidableEq Loc] (rdec : Decoder (readProblem m))
    (hrdec : rdec.IsClusterHalving) (dec : Decoder (memProblem m T))
    (hdec : dec.IsClusterHalving) {decZ : Decoder (memZProblem m T)} (hdecZ : decZ.IsConsistent)
    (remb : SurfaceQubit m ↪ Loc) (emb : MemSlot m T ↪ Loc) {p : ℝ} (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * 10 * Real.sqrt p < 1)
    (rloc : Ω → Finset (SurfaceQubit m)) (hrloc : ∀ ω, (rloc ω).map remb ⊆ path ω)
    (y : Ω → SurfaceQubit m → F2)
    (loc : Ω → Finset (MemSlot m T)) (hloc : ∀ ω, (loc ω).map emb ⊆ path ω)
    (zloc : Ω → Finset (MemZSlot m T))
    (o : Ω → Fin (T + 1) → Early.OldWord m) (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2)
    (r : Ω → SurfaceQubit m → F2) :
    Witnessed path (fun _ => p) (univ.map remb ∪ univ.map emb)
      (prepZeroStep rdec hrdec.1 dec hdecZ rloc y loc zloc o xo w wx r).fails
      (clusterBound (Fintype.card (SurfaceQubit m)) 6 (m + 1) p +
        clusterBound (Fintype.card (MemSlot m T)) 10 (m + 1) p) :=
  Witnessed.or (fun _ => hp)
    (witnessed_readStep rdec hrdec _ _ remb hp (rate_le_of_le (by norm_num) hr) rloc hrloc y _)
    (witnessed_memoryStepFT dec hdec emb hp hr loc hloc o w)

/-- **A reset to `|+̄⟩` has a cluster witness**, with the bound of `witnessed_prepZeroStep`. -/
theorem witnessed_prepPlusStep [DecidableEq Loc] (rdec : Decoder (readProblem m))
    (hrdec : rdec.IsClusterHalving) (dec : Decoder (memProblem m T))
    (hdec : dec.IsClusterHalving) {decZ : Decoder (memZProblem m T)} (hdecZ : decZ.IsConsistent)
    (remb : SurfaceQubit m ↪ Loc) (emb : MemSlot m T ↪ Loc) {p : ℝ} (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * 10 * Real.sqrt p < 1)
    (rloc : Ω → Finset (SurfaceQubit m)) (hrloc : ∀ ω, (rloc ω).map remb ⊆ path ω)
    (y : Ω → SurfaceQubit m → F2)
    (loc : Ω → Finset (MemSlot m T)) (hloc : ∀ ω, (loc ω).map emb ⊆ path ω)
    (zloc : Ω → Finset (MemZSlot m T))
    (o : Ω → Fin (T + 1) → Early.OldWord m) (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2)
    (r : Ω → SurfaceQubit m → F2) :
    Witnessed path (fun _ => p) (univ.map remb ∪ univ.map emb)
      (prepPlusStep rdec hrdec.1 dec hdecZ rloc y loc zloc o xo w wx r).fails
      (clusterBound (Fintype.card (SurfaceQubit m)) 6 (m + 1) p +
        clusterBound (Fintype.card (MemSlot m T)) 10 (m + 1) p) :=
  Witnessed.or (fun _ => hp)
    (witnessed_readStep rdec hrdec _ _ remb hp (rate_le_of_le (by norm_num) hr) rloc hrloc y _)
    (witnessed_memoryStepFT dec hdec emb hp hr loc hloc o w)

end SurfaceComputation
