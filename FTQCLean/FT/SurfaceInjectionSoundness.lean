/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceRoughWitness

/-!
# A grown magic patch is bad only if its encoding or its growth merge fails

§17.3.4 ("Magic State Injection") makes a magic state by encoding it in a small patch with a
non-fault-tolerant circuit and growing the patch by lattice merges with patches in a fixed
logical state: "if the additional patches are in the `|0⟩` state, then we can resolve the merge
ambiguity ... and the logical state remains the magic state we want. ... The overall logical
error rate is therefore just a constant times the physical error rate."

`SurfaceComputation.witnessed_injection` turns this into a witnessed bound **assuming** the
semantic statement `hbad`: the injected state is bad only if the encoding has a fault or a growth
merge fails. This file proves that statement for a growth by one noisy lattice-surgery merge,
modelled in Hilbert space by the `Z̄ Z̄` merge-and-split of `LatticeSurgery.Seam.Time.finished`
(data patch `D = surfaceLogicalBlock m`, ancilla `A = surfaceLogicalBlockLeft m`, `T + 1` noisy
rounds, faults anywhere in the merge, the split and its frame), and derives the witnessed bound
and a level-`0` factory slot from it.

## Main results

* `SurfaceComputation.zz_grow`: the noiseless growth step in the smooth basis: measuring
  `Z̄_D Z̄_A = (-1)^b` on `(α |0̄⟩ + β |1̄⟩)_D ⊗ |+̄⟩_A` leaves
  `(α |0̄, b̄⟩ + β |1̄, 1 + b̄⟩) / √2`, the same logical state in the grown patch, whose logical
  basis depends on the outcome `b` (`SurfaceComputation.zzGrownKet`). It is the Hadamard dual
  of `LatticeSurgery.grow_by_merge`.
* `SurfaceComputation.InjectionBad`: a run is **bad** if some branch of the noisy merge on the
  encoded input of that run is not, up to a scalar and the explicit outgoing `X` frame, the grown
  magic state for the **decoded** merge outcome. This is a statement about Hilbert-space outputs.
* `SurfaceComputation.injection_hbad`: **the hypothesis `hbad` of `witnessed_injection`**: a bad
  run has a fault in the encoding circuit or a failed merge (`mergeZZFails`). The only property of
  the encoder used is that it prepares the intended state when none of its locations is faulty.
  The proof is the outgoing-state theorem of the merge (`LatticeSurgery.Seam.Time.good_branch`)
  composed with `zz_grow`.
* `SurfaceComputation.witnessed_grownMagic`: hence a bad run is witnessed with weight
  `(N₀ + 3 V (2 e · 10)² / (e · 10)) p = O(p)`, `N₀ ≥` the number of encoding locations and
  `V` the number of merge locations.
* `SurfaceComputation.isFactorySlot_grownMagic`: the injected-and-grown magic state, good unless
  the run is bad, is a level-`0` slot of `IsFactorySlot` with injection weight `O(p)`, with
  no remaining hypothesis besides the encoder's fault-free correctness.

## Scope

One growth merge. The `Seam` geometry merges two patches of the same size; a growth by several
merges of increasing size needs the merge of a rectangular patch with a square one, which the
library does not model. Between two merges the residual outgoing frame of the first is an
incoming error of the second, so a failure event of a later merge would depend on the faults of
the earlier one; `witnessed_injection` charges each merge for its own faults only.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.3.4 ("Magic State Injection", Protocol 17.7 steps 1–2), §17.3.3 ("Lattice Merging").
-/

open Finset Matrix

namespace SurfaceComputation

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Noise LatticeSurgery.Seam.Time
  LatticeSurgery.Seam.Time.Detector
open LatticeSurgery.Seam.Persistent (shift)

/-! ### The noiseless growth step in the smooth basis -/

section Grow

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
variable (B₁ : LogicalBlock ι₁) (B₂ : LogicalBlock ι₂)

/-- The logical basis of the grown patch after the outcome `(-1)^b` of `Z̄₁ Z̄₂`:
`|ā⟩' = |ā⟩₁ ⊗ |a + b⟩₂`. -/
noncomputable def zzGrownKet (b a : F2) : (ι₁ ⊕ ι₂ → F2) → ℂ :=
  tensorSum (B₁.ket a) (B₂.ket (a + b))

/-- **Growing a patch by a smooth merge with `|+̄⟩`.** Measuring `Z̄₁ Z̄₂` with outcome `b` on
`(α |0̄⟩ + β |1̄⟩) ⊗ |+̄⟩` leaves `(α |0̄⟩' + β |1̄⟩') / √2`: the logical state is unchanged. -/
theorem zz_grow (α β : ℂ) (o : F2) :
    Pauli.measProj (zzOp B₁ B₂) o *ᵥ tensorSum (α • B₁.ket 0 + β • B₁.ket 1) B₂.ketPlus =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (α • zzGrownKet B₁ B₂ o 0 + β • zzGrownKet B₁ B₂ o 1) := by
  rw [LogicalBlock.ketPlus_eq, tensorSum_smul_right, tensorSum_add_left, tensorSum_add_right,
    tensorSum_add_right, tensorSum_smul_left, tensorSum_smul_left, tensorSum_smul_left,
    tensorSum_smul_left]
  simp only [Matrix.mulVec_smul, Matrix.mulVec_add, zzMerge_action_on_basis, zzGrownKet]
  have h11 : (1 : F2) + 1 = 0 := by decide
  have h01 : (0 : F2) ≠ 1 := by decide
  rcases F2.eq_zero_or_eq_one o with rfl | rfl
  · simp [h11]
  · simp only [h11, add_zero, zero_add, ↓reduceIte, h01, smul_zero]

end Grow

/-! ### One noisy growth merge -/

section Injection

variable {Loc : Type*} {Ω : Type*} {path : Ω → Finset Loc}

/-- The data patch of the growth: `surfaceCode m` with `Z̄` on its right boundary. -/
noncomputable abbrev dataBlock (m : ℕ) := surfaceLogicalBlock m

/-- The ancilla patch of the growth, prepared in `|+̄⟩`. -/
noncomputable abbrev ancBlock (m : ℕ) := surfaceLogicalBlockLeft m

/-- The intended input of the growth merge: the magic state `α |0̄⟩ + β |1̄⟩` on the data
patch and `|+̄⟩` on the ancilla patch. -/
noncomputable def growthInput (m : ℕ) (α β : ℂ) : Early.Word m → ℂ :=
  tensorSum (α • (dataBlock m).ket 0 + β • (dataBlock m).ket 1) (ancBlock m).ketPlus

/-- The grown magic state for the merge outcome `b`. -/
noncomputable def grownState (m : ℕ) (α β : ℂ) (b : F2) : Early.Word m → ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
    (α • zzGrownKet (dataBlock m) (ancBlock m) b 0 + β • zzGrownKet (dataBlock m) (ancBlock m) b 1)

theorem growthInput_mem (m : ℕ) (α β : ℂ) : growthInput m α β ∈ (incoming m).codeSpace :=
  tensorSum_mem_codeSpace_sumBlock
    (Submodule.add_mem _ (Submodule.smul_mem _ _ ((dataBlock m).ket_mem_codeSpace 0))
      (Submodule.smul_mem _ _ ((dataBlock m).ket_mem_codeSpace 1)))
    (ancBlock m).ketPlus_mem_codeSpace

open scoped Classical in
/-- **A bad injection run.** The noisy growth merge of run `ω` (fault history from the local
fault set `loc ω`, input `input ω` prepared by the encoding circuit) is bad if on some transcript
`o` and bridge word `t` its output is not a scalar multiple of the grown magic state for the
decoded outcome `alg.label o`, carrying the explicit outgoing `X` frame of the merge. -/
def InjectionBad (alg : Selection) {m T : ℕ} (loc : Ω → Finset (Slot m T))
    (input : Ω → Early.Word m → ℂ) (α β : ℂ) (ω : Ω) : Prop :=
  ¬ ∀ (o : Tape m T) (t : Fin m → F2), ∃ c : ℂ,
    finished (history (F2.indicator (loc ω))) o t *ᵥ input ω =
      c • (shift (outgoing (history (F2.indicator (loc ω)))) *ᵥ grownState m α β (alg.label o))

open scoped Classical in
/-- **The hypothesis `hbad` of `witnessed_injection`, proved.** If the encoding circuit on the
locations `Renc` prepares the intended input whenever none of its locations is faulty, then a
bad injection run has a faulty encoding location or a failed growth merge. -/
theorem injection_bad_imp (alg : Selection) {m T : ℕ} (loc : Ω → Finset (Slot m T))
    (input : Ω → Early.Word m → ℂ) (α β : ℂ) (Renc : Finset Loc)
    (henc : ∀ ω, (∀ l ∈ Renc, l ∉ path ω) → input ω = growthInput m α β) (ω : Ω)
    (hbad : InjectionBad alg loc input α β ω) :
    (∃ l ∈ Renc, l ∈ path ω) ∨ mergeZZFails alg loc ω := by
  by_contra hno
  push Not at hno
  obtain ⟨hclean, hmerge⟩ := hno
  apply hbad
  intro o t
  rw [henc ω hclean, good_branch alg _ hmerge o t (growthInput_mem m α β), growthInput,
    Split.parityProj, zz_grow]
  exact ⟨_, rfl⟩

/-- The same in the form of `witnessed_injection` with one growth stage. -/
theorem injection_hbad (alg : Selection) {m T : ℕ} (loc : Ω → Finset (Slot m T))
    (input : Ω → Early.Word m → ℂ) (α β : ℂ) (Renc : Finset Loc)
    (henc : ∀ ω, (∀ l ∈ Renc, l ∉ path ω) → input ω = growthInput m α β) :
    ∀ ω, InjectionBad alg loc input α β ω → (∃ l ∈ Renc, l ∈ path ω) ∨
      ∃ k ∈ range 1, mergeZZFails alg ((fun _ : ℕ => loc) k) ω := by
  intro ω h
  rcases injection_bad_imp alg loc input α β Renc henc ω h with h | h
  · exact Or.inl h
  · exact Or.inr ⟨0, by simp, h⟩

/-- **A grown magic patch is bad with weight `O(p)`.** With the encoding on `Renc`
(`#Renc ≤ N₀`), the merge locations `emb` (at least distance `2`) and `2 e · 10 √p ≤ 1/4`, the bad
event is witnessed with weight `(N₀ + 3 V (2 e · 10)² / (e · 10)) p`, `V = |Slot m T|`. -/
theorem witnessed_grownMagic [DecidableEq Loc] (alg : Selection) {m T : ℕ} (hm : 1 ≤ m)
    (hT : 1 ≤ T) (emb : Slot m T ↪ Loc) {p : ℝ} (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * 10 * Real.sqrt p ≤ 1 / 4) (Renc : Finset Loc) {N₀ : ℝ}
    (hN₀ : (#Renc : ℝ) ≤ N₀) (loc : Ω → Finset (Slot m T))
    (hloc : ∀ ω, (loc ω).map emb ⊆ path ω) (input : Ω → Early.Word m → ℂ) (α β : ℂ)
    (henc : ∀ ω, (∀ l ∈ Renc, l ∉ path ω) → input ω = growthInput m α β) :
    Witnessed path (fun _ => p) (Renc ∪ univ.map emb) (InjectionBad alg loc input α β)
      ((N₀ + 3 * (Fintype.card (Slot m T) : ℝ) * (2 * Real.exp 1 * 10) ^ 2 /
        (Real.exp 1 * 10)) * p) := by
  have hr' : 2 * Real.exp 1 * 10 * Real.sqrt p < 1 := by linarith
  have h1 : Witnessed path (fun _ => p) Renc (fun ω => ∃ l ∈ Renc, l ∈ path ω)
      (∑ _l ∈ Renc, p) := Witnessed.ofAnyFault Renc fun _ h => h
  have h2 := witnessed_mergeZZ (path := path) alg m T emb hp hr' loc hloc
  refine (h1.or (fun _ => hp) h2).mono subset_rfl
    (fun ω h => injection_bad_imp alg loc input α β Renc henc ω h) ?_
  rw [sum_const, nsmul_eq_mul]
  set V : ℝ := ((Fintype.card (Slot m T) : ℕ) : ℝ)
  have hg := SurfaceGateSet.growth_error_le 1 (N₀ := N₀) (V := V)
    (fun k => if k = 0 then clusterBound V 10 (distance m T) p else 0)
    (fun k => if k = 0 then V else 0) (fun k => if k = 0 then distance m T else k + 2) hp
    (by positivity) hr
    (fun k => by
      split_ifs with hk
      · subst hk
        simp
      · positivity)
    (fun k => by
      split_ifs with hk
      · subst hk
        simp only [distance]
        omega
      · exact le_rfl)
    (fun k => by
      split_ifs with hk
      · simp only [clusterBound, Nat.cast_ofNat]
        exact le_rfl
      · simp)
  simp only [sum_range_one, ↓reduceIte] at hg
  have : (#Renc : ℝ) * p ≤ N₀ * p := mul_le_mul_of_nonneg_right hN₀ hp
  linarith

/-- The outcome of an injected-and-grown magic state: bad on a bad run, good otherwise. -/
noncomputable def grownOutcome (alg : Selection) {m T : ℕ} (loc : Ω → Finset (Slot m T))
    (input : Ω → Early.Word m → ℂ) (α β : ℂ) (ω : Ω) : Distillation.Outcome := by
  classical
  exact if InjectionBad alg loc input α β ω then .bad else .good

/-- **The level-`0` slot of a surface-code factory.** The injected-and-grown magic state is a
level-`0` factory slot (`IsFactorySlot.leaf`) for any distillation code, with injection weight
`ε₀ = (N₀ + 3 V (2 e · 10)² / (e · 10)) p`: the slot never rejects and is bad exactly on the bad
runs, whose witness is `witnessed_grownMagic`. -/
theorem isFactorySlot_grownMagic [DecidableEq Loc] (alg : Selection) {m T : ℕ} (hm : 1 ≤ m)
    (hT : 1 ≤ T) (emb : Slot m T ↪ Loc) {p : ℝ} (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * 10 * Real.sqrt p ≤ 1 / 4) (Renc : Finset Loc) {N₀ : ℝ}
    (hN₀ : (#Renc : ℝ) ≤ N₀) (loc : Ω → Finset (Slot m T))
    (hloc : ∀ ω, (loc ω).map emb ⊆ path ω) (input : Ω → Early.Word m → ℂ) (α β : ℂ)
    (henc : ∀ ω, (∀ l ∈ Renc, l ∉ path ω) → input ω = growthInput m α β)
    {ι : Type} [Fintype ι] (C : CSSCode ι) (K : ℕ) (δ : ℝ) :
    IsFactorySlot path (fun _ => p) C K
      ((N₀ + 3 * (Fintype.card (Slot m T) : ℝ) * (2 * Real.exp 1 * 10) ^ 2 /
        (Real.exp 1 * 10)) * p) δ 0 (Renc ∪ univ.map emb)
      (grownOutcome alg loc input α β) := by
  classical
  refine IsFactorySlot.leaf (fun ω => ?_) ?_
  · unfold grownOutcome
    split_ifs <;> decide
  · refine (witnessed_grownMagic alg hm hT emb hp hr Renc hN₀ loc hloc input α β henc).mono
      subset_rfl (fun ω h => ?_) le_rfl
    unfold grownOutcome at h
    split_ifs at h with hb
    exact hb

end Injection

end SurfaceComputation
