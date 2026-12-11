/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceUniversal.Preparation
import FTQCLean.FT.SurfaceUniversal.Rotation

/-!
# Programs with noisy preparations and rotated Hadamards: the threshold

Gottesman, *Surviving as a Quantum Computer in a Classical World*, §17.3.5.
`SurfaceComputation.universal_surgery_threshold` bounds the failure probability of programs of
smooth and rough merges, memory, Hadamards by relabelling, and readouts whose delivered states
are *assumed* correct when a factory slot is good. This file adds two operations with no
assumption on a delivered state and no relabelling:

* `PrepOp`: reset of a patch to `|0̄⟩` or `|+̄⟩` by a noisy preparation (`prepZeroStep`,
  `prepPlusStep`);
* `RotOp`: the Hadamard gadget with a noisy rotation (`RotatedHadamard.step`).

## Main statements

* `SurgeryOpV.witnessed`: every operation is witnessed with the uniform bound for `2 c`.
* `universal_surgery_threshold_prepared`: the statement of `universal_surgery_threshold` for
  programs of `SurgeryOpV`.

## Restrictions

Magic states are still delivered through `ReadOp` from slots satisfying `IsFactorySlot`: the
factories are not yet programs of the register. A `RotOp` carries a `RotatedHadamard`, whose
instance for the rotation of Fig. 17.24 is not yet constructed. The conclusion bounds the
probability, under the given weights of runs, that the run does not implement the ideal
operation selected by its record; it is not yet a statement about an output distribution
(see `sum_abs_outputLaw_sub_le`).
-/

open Finset Matrix

namespace SurfaceComputation

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Noise LatticeSurgery.Seam.Time
  LatticeSurgery.Seam.Time.Detector SurfaceUniversal PatchRegister

/-- **Reset of the patch `i` of a register** to `|0̄⟩` (`plus = false`) or `|+̄⟩`
(`plus = true`) at distance `d`: the data of `prepZeroStep` / `prepPlusStep` with `d - 1 + 1`
rounds, on the pair `(i, j)` (`j` is a spectator). -/
structure PrepOp (Ω Loc : Type*) (n d : ℕ) (path : Ω → Finset Loc) where
  i : Fin n
  j : Fin n
  ne : i ≠ j
  /-- Whether the patch is reset to `|+̄⟩` rather than `|0̄⟩`. -/
  plus : Bool
  remb : SurfaceQubit (d - 1) ↪ Loc
  emb : MemSlot (d - 1) (d - 1) ↪ Loc
  rloc : Ω → Finset (SurfaceQubit (d - 1))
  hrloc : ∀ ω, (rloc ω).map remb ⊆ path ω
  y : Ω → SurfaceQubit (d - 1) → F2
  loc : Ω → Finset (MemSlot (d - 1) (d - 1))
  hloc : ∀ ω, (loc ω).map emb ⊆ path ω
  zloc : Ω → Finset (MemZSlot (d - 1) (d - 1))
  o : Ω → Fin (d - 1 + 1) → Early.OldWord (d - 1)
  xo : Ω → Fin (d - 1 + 1) → SurfaceMergeXCheck (d - 1) → F2
  w : Ω → Early.OldWord (d - 1)
  wx : Ω → SurfaceMergeXCheck (d - 1) → F2
  r : Ω → SurfaceQubit (d - 1) → F2

/-- **A Hadamard with rotation on the patch `i` of a register** (`j` is a spectator). -/
structure RotOp (Ω Loc : Type*) (n d : ℕ) (path : Ω → Finset Loc) (p β : ℝ) where
  i : Fin n
  j : Fin n
  ne : i ≠ j
  /-- The gadget on one patch. -/
  gadget : RotatedHadamard Ω Loc path (d - 1) p β

variable {Ω Loc : Type*} {path : Ω → Finset Loc} {n d nT : ℕ}
  {slot : Fin nT → Ω → Distillation.Outcome} {p β : ℝ}

open scoped Classical in
/-- The gadget of a reset (minimum-weight decoders). -/
noncomputable def PrepOp.toPairStep (g : PrepOp Ω Loc n d path) : PairStep Ω n (d - 1) :=
  ⟨g.i, g.j, g.ne,
    if g.plus then
      prepPlusStep (readProblem _).minWeightDecoder (readProblem_minWeight_consistent _)
        (memProblem _ _).minWeightDecoder (decZ := (memZProblem _ _).minWeightDecoder)
        (DistProblem.isMinWeight_minWeightDecoder _).1 g.rloc g.y g.loc g.zloc g.o g.xo g.w g.wx
        g.r
    else
      prepZeroStep (readProblem _).minWeightDecoder (readProblem_minWeight_consistent _)
        (memProblem _ _).minWeightDecoder (decZ := (memZProblem _ _).minWeightDecoder)
        (DistProblem.isMinWeight_minWeightDecoder _).1 g.rloc g.y g.loc g.zloc g.o g.xo g.w g.wx
        g.r⟩

/-- The locations of a reset: those of the readout and of the `X` history of the preparation. -/
def PrepOp.region [DecidableEq Loc] (g : PrepOp Ω Loc n d path) : Finset Loc :=
  univ.map g.remb ∪ univ.map g.emb

/-- The gadget of a Hadamard with rotation. -/
noncomputable def RotOp.toPairStep (g : RotOp Ω Loc n d path p β) : PairStep Ω n (d - 1) :=
  ⟨g.i, g.j, g.ne, g.gadget.step⟩

/-- **An operation of a universal program**: an operation of `SurgeryOpU`, a reset by noisy
preparation, or a Hadamard with rotation. -/
abbrev SurgeryOpV (Ω Loc : Type*) (n d : ℕ) (path : Ω → Finset Loc)
    (slot : Fin nT → Ω → Distillation.Outcome) (p β : ℝ) :=
  SurgeryOpU Ω Loc n d path slot ⊕ PrepOp Ω Loc n d path ⊕ RotOp Ω Loc n d path p β

/-- The gadget of an operation. -/
noncomputable def SurgeryOpV.toPairStep :
    SurgeryOpV Ω Loc n d path slot p β → PairStep Ω n (d - 1)
  | .inl g => g.toPairStep
  | .inr (.inl g) => g.toPairStep
  | .inr (.inr g) => g.toPairStep

/-- The locations of an operation. -/
noncomputable def SurgeryOpV.region [DecidableEq Loc] :
    SurgeryOpV Ω Loc n d path slot p β → Finset Loc
  | .inl g => g.region
  | .inr (.inl g) => g.region
  | .inr (.inr g) => g.gadget.region

/-- **A reset at distance `d` is witnessed with the uniform bound** (`Δ ≥ 10`, `c ≥ 36`). -/
theorem PrepOp.witnessed [DecidableEq Loc] (hd : 1 ≤ d) {Δ : ℕ} (hΔ : 10 ≤ Δ) {c : ℝ}
    (hc : 36 ≤ c) (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1)
    (g : PrepOp Ω Loc n d path) :
    Witnessed path (fun _ => p) g.region g.toPairStep.step.fails (uniformBound c Δ p d) := by
  have hΔR : (10 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hr10 : 2 * Real.exp 1 * 10 * Real.sqrt p < 1 :=
    lt_of_le_of_lt (by gcongr) hr
  have hbound : clusterBound (Fintype.card (SurfaceQubit (d - 1))) 6 (d - 1 + 1) p +
      clusterBound (Fintype.card (MemSlot (d - 1) (d - 1))) 10 (d - 1 + 1) p ≤
      uniformBound c Δ p d := by
    have hS : (Fintype.card (SurfaceQubit (d - 1)) : ℝ) ≤ 2 * (d : ℝ) ^ 3 := by
      obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
      rw [card_surfaceQubit]
      push_cast
      nlinarith [sq_nonneg (k : ℝ), mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
        (sq_nonneg (k : ℝ))]
    calc _ ≤ clusterBound (Fintype.card (SurfaceQubit (d - 1))) Δ d p +
          clusterBound (Fintype.card (MemSlot (d - 1) (d - 1))) Δ d p :=
          add_le_add (clusterBound_mono (Nat.cast_nonneg _) le_rfl (by norm_num) (by omega) hd
              (by omega) hr)
            (clusterBound_mono (Nat.cast_nonneg _) le_rfl (by norm_num) hΔ hd (by omega) hr)
      _ ≤ uniformBound c Δ p d := by
        rw [clusterBound_add, uniformBound]
        exact clusterBound_mono (by positivity)
          (by linarith [card_memSlot_le d hd,
            mul_le_mul_of_nonneg_right hc (pow_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) 3)])
          (by omega) le_rfl hd le_rfl hr
  have hR := (DistProblem.isMinWeight_minWeightDecoder (readProblem (d - 1))).isClusterHalving
  have hM := (DistProblem.isMinWeight_minWeightDecoder
    (memProblem (d - 1) (d - 1))).isClusterHalving
  have hZ := (DistProblem.isMinWeight_minWeightDecoder (memZProblem (d - 1) (d - 1))).1
  cases hplus : g.plus
  · have h := witnessed_prepZeroStep (path := path) _ hR _ hM hZ g.remb g.emb hp hr10 g.rloc
      g.hrloc g.y g.loc g.hloc g.zloc g.o g.xo g.w g.wx g.r
    refine h.mono subset_rfl (fun ω hω => ?_) hbound
    simpa [PrepOp.toPairStep, hplus] using hω
  · have h := witnessed_prepPlusStep (path := path) _ hR _ hM hZ g.remb g.emb hp hr10 g.rloc
      g.hrloc g.y g.loc g.hloc g.zloc g.o g.xo g.w g.wx g.r
    refine h.mono subset_rfl (fun ω hω => ?_) hbound
    simpa [PrepOp.toPairStep, hplus] using hω

/-- **Every operation is witnessed with the uniform bound for `2 c`**; the weight of the
rotation gadgets is this bound. -/
theorem SurgeryOpV.witnessed [DecidableEq Loc] (hd : 1 ≤ d) {Δ : ℕ} (hΔ : 10 ≤ Δ) {c : ℝ}
    (hc : 36 ≤ c) (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1)
    (g : SurgeryOpV Ω Loc n d path slot p (uniformBound (2 * c) Δ p d)) :
    Witnessed path (fun _ => p) g.region g.toPairStep.step.fails
      (uniformBound (2 * c) Δ p d) := by
  rcases g with g | g | g
  · exact SurgeryOpU.witnessed hd hΔ hc hp hr g
  · exact (PrepOp.witnessed hd hΔ hc hp hr g).mono subset_rfl (fun _ h => h)
      (uniformBound_mono_c (by linarith) (by linarith) (by omega) hd hr)
  · exact g.gadget.witnessed_step

/-- The requirement of an operation holds when every slot is good; resets and rotations have
no requirement. -/
theorem SurgeryOpV.needs_of_good (g : SurgeryOpV Ω Loc n d path slot p β) (ω : Ω)
    (hgood : ∀ j, slot j ω = .good) : g.toPairStep.step.needs ω := by
  rcases g with g | g | g
  · exact g.needs_of_good ω hgood
  · simp only [SurgeryOpV.toPairStep, PrepOp.toPairStep]
    split_ifs <;> trivial
  · trivial

open scoped Classical in
/-- **§17.3.5 for programs with noisy preparations and rotated Hadamards.** The statement of
`universal_surgery_threshold` for programs of `SurgeryOpV`: resets by noisy preparation need no
hypothesis on a delivered state, and Hadamards are gadgets with a rotation. Magic states are
still delivered from slots satisfying `IsFactorySlot`. -/
theorem universal_surgery_threshold_prepared {Δ : ℕ} (hΔ : 10 ≤ Δ) {c cG cR ε₀ p : ℝ}
    (hc : 36 ≤ c) (hcG : 0 ≤ cG) (hcR : 0 ≤ cR) (hp : 0 < p)
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) (hε₀ : 0 < ε₀) (hq : 4 * 14865 * ε₀ ^ 2 < 1) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ d r : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        ∀ {Loc Ω : Type} [Fintype Loc] [DecidableEq Loc] [Fintype Ω]
          (path : Ω → Finset Loc) (μ : Ω → ℝ),
          (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (pathLaw path μ) (fun _ => p) →
          ∀ (n nT : ℕ) (slotRegion : Fin nT → Finset Loc)
            (slot : Fin nT → Ω → Distillation.Outcome)
            (prog : List (SurgeryOpV Ω Loc n d path slot p (uniformBound (2 * c) Δ p d))),
          (prog.length : ℝ) ≤ cG * N → nT ≤ N →
          (∀ j, IsFactorySlot path (fun _ => p) QRM15 3 ε₀
            (cR * uniformBound (2 * c) Δ p d) r (slotRegion j) (slot j)) →
          ∑ ω with RunWrong ((prog.map SurgeryOpV.toPairStep).map PairStep.lift) ω,
            μ ω ≤ ε := by
  obtain ⟨a, b, h⟩ := register_threshold (Δ := Δ) (c := 2 * c) (cG := cG) (cR := cR) (ε₀ := ε₀)
    (by omega) (by linarith) hcG hcR hp hr hε₀ hq
  refine ⟨a, b, fun N ε hN hε hε1 => ?_⟩
  obtain ⟨d, r, hd, hda, hra, hall⟩ := h N ε hN hε hε1
  refine ⟨d, r, hd, hda, hra, ?_⟩
  intro Loc Ω _ _ _ path μ hμ noise n nT slotRegion slot prog hG hT hslot
  refine hall path μ hμ noise n (d - 1) (prog.map SurgeryOpV.toPairStep)
    (fun k => (prog.get (Fin.cast (List.length_map _) k)).region) nT slotRegion slot
    (fun g hg ω hω => ?_) (by simpa using hG) hT (fun k => ?_) hslot
  · obtain ⟨g', -, rfl⟩ := List.mem_map.mp hg
    exact g'.needs_of_good ω hω
  · have := SurgeryOpV.witnessed hd hΔ hc hp.le hr (prog.get (Fin.cast (List.length_map _) k))
    simpa using this

end SurfaceComputation
