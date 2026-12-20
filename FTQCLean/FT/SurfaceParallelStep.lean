/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceParallelWitness
import FTQCLean.FT.SurfaceUniversalOps

/-!
# Parallel merges in the surface-code register

A program can mix the existing register operations with smooth and rough
merges whose Z scans use native fault locations. For the rough case the
input and output duality maps are ideal. Each conditional merge fixes both
embeddings before sampling the path and pays for both alternatives. Thus
even a condition correlated with the faults cannot pick a cheaper region
after observing the path.

The register conclusion is a branch law up to a scalar. The distribution
of records does not follow from this law alone. The original delivery and
factory assumptions remain in force.
-/

open Finset SurfaceComputation
open LatticeSurgery.Seam

namespace LatticeSurgery.Seam.Parallel

variable {Ω Loc : Type*} {n d nT : ℕ} {path : Ω → Finset Loc}
  {slot : Fin nT → Ω → Distillation.Outcome}

/-- A smooth merge, or its rough conjugate, in a fixed region. -/
structure Merge (Ω Loc : Type*) (d : ℕ) (path : Ω → Finset Loc) where
  rough : Bool
  emb : Operation (d - 1) (d - 1) ↪ Loc
  loc : Ω → Finset (Operation (d - 1) (d - 1))
  hloc : ∀ ω, (loc ω).map emb ⊆ path ω
  faults : Ω → Faults (d - 1) (d - 1)
  onPath : ∀ ω, (faults ω).On (loc ω)
  record : Ω → Record (d - 1) (d - 1)

noncomputable def Merge.step (g : Merge Ω Loc d path) :
    Step Ω (Early.Word (d - 1)) (incoming (d - 1)).codeSpace :=
  let s := correctedStep g.faults g.record
  if g.rough then s.conj (SurfaceDual.dual _) (fun _ h => SurfaceDual.dual_mem_codeSpace h)
  else s

theorem Merge.step_fails (g : Merge Ω Loc d path) : g.step.fails = fun ω => (g.faults ω).Fails := by
  unfold step
  split_ifs <;> rfl

theorem Merge.step_needs (g : Merge Ω Loc d path) (ω : Ω) : g.step.needs ω := by
  unfold step
  split_ifs <;> trivial

/-- The dual conjugation makes the ideal operation the XX parity projector. -/
theorem Merge.ideal_rough (g : Merge Ω Loc d path) (h : g.rough) (ω : Ω) :
    g.step.ideal ω = Pauli.measProj (Pauli.ofX (SurfaceDual.dualMask (d - 1)))
      (Time.Detector.localDecode (g.record ω).o) := by
  simp only [step, h, ↓reduceIte, Step.conj_ideal]
  exact SurfaceDual.dual_parityProj _

/-- Both possible implementations are specified on the same patch pair.
A fixed merge can use identical alternatives. -/
structure Choice (Ω Loc : Type*) (n d : ℕ) (path : Ω → Finset Loc) where
  i : Fin n
  j : Fin n
  ne : i ≠ j
  test : Ω → Prop
  dec : DecidablePred test
  yes : Merge Ω Loc d path
  no : Merge Ω Loc d path

noncomputable def Choice.pair (g : Choice Ω Loc n d path) : PairStep Ω n (d - 1) :=
  let _ := g.dec
  ⟨g.i, g.j, g.ne, Step.ite g.test g.yes.step g.no.step⟩

noncomputable def Choice.region [DecidableEq Loc] (g : Choice Ω Loc n d path) :=
  univ.map g.yes.emb ∪ univ.map g.no.emb

theorem Choice.needs (g : Choice Ω Loc n d path) (ω : Ω) : g.pair.step.needs ω := by
  simp only [pair, Step.ite]
  split_ifs <;> apply Merge.step_needs

theorem Choice.witnessed [DecidableEq Loc] (hd : 1 ≤ d) {p : ℝ}
    (hp : 0 ≤ p) (small : p < threshold) (g : Choice Ω Loc n d path) :
    Witnessed path (fun _ => p) g.region g.pair.step.fails
      (uniformBound 72 10 (effectiveRate p) d) := by
  have one (a : Merge Ω Loc d path) : Witnessed path (fun _ => p) (univ.map a.emb)
      a.step.fails (uniformBound 36 10 (effectiveRate p) d) := by
    rw [Merge.step_fails]
    exact witnessed_faults hd a.emb hp small a.loc a.hloc a.faults a.onPath
  refine ((one g.yes).or (fun _ => hp) (one g.no)).mono subset_rfl ?_ ?_
  · intro ω h
    simp only [pair, Step.ite] at h
    split_ifs at h
    · exact Or.inl h
    · exact Or.inr h
  · unfold uniformBound
    rw [clusterBound_add, ← add_mul]
    norm_num

/-- The existing universal register program can use the new merge gadget
at any step. All the supplied operations and layouts are fixed up front. -/
abbrev Instruction (Ω Loc : Type*) (n d : ℕ) (path : Ω → Finset Loc)
    (slot : Fin nT → Ω → Distillation.Outcome) :=
  SurgeryOpU Ω Loc n d path slot ⊕ Choice Ω Loc n d path

noncomputable def Instruction.pair : Instruction Ω Loc n d path slot → PairStep Ω n (d - 1)
  | .inl g => g.toPairStep
  | .inr g => g.pair

noncomputable def Instruction.region [DecidableEq Loc] :
    Instruction Ω Loc n d path slot → Finset Loc
  | .inl g => g.region
  | .inr g => g.region

theorem Instruction.needs (g : Instruction Ω Loc n d path slot) (ω : Ω)
    (ok : ∀ j, slot j ω = .good) : g.pair.step.needs ω := by
  cases g with
  | inl a => exact a.needs_of_good ω ok
  | inr a => exact a.needs ω

private theorem le_effectiveRate {p : ℝ} (hp : 0 ≤ p) (small : p < threshold) :
    p ≤ effectiveRate p := by
  have hq : 0 ≤ effectiveRate p := Real.sqrt_nonneg _
  have hq1 : effectiveRate p ≤ 1 := by
    have hs : Real.sqrt (effectiveRate p) ≤ 1 := by
      nlinarith [rate_lt_one hp small, Real.sqrt_nonneg (effectiveRate p),
        Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)]
    nlinarith [Real.sq_sqrt hq, Real.sqrt_nonneg (effectiveRate p)]
  have h := pow_le_pow_of_le_one hq hq1 (show 1 ≤ 4 by decide)
  rw [pow_one, effectiveRate_pow hp] at h
  linarith

theorem Instruction.witnessed [DecidableEq Loc] (hd : 1 ≤ d) {p : ℝ}
    (hp : 0 ≤ p) (small : p < threshold) (g : Instruction Ω Loc n d path slot) :
    Witnessed path (fun _ => p) g.region g.pair.step.fails
      (uniformBound 72 10 (effectiveRate p) d) := by
  cases g with
  | inr a => exact a.witnessed hd hp small
  | inl a =>
    obtain ⟨F, reg, hit, cost⟩ := SurgeryOpU.witnessed hd (Δ := 10) le_rfl (c := 36) le_rfl
      (p := effectiveRate p) (Real.sqrt_nonneg _) (by exact_mod_cast rate_lt_one hp small) a
    refine ⟨F, reg, hit, ?_⟩
    rw [show (72 : ℝ) = 2 * 36 by norm_num]
    exact (F.enumerator_mono (fun _ => hp) (fun _ => le_effectiveRate hp small)).trans cost

open scoped Classical in
/-- Uniform register branch guarantee at logarithmic distance. All the
parallel merges and their alternative layouts are included in the same
local-stochastic law as the other operations and the supplied factories.
The failure event tests the operator on the entire register code space. -/
theorem register_branch_threshold {cG cR ε₀ p : ℝ} (hcG : 0 ≤ cG) (hcR : 0 ≤ cR)
    (hp : 0 < p) (small : p < threshold) (hε₀ : 0 < ε₀) (hq : 4 * 14865 * ε₀ ^ 2 < 1) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ d r : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        ∀ {Loc Ω : Type} [Fintype Loc] [DecidableEq Loc] [Fintype Ω]
          (path : Ω → Finset Loc) (μ : Ω → ℝ),
          (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (pathLaw path μ) (fun _ => p) →
          ∀ (n nT : ℕ) (slotRegion : Fin nT → Finset Loc)
            (slot : Fin nT → Ω → Distillation.Outcome)
            (prog : List (Instruction Ω Loc n d path slot)),
          (prog.length : ℝ) ≤ cG * N → nT ≤ N →
          (∀ j, IsFactorySlot path (fun _ => p) QRM15 3 ε₀
            (cR * uniformBound 72 10 (effectiveRate p) d) r (slotRegion j) (slot j)) →
          ∑ ω with RunWrong (prog.map fun g => g.pair.lift) ω, μ ω ≤ ε := by
  have hRate : 0 < effectiveRate p := by unfold effectiveRate; positivity
  obtain ⟨a, b, h⟩ := surface_threshold_at_rate hp.le (Δ := 10) (c := 72)
    (by decide) (by norm_num) hcG hcR hRate (by exact_mod_cast rate_lt_one hp.le small) hε₀ hq
  refine ⟨a, b, fun N ε hN hε hε1 => ?_⟩
  obtain ⟨d, r, hd, hda, hra, hall⟩ := h N ε hN hε hε1
  refine ⟨d, r, hd, hda, hra, ?_⟩
  intro Loc Ω _ _ _ path μ hμ noise n nT slotRegion slot prog hG hT hslot
  let l := prog.map fun g => g.pair.lift
  let region (i : Fin l.length) := (prog.get (Fin.cast (List.length_map _) i)).region
  have needs : ∀ g ∈ l, ∀ ω, (∀ j, slot j ω = .good) → g.needs ω := by
    intro g hg ω good
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hg
    exact a.needs ω good
  refine hall path μ hμ noise (Computation.ofSteps l region nT slotRegion slot needs)
    ?_ hT ?_ hslot
  · simpa [Computation.ofSteps, l] using hG
  · intro i
    simp only [Computation.ofSteps, l, region, List.get_eq_getElem, List.getElem_map,
      PairStep.lift_fails]
    exact Instruction.witnessed hd hp.le small _

end LatticeSurgery.Seam.Parallel
