/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Register.Parallel.Witness
import FTQCLean.FT.Surface.Universal.Ops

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
      (Frontier.label (g.record ω).o) := by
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
  ⟨g.i, g.j, g.ne,
    { op := fun ω => if g.test ω then g.yes.step.op ω else g.no.step.op ω
      ideal := fun ω => if g.test ω then g.yes.step.ideal ω else g.no.step.ideal ω
      fails := fun ω => if g.test ω then g.yes.step.fails ω else g.no.step.fails ω
      needs := fun ω => if g.test ω then g.yes.step.needs ω else g.no.step.needs ω
      law := fun ω hf hn => by
        by_cases h : g.test ω
        · simp only [h, ↓reduceIte] at hf hn ⊢; exact g.yes.step.law ω hf hn
        · simp only [h, ↓reduceIte] at hf hn ⊢; exact g.no.step.law ω hf hn
      maps := fun ω ψ hψ => by
        by_cases h : g.test ω
        · simp only [h, ↓reduceIte]; exact g.yes.step.maps ω ψ hψ
        · simp only [h, ↓reduceIte]; exact g.no.step.maps ω ψ hψ }⟩

noncomputable def Choice.region [DecidableEq Loc] (g : Choice Ω Loc n d path) :=
  univ.map g.yes.emb ∪ univ.map g.no.emb

theorem Choice.needs (g : Choice Ω Loc n d path) (ω : Ω) : g.pair.step.needs ω := by
  simp only [pair]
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
    simp only [pair] at h
    split_ifs at h
    · exact Or.inl h
    · exact Or.inr h
  · rw [uniformBound_add]
    norm_num

theorem le_effectiveRate {p : ℝ} (hp : 0 ≤ p) (small : p < threshold) :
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

end LatticeSurgery.Seam.Parallel
