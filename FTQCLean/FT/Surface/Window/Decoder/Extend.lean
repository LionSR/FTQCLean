/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Decoder.Splice

/-!
# An irreversible commit with lookahead

Suppose the previous commitments still extend to some global minimum.
Freeze them, fit the detector rows through a buffer, and commit the
first slice of the fit. A discrepancy with a global minimum can be
exchanged on a whole component. If it reaches the far edge there is
a large connected one-third faulty set. Otherwise the exchange is exact,
preserves global minimality and keeps all earlier commitments.

The global solution is an existential invariant in this argument.
The local solver need never choose the same representative in a tie.
-/

open Finset Matrix

namespace SurfaceComputation.Window

variable {J O V : Type} [Fintype J] [Fintype O] [Fintype V]
  {P : DistProblem J O V}

/-- Minimum weight for a particular record, including consistency. -/
def Optimal (P : DistProblem J O V) (y : J → F2) (g : V → F2) : Prop :=
  P.H *ᵥ g = y ∧ ∀ a, P.H *ᵥ a = y → hammingNorm g ≤ hammingNorm a

namespace Band

variable (B : Band P)

def Agrees (i : ℕ) (u g : V → F2) : Prop := ∀ v, B.time v < i → u v = g v

def Fits (n : ℕ) (y : J → F2) (u : V → F2) : Prop :=
  ∀ j, B.row j < n → (P.H *ᵥ u) j = y j

/-- The past is frozen and the objective includes its constant weight. -/
def Best (i n : ℕ) (y : J → F2) (u : V → F2) : Prop :=
  B.Fits n y u ∧ ∀ a, B.Agrees i u a → B.Fits n y a → hammingNorm u ≤ hammingNorm a

def Extendible (i : ℕ) (y : J → F2) (u : V → F2) : Prop :=
  ∃ g, Optimal P y g ∧ B.Agrees i u g

variable [DecidableEq V] {B} {b i : ℕ} {f g u : V → F2}

private theorem improve
    (sparse : ¬ Dense P b f)
    (best : B.Best i (i + b + 1) (P.H *ᵥ f) u)
    (opt : Optimal P (P.H *ᵥ f) g) (agr : B.Agrees i u g)
    {v : V} (hv : B.time v = i) (diff : u v ≠ g v) :
    ∃ a, Optimal P (P.H *ᵥ f) a ∧ u v = a v ∧ ∀ x, u x = g x → u x = a x := by
  let S := F2.support f ∪ F2.support g ∪ F2.support u
  have hf : F2.support f ⊆ S := (subset_union_left.trans subset_union_left)
  have hg : F2.support g ⊆ S := (subset_union_right.trans subset_union_left)
  have hu : F2.support u ⊆ S := subset_union_right
  have hit : v ∈ S := by
    by_cases e : g v = 0
    · exact hu (F2.mem_support.mpr (by rwa [← e]))
    exact hg (F2.mem_support.mpr e)
  obtain ⟨C, sub, conn, iso, vc⟩ := component P.adjGraph hit
  have hgf : hammingNorm g ≤ hammingNorm (Finset.piecewise C f g) := by
    apply opt.2
    funext j
    exact (exchange iso hf hg (congrFun opt.1.symm j)).trans (congrFun opt.1 j)
  have hug : hammingNorm u ≤ hammingNorm (Finset.piecewise C g u) := by
    refine best.2 _ ?_ ?_
    · intro x hx
      by_cases h : x ∈ C <;> simp [Finset.piecewise, h, agr x hx]
    intro j hj
    exact (exchange iso hg hu ((congrFun opt.1 j).trans (best.1 j hj).symm)).trans (best.1 j hj)
  have small : C.card < b :=
    lt_of_not_ge fun large => sparse ⟨C, large, conn, third sub hgf hug⟩
  have same : P.H *ᵥ Finset.piecewise C u g = P.H *ᵥ f := by
    refine Eq.trans ?_ opt.1
    funext j
    by_cases hj : B.row j < i + b + 1
    · exact exchange iso hu hg ((best.1 j hj).trans (congrFun opt.1.symm j))
    apply check_outside
    intro x hx
    by_contra nz
    have := (B.span j x nz).2
    have := B.diameter conn vc hx
    omega
  have cheap := (replace_le C u g).mpr ((compare C u g).mp hug)
  refine ⟨Finset.piecewise C u g, ⟨same, fun a ha => cheap.trans (opt.2 a ha)⟩, ?_, ?_⟩
  · simp [Finset.piecewise, vc]
  intro x e
  simp [Finset.piecewise, e]

theorem commit (sparse : ¬ Dense P b f)
    (best : B.Best i (i + b + 1) (P.H *ᵥ f) u)
    (ext : B.Extendible i (P.H *ᵥ f) u) :
    B.Extendible (i + 1) (P.H *ᵥ f) u := by
  have many (S : Finset V) (times : ∀ v ∈ S, B.time v = i) :
      ∃ g, Optimal P (P.H *ᵥ f) g ∧ B.Agrees i u g ∧ ∀ v ∈ S, u v = g v := by
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨g, o, a⟩ := ext
      exact ⟨g, o, a, by simp⟩
    | @insert v S _ ih =>
      obtain ⟨g, o, a, e⟩ := ih fun x h => times x (mem_insert_of_mem h)
      by_cases h : u v = g v
      · exact ⟨g, o, a, (forall_mem_insert _ _ _).mpr ⟨h, e⟩⟩
      obtain ⟨w, ow, eq, keep⟩ := improve sparse best o a (times v (mem_insert_self ..)) h
      exact ⟨w, ow, fun x hx => keep x (a x hx),
        (forall_mem_insert _ _ _).mpr ⟨eq, fun x hx => keep x (e x hx)⟩⟩
  obtain ⟨g, o, a, e⟩ := many (univ.filter fun v => B.time v = i)
    (fun _ h => (mem_filter.mp h).2)
  refine ⟨g, o, ?_⟩
  intro x hx
  by_cases h : B.time x < i
  · exact a x h
  exact e x (mem_filter.mpr ⟨mem_univ _, by omega⟩)

end Band

end SurfaceComputation.Window
