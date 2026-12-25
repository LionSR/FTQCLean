/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceRoughWitness

/-!
# Gadgets with an outgoing-state law, composed as operators

A gadget of a surface-code computation (Gottesman, §17.3.5) acts on a register `V` with a code
space `S`: on run `ω` it applies the operator `op ω`, and `ideal ω` is the ideal logical
operation selected by the classical record of the run (for a merge, the projector onto the
decoded outcome). The **law** of the gadget says that on every run on which it does not fail, and
on which its prerequisite holds, it acts on `S` as a scalar multiple of `ideal ω`, and that
`ideal ω` maps `S` into itself.

* `SurfaceComputation.Step`: a gadget with its failure event, its prerequisite and its law.
* `SurfaceComputation.Step.run_law`: a sequence of steps none of which fails acts on `S` as a
  scalar multiple of the composite ideal operation.
* `SurfaceComputation.capProblem`, `cap_distGE`: the decoding problem of `X` errors on two
  `surfaceCode m` patches; an undetected error that is not a stabilizer of both patches has
  weight at least `m + 1`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.3.3 to §17.3.5.
-/

open Finset Matrix
open ComposableFT (clusterBound)

namespace SurfaceComputation

/-! ### Gadgets composed as operators -/

section Steps

variable {Ω V : Type*} [Fintype V] [DecidableEq V]

/-- **A gadget with an outgoing-state law** on the register `V` with code space `S`. -/
structure Step (Ω V : Type*) [Fintype V] [DecidableEq V] (S : Submodule ℂ (V → ℂ)) where
  /-- The operator applied on run `ω` (a Kraus operator selected by the outcomes of the run). -/
  op : Ω → Matrix V V ℂ
  /-- The ideal logical operation selected by the classical record of run `ω`. -/
  ideal : Ω → Matrix V V ℂ
  /-- The failure event of the gadget. -/
  fails : Ω → Prop
  /-- A prerequisite of the gadget, e.g. that the magic state it consumes is good. -/
  needs : Ω → Prop
  /-- **The law**: if the gadget does not fail and its prerequisite holds, it acts on the code
  space as a scalar multiple of its ideal operation. -/
  law : ∀ ω, ¬ fails ω → needs ω → ∃ κ : ℂ, ∀ ψ ∈ S, op ω *ᵥ ψ = κ • (ideal ω *ᵥ ψ)
  /-- The ideal operation maps the code space into itself. -/
  maps : ∀ ω, ∀ ψ ∈ S, ideal ω *ᵥ ψ ∈ S

variable {S : Submodule ℂ (V → ℂ)}

namespace Step

/-- The operator applied by a sequence of steps, the head of the list first. -/
def runOp : List (Step Ω V S) → Ω → Matrix V V ℂ
  | [], _ => 1
  | g :: l, ω => runOp l ω * g.op ω

/-- The composite ideal operation, the head of the list first. -/
def runIdeal : List (Step Ω V S) → Ω → Matrix V V ℂ
  | [], _ => 1
  | g :: l, ω => runIdeal l ω * g.ideal ω

theorem runIdeal_maps : ∀ (l : List (Step Ω V S)) (ω : Ω), ∀ ψ ∈ S, runIdeal l ω *ᵥ ψ ∈ S
  | [], _, ψ, hψ => by simpa [runIdeal] using hψ
  | g :: l, ω, ψ, hψ => by
    rw [runIdeal, ← Matrix.mulVec_mulVec]
    exact runIdeal_maps l ω _ (g.maps ω ψ hψ)

/-- **Composition of outgoing-state laws.** If no step of the sequence fails and every
prerequisite holds, the sequence acts on the code space as a scalar multiple of the composite
ideal operation. -/
theorem run_law : ∀ (l : List (Step Ω V S)) (ω : Ω), (∀ g ∈ l, ¬ g.fails ω ∧ g.needs ω) →
    ∃ κ : ℂ, ∀ ψ ∈ S, runOp l ω *ᵥ ψ = κ • (runIdeal l ω *ᵥ ψ)
  | [], _, _ => ⟨1, fun ψ _ => by simp [runOp, runIdeal]⟩
  | g :: l, ω, h => by
    obtain ⟨κ₁, h₁⟩ := g.law ω (h g List.mem_cons_self).1 (h g List.mem_cons_self).2
    obtain ⟨κ₂, h₂⟩ := run_law l ω fun g' hg' => h g' (List.mem_cons_of_mem _ hg')
    refine ⟨κ₁ * κ₂, fun ψ hψ => ?_⟩
    rw [runOp, runIdeal, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h₁ ψ hψ,
      Matrix.mulVec_smul, h₂ _ (g.maps ω ψ hψ), smul_smul]

end Step

end Steps

/-! ### Memory and merge steps on two surface-code patches -/

section Seam

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Noise LatticeSurgery.Seam.Time
  LatticeSurgery.Seam.Time.Detector
open LatticeSurgery.Seam.Persistent (shift)

variable {m T : ℕ} {Ω : Type*}

/-! #### A witnessed memory step (code capacity) -/

/-- The inherited `Z` checks of the two patches, as one block-diagonal check matrix. -/
def capH (m : ℕ) : Matrix (OldZ m) (Patches m) F2 :=
  Matrix.fromBlocks (hgpHZ (openRepCheck m) (openRepCheck m)) 0 0
    (hgpHZ (openRepCheck m) (openRepCheck m))

/-- The observables: their product vanishes exactly on `X` stabilizers of both patches. -/
noncomputable def capL (m : ℕ) :
    Matrix (Fin (Module.finrank F2 (surfaceCode m).C_X.dual) ⊕
      Fin (Module.finrank F2 (surfaceCode m).C_X.dual)) (Patches m) F2 :=
  Matrix.fromBlocks (surfaceCode m).xLogicalMatrix 0 0 (surfaceCode m).xLogicalMatrix

/-- **The code-capacity decoding problem of the two patches** for `X` errors. -/
noncomputable def capProblem (m : ℕ) :
    DistProblem (OldZ m) (Fin (Module.finrank F2 (surfaceCode m).C_X.dual) ⊕
      Fin (Module.finrank F2 (surfaceCode m).C_X.dual)) (Patches m) :=
  ⟨capH m, capL m⟩

noncomputable instance (m : ℕ) : DecidableRel (capProblem m).adjGraph.Adj :=
  DistProblem.instDecidableRelAdjGraph _

theorem capH_mulVec (e : Early.Word m) : capH m *ᵥ e = Early.oldWord e := by
  rw [Early.oldWord_blocks]
  funext j
  rcases j with j | j <;>
    simp [capH, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]

private theorem halves (x : Early.Word m) : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by
  funext q
  cases q <;> rfl

theorem capL_mulVec_eq_zero_iff (x : Early.Word m) :
    capL m *ᵥ x = 0 ↔ x ∘ Sum.inl ∈ (surfaceCode m).C_X ∧ x ∘ Sum.inr ∈ (surfaceCode m).C_X := by
  rw [← CSSCode.xLogicalMatrix_mulVec_eq_zero_iff, ← CSSCode.xLogicalMatrix_mulVec_eq_zero_iff]
  have e : capL m *ᵥ x = Sum.elim ((surfaceCode m).xLogicalMatrix *ᵥ (x ∘ Sum.inl))
      ((surfaceCode m).xLogicalMatrix *ᵥ (x ∘ Sum.inr)) := by
    funext j
    rcases j with j | j <;>
      simp [capL, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]
  rw [e]
  constructor
  · intro h
    exact ⟨funext fun j => congrFun h (.inl j), funext fun j => congrFun h (.inr j)⟩
  · rintro ⟨h1, h2⟩
    funext j
    rcases j with j | j
    · exact congrFun h1 j
    · exact congrFun h2 j

/-- An `X` error whose two halves are `X` stabilizers is a stabilizer of the two patches. -/
theorem ofX_mem_incoming {x : Early.Word m} (h1 : x ∘ Sum.inl ∈ (surfaceCode m).C_X)
    (h2 : x ∘ Sum.inr ∈ (surfaceCode m).C_X) : Pauli.ofX x ∈ incoming m := by
  refine StabCode.mem_sumBlock.mpr ⟨_, CSSCode.ofX_mem_toStabCode h1, _,
    CSSCode.ofX_mem_toStabCode h2, ?_⟩
  ext1
  · funext q; cases q <;> rfl
  · funext q; cases q <;> rfl
  · rfl

/-- The code-capacity problem has distance `m + 1`: an `X` error invisible to the inherited
checks that is not a stabilizer of both patches has weight at least `m + 1`. -/
theorem cap_distGE (m : ℕ) : (capProblem m).DistGE (m + 1) := by
  intro x ⟨hH, hL⟩
  change capH m *ᵥ x = 0 at hH
  change capL m *ᵥ x ≠ 0 at hL
  rw [capH_mulVec, Early.oldWord_blocks] at hH
  have hd : (surfaceCode m).XDistGE (m + 1) :=
    CSSCode.le_xDistance_iff.mp (by rw [xDistance_surfaceCode])
  have dual (y : SurfaceQubit m → F2) (hy : hgpHZ (openRepCheck m) (openRepCheck m) *ᵥ y = 0) :
      y ∈ (surfaceCode m).C_Z.dual := by
    rwa [surfaceCode, CSSCode.hgp, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
      LinearCode.mem_ofCheck]
  have hw : hammingNorm x = hammingNorm (x ∘ Sum.inl) + hammingNorm (x ∘ Sum.inr) := by
    simp [hammingNorm, Finset.card_filter, Fintype.sum_sum_type]
  by_contra hsmall
  push Not at hsmall
  apply hL
  rw [capL_mulVec_eq_zero_iff]
  exact ⟨hd _ (dual _ (funext fun j => congrFun hH (.inl j))) (by omega),
    hd _ (dual _ (funext fun j => congrFun hH (.inr j))) (by omega)⟩

end Seam

end SurfaceComputation
