/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.PatchRotation.General

/-!
# Code-deformation steps on a structured qubit type

A round of a code deformation is certified by spans (`CodeDeformation.SpanStep`) on the register
`Fin n`. Here the generators, the logical representatives and the measured operators are given on
any finite qubit type `κ`. `CodeDeformation.stageOf` and `CodeDeformation.roundOf` are the
corresponding stage and round on the register `Fin (Fintype.card κ)`; the transport
`CodeDeformation.tv` preserves overlaps and spans.

## Main results

* `CodeDeformation.spanStep_stageOf`: span conditions on `κ` give a `SpanStep` on the register.
* `CodeDeformation.stepOK_stageOf`: the corresponding certified step.
-/

open Matrix

namespace CodeDeformation

/-! ### Protocols on a structured qubit type -/

section Structured

variable {κ : Type*} [Fintype κ]

/-- A vector on a finite qubit type `κ`, transported to the enumerated register
`Fin (Fintype.card κ)`. -/
noncomputable def tv (v : κ → F2) : Fin (Fintype.card κ) → F2 :=
  v ∘ (Fintype.equivFin κ).symm

/-- The transport preserves the symplectic pairing of `X`- and `Z`-type supports. -/
theorem tv_dotProduct (u v : κ → F2) : tv u ⬝ᵥ tv v = u ⬝ᵥ v := by
  simp only [dotProduct, tv, Function.comp]
  exact Equiv.sum_comp (Fintype.equivFin κ).symm fun x => u x * v x

/-- The transport is additive. -/
theorem tv_add (u v : κ → F2) : tv (u + v) = tv u + tv v := rfl

/-- The transport of zero. -/
theorem tv_zero : tv (0 : κ → F2) = 0 := rfl

/-- The transport carries spans to spans. -/
theorem tv_mem_span {L : List (κ → F2)} {v : κ → F2}
    (h : v ∈ Submodule.span F2 {u | u ∈ L}) :
    tv v ∈ Submodule.span F2 {u | u ∈ L.map tv} := by
  let f : (κ → F2) →ₗ[F2] Fin (Fintype.card κ) → F2 :=
    LinearMap.funLeft F2 F2 (Fintype.equivFin κ).symm
  have hs : {u | u ∈ L.map tv} = f '' {u | u ∈ L} := by
    ext w
    simp only [Set.mem_ofPred_eq, List.mem_map, Set.mem_image]
    rfl
  rw [hs, Submodule.span_image]
  exact Submodule.mem_map_of_mem h

/-- The stage on the enumerated register with the generators `gens` and the logical
representatives `logical` given on the qubit type `κ`. -/
noncomputable def stageOf (gens : Bool → List (κ → F2)) (logical : Bool → κ → F2) :
    Stage (Fintype.card κ) :=
  ⟨fun τ => (gens τ).map tv, fun τ => tv (logical τ)⟩

/-- The round on the enumerated register measuring the operators `meas` of type `typ` given on
the qubit type `κ`. -/
noncomputable def roundOf (typ : Bool) (meas : List (κ → F2)) : Round (Fintype.card κ) :=
  ⟨typ, meas.map tv⟩

/-- The span condition for vectors on `κ`: `y + x` lies in the span of the generators `gens τ` and,
when `τ` is the measured type `typ`, of the measured operators; when it is not, `y` commutes with
every measured operator. -/
def SpanOn (typ : Bool) (meas : List (κ → F2)) (gens : Bool → List (κ → F2)) (τ : Bool)
    (x y : κ → F2) : Prop :=
  y + x ∈ Submodule.span F2 {u | u ∈ gens τ ++ (if τ = typ then meas else [])} ∧
    (τ ≠ typ → ∀ m ∈ meas, y ⬝ᵥ m = 0)

variable {typ : Bool} {meas : List (κ → F2)} {gens gens' : Bool → List (κ → F2)}
  {logical logical' : Bool → κ → F2}

/-- A span condition on `κ` gives one on the enumerated register. -/
theorem SpanOn.tv_add_mem_combSpan {τ : Bool} {x y : κ → F2} (h : SpanOn typ meas gens τ x y) :
    tv x + tv y ∈ combSpan (roundOf typ meas) (stageOf gens logical) τ ∧
      (τ ≠ typ → ∀ m ∈ (roundOf typ meas).meas, tv y ⬝ᵥ m = 0) := by
  refine ⟨?_, fun hτ m hm => ?_⟩
  · have h1 := tv_mem_span h.1
    rw [List.map_append, apply_ite (List.map tv), List.map_nil, tv_add, add_comm] at h1
    exact h1
  · obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
    rw [tv_dotProduct]
    exact h.2 hτ m' hm'

/-- **Span conditions on `κ` certify the round on the enumerated register**: every new generator,
and the new logical representative relative to the old one, satisfies `SpanOn`. -/
theorem spanStep_stageOf (h : ∀ τ, (∀ y ∈ gens' τ, SpanOn typ meas gens τ 0 y) ∧
    SpanOn typ meas gens τ (logical τ) (logical' τ)) :
    SpanStep (roundOf typ meas) (stageOf gens logical) (stageOf gens' logical') := by
  intro τ
  refine ⟨fun y hy => ?_, (h τ).2.tv_add_mem_combSpan⟩
  obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
  have := ((h τ).1 y' hy').tv_add_mem_combSpan (logical := logical)
  rwa [tv_zero, zero_add] at this

/-- **A step certified by spans on `κ` is a certified step on the enumerated register.** -/
theorem stepOK_stageOf (h : ∀ τ, (∀ y ∈ gens' τ, SpanOn typ meas gens τ 0 y) ∧
    SpanOn typ meas gens τ (logical τ) (logical' τ)) :
    StepOK (roundOf typ meas) (stageOf gens logical) (stageOf gens' logical')
      (spanCert (roundOf typ meas) (stageOf gens logical) (stageOf gens' logical')) :=
  stepOK_spanCert (spanStep_stageOf h)

end Structured

end CodeDeformation
