import FTQCLean.FT.SurfaceFactoryStatic

/-! A public-client regression on both sides of the compiler. -/

open Finset Matrix LatticeSurgery LatticeSurgery.Seam.Parallel SurfaceComputation
  SurfaceGrowth SurfaceDelivery Register Register.Logical Register.Factory

namespace SurfaceFactoryThresholdTest

-- The logical branch uses H, T and CNOT before feedback. Both measurement
-- bits are returned. Even the selected second gate depends on the first bit.
private def program : Circuit 2 (F2 × F2) 6 :=
  .gate (.had 0) <| .gate (.phase 0) <| .gate (.cnot 0 1 (by decide)) <|
    .measure 0 fun b =>
    .gate (if b = 0 then .had 1 else .phase 1) <|
    .measure 1 fun c => .output (b, c)

private def selectSite : Act 3 → Fin 1 := fun _ => 0

-- K = 1, r = 1. Every site grows all 45 leaves from d = 2 to d = 3
-- and runs the three physical 15-to-1 attempts. Use every marked
-- data location for both X and Z, flip marked reports and readouts,
-- and substitute encoded zero for damaged injections.
private abbrev Loc := Layout.Locations 0 1 1 48 1
private abbrev Seed := Finset Loc

private noncomputable def marks : Layout.Marks Seed Loc 2 where
  merge _ _ := ⟨fun _ => [], 0, 0⟩
  x _ _ := true
  z _ _ := true
  read _ _ := true
  damaged _ _ := Target.ket 1 .zero

example : Fintype.card Loc ≤ 48 * ((3 ^ 1) ^ 4 * (0 + 1 + 10012 * (1 + 2) ^ 4)) :=
  Layout.volume 0 1 1 48 1

open scoped Classical in
private theorem physical_bound {p : ℝ} (hp : 0 ≤ p) (small : p < cutoff 1)
    {w : Seed → ℝ} (noise : IsLocalStochastic w (fun _ => p))
    {ψ : State 2} (unit : mass ψ = 1) :
    IsProbDist (Layout.output program selectSite id marks w ψ) ∧
      IsProbDist (program.law ψ) ∧
      statDist (Layout.output program selectSite id marks w ψ) (program.law ψ) ≤
        48 * (cost p 3 + factoryBound 15 3 3 (injWeight 1 p) (1146 * cost p 3) 1) := by
  have law : pathLaw id w = w := by funext Φ; simp [pathLaw, sum_filter]
  obtain ⟨hs, hg, -⟩ := below zero_le_one hp small
  have h := Factory.output_bound hp hs hg noise.nonneg (by rwa [law])
    program selectSite (Layout.grid id marks) unit
  norm_num [Layout.output] at h ⊢
  exact h

-- This example has no assumptions on factory delivery or noise. All
-- positive-weight private records contribute to the final distribution.
open scoped Classical in
example :
    statDist (Layout.output program selectSite id marks
      (faultWeight fun _ => 0) (Logical.ket 0)) (program.law (Logical.ket 0)) = 0 := by
  have norm : mass (Logical.ket (0 : Logical.Bits 2)) = 1 := by
    simp [mass, Logical.ket, Pi.single_apply]
  have noise : IsLocalStochastic (faultWeight fun _ : Loc => 0) (fun _ => 0) :=
    isLocalStochastic_faultWeight (fun _ => le_rfl) (fun _ => zero_le_one)
  have b := (physical_bound le_rfl (cutoff_pos zero_le_one) noise norm).2.2
  apply le_antisymm _ (statDist_nonneg ..)
  simpa [cost, uniformBound, clusterBound, effectiveRate, injWeight, factoryBound] using b

end SurfaceFactoryThresholdTest
