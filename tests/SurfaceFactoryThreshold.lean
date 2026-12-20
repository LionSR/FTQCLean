import FTQCLean.FT.SurfaceCodeWaitingThreshold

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
-- and put Pauli faults on both outputs of marked encoder CNOTs.
private abbrev Loc := Raw.Locations 1 1 48 1
private abbrev Seed := Finset Loc

private noncomputable def marks : Raw.Marks Seed Loc 2 where
  merge _ _ := ⟨fun _ => [], 0, 0⟩
  x _ _ := true
  z _ _ := true
  read _ _ := true
  encoder _ _ := ((1, 0), (1, 1))

-- One operation and three memory pairs for each of the 1,146
-- addresses in a candidate, plus 15 × 1,146 storage ports. No memory
-- port reuses the active region.
example : Fintype.card ActiveAddr = 1146 ∧ Fintype.card Addr = 21774 :=
  ⟨active_card, addr_card⟩

example (q : Fin 6) :
    ∃! i : Fin 3, ∃ h : 2 * i.val + 1 < 6,
      Cycle.left 6 i h = q ∨ Cycle.right 6 i h = q := Cycle.covers q

open scoped Classical in
example (c : Retry) (a : ActiveAddr) (i : Fin 3) :
    let e : Layout.Tree 9 1 1 ↪ Loc :=
      (Layout.right _ _).trans (Layout.fix ((0 : Fin 48), (0 : Fin 1)))
    let D := Layout.node id (Raw.values id marks) (r := 0) e c
    Disjoint (D (.inl (a, 0))).region (D (.inl (a, i.succ))).region := by
  intro e D
  exact Layout.node_disjoint id (Raw.values id marks) (r := 0) e c fun h =>
    Fin.succ_ne_zero i (congrArg Prod.snd (Sum.inl.inj h.symm))

example (u : Label) : 34 ≤ Hold.delay u ∧ Hold.delay u ≤ 1070 := Hold.delay_bounds u

example {u v : Label} (ne : u ≠ v) (i : Fin (Hold.delay u)) (j : Fin (Hold.delay v)) :
    Hold.address u i ≠ Hold.address v j := Hold.separate ne i j

example {m : ℕ} (D : Addr → Device m) {s : Label → Option (Patch m)} {u : Label}
    (lost : s u = none) (z : (Hold.check D s).Tape) :
    (Hold.check D s).value z = none ∧ (Hold.check D s).weight z =
      (candidate D (fun v => (s v).getD (resetZero m))).weight z :=
  ⟨Hold.check_erase D lost z, Hold.check_weight D s z⟩

-- On the actual joint trial records, an erased child rejects the
-- corresponding attempt and needs a failed port from its own waiting interval.
example {Ω A : Type} {path : Ω → Finset A} {K r : ℕ} {N₀ : ℝ}
    (D : Retry → Node path (K + 1)) (C : Retry → Label → Plant path N₀ K r)
    (c : Retry) (u : Label) (t : Draw.Observed (Plant.records D C))
    (lost : Plant.Lost D C c u t) :
    Plant.Reject D C c t ∧
      ∃ i, (D c (Hold.address u i)).Bad (Draw.seed (Plant.records D C) t) :=
  ⟨Plant.lost_reject D C c u t lost, Plant.lost_cause D C c u t lost⟩

example : Fintype.card Loc ≤ 48 * ((3 ^ 1) ^ 4 * (10 + 190012 * (1 + 2) ^ 4)) :=
  Layout.volume 9 1 1 48 1

open scoped Classical in
private theorem physical_bound {p : ℝ} (hp : 0 ≤ p) (small : p < cutoff 10)
    {w : Seed → ℝ} (noise : IsLocalStochastic w (fun _ => p))
    {ψ : State 2} (unit : mass ψ = 1) :
    IsProbDist (Raw.output program selectSite id marks w ψ) ∧
      IsProbDist (program.law ψ) ∧
      statDist (Raw.output program selectSite id marks w ψ) (program.law ψ) ≤
        48 * (cost p 3 + factoryBound 15 3 3 (injWeight 10 p) (21774 * cost p 3) 1) := by
  have law : pathLaw id w = w := by funext Φ; simp [pathLaw, sum_filter]
  obtain ⟨hs, hg, -⟩ := below (by norm_num : (0 : ℝ) ≤ 10) hp small
  have h := Factory.output_bound hp hs hg noise.nonneg (by rwa [law])
    program selectSite (Layout.grid id (Raw.values id marks)) unit
  norm_num [Raw.output, Layout.output] at h ⊢
  exact h

-- This example has no assumptions on factory delivery or noise. All
-- positive-weight private records contribute to the final distribution.
open scoped Classical in
example :
    statDist (Raw.output program selectSite id marks
      (faultWeight fun _ => 0) (Logical.ket 0)) (program.law (Logical.ket 0)) = 0 := by
  have norm : mass (Logical.ket (0 : Logical.Bits 2)) = 1 := by
    simp [mass, Logical.ket, Pi.single_apply]
  have noise : IsLocalStochastic (faultWeight fun _ : Loc => 0) (fun _ => 0) :=
    isLocalStochastic_faultWeight (fun _ => le_rfl) (fun _ => zero_le_one)
  have b := (physical_bound le_rfl Raw.threshold_pos noise norm).2.2
  apply le_antisymm _ (statDist_nonneg ..)
  simpa [cost, uniformBound, clusterBound, effectiveRate, injWeight, factoryBound] using b

-- The same program with two pairs of memory rounds per instruction.
-- The three-patch register pairs 0 with 1, then 2 with 0.
example : Sweep.steps 2 6 = 144 := rfl

example : Sweep.left (n := 2) ⟨1, by decide⟩ = 2 ∧
    Sweep.right (n := 2) ⟨1, by decide⟩ = 0 := by decide

open scoped Classical in
example {p ε : ℝ} (hp : 0 ≤ p) (small : p < cutoff 10) (hε : 0 < ε) (he : ε ≤ 1) :
    ∃ K r, ∀ (L : Raw.Marks (Finset (Sweep.Locations K r 2 6 1))
      (Sweep.Locations K r 2 6 1) (K + 1)) (w : Finset (Sweep.Locations K r 2 6 1) → ℝ),
      IsLocalStochastic w (fun _ => p) → ∀ ψ : State 2, mass ψ = 1 →
        statDist (Sweep.output (by decide) program selectSite id L w ψ) (program.law ψ) ≤ ε := by
  obtain ⟨_, _, result⟩ := Sweep.threshold hp small
  obtain ⟨K, r, _, _, bound⟩ := result 144 ε (by decide) hε he
  refine ⟨K, r, ?_⟩
  intro L w noise ψ unit
  have law : pathLaw id w = w := by funext Φ; simp [pathLaw, sum_filter]
  have h := (bound (Ω := Finset (Sweep.Locations K r 2 6 1))
    (by decide : 0 < 2) program selectSite (by decide)).2
  exact (h id L w noise.nonneg (by rwa [law]) ψ unit).2.2

-- These observations retain the acceptance flags of the same factories
-- used by the compiler. Their marginal is the original support law.
open scoped Classical in
private noncomputable def grid : Grid (id : Seed → Finset Loc) 10 1 1 48 1 :=
  Layout.grid id (Raw.values id marks)

-- No ideal distillation law is supplied. On every private record of
-- this distance-three site, the same physical rounds satisfy Protocol
-- 13.2 and select the state actually used by the compiler.
open scoped Classical in
example (i : Fin 48) :
    ∃ (D : Retry → Node (id : Seed → Finset Loc) 2)
      (C : Retry → Label → Plant (id : Seed → Finset Loc) 10 1 0)
      (q : Grid.Observation grid → Plant.Observation D C),
      (∀ c, (Plant.rounds D C c).Law (Plant.nodeFail D C c) (Plant.children D C c)) ∧
      ∀ t, ¬ ZeroBranch (Plant.rounds D C) (q t) ∧
        stepLabel (Plant.rounds D C) (q t) = Grid.status grid i 0 t ∧
        (if Grid.status grid i 0 t = .reject then (resetZero 2).ket
          else stepState (Plant.rounds D C) (q t)) = (Grid.state grid i 0 t).ket := by
  obtain ⟨D, C, q, _, _, law, choice, _⟩ := Grid.round_execution grid i 0
  refine ⟨D, C, q, law, fun t => ?_⟩
  obtain ⟨_, label, replacement⟩ := choice t
  exact ⟨Plant.no_zero_branch D C _, label, by rwa [← label]⟩

open scoped Classical in
example (w : Seed → ℝ) :
    pathLaw (Grid.pathAt grid) (Draw.weightAt (Grid.reports grid) w) = w := by
  rw [show pathLaw (Grid.pathAt grid) (Draw.weightAt (Grid.reports grid) w) = pathLaw id w
    from Draw.path_eq (Grid.reports grid) id w]
  funext Φ
  simp [pathLaw, sum_filter]

open scoped Classical in
example (w : Seed → ℝ) (ψ : State 2) :
    Grid.observedOutput grid (program.compile selectSite) w (encode 2 ψ) =
      Raw.output program selectSite id marks w ψ := Grid.observed_eq grid _ _ _

open scoped Classical in
example {p : ℝ} (hp : 0 ≤ p) (small : p < cutoff 10)
    {w : Seed → ℝ} (noise : IsLocalStochastic w (fun _ => p)) (i : Fin 48) :
    ∑ t with Grid.status grid i 0 t ≠ .good, Draw.weightAt (Grid.reports grid) w t ≤
      factoryBound 15 3 3 (injWeight 10 p) (21774 * cost p 3) 1 := by
  have law : pathLaw id w = w := by funext Φ; simp [pathLaw, sum_filter]
  obtain ⟨hs, hg, -⟩ := below (by norm_num : (0 : ℝ) ≤ 10) hp small
  exact Grid.prob_not_good grid i 0 hp hs hg noise.nonneg (by rwa [law])

open scoped Classical in
example (i : Fin 48) (t : Grid.Observation grid) :
    mass ((Grid.readOp grid i 0 (by decide : (0 : Fin 3) ≠ 1) (fun _ => 0)).out t) = 1 :=
  Grid.read_live grid i 0 _ _ t

-- A closed, nonzero-noise specialization with no premises for the
-- circuit, input or physical law. It includes the full swept volume.
open scoped Classical in
example :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ K r, (Fintype.card (Sweep.Locations K r 2 6 1) : ℝ) ≤
          C * 144 * (1 + Real.log (144 / ε)) ^ 8 ∧
        ∀ L : Raw.Marks (Finset (Sweep.Locations K r 2 6 1))
          (Sweep.Locations K r 2 6 1) (K + 1),
          statDist (Sweep.onDemand (by decide) program selectSite id L
            (faultWeight fun _ => 1 / (10 : ℝ) ^ 16) (Logical.ket 0))
            (program.law (Logical.ket 0)) ≤ ε := by
  obtain ⟨B, hB, result⟩ := Sweep.uniform_threshold
  have pos : 0 < B := zero_lt_one.trans_le hB
  refine ⟨190022 * B ^ 8, by positivity, fun ε hε he => ?_⟩
  obtain ⟨K, r, _, _, count, bound⟩ := result 2 6 (by decide) ε hε he
  refine ⟨K, r, ?_, ?_⟩
  · have sites : ((max 1 (Sweep.steps 2 6) : ℕ) : ℝ) = 144 := by
      norm_num [Sweep.steps, Sweep.width]
    rw [sites] at count
    exact count
  · intro L
    let p : Sweep.Locations K r 2 6 1 → ℝ := fun _ => 1 / (10 : ℝ) ^ 16
    have h : IsLocalStochastic (faultWeight p) p :=
      isLocalStochastic_faultWeight (fun _ => by unfold p; norm_num)
        (fun _ => by unfold p; norm_num)
    have law : pathLaw id (faultWeight p) = faultWeight p := by
      funext Φ
      simp [pathLaw, sum_filter]
    have unit : mass (Logical.ket (0 : Logical.Bits 2)) = 1 := by
      simp [mass, Logical.ket, Pi.single_apply]
    rw [Sweep.onDemand_eq]
    exact (bound program id L _ p h.nonneg (by rwa [law]) (fun _ => le_rfl) _ unit).2.2

-- With a full sweep for each reserved factory address, the input
-- and physical law are still closed. All magic is prepared on demand.
open scoped Classical in
example :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ K r,
        let W := Fintype.card (Layout.Tree 9 K r)
        (Fintype.card (Sweep.Latency.Locations K r 2 W 6) : ℝ) ≤
          C * 144 * (1 + Real.log (144 / ε)) ^ 16 ∧
        ∀ L : Raw.Marks (Finset (Sweep.Latency.Locations K r 2 W 6))
          (Sweep.Latency.Locations K r 2 W 6) (K + 1),
          statDist (Sweep.Latency.output (by decide) program id L
            (faultWeight fun _ => 1 / (10 : ℝ) ^ 16) (Logical.ket 0))
            (program.law (Logical.ket 0)) ≤ ε := by
  obtain ⟨B, hB, result⟩ := Sweep.Latency.uniform_threshold
  have pos : 0 < B := zero_lt_one.trans_le hB
  refine ⟨190023 ^ 2 * B ^ 16, by positivity, fun ε hε he => ?_⟩
  obtain ⟨K, r, _, _, hw, all⟩ := result 2 6 (by decide) ε hε he
  let W := Fintype.card (Layout.Tree 9 K r)
  obtain ⟨count, bound⟩ := all W hw
  refine ⟨K, r, ?_, ?_⟩
  · have sites : ((max 1 (Sweep.steps 2 6) : ℕ) : ℝ) = 144 := by
      norm_num [Sweep.steps, Sweep.width]
    rw [sites] at count
    exact count
  · intro L
    let p : Sweep.Latency.Locations K r 2 W 6 → ℝ := fun _ => 1 / (10 : ℝ) ^ 16
    have h : IsLocalStochastic (faultWeight p) p :=
      isLocalStochastic_faultWeight (fun _ => by unfold p; norm_num)
        (fun _ => by unfold p; norm_num)
    have law : pathLaw id (faultWeight p) = faultWeight p := by
      funext Φ
      simp [pathLaw, sum_filter]
    have unit : mass (Logical.ket (0 : Logical.Bits 2)) = 1 := by
      simp [mass, Logical.ket, Pi.single_apply]
    exact (bound program id L _ p h.nonneg (by rwa [law]) (fun _ => le_rfl) _ unit).2.2

end SurfaceFactoryThresholdTest
