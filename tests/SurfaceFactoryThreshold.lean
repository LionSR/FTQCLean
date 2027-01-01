import FTQCLean.FT.Surface.Register.Thresholds.Waiting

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

example (u : QRM15Point) : 34 ≤ Hold.delay u ∧ Hold.delay u ≤ 1070 := Hold.delay_bounds u

example {u v : QRM15Point} (ne : u ≠ v) (i : Fin (Hold.delay u)) (j : Fin (Hold.delay v)) :
    Hold.address u i ≠ Hold.address v j := Hold.separate ne i j

example {m : ℕ} (D : Addr → Device m) {s : QRM15Point → Option (Patch m)} {u : QRM15Point}
    (lost : s u = none) (z : (Hold.check D s).Tape) :
    (Hold.check D s).value z = none ∧ (Hold.check D s).weight z =
      (candidate D (fun v => (s v).getD (resetZero m))).weight z :=
  ⟨Hold.check_erase D lost z, Hold.check_weight D s z⟩

-- On the actual joint trial records, an erased child rejects the
-- corresponding attempt and needs a failed port from its own waiting interval.
example {Ω A : Type} {path : Ω → Finset A} {K r : ℕ} {N₀ : ℝ}
    (D : Retry → Node path (K + 1)) (C : Retry → QRM15Point → Plant path N₀ K r)
    (c : Retry) (u : QRM15Point) (t : Draw.Observed (Plant.records D C))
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
  have law : fiberWeight id w = w := by funext Φ; simp [fiberWeight, sum_filter]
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
  simpa [cost, uniformBound, ComposableFT.clusterBound, effectiveRate, injWeight, factoryBound]
    using b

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
  have law : fiberWeight id w = w := by funext Φ; simp [fiberWeight, sum_filter]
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
      (C : Retry → QRM15Point → Plant (id : Seed → Finset Loc) 10 1 0)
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
    fiberWeight (Grid.pathAt grid) (Draw.weightAt (Grid.reports grid) w) = w := by
  rw [show fiberWeight (Grid.pathAt grid) (Draw.weightAt (Grid.reports grid) w) = fiberWeight id w
    from Draw.path_eq (Grid.reports grid) id w]
  funext Φ
  simp [fiberWeight, sum_filter]

open scoped Classical in
example (w : Seed → ℝ) (ψ : State 2) :
    Grid.observedOutput grid (program.compile selectSite) w (encode 2 ψ) =
      Raw.output program selectSite id marks w ψ := Grid.observed_eq grid _ _ _

open scoped Classical in
example {p : ℝ} (hp : 0 ≤ p) (small : p < cutoff 10)
    {w : Seed → ℝ} (noise : IsLocalStochastic w (fun _ => p)) (i : Fin 48) :
    ∑ t with Grid.status grid i 0 t ≠ .good, Draw.weightAt (Grid.reports grid) w t ≤
      factoryBound 15 3 3 (injWeight 10 p) (21774 * cost p 3) 1 := by
  have law : fiberWeight id w = w := by funext Φ; simp [fiberWeight, sum_filter]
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
    have law : fiberWeight id (faultWeight p) = faultWeight p := by
      funext Φ
      simp [fiberWeight, sum_filter]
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
    have law : fiberWeight id (faultWeight p) = faultWeight p := by
      funext Φ
      simp [fiberWeight, sum_filter]
    have unit : mass (Logical.ket (0 : Logical.Bits 2)) = 1 := by
      simp [mass, Logical.ket, Pi.single_apply]
    exact (bound program id L _ p h.nonneg (by rwa [law]) (fun _ => le_rfl) _ unit).2.2

namespace RawIdleRegression

open Raw SurfaceGrowth CodeGrowth GateTeleportation

-- On the last tick the southeast CNOT has the northwest wire idle.
-- An X there moves a nonzero ideal amplitude off the two Z checks.
private def fault : Raw.Idle.Faults :=
  Sum.elim (fun _ => 0) (fun s => if s = (4, 0) then ((1, 0), 0) else 0)

private theorem earlier (j : Fin 5) (hj : j ≠ 4) (v : Bits5 → ℂ) :
    Raw.Idle.layer fault j v = Raw.gate 0 j (Idle.wires j 0) (Idle.wires j 1) v := by
  have h (q : Raw.Wire) : Idle.mark fault j q = 0 := by simp [Idle.mark, fault, hj]
  rw [Idle.layer]
  simp_rw [h]
  change W 0 0 *ᵥ _ = _
  rw [W_zero, one_mulVec]
  rfl

private theorem mask (q : Raw.Wire) :
    Idle.mark fault 4 q = ((Pi.single nw 1 : Bits5) q, 0) := by
  rw [Idle.mark, sum_eq_single (0 : Fin 3)]
  · have he : Idle.idle 4 0 = nw := rfl
    simp [he, fault, Pi.single_apply, eq_comm]
    split_ifs <;> rfl
  · intro i _ hi
    simp [fault, hi]
  · simp

private def faults : Raw.Marks Unit (Fin 25) 1 where
  merge _ _ := ⟨fun _ => [], 0, 0⟩
  x _ _ := false
  z _ _ := false
  read _ _ := false
  encoder _ _ := ((1, 0), 0)

private noncomputable def path (_ : Unit) := ({Idle.index (.inr (4, 0))} : Finset (Fin 25))

private theorem single : Idle.pattern path faults () (Function.Embedding.refl _) = fault := by
  funext a
  rcases a with a | a <;> simp [Idle.pattern, path, fault, faults]

example : Raw.Idle.run (Idle.pattern path faults () (Function.Embedding.refl _)) 0 = 0 ∧
    Raw.run 0 0 ≠ 0 := by
  rw [single]
  constructor
  · rw [Idle.run, earlier 3 (by decide), earlier 2 (by decide), earlier 1 (by decide),
      earlier 0 (by decide), Idle.layer]
    simp_rw [mask]
    change (W (Pi.single nw 1) 0 *ᵥ Raw.run 0) 0 = 0
    rw [W, ZFrame.zph_zero, Matrix.mul_one, LatticeSurgery.Seam.Time.shift_apply, zero_add,
      Raw.run_apply]
    simp [ketZero, nw, ne, sw, se, mid]
  · rw [Raw.run_apply]
    simp [ketZero, magicStateT_apply, invRoot_ne]

end RawIdleRegression

-- Six encoder ticks, two growth strips, one level of distillation.
example : Timing.ticks 1 1 = 1154 ∧ Sweep.Latency.steps 2 (Timing.ticks 1 1) 6 = 110928 :=
  by decide

example (u : QRM15Point) : ∃ l r : List Timing.Slot,
    Timing.schedule = l ++ (Timing.loadPort u, some u) :: r ∧ l.length + 1 = Hold.delay u :=
  Timing.release_at u

example {m : ℕ} (D : Addr → Device m) :
    Timing.Trace (Timing.ports D) Timing.schedule (round D) ∧
      (Timing.schedule.map Prod.fst).Nodup ∧ Timing.schedule.length = 1146 :=
  ⟨Timing.round_trace D, Timing.nodup, Timing.length⟩

namespace Timed

open Sweep.Latency.Concurrent

private abbrev Table := Locations 1 1 2 6

example : Fintype.card Raw.Idle.Address = 25 := Raw.Idle.card

open scoped Classical in
example (L : Raw.Marks (Finset Table) Table 2) (ω : Finset Table) (i : Fin 110928) :
    Timing.Production 1 1154
      ((Sweep.Latency.Concurrent.grid id L i 0).plant.sample ω) :=
  Timing.placed id L ω (supplyPort (group (n := 2) (W := 1154) (k := 6) i))

open scoped Classical in
example (L : Raw.Marks (Finset Table) Table 2) (ω : Finset Table) :
    Executes (by decide : 0 < 2) 1 1154 110928 (rows id L ω)
      (program.compile selectSite) 0
      (run (rows id L ω) (by decide : 0 < 2) 1154 (program.compile selectSite) 0) :=
  scheduled id L (by decide) program ω

-- The same program needs 48 factory reservations for 110,928 rows.
-- Any two loads on a path use distinct increasing reservations.
example : Fintype.card Table = 110928 * Fintype.card (Layout.Instruction 2) +
    48 * Fintype.card (Layout.Tree 24 1 1) := by
  have hr : Sweep.Latency.steps 2 (Timing.ticks 1 1) 6 = 110928 := by decide
  simp only [Table, Locations, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    hr, Nat.reduceMul, Nat.reduceAdd]

open scoped Classical in
example (L : Raw.Marks (Finset Table) Table 2) (ω : Finset Table) (bits : ℕ → F2) :
    (requests 1154 bits (program.compile selectSite) 0).Pairwise
      (fun i j => i / 2311 < j / 2311) :=
  ((scheduled id L (by decide) program ω).separated bits).2

open scoped Classical in
example (L : Raw.Marks (Finset Table) Table 2) (ω : Finset Table) (bits : ℕ → F2) :
    (requests 1154 bits (program.compile selectSite) 0).Pairwise
      (fun i j => ∀ hi hj,
        Disjoint (Sweep.Latency.Concurrent.grid id L ⟨i, hi⟩ 0).plant.region
          (Sweep.Latency.Concurrent.grid id L ⟨j, hj⟩ 0).plant.region) :=
  requests_apart id L (by decide) program ω bits

example (β u : ℝ) :
    110928 * β + 48 * u = 144 * β + 48 * u + 110784 * β := by
  have h := charge 2 1154 6 β u
  norm_num [Sweep.Latency.steps, Sweep.Latency.count, Sweep.Latency.pairs,
    Sweep.steps, Sweep.width] at h
  exact h

-- The same 48 private records, including any rejected deliveries,
-- suffice for the whole output law at every physical support law.
section Recorded

variable (L : Raw.Marks (Finset Table) Table 2)

open scoped Classical in
example (w : Finset Table → ℝ) (ψ : State 2) :
    (Sweep.Latency.compile (by decide) 1154 program).physical
        (Sweep.Latency.Concurrent.physical id L) (Draw.weightAt (reports id L) w) (encode 2 ψ) =
      output id L (by decide) program w ψ :=
  recorded_eq id L (by decide) program w ψ

open scoped Classical in
example (w : Finset Table → ℝ) :
    fiberWeight (id ∘ Draw.seed (reports id L)) (Draw.weightAt (reports id L) w) = w := by
  rw [Draw.path_eq]
  funext Φ
  simp [fiberWeight, sum_filter]

open scoped Classical in
example (i : Fin 110928) (t : Observation id L) :
    let x := readOp id L i (by decide : (0 : Fin 3) ≠ 1) (fun _ => 0)
    x.out t = (Sweep.Latency.Concurrent.physical id L i 0 t).supply ∧ mass (x.out t) = 1 :=
  read_eq id L i (by decide : (0 : Fin 3) ≠ 1) (fun _ => 0) t

open scoped Classical in
example (j : Fin 48) (t : Observation id L) (h : status id L j t = .reject) :
    state id L j t = resetZero 2 ∧ status id L j t ≠ .good :=
  rejection id L j t h

open scoped Classical in
example (j : Fin 48) :
    ∃ (D : Retry → Node (id : Finset Table → Finset Table) 2)
      (C : Retry → QRM15Point → Plant (id : Finset Table → Finset Table) 25 1 0)
      (q : Observation id L → Plant.Observation D C),
      (∀ c, (Plant.rounds D C c).Law (Plant.nodeFail D C c) (Plant.children D C c)) ∧
      ∀ t, ¬ ZeroBranch (Plant.rounds D C) (q t) ∧
        stepLabel (Plant.rounds D C) (q t) = status id L j t ∧
        (if status id L j t = .reject then (resetZero 2).ket
          else stepState (Plant.rounds D C) (q t)) = (state id L j t).ket := by
  obtain ⟨D, C, q, _, _, law, choice, _⟩ := round_execution (r := 0) id L j
  refine ⟨D, C, q, law, fun t => ?_⟩
  obtain ⟨_, label, replacement⟩ := choice t
  exact ⟨Plant.no_zero_branch D C _, label, by rwa [← label]⟩

open scoped Classical in
example {p : ℝ} (hp : 0 ≤ p) (small : p < cutoff 25) {w : Finset Table → ℝ}
    (noise : IsLocalStochastic w (fun _ => p)) (j : Fin 48) :
    ∑ t with status id L j t ≠ .good, Draw.weightAt (reports id L) w t ≤
      factoryBound 15 3 3 (injWeight 25 p) (21774 * cost p 3) 1 := by
  have law : fiberWeight id w = w := by funext Φ; simp [fiberWeight, sum_filter]
  exact prob_not_good id L j hp small noise.nonneg (by rwa [law])

end Recorded

-- The error and volume guarantee for the concurrent evaluator,
-- at an explicit physical rate with no liveness or ideal-supply premise.
open scoped Classical in
example :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ K r, (Fintype.card (Locations K r 2 6) : ℝ) ≤
          1148 * 124 * 144 * (C * (1 + Real.log (144 / ε))) ^ 4 +
            190023 * 48 * (C * (1 + Real.log (144 / ε))) ^ 8 ∧
        ∀ L : Raw.Marks (Finset (Locations K r 2 6)) (Locations K r 2 6) (K + 1),
          statDist (output id L (by decide) program
            (faultWeight fun _ => 1 / (10 : ℝ) ^ 16) (Logical.ket 0))
            (program.law (Logical.ket 0)) ≤ ε := by
  obtain ⟨B, hB, result⟩ := Sweep.Latency.Concurrent.uniform_threshold
  have pos : 0 < B := zero_lt_one.trans_le hB
  refine ⟨B, pos, fun ε hε he => ?_⟩
  obtain ⟨K, r, _, _, _, count, bound⟩ := result 2 6 (by decide) ε hε he
  refine ⟨K, r, ?_, ?_⟩
  · have sites : ((max 1 (Sweep.steps 2 6) : ℕ) : ℝ) = 144 := by
      norm_num [Sweep.steps, Sweep.width]
    rw [sites, show ((8 * 6 : ℕ) : ℝ) = 48 from by norm_num] at count
    exact count
  · intro L
    let p : Locations K r 2 6 → ℝ := fun _ => 1 / (10 : ℝ) ^ 16
    have h : IsLocalStochastic (faultWeight p) p :=
      isLocalStochastic_faultWeight (fun _ => by unfold p; norm_num)
        (fun _ => by unfold p; norm_num)
    have law : fiberWeight id (faultWeight p) = faultWeight p := by
      funext Φ
      simp [fiberWeight, sum_filter]
    have unit : mass (Logical.ket (0 : Logical.Bits 2)) = 1 := by
      simp [mass, Logical.ket, Pi.single_apply]
    exact ((bound program id L).2 _ p h.nonneg (by rwa [law]) (fun _ => le_rfl) _ unit).2.2

end Timed

end SurfaceFactoryThresholdTest
