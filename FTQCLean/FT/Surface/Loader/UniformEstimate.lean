/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Loader.Schedule
import FTQCLean.FT.Surface.Rolling.Lookahead.Overflow
import FTQCLean.FT.Surface.Window.Controller.FinalJob
import FTQCLean.FT.Surface.Loader.DataBound
import FTQCLean.FT.Surface.Trellis.Controller.Expect
import FTQCLean.FT.Surface.Rolling.Lookahead.Width

/-!
# Uniform lookahead for all preparation jobs
-/

section

/-!
## A uniform overflow charge on all preparation patches

The final square of side m+1 bounds every rectangle in
growth. Only the lookahead w occurs in the exponent. One
contact map includes both Pauli marks of each two-qubit gate.
-/

open Finset Matrix SurfaceComputation
open ZFrame SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Bounds

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (pa)

open Layout (frameX frameZ)

variable {Ω P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {m w : ℕ} {p : ℝ}
    (G : Initialization.Patch P X Z) (c : Bool) (f : Ω → Finset G.Location)
    (M : Ω → G.Location → Stamp)

theorem rate_small :
    Buffered.rate ≤ (Buffer.t ^ 3) ^ 17 / 357 ∧ Buffered.rate ≤ 1 / 4 := by
  rw [Buffered.rate_eq,Prepared.rate_eq]
  have lo := Sweep.Latency.Concurrent.Live.rate_pos.le
  have hi : Sweep.Latency.Concurrent.Live.rate ≤ Buffer.t ^ 3 := by
    norm_num [Sweep.Latency.Concurrent.Live.rate,Sweep.Latency.Concurrent.Live.q,Buffer.t]
  generalize Sweep.Latency.Concurrent.Live.rate = r at lo hi ⊢
  have u : Buffer.t ^ 3 ≤ 1 / 4 := by norm_num [Buffer.t]
  have v : r / 2 ≤ 1 := by linarith
  refine ⟨?_, (Initialization.physical_le (by positivity) v).trans (by linarith)⟩
  let s := (r / 2) ^ 2 / 3
  have a : 0 ≤ s := by unfold s;positivity
  have b : s ≤ r / 2 := fraction (by positivity) v
  have d : 0 ≤ Charges.sideRate s := sq_nonneg _
  have e := Charges.side_le a (b.trans v)
  have t : Initialization.loss (Charges.sideRate s) ≤ Buffer.t ^ 3 := by
    unfold Initialization.loss
    nlinarith
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) t 17) (by norm_num)

theorem cost (hw : 1 ≤ w) (size : Fintype.card P + 1 ≤ 3 * (m + 1) ^ 2)
    (hp : 0 ≤ p) (bound : p ≤ Buffered.rate) :
    Witnessed f (fun _ => p) univ (G.test c w f M).fails (Certified.cost m w) := by
  have t := Buffer.positive.le
  have u : Buffer.t ^ 3 ≤ 1 := pow_le_one₀ t (by linarith [Buffer.low])
  have h : ∀ _ : G.Location, p ≤ (Buffer.t ^ 3) ^ 17 / 357 := fun _ =>
    bound.trans rate_small.1
  have x := G.transfer f M (fun _ => hp) frameX (fun ω => G.R.xHistory (G.draw f M ω))
    (fun _ _ ne he => ne (congrArg Prod.fst he)) (pow_nonneg t _) u h
    (charged (Detector.dem G.x.H (!c) _) (Detector.degree _ _ G.x.row G.x.col)
      t Buffer.low hw _)
  have z := G.transfer f M (fun _ => hp) frameZ (fun ω => G.R.zHistory (G.draw f M ω))
    (fun _ _ ne he => ne (congrArg Prod.snd he)) (pow_nonneg t _) u h
    (charged (Detector.dem G.z.H c _) (Detector.degree _ _ G.z.row G.z.col)
      t Buffer.low hw _)
  refine (x.or (fun _ => hp) z).mono (subset_univ _) (fun _ e => e) ?_
  have a := Nat.cast_le (α := ℝ) |>.mpr (Certified.size G.x size)
  have d := Nat.cast_le (α := ℝ) |>.mpr (Certified.size G.z size)
  push_cast at a d
  unfold Checks.Site at a d
  unfold Window.charge Certified.cost
  rw [← add_mul]
  exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) Buffer.low _)
    (by positivity) (by positivity)

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Bounds

end

section

/-!
## Physical and comparison laws for an arbitrary job

The law on the real pulse tape is defined on every fault
draw. The comparison run only certifies a common Pauli frame
and two costs on the original support. This is useful for
both early growth strips and the last full-size patches.
-/

open Finset Matrix SurfaceComputation
open ZFrame SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Bounds

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (pa)

variable {Ω P : Type} [Fintype P] [DecidableEq P] {C : Recipe P} {m w : ℕ}

structure Estimate (D : C.Model) (m w : ℕ) (f : Ω → Finset C.Event)
    (a : Buffer.Test Ω C.Event) (run : Ω → Draw (Block P)) : Prop where
  lands : ∀ ω, ¬ a.fails ω → (run ω).Ensures
    (fun u => Scanned.Phase u.ket (pa (D.error a.path a.mark ω) *ᵥ D.goal))
  failure : ∀ {p}, 1 ≤ w → 0 ≤ p → p ≤ Buffered.rate →
    Witnessed f (fun _ => p) univ a.fails (Certified.cost m w)
  frames : ∀ {p r}, 0 ≤ p → p ≤ Initialization.physical r → 0 ≤ r → r ≤ 1 →
    Charges f (fun _ => p) univ (fun ω => support (D.error a.path a.mark ω)) r

theorem Estimate.restate {D : C.Model} {f : Ω → Finset C.Event}
    {a : Buffer.Test Ω C.Event} {run : Ω → Draw (Block P)} (E : Estimate D m w f a run)
    {v : (P → F2) → ℂ} (h : Scanned.Phase D.goal v) :
    Estimate (D.restate h) m w f a run :=
  ⟨fun ω good => (E.lands ω good).mono (fun _ e => chain e (displace _ h)),
    E.failure, E.frames⟩

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    (G : Initialization.Patch P X Z) (c : Bool) (f : Ω → Finset G.Location)
    (M : Ω → G.Location → Stamp)

theorem bare (w : ℕ) (size : Fintype.card P + 1 ≤ 3 * (m + 1) ^ 2) :
    Estimate (G.model c) m w f (G.test c w f M) (fun ω => G.buffered c w (G.draw f M ω)) := by
  refine ⟨G.compared c w f M,fun h => cost G c f M h size,?_⟩
  intro p r hp bound hr hu
  exact (G.comparison_charge c w f M (fun _ => hp) (fun _ => bound)
    (by positivity) ((fraction hr hu).trans hu)).mono
    Subset.rfl (fun _ => Subset.rfl) (by positivity) (fraction hr hu)

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Bounds

end

section

/-!
## The phase layer and its locations stay in the bill

The controller supplies a plus state to the physical folded
circuit. No second overflow charge is needed for this final
layer, whose gate marks remain part of the residual estimate.
-/

open Finset Matrix SurfaceComputation
open ZFrame SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Bounds

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (pa)

variable {Ω : Type} {m : ℕ} (w : ℕ)

theorem folded (f : Ω → Finset (Fold.Event m)) (M : Ω → Fold.Event m → Stamp) :
    Estimate (Fold.model m) m w f (Fold.test w f M) (fun ω =>
      ((square m).buffered true w (Fold.input f M ω)).map (Fold.finish (Fold.after f M ω))) := by
  let g := restrict (Layout.left _ _) f
  let l := fun ω => M ω ∘ Sum.inl
  refine ⟨?_,?_,?_⟩
  · intro ω ok
    refine ((square m).compared true w g l ω ok).map ?_
    intro u hu
    let a := Fold.test w f M
    change Scanned.Phase (Fold.finish (Fold.after f M ω) u).ket
      (pa (Fold.error a.path a.mark ω) *ᵥ Target.ket m .y)
    obtain ⟨e,h⟩ := Fold.test_eq (b := w) f M ω
    unfold Fold.error
    rw [e,h]
    exact Fold.delivered _ _ _ (chain hu (displace _ (plus_phase m)))
  · intro p hw hp hb
    have a := cost (square m) true g l hw (Certified.area m) hp hb
    exact (Relay.Ledger.lift (path := f) (ρ := fun _ => p) (Layout.left _ _) a).mono
      (subset_univ _) (fun _ e => e) le_rfl
  intro p r hp bound hr hu
  exact Fold.comparison_charge w f M (fun _ => hp) (fun _ => bound) hr hu

noncomputable def standard (m : ℕ) : (a : Kind) → (Ω → Finset (a.prepare m).Event) →
    (Ω → (a.prepare m).Event → Stamp) → Buffer.Test Ω (a.prepare m).Event
  | .basis c, f, M => (square m).test c w f M
  | .y, f, M => Fold.test w f M

theorem main (m : ℕ) (a : Kind) (f : Ω → Finset (a.prepare m).Event)
    (M : Ω → (a.prepare m).Event → Stamp) :
    Estimate (a.model m) m w f (standard w m a f M) (squareDraw w m a f M) := by
  rcases a with ⟨_|_⟩|_
  · exact (bare (square m) false f M w (Certified.area m)).restate (zero_phase m)
  · exact (bare (square m) true f M w (Certified.area m)).restate (plus_phase m)
  exact folded w f M

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Bounds

end

section

/-!
## A single comparison on all reserved preparation addresses

Give every job the same temporal lookahead w, including
the earliest strips, and retain each job's own spatial size.
Direct locations and their marks pass through unchanged.
-/

open Finset Matrix SurfaceComputation
open ZFrame SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Bounds

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (pa)

variable {K : ℕ} {Ω A B : Type} (w : ℕ)

open Job (wide tall circuit proof Shape area)

noncomputable def test : (j : Job K A B) → (Ω → Finset (circuit j).Event) →
    (Ω → (circuit j).Event → Stamp) → Buffer.Test Ω (circuit j).Event
  | .inl (_,a) => standard w (K + 1) (purpose a)
  | .inr (_,i,c,false) => (wide i).test c w
  | .inr (_,i,c,true) => (tall i).test c w

theorem estimate (j : Job K A B) (f : Ω → Finset (circuit j).Event)
    (M : Ω → (circuit j).Event → Stamp) :
    Estimate (proof j) (K + 1) w f (test w j f M) (perform w j f M) := by
  rcases j with ⟨a,x⟩|⟨z,i,c,_|_⟩
  · exact main w (K + 1) (purpose x) f M
  · exact bare (wide i) c f M w (area (by omega) (by omega))
  exact bare (tall i) c f M w (area (by omega) (by omega))

variable [Fintype A] [Fintype B] (f : Ω → Finset (Route.Space K A B))
    (M : Ω → Route.Space K A B → Stamp)

noncomputable def localTest (j : Job K A B) :=
  test w j (Lots.sub Job.circuit (Route.fresh f) j)
    (Lots.marks Job.circuit (Route.freshMarks M) j)

noncomputable def pool : Buffer.Test Ω (Route.Space K A B) where
  path ω := (Route.direct f ω).disjSum (univ.sigma fun j => (localTest w f M j).path ω)
  mark ω := Sum.elim (Route.directMarks M ω) (fun i => (localTest w f M i.1).mark ω i.2)
  fails ω := ∃ j, (localTest w f M j).fails ω

theorem direct : Route.direct (pool w f M).path = Route.direct f := by
  funext ω
  ext x
  rw [Route.direct, Relay.Ledger.mem_restrict]
  exact inl_mem_disjSum

theorem job_path (j : Job K A B) :
    Lots.sub circuit (Route.fresh (pool w f M).path) j = (localTest w f M j).path := by
  funext ω
  ext i
  simp only [Lots.sub,Route.fresh,Relay.Ledger.mem_restrict,
    Function.Embedding.sigmaMk_apply,Layout.right,Function.Embedding.coeFn_mk,
    pool,inr_mem_disjSum,mem_sigma,mem_univ,true_and]

theorem job_marks (j : Job K A B) :
    Lots.marks circuit (Route.freshMarks (pool w f M).mark) j = (localTest w f M j).mark := rfl

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Bounds

end

section

/-!
## Separate dependence on the lookahead and the distance

One witness union covers every possible preparation. A second
charge transfers the full existing adaptive error calculation
to the very same physical locations, with no independence or
conditioning at branch boundaries.
-/

open Finset Matrix SurfaceComputation
open ZFrame SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Bounds

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (pa)

variable {K : ℕ} {Ω A B : Type} (w : ℕ)
variable [Fintype A] [Fintype B] (f : Ω → Finset (Route.Space K A B))
    (M : Ω → Route.Space K A B → Stamp)
variable {p : ℝ}

theorem overflow (hp : 0 ≤ p) (bound : p ≤ Buffered.rate) (hw : 1 ≤ w) :
    Witnessed f (fun _ => p) univ (pool w f M).fails
      (Fintype.card (Job K A B) * Certified.cost (K + 1) w) := by
  have part (j : Job K A B) : Witnessed (Route.fresh f) (fun _ => p) univ
      (localTest w f M j).fails (Certified.cost (K + 1) w) := by
    have a := (estimate w j (Lots.sub Job.circuit (Route.fresh f) j)
      (Lots.marks Job.circuit (Route.freshMarks M) j)).failure hw hp bound
    exact (Relay.Ledger.lift (path := Route.fresh f) (ρ := fun _ => p) (.sigmaMk j) a).mono
      (subset_univ _) (fun _ h => h) le_rfl
  have z := Witnessed.biUnion (fun _ => hp) univ fun j _ => part j
  have v := Relay.Ledger.lift (path := f) (ρ := fun _ => p) (Layout.right _ _)
    (z.mono (subset_univ _) (fun _ e => e) le_rfl)
  refine v.mono (subset_univ _) ?_ (by simp)
  rintro ω ⟨j,h⟩
  exact ⟨j,mem_univ _,h⟩

theorem charge {r : ℝ} (hp : 0 ≤ p) (bound : p ≤ Initialization.physical r)
    (hr : 0 ≤ r) (hu : r ≤ 1) :
    Charges f (fun _ => p) univ (Route.joint (pool w f M).path (pool w f M).mark) r := by
  let d := Route.residual (pool w f M).path (pool w f M).mark
  refine Charges.sum (fun _ => hp) ?_
    (Charges.parallel (fun j ω => support (d ω j)) (fun _ => hp) ?_)
  · rw [direct]
    exact Charges.direct _ _ (fun _ => hp) (fun _ => bound.trans (physical_le hr hu))
  intro j
  unfold d Route.residual Lots.frames
  rw [job_path,job_marks]
  exact (estimate w j (Lots.sub Job.circuit (Route.fresh f) j)
    (Lots.marks Job.circuit (Route.freshMarks M) j)).frames hp bound hr hu

theorem transfer {r b : ℝ} {E : Ω → Prop} (hp : 0 ≤ p)
    (bound : p ≤ Initialization.physical (r / 2)) (hr : 0 ≤ r) (hu : r ≤ 1)
    (g : Witnessed (Route.mixed (pool w f M).path (pool w f M).mark)
      (fun _ => r) univ E b) : Witnessed f (fun _ => p) univ E b :=
  (charge w f M hp bound (by positivity) (by linarith)).transfer (fun _ => hp)
    ((Route.graph K A B).transfer _ (ρ := fun _ => r / 2) (fun _ => by positivity) hr hu
      (fun _ => by simp) (Route.cover _ _) g)

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Bounds

end

section

/-!
## A bound for every window on the same clock

The set of reserved inspections is static. Only the overflow
term depends on the number of future reports. After loading,
the timed execution depends on the comparison through its
released blocks alone.
-/

open Finset Matrix SurfaceComputation
open ZFrame SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Bounds

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (pa)

variable {K r n k : ℕ} {Ω : Type} (w : ℕ)
    (f : Ω → Finset (Location K r n k)) (M : FaultLabels Ω K r n k)

def Bad (ω : Ω) :=
  (pool w f M).fails ω ∨ Prepared.Bad (pool w f M).path (pool w f M).mark ω

noncomputable def count (K r n k : ℕ) := Fintype.card (Basis.Slot K r n k)

noncomputable def budget (K r n k w : ℕ) :=
  count K r n k * Certified.cost (K + 1) w + Prepared.budget K r n k

theorem witnessed {p : ℝ} (hp : 0 ≤ p) (bound : p ≤ Buffered.rate) (hw : 1 ≤ w) :
    Witnessed f (fun _ => p) univ (Bad w f M) (budget K r n k w) := by
  have a := overflow w f M hp bound hw
  rw [Buffered.rate_eq,Prepared.rate_eq] at bound
  exact (a.or (fun _ => hp) (transfer w f M hp bound Sweep.Latency.Concurrent.Live.rate_pos.le
    Prepared.effective_le (Prepared.joint_bound _ (pool w f M).mark))).mono
      (subset_univ _) (fun _ u => u) le_rfl

theorem same_base : Route.base (pool w f M).path = Route.base f := by
  unfold Route.base
  rw [direct]

theorem same_stamps :
    Route.stamps (pool w f M).path (pool w f M).mark = Route.stamps f M := by
  unfold Route.stamps
  rw [same_base]
  rfl

theorem same_port : Route.port (pool w f M).path (pool w f M).mark = Route.port f M := by
  unfold Route.port Route.device
  rw [same_stamps,same_base]

theorem same_leaf : Route.leaf (pool w f M).path (pool w f M).mark = Route.leaf f M := by
  unfold Route.leaf Route.stage Route.native Route.encoder Route.leafLabels
  rw [same_stamps,same_base]

theorem roots_eq : Timed.roots (pool w f M).path (pool w f M).mark = Timed.roots f M := by
  unfold Timed.roots Timed.root leaves panel
  rw [same_leaf,same_port]

theorem program_eq : Timed.program (pool w f M).path (pool w f M).mark = Timed.program f M := by
  unfold Timed.program Timed.bank Prepared.row
  rw [same_port]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Bounds

end

section

/-!
## Transmitting a private data bit under the new estimate

The bit is fused with the last physical pulse. The proof uses
the same comparison test as for a zero job at that address.
Positive tape weight is needed only when normalizing a vector.
-/

open Finset Matrix SurfaceComputation
open ZFrame SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Bounds

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (pa)

variable {m : ℕ} (w : ℕ) (f : Basis.Fault m) (x : F2)

theorem data_ok (ok : ¬ (square m).overflow false w f) (a : Bell.Single m)
    (phase : Scanned.Phase (pa ((square m).substitute false w f) *ᵥ (square m).goal false)
      (pa a *ᵥ (square m).goal false)) :
    (draw w f x).Ensures (fun u =>
      Scanned.Phase u.ket (pa a *ᵥ (surfaceLogicalBlock m).ket x)) := by
  intro t ht
  have nz : prepare w f x t ≠ 0 := by
    intro h
    exact ht.ne (by change 0 = mass (prepare w f x t); simp [h])
  refine Block.ray nz ?_ ?_
  · rw [Register.mass_isometry (Bell.pa_iso _), ← Basis.kick_zero,
      Register.mass_isometry (Bell.pa_iso _), Target.norm]
  obtain ⟨c,_,e⟩ := Initialization.reverse (fused w f x t)
  obtain ⟨d,he⟩ := (square m).vector_pure false w f ok t
  obtain ⟨s,_,eq⟩ := Initialization.reverse (chain (displace _ phase) (Basis.moved a x))
  refine ⟨c * d * s,?_⟩
  rw [e,he,Matrix.mulVec_smul,eq,smul_smul,smul_smul]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Bounds

end

section

/-!
## Simultaneous guarantee for all positive private tapes

This uses the actual draws of the shorter controller. On the
complement of the overflow event, the joint output agrees
with the comparison on every job, up to independent phases.
-/

open Finset Matrix SurfaceComputation
open ZFrame SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Bounds

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (pa)

variable {K r n k : ℕ} {Ω : Type} (w : ℕ)
    (f : Ω → Finset (Location K r n k)) (M : FaultLabels Ω K r n k)
    (x : Bits n) (ω : Ω)

theorem lands (ok : ¬ (pool w f M).fails ω) :
    (together (jobs f M (uniform n w) x ω)).Ensures
      (Basis.Lands (pool w f M).path (pool w f M).mark x ω) := by
  let D := pool w f M
  refine protected_tapes (D := jobs f M (uniform n w) x ω)
    (Q := fun j u => Scanned.Phase u.ket
      (pa (Route.residual D.path D.mark ω j) *ᵥ Basis.goal x j)) ?_
  intro j
  have good : ¬ (localTest w f M j).fails ω := fun e => ok ⟨j,e⟩
  dsimp only [D,Route.residual,Lots.frames]
  rw [job_path,job_marks]
  by_cases h : ∃ i, j = Basis.site i
  · obtain ⟨i,rfl⟩ := h
    change (draw (width (uniform n w) i) (Basis.pulses f M ω i) (Basis.value x i)).Ensures _
    rw [show width (uniform n w) i = w by simp [width,uniform]]
    exact data_ok w (Basis.pulses f M ω i) (Basis.value x i) good _
      ((square (K + 1)).comparison_phase false
        ((square (K + 1)).proxy false w
          (Lots.sub Job.circuit (Route.fresh f) (Basis.site i))
          (Lots.marks Job.circuit (Route.freshMarks M) (Basis.site i))) ω)
  unfold jobs Basis.goal
  erw [Basis.original (D := fun t => Draw (Block (Job.Shape t))) _ _ j h,
    Basis.original (D := fun t => (Job.Shape t → F2) → ℂ) _ _ j h]
  exact (estimate w j (Lots.sub Job.circuit (Route.fresh f) j)
    (Lots.marks Job.circuit (Route.freshMarks M) j)).lands ω good

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Bounds

end

section

/-!
## Agreement after adaptive execution

Every root is dispatched by the same on-demand clock, whether
its factory accepts or rejects. The two fault tests suffice
for agreement at the actual logical output alphabet.
-/

open Finset Matrix SurfaceComputation
open ZFrame SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Bounds

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (pa)

open Sweep.Latency (selectSite)

variable {K r n k : ℕ} {Ω : Type} (w : ℕ)
    (f : Ω → Finset (Location K r n k)) (M : FaultLabels Ω K r n k)
    (x : Bits n) (fit : Timed.Fits n) (hk : 0 < k)
    {Y : Type} [DecidableEq Y] (P : Register.Logical.Circuit n Y k) (ω : Ω)

theorem normalized [Fintype Y] :
    IsProbDist (physical f M fit hk P ω (uniform n w) x) :=
  Streaming.average (together (jobs f (Timed.fuse M) (uniform n w) x ω))
    (fun v => Timed.Clock.controllerRun f M fit P ω v (Basis.input hk v))
    (fun v => Streaming.root_law f M fit hk P ω v)

theorem success (ok : ¬ Bad w f M ω) (v : Stock K r n k)
    (land : Basis.Lands (pool w f M).path (pool w f M).mark x ω v) (y : Y) :
    (Timed.roots f M ω v).expect (fun R =>
      (P.compile selectSite).eval (Timed.program f M fit ω v R) (Basis.input hk v) y) =
        P.law (Register.Logical.ket x) y := by
  obtain ⟨u,hu⟩ := Basis.comparison_stock land
  have e := Timed.all_good (not_or.mp ok).2 hu
  rw [Timed.same_roots,roots_eq] at e
  apply Streaming.constant_on_support
  intro t pos
  have h := Timed.program_eq (pool w f M).path (pool w f M).mark x fit hk P (not_or.mp ok).2
    (s := (v,_)) ⟨land,e t pos⟩ y
  rw [Timed.run,program_eq] at h
  exact h

theorem faithful (ok : ¬ Bad w f (Timed.fuse M) ω) :
    physical f M fit hk P ω (uniform n w) x = P.law (Register.Logical.ket x) := by
  funext y
  apply Streaming.constant_on_support
  intro t pos
  rw [← Timed.Clock.all_steps]
  exact success w f (Timed.fuse M) x fit hk P ω ok _
    (lands w f (Timed.fuse M) x ω (not_or.mp ok).1 t pos) y

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Bounds

end

section

/-!
## A sufficient lookahead below the distance

Use the real number of jobs including reserved alternatives.
The original budget pays for everything except preparation
overflow. Any larger lookahead also works by the same proof.
-/

open Finset Matrix SurfaceComputation
open ZFrame SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Bounds

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (pa)

variable {K r n k w : ℕ} {p ε : ℝ}
    (hk : 0 < k) (fit : Timed.Fits n)

theorem reliable (hp : 0 ≤ p) (h : p ≤ Buffered.rate) (hw : 1 ≤ w) :
    Accurate hk fit K r (uniform n w) p (budget K r n k w) := by
  intro Ω Y instΩ instY eqY P path L μ pos faults x
  classical
  have law := prob_seed pos faults
  have each (ω : Ω) := normalized w path L x fit hk P ω
  have ideal := P.law_dist (Basis.unit x)
  refine ⟨⟨fun y => sum_nonneg fun ω _ => mul_nonneg (pos ω) ((each ω).nonneg y),?_⟩,?_⟩
  · unfold output
    rw [sum_comm]
    simp_rw [← Finset.mul_sum,fun ω => (each ω).sum_eq_one,mul_one]
    exact law.sum_eq_one
  exact (statDist_mixture_le pos law.sum_eq_one each ideal (Bad w path (Timed.fuse L))
    (fun ω g => faithful w path L x fit hk P ω g)).trans
    (Witnessed.prob_le pos faults (witnessed w path (Timed.fuse L) hp h hw))

theorem count_pos (K r n : ℕ) (hk : 0 < k) : 0 < count K r n k :=
  Fintype.card_pos_iff.mpr ⟨Basis.site (Basis.first K r n hk)⟩

noncomputable def horizon (K r n k : ℕ) (ε : ℝ) :=
  Certified.horizon (K + 1) (count K r n k) ε

theorem sufficient (hp : 0 ≤ p) (h : p ≤ Buffered.rate) (he : 0 < ε)
    (ok : Buffered.budget K r n k ≤ ε) (hw : horizon K r n k ε ≤ w) :
    Accurate hk fit K r (uniform n w) p ε := by
  have first := Certified.width (count_pos K r n hk) he hw
  have a : budget K r n k w ≤ ε := by
    rw [Buffered.budget] at ok
    rw [budget]
    linarith only [first,ok]
  intro Ω Y fΩ fY eqY P path L μ pos faults x
  obtain ⟨d,t⟩ := reliable hk fit (K := K) (r := r) hp h
    ((le_max_left ..).trans hw) P path L μ pos faults x
  exact ⟨d,t.trans a⟩

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Bounds

end
