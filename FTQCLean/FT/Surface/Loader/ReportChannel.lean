/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Loader.ReadoutBias
import FTQCLean.FT.Surface.Loader.DistanceWindow
import FTQCLean.FT.Surface.Loader.Receiver
import FTQCLean.FT.Surface.Loader.Risk
import FTQCLean.FT.Surface.Loader.PhysicalInputs

/-!
# A sufficient classical record for private loading
-/

section

/-!
## The binary experiment obtained by revealing a packet

A packet determines the output ray. Its distribution is a
finite pushforward of the physical fault law. Bound the
maximum-likelihood success even for a receiver granted this
whole packet in addition to the quantum block.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Disclosure

open SurfaceComputation.Window FrameDem

open Loader (probability Receiver)
open Track (Packet packet)

variable {m b n k : ℕ} {p : ℝ}

noncomputable def channel (p : ℝ) (m b n : ℕ) (x : F2) (u : Packet m) :=
  ∑ S, if u = packet b n x S then ToggleLaw.weight p S else 0

theorem push (p : ℝ) (b n : ℕ) (x : F2) (f : Packet m → ℝ) :
    ∑ u, channel p m b n x u * f u =
      ∑ S, ToggleLaw.weight p S * f (packet b n x S) := by
  simp only [channel,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem prob (hp : 0 ≤ p) (hu : p ≤ 1) (x : F2) : IsProbDist (channel p m b n x) := by
  constructor
  · intro u
    refine sum_nonneg fun _ _ => ?_
    split
    · exact faultWeight_nonneg (fun _ => hp) (fun _ => hu) _
    exact le_rfl
  simpa only [mul_one,ToggleLaw.weight,sum_faultWeight] using
    push p b n x (fun _ : Packet m => 1)

noncomputable def best (p : ℝ) (b n : ℕ) (u : Packet m) :=
  max (channel p m b n 0 u) (channel p m b n 1 u)

theorem testing (hp : 0 ≤ p) (hu : p ≤ 1 / 2) (fit : n + 2 * (b + 2) = m + 1)
    (f : Packet m → ℝ) (range : ∀ u, 0 ≤ f u ∧ f u ≤ 1) :
    |(∑ u, channel p m b n 0 u * f u) - ∑ u, channel p m b n 1 u * f u| ≤
      Track.factor p m b n := by
  rw [push,push,← sum_sub_distrib]
  simp only [← mul_sub]
  refine Track.bias hp hu fit (fun S => f (packet b n 0 S) - f (packet b n 1 S)) ?_ ?_
  · intro S
    rw [abs_le]
    constructor <;> linarith only [range (packet b n 0 S),range (packet b n 1 S)]
  intro r h S a
  have t := Track.invariant r S fit h a 1
  have u := Track.invariant r S fit h a 0
  rw [CharTwo.add_self_eq_zero] at t
  rw [zero_add] at u
  rw [t,u,neg_sub]

theorem optimal (hp : 0 ≤ p) (hu : p ≤ 1 / 2) (fit : n + 2 * (b + 2) = m + 1) :
    ∑ u : Packet m, best p b n u ≤ 2 * Track.score p m b n := by
  let a := channel p m b n 0
  let c := channel p m b n 1
  let f := fun u => if c u ≤ a u then (1 : ℝ) else 0
  have e (u : Packet m) :
      best p b n u = c u + (a u * f u - c u * f u) := by
    change max (a u) (c u) = _
    by_cases h : c u ≤ a u
    · simp [f,h]
    simp [f,h,max_eq_right (le_of_not_ge h)]
  simp only [e, sum_add_distrib, sum_sub_distrib]
  have t : ∑ u, c u = 1 := (prob hp (by linarith) _).sum_eq_one
  have d := (abs_le.mp (testing hp hu fit f fun u => by unfold f;split <;> norm_num)).2
  unfold Track.score
  change (∑ u, channel p m b n 1 u) = 1 at t
  unfold a c
  linarith only [t,d]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Disclosure

end

section

/-!
## Pushing the joint fault experiment onto finite packets

For a register of prepared inputs, allow a different planned
lookahead at each slot. Independence is used only in the input
preparation draws. The receiver may use all packets jointly.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Disclosure

open SurfaceComputation.Window FrameDem

open Loader (probability Receiver)
open Track (Packet packet)
open Register.Factory

variable {m k : ℕ} {p : ℝ}
variable (b n : Fin k → ℕ)

abbrev Samples (m k : ℕ) := Fin k → Finset (Row.Site m)
abbrev Reports (m k : ℕ) := Fin k → Packet m

noncomputable def packets (x : Loader.Bits k) (S : Samples m k) : Reports m k :=
  fun i => packet (b i) (n i) (x i) (S i)

noncomputable def density (p : ℝ) (x : Loader.Bits k) (u : Reports m k) :=
  ∏ i, channel p m (b i) (n i) (x i) (u i)

open scoped Classical in
theorem weight_at (p : ℝ) (x : Loader.Bits k) (u : Reports m k) :
    density b n p x u =
      ∑ S : Samples m k, if u = packets b n x S then probability (fun _ => m) p S else 0 := by
  unfold density channel
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun S _ => ?_
  by_cases h : u = packets b n x S
  · rw [ite_eq_left h]
    exact prod_congr rfl fun i _ => ite_eq_left (congrFun h i)
  rw [ite_eq_right h]
  obtain ⟨i,ne⟩ := not_forall.mp (mt funext h)
  exact prod_eq_zero (mem_univ i) (ite_eq_right ne)

theorem joint (p : ℝ) (x : Loader.Bits k) (f : Reports m k → ℝ) :
    ∑ u, density b n p x u * f u =
      ∑ S : Samples m k, probability (fun _ => m) p S * f (packets b n x S) := by
  simp only [weight_at,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_eq_single_of_mem (packets b n x S) (mem_univ _)]
  · rw [ite_eq_left rfl]
  intro z _ ne
  rw [ite_eq_right ne,zero_mul]

theorem normalized (hp : 0 ≤ p) (hu : p ≤ 1) (x : Loader.Bits k) :
    IsProbDist (density (m := m) b n p x) := by
  constructor
  · exact fun u => prod_nonneg fun _ _ => (prob hp hu _).nonneg _
  unfold density
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun _ _ => (prob hp hu _).sum_eq_one

noncomputable def cap (p : ℝ) (u : Reports m k) := ∏ i, best p (b i) (n i) (u i)

theorem dominates (hp : 0 ≤ p) (hu : p ≤ 1) (x : Loader.Bits k) (u : Reports m k) :
    density b n p x u ≤ cap b n p u := by
  refine prod_le_prod₀ (fun i _ => (prob hp hu _).nonneg _) fun i _ => ?_
  unfold best
  rcases F2.eq_zero_or_eq_one (x i) with e|e
  · rw [e]
    exact le_max_left _ _
  rw [e]
  exact le_max_right _ _

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Disclosure

end

section

/-!
## Joint success and distance for an arbitrary receiver

A receiver may measure the released register jointly and use
additional independent random resources. Grant it the packet
even when this supplies more information than a quantum
measurement. Pointwise domination and normalization suffice.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Disclosure

open SurfaceComputation.Window FrameDem

open Loader (probability Receiver)
open Track (Packet packet)
open Register.Factory

variable {m k : ℕ} {p : ℝ}
variable (b n : Fin k → ℕ)

def Fits (m : ℕ) := ∀ i, n i + 2 * (b i + 2) = m + 1

noncomputable def score (m : ℕ) (p : ℝ) := ∏ i, Track.score p m (b i) (n i)

theorem ceiling (hp : 0 ≤ p) (hu : p ≤ 1 / 2) (fit : Fits b n m) :
    ∑ u : Reports m k, cap b n p u ≤ Fintype.card (Loader.Bits k) * score b n m p := by
  unfold cap score
  rw [← Fintype.prod_sum]
  have eq : (Fintype.card (Loader.Bits k) : ℝ) = ∏ _ : Fin k, (2 : ℝ) := by
    simp [Loader.Bits,show Fintype.card F2 = 2 from rfl]
  rw [eq,← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => sum_nonneg fun u _ => ?_) fun i _ => optimal hp hu (fit i)
  exact le_max_of_le_left ((prob hp (by linarith) _).nonneg _)

variable (D : Reports m k → Loader.Bits k → ℝ)
    (valid : ∀ u, IsProbDist (D u))

noncomputable def law (p : ℝ) (x y : Loader.Bits k) := ∑ u, density b n p x u * D u y

include valid

theorem distribution (hp : 0 ≤ p) (hu : p ≤ 1) (x : Loader.Bits k) :
    IsProbDist (law b n D p x) := by
  constructor
  · exact fun _ => sum_nonneg fun _ _ =>
      mul_nonneg ((normalized b n hp hu x).nonneg _) ((valid _).nonneg _)
  unfold law
  rw [sum_comm]
  simp only [← mul_sum, fun u => (valid u).sum_eq_one, mul_one]
  exact (normalized b n hp hu x).sum_eq_one

theorem total (hp : 0 ≤ p) (hu : p ≤ 1 / 2) (fit : Fits b n m) :
    ∑ x, law b n D p x x ≤ Fintype.card (Loader.Bits k) * score b n m p := by
  refine le_trans ?_ (ceiling b n hp hu fit)
  unfold law
  rw [sum_comm]
  refine sum_le_sum fun u _ => ?_
  calc
    _ ≤ ∑ x, cap b n p u * D u x :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
        (dominates b n hp (by linarith) x u) ((valid u).nonneg x)
    _ = _ := by rw [← mul_sum,(valid u).sum_eq_one,mul_one]

theorem worst (hp : 0 ≤ p) (hu : p ≤ 1 / 2) (fit : Fits b n m) :
    ∃ x, 1 - score b n m p ≤ statDist (law b n D p x) (Receiver.ideal x) := by
  by_contra! bad
  have lt (x) (_ : x ∈ univ) : score b n m p < law b n D p x x := by
    have a := bad x
    rw [Receiver.point _ _ (distribution b n D valid hp (by linarith) x)] at a
    exact (sub_lt_sub_iff_left (1 : ℝ)).mp a
  have a := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset (Loader.Bits k)).Nonempty) lt
  rw [sum_const,card_univ,nsmul_eq_mul] at a
  exact (total b n D valid hp hu fit).not_gt a

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Disclosure

end

section

/-!
## Removing the packet from the actual continuation

A phase-invariant receiver of the prepared blocks has exactly
the same law as feeding their canonical rays to that receiver.
The auxiliary packet is used only to factor the probability
calculation. All private preparation tapes are summed out.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Disclosure

open SurfaceComputation.Window FrameDem

open Loader (probability Receiver)
open Track (Packet packet)
open Register.Factory

variable {m k : ℕ} {p : ℝ}
variable (b n : Fin k → ℕ)

variable (D : Receiver (fun _ : Fin k => m))

noncomputable def produced (x : Loader.Bits k) (S : Samples m k) :=
  together (P := fun _ : Fin k => Square m) fun i => Track.draw (S i) (b i) (n i) (x i)

noncomputable def answer (u : Reports m k) := D.answer (fun i => Track.release (u i))

theorem valid (u : Reports m k) : IsProbDist (answer D u) := D.valid _

theorem canonical_tapes (x : Loader.Bits k) (S : Samples m k) :
    (produced b n x S).Ensures (fun u => ∀ i, Scanned.Phase (u i).ket
      (Track.release (packets b n x S i)).ket) :=
  protected_tapes (I := Fin k) (P := fun _ => Square m)
    (D := fun i => Track.draw (S i) (b i) (n i) (x i))
    (Q := fun i z => Scanned.Phase z.ket (Track.release (packets b n x S i)).ket)
    (fun i => Track.sufficient (S i) (b i) (n i) (x i))

theorem response (x : Loader.Bits k) (S : Samples m k) (y : Loader.Bits k) :
    (produced b n x S).expect (fun v => D.answer v y) = answer D (packets b n x S) y := by
  let v := fun i => Track.release (packets b n x S i)
  let M := produced b n x S
  have a := canonical_tapes b n x S
  refine Eq.trans ?_ (Draw.expect_const M (D.answer v y))
  unfold Draw.expect
  refine sum_congr rfl fun t _ => ?_
  rcases (M.nonneg t).eq_or_lt with h|h
  · change M.weight t * _ = M.weight t * _
    rw [← h,zero_mul,zero_mul]
  exact congrArg (M.weight t * ·) (congrFun (D.phase _ _ (a t h)) y)

theorem output_law (p : ℝ) (x y : Loader.Bits k) :
    ∑ S : Samples m k, probability (fun _ => m) p S *
      (produced b n x S).expect (fun v => D.answer v y) =
        law b n (answer D) p x y := by
  simp_rw [response]
  exact (joint b n p x (fun u => answer D u y)).symm

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Disclosure

end

section

/-!
## A fixed many-row assignment on every input reservation

Use only the physical locations already present on the
elementary controller calendar. All non-input locations retain
their given marks. The assignment is independent of the input
word, all fault flags and all private quantum outcomes.
-/

open Finset Matrix SurfaceComputation
open ZFrame SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared
open Relay (RowIndex Roots)

variable {K r n k : ℕ}
open Memory.Extraction (Stamp)
open Lanes
variable (hk : 0 < k)
variable (w : Fin n → ℕ) (Z : Location K r n k → Stamp)

def stages (K : ℕ) (w : Fin n → ℕ) : Fin n → ℕ := fun i => Row.stages (K + 1) (w i)

noncomputable def axis (K : ℕ) (w : Fin n → ℕ) (z : Local K n) : Stamp :=
  Wiring.label (square (K + 1)) (Track.pattern (K + 1) (w z.1) (stages K w z.1)) z.2

noncomputable def assignment : Location K r n k → Stamp :=
  Function.extend (port K r n hk) (axis K w) Z

theorem assignment_at (z : Local K n) :
    assignment hk w Z (port K r n hk z) = axis K w z :=
  (port K r n hk).injective.extend_apply _ _ _

theorem assigned (fixed : ∀ i, (Z i).1 ≠ 0) (i : Location K r n k) :
    (assignment hk w Z i).1 ≠ 0 := by
  by_cases h : ∃ z, port K r n hk z = i
  · obtain ⟨z,rfl⟩ := h
    rw [assignment_at]
    exact Wiring.active _
  rw [assignment,Function.extend_apply' _ _ _ h]
  exact fixed i

noncomputable def multi : FaultLabels (Draws K r n k) K r n k :=
  fun _ => assignment hk w Z

theorem many_pulses (U : FieldOf K n) (S : Draws K r n k) (i : Fin n) :
    Basis.pulses (refresh hk r U) (Timed.fuse (multi hk w Z)) S (Basis.atData K r hk i) =
      Track.faults (U i) (w i) (stages K w i) := by
  unfold Basis.pulses
  have h := at_input hk (r := r) U i
  have g : Lots.marks Job.circuit (Route.freshMarks (Timed.fuse (multi hk w Z)))
      (Basis.site (Basis.atData K r hk i)) =
      fun _ => Wiring.label (square (K + 1)) (Track.pattern (K + 1) (w i) (stages K w i)) :=
    funext fun _ => funext fun e => assignment_at hk w Z (i,e)
  change Lots.sub Job.circuit (Route.fresh (refresh hk r U)) (Basis.site (Basis.atData K r hk i)) =
    fun _ => U i at h
  rw [h,g]
  rfl

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

end
