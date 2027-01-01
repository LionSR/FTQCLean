/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Loader.ReportChannel
import FTQCLean.FT.Surface.Trellis.Controller.Expect
import FTQCLean.FT.Surface.Loader.PhysicalInputs
import FTQCLean.FT.Surface.Loader.DistanceWindow
import FTQCLean.FT.Surface.Loader.DataBound
import FTQCLean.FT.Surface.Trellis.Controller.Law

/-!
# Response of the compiled controller to the loaded word
-/

section

/-!
## A shared part of the two packet laws

If two words agree at a coordinate, the entire packet law
there is shared. Otherwise a common subdistribution has mass
at least one minus the single-bit contrast. Tensor these
subdistributions even for joint, adaptive receivers.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Disclosure

open SurfaceComputation.Window FrameDem

open Track (Packet factor)

variable {m k : ℕ} {p : ℝ}

theorem range_factor (hp : 0 ≤ p) (hu : p ≤ 1 / 2) {b n : ℕ}
    (fit : n + 2 * (b + 2) = m + 1) : factor p m b n ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨a,c⟩ := Track.base hp hu fit
  exact ⟨pow_nonneg a _,pow_le_one₀ a c⟩

noncomputable def overlap (p : ℝ) (m b n : ℕ) (x y : F2) (u : Packet m) :=
  min (channel p m b n x u) (channel p m b n y u)

theorem amount (hp : 0 ≤ p) (hu : p ≤ 1 / 2) {b n : ℕ}
    (fit : n + 2 * (b + 2) = m + 1) (x y : F2) :
    (if x = y then 1 else 1 - factor p m b n) ≤ ∑ u, overlap p m b n x y u := by
  have h (v : F2) : ∑ u, channel p m b n v u = 1 := (prob hp (by linarith) v).sum_eq_one
  have a : (∑ u : Packet m, overlap p m b n 0 1 u) + (∑ u : Packet m, best p b n u) = 2 := by
    rw [← sum_add_distrib]
    simp only [overlap,best,min_add_max,sum_add_distrib,h]
    norm_num
  have c := optimal hp hu fit
  unfold Track.score at c
  rcases F2.eq_zero_or_eq_one x with e|e <;> rcases F2.eq_zero_or_eq_one y with t|t
  · simp [e,t,overlap,h]
  · rw [e,t,ite_eq_right zero_ne_one]
    linarith only [c,a]
  · rw [e,t,ite_eq_right one_ne_zero]
    have z (u : Packet m) : overlap p m b n 1 0 u = overlap p m b n 0 1 u := min_comm _ _
    simp_rw [z]
    linarith only [c,a]
  simp [e,t,overlap,h]

variable (b n : Fin k → ℕ) (x y : Loader.Bits k)

noncomputable def common (p : ℝ) (u : Reports m k) :=
  ∏ i, overlap p m (b i) (n i) (x i) (y i) (u i)

noncomputable def shared (p : ℝ) (m : ℕ) :=
  ∏ i, if x i = y i then 1 else 1 - factor p m (b i) (n i)

theorem shared_mass (hp : 0 ≤ p) (hu : p ≤ 1 / 2) (fit : ∀ i, x i ≠ y i →
    n i + 2 * (b i + 2) = m + 1) :
    shared b n x y p m ≤ ∑ u : Reports m k, common b n x y p u := by
  unfold shared common
  rw [← Fintype.prod_sum]
  refine prod_le_prod₀ ?_ ?_
  · intro i _
    split
    · exact zero_le_one
    next h => exact sub_nonneg.mpr (range_factor hp hu (fit i h)).2
  intro i _
  by_cases h : x i = y i
  · have a := (prob (m := m) (b := b i) (n := n i) hp (by linarith) (y i)).sum_eq_one
    simp [h,overlap,a]
  exact amount hp hu (fit i h) _ _

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Disclosure

end

section

/-!
## Data processing for all finite output alphabets

A stochastic kernel can use the complete packet jointly.
The image of the common part lies below both outputs and
has exactly the same total mass.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Disclosure

open SurfaceComputation.Window FrameDem

open Track (Packet factor)

variable {m k : ℕ} {p : ℝ}
variable {Y : Type} [Fintype Y]
variable (b n : Fin k → ℕ) (D : Reports m k → Y → ℝ) (valid : ∀ u, IsProbDist (D u))

noncomputable def apply (μ : Reports m k → ℝ) (z : Y) :=
  ∑ u, μ u * D u z

include valid

theorem sum_apply (μ : Reports m k → ℝ) :
    ∑ z, apply D μ z = ∑ u, μ u := by
  unfold apply
  rw [sum_comm]
  simp only [← mul_sum,fun u => (valid u).sum_eq_one,mul_one]

theorem apply_prob (hp : 0 ≤ p) (hu : p ≤ 1) (x : Loader.Bits k) :
    IsProbDist (apply D (density b n p x)) := by
  have a := normalized (m := m) b n hp hu x
  exact ⟨fun z => sum_nonneg fun u _ => mul_nonneg (a.nonneg u) ((valid u).nonneg z),
    (sum_apply D valid _).trans a.sum_eq_one⟩

theorem mono {μ ν : Reports m k → ℝ} (h : ∀ u, μ u ≤ ν u) (z : Y) :
    apply D μ z ≤ apply D ν z :=
  sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (h u) ((valid u).nonneg z)

theorem contracts (hp : 0 ≤ p) (hu : p ≤ 1 / 2) (x y : Loader.Bits k)
    (fit : ∀ i, x i ≠ y i → n i + 2 * (b i + 2) = m + 1) :
    statDist (apply D (density b n p x)) (apply D (density b n p y)) ≤
      1 - shared b n x y p m := by
  let μ := density (m := m) b n p x
  let ν := density (m := m) b n p y
  let η := common (m := m) b n x y p
  have a (u : Reports m k) (i : Fin k) :
      0 ≤ overlap p m (b i) (n i) (x i) (y i) (u i) :=
    le_min ((prob hp (by linarith) _).nonneg _) ((prob hp (by linarith) _).nonneg _)
  have b₁ (u) : η u ≤ μ u :=
    prod_le_prod₀ (fun i _ => a u i) (fun _ _ => min_le_left ..)
  have b₂ (u) : η u ≤ ν u :=
    prod_le_prod₀ (fun i _ => a u i) (fun _ _ => min_le_right ..)
  have t (z) : |apply D μ z - apply D ν z| ≤ apply D μ z + apply D ν z - 2 * apply D η z :=
    abs_le.mpr ⟨by linarith only [mono D valid b₁ z],by linarith only [mono D valid b₂ z]⟩
  have e := sum_le_sum (s := univ) (fun z _ => t z)
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_apply D valid,
    sum_apply D valid,sum_apply D valid] at e
  have ex : ∑ u, μ u = 1 := (normalized b n hp (by linarith) x).sum_eq_one
  have ey : ∑ u, ν u = 1 := (normalized b n hp (by linarith) y).sum_eq_one
  have h : shared b n x y p m ≤ ∑ u, η u := shared_mass b n x y hp hu fit
  change 1 / 2 * ∑ z, |apply D μ z - apply D ν z| ≤ _
  linarith only [ex,ey,e,h]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Disclosure

end

section

/-!
## Disintegration for the full adaptive output alphabet

At fixed physical support outside private input preparation,
the subsequent controller defines a kernel from released
packets to outputs. The kernel includes all remaining private
tapes and on-demand factory choices. It is the same for every
value of the input.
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
variable {Y : Type} [DecidableEq Y]
variable (fit : Timed.Fits n) (P : Register.Logical.Circuit n Y k)
    (b : Policy n) (Z : Location K r n k → Stamp)
variable (x : Bits n)

noncomputable def render (S : Draws K r n k) (a : Disclosure.Reports (K + 1) n) :=
  effect id (Timed.fuse (multi hk b.data Z)) fit hk P S b.stock (fun i => Track.release (a i))

theorem render_prob [Fintype Y] (S : Draws K r n k) (a : Disclosure.Reports (K + 1) n) :
    IsProbDist (render hk fit P b Z S a) := by
  let L := Timed.fuse (multi hk b.data Z)
  let u := fun i => Track.release (a i)
  exact Streaming.average (extras id L hk S b.stock)
    (fun v => reply id L fit hk P S v u) (fun v => valid id L fit hk P S v u)

theorem manufactured (S : Draws K r n k) (U : FieldOf K n) :
    suppliedDraw (refresh hk r U) (Timed.fuse (multi hk b.data Z)) hk S b x =
      Disclosure.produced b.data (stages K b.data) x U := by
  unfold suppliedDraw Disclosure.produced
  simp_rw [many_pulses]

theorem responded (S : Draws K r n k) (U : FieldOf K n) (y : Y) :
    physical id (multi hk b.data Z) fit hk P (refresh hk r U S) b x y =
      render hk fit P b Z S (Disclosure.packets b.data (stages K b.data) x U) y := by
  let L := Timed.fuse (multi hk b.data Z)
  have away (u : Data K n) :
      effect (refresh hk r U) L fit hk P S b.stock u y = effect id L fit hk P S b.stock u y := by
    simp only [effect,reply,Timed.run,same_extras,roots,program]
  rw [batch,natural id (Timed.fuse (multi hk b.data Z)) fit hk P b x (refresh hk r U) S]
  change evaluate (refresh hk r U) (Timed.fuse (multi hk b.data Z)) fit hk P S b x y = _
  rw [dispatch_output,manufactured]
  apply Streaming.constant_on_support
  intro t pos
  have eq := Disclosure.canonical_tapes b.data (stages K b.data) x U t pos
  refine (away _).trans ?_
  exact congrArg (extras id L hk S b.stock).expect
    (funext fun v => congrFun (invariant id L fit hk P S v _ _ eq) y)

noncomputable def parallelLaw (p : ℝ) (x : Bits n) (y : Y) :=
  ∑ S : Draws K r n k, ToggleLaw.weight p S * physical id (multi hk b.data Z) fit hk P S b x y

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

end

section

/-!
## Every finite-output execution factors through the packet law

An exact equality disintegrates the independent circuit
fault law. The refreshed coordinates are precisely the
physical input slots. Program branches can process the
released blocks jointly and use all other resources.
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
variable {Y : Type} [DecidableEq Y]
variable (fit : Timed.Fits n) (P : Register.Logical.Circuit n Y k)
    (b : Policy n) (Z : Location K r n k → Stamp)
variable {p : ℝ}

noncomputable def kernel (p : ℝ) (a : Disclosure.Reports (K + 1) n) (y : Y) :=
  ∑ S, ToggleLaw.weight p S * render hk fit P b Z S a y

theorem stochastic [Fintype Y] (hp : 0 ≤ p) (hu : p ≤ 1) (a : Disclosure.Reports (K + 1) n) :
    IsProbDist (kernel hk fit P b Z p a) :=
  Streaming.average (noise (Location K r n k) hp hu)
    (fun S => render hk fit P b Z S a) (fun S => render_prob hk fit P b Z S a)

theorem packet_law (p : ℝ) (x : Bits n) :
    parallelLaw hk fit P b Z p x = Disclosure.apply (kernel hk fit P b Z p)
      (Disclosure.density b.data (stages K b.data) p x) := by
  funext y
  rw [parallelLaw,identical (port K r n hk)]
  have a (S : Draws K r n k) :
      (∑ U, probability (fun _ => K + 1) p U *
        physical id (multi hk b.data Z) fit hk P (refresh hk r U S) b x y) =
      ∑ u, Disclosure.density b.data (stages K b.data) p x u * render hk fit P b Z S u y := by
    simp_rw [responded]
    exact (Disclosure.joint b.data (stages K b.data) p x
      (fun u => render hk fit P b Z S u y)).symm
  change (∑ S, ToggleLaw.weight p S * ∑ U, probability (fun _ => K + 1) p U *
    physical id (multi hk b.data Z) fit hk P (refresh hk r U S) b x y) = _
  simp_rw [a]
  simp only [Disclosure.apply,kernel,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem parallel_prob [Fintype Y] (hp : 0 ≤ p) (hu : p ≤ 1) (x : Bits n) :
    IsProbDist (parallelLaw hk fit P b Z p x) := by
  rw [packet_law]
  exact Disclosure.apply_prob _ _ _ (stochastic hk fit P b Z hp hu) hp hu x

theorem fits_rows (h : ∀ i, 2 * (b.data i + 2) ≤ K + 2) :
    Disclosure.Fits b.data (stages K b.data) (K + 1) :=
  fun i => Row.size_of (h i)

theorem contrast [Fintype Y] (hp : 0 ≤ p) (hu : p ≤ 1 / 2)
    (x y : Bits n) (h : ∀ i, x i ≠ y i → 2 * (b.data i + 2) ≤ K + 2) :
    statDist (parallelLaw hk fit P b Z p x) (parallelLaw hk fit P b Z p y) ≤
      1 - Disclosure.shared b.data (stages K b.data) x y p (K + 1) := by
  rw [packet_law,packet_law]
  exact Disclosure.contracts _ _ _ (stochastic hk fit P b Z hp (by linarith))
    hp hu x y (fun i hi => Row.size_of (h i hi))

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

end

section

/-!
## Joint output of a physical word reader

The reader is one of the circuits which a universal
choice of preparation windows must support. It uses the
same adaptive controller, with every error branch kept.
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
variable (fit : Timed.Fits n) (P : Register.Logical.Circuit n (Bits n) k)
    (b : Policy n) (Z : Location K r n k → Stamp)
variable {p : ℝ} (hp : 0 ≤ p)

include hp in
theorem many_rows (half : p ≤ 1 / 2) (reads : Reads P)
    (h : ∀ i, 2 * (b.data i + 2) ≤ K + 2) :
    ∃ x, IsProbDist (parallelLaw hk fit P b Z p x) ∧
      1 - Disclosure.score b.data (stages K b.data) (K + 1) p ≤
        statDist (parallelLaw hk fit P b Z p x) (P.law (Register.Logical.ket x)) := by
  have u : p ≤ 1 := by linarith
  obtain ⟨x,v⟩ := Disclosure.worst _ _ _ (stochastic hk fit P b Z hp u) hp half (fits_rows b h)
  refine ⟨x,parallel_prob hk fit P b Z hp u x,?_⟩
  rw [packet_law,reads x]
  exact v

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

end

section

/-!
## The compiled word becomes as hard to read as independent fair bits

The minimum distance needed in this statement depends only
on the noise rate, the lookahead cap and the target advantage.
There is no dependence on the number of input slots, the other
preparation jobs, the factory schedule or the receiver.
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
variable {p : ℝ}

theorem no_advantage (hp : 0 < p) (hu : p ≤ 1 / 2) (B : ℕ) {η : ℝ} (he : 0 < η) :
    ∃ N, ∀ {K r n k : ℕ}, N ≤ K → ∀ (hk : 0 < k) (fit : Timed.Fits n)
      (P : Register.Logical.Circuit n (Bits n) k), Reads P →
      ∀ b : Policy n, (∀ i, b.data i ≤ B) → ∀ Z : Location K r n k → Stamp,
        ∃ x, IsProbDist (parallelLaw hk fit P b Z p x) ∧
          1 - ((1 + η) / 2) ^ n ≤
            statDist (parallelLaw hk fit P b Z p x) (P.law (Register.Logical.ket x)) := by
  obtain ⟨N,g⟩ := Track.bounded hp hu B he
  refine ⟨N,?_⟩
  intro K r n k hK hk fit P reads b hb Z
  have t (i) := g (K + 1) (by omega) (b.data i) (hb i)
  obtain ⟨x,d,h⟩ := many_rows hk fit P b Z hp.le hu reads (fun i => (t i).1)
  refine ⟨x,d,le_trans (sub_le_sub_left ?_ _) h⟩
  rw [show ((1 + η) / 2) ^ n = ∏ _ : Fin n, (1 + η) / 2 by
    rw [prod_const,card_univ,Fintype.card_fin]]
  refine prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
  · have a := (Track.base hp.le hu (Row.size_of (t i).1)).1
    unfold Track.score Track.factor stages
    positivity
  unfold Track.score stages
  linarith only [(t i).2]

theorem one_input (hp : 0 < p) (hu : p ≤ 1 / 2) (B : ℕ) {η : ℝ} (he : 0 < η) :
    ∃ (P : Register.Logical.Circuit 1 (Bits 1) 1) (N : ℕ), Reads P ∧
      ∀ {K r : ℕ}, N ≤ K → ∀ b : Policy 1, (∀ i, b.data i ≤ B) →
        ∀ Z : Location K r 1 1 → Stamp,
          ∃ x, 1 / 2 - η ≤ statDist
            (parallelLaw (by decide) (by unfold Timed.Fits; decide) P b Z p x)
            (P.law (Register.Logical.ket x)) := by
  obtain ⟨N,h⟩ := no_advantage hp hu B (show 0 < 2 * η by positivity)
  obtain ⟨P,a⟩ := exists_reader 1
  refine ⟨P,N,a,?_⟩
  intro K r hK b hb Z
  obtain ⟨x,_,v⟩ := h hK (by decide) (by unfold Timed.Fits; decide) P a b hb Z
  rw [pow_one] at v
  exact ⟨x,le_trans (by linarith) v⟩

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

end

section

/-!
## A comparison at identical calendar and physical marks

Retain the original width, all controller transitions and
the product fault law. Compare changing just the data-slot
lookahead with the original distance-scaled policy. Also
bound the streaming alternative, with the same physical
locations and its persistent classical table.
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
variable {Y : Type} [Fintype Y] [DecidableEq Y]
variable (fit : Timed.Fits n) (P : Register.Logical.Circuit n Y k)
    (b : Policy n) (Z : Location K r n k → Stamp)
variable {p ε : ℝ}

open ToggleLaw

noncomputable def streamLaw (p : ℝ) (x : Bits n) (y : Y) :=
  ∑ S : Draws K r n k, weight p S *
    Streaming.physical id (multi hk b.data Z) x hk P fit S y

noncomputable def longLaw (p : ℝ) :=
  output hk fit (uniform n (K + 2)) P id (multi hk b.data Z) (weight p)

theorem alternatives (hp : 0 < p) (h : p ≤ Buffered.rate) (ok : Buffered.budget K r n k ≤ ε)
    (x : Bits n) :
    IsProbDist (longLaw hk fit P b Z p x) ∧
    statDist (longLaw hk fit P b Z p x) (P.law (Register.Logical.ket x)) ≤ ε ∧
    IsProbDist (streamLaw hk fit P b Z p x) ∧
    statDist (streamLaw hk fit P b Z p x) (P.law (Register.Logical.ket x)) ≤ ε / 2 := by
  classical
  have a := h.trans Buffered.rate_eq.le
  have u : p ≤ 1 := a.trans Prepared.rate_le_one
  let L := multi hk b.data Z
  let μ : Draws K r n k → ℝ := weight p
  have pos : ∀ S, 0 ≤ μ S := faultWeight_nonneg (fun _ => hp.le) (fun _ => u)
  have noise : IsLocalStochastic (fiberWeight id μ) (fun _ => p) :=
    Streaming.Comparison.independent hp u
  have total : ∑ S, μ S = 1 := sum_faultWeight _
  obtain ⟨d,g⟩ := sufficient hk fit h ok P id L μ pos noise x
  have each := Streaming.normalized id L x hk P fit
  refine ⟨d,g,⟨fun y => sum_nonneg fun S _ => mul_nonneg (pos S) ((each S).nonneg y),?_⟩,?_⟩
  · unfold streamLaw
    rw [sum_comm]
    refine Eq.trans (sum_congr rfl ?_) total
    intro S _
    rw [← Finset.mul_sum]
    exact (congrArg (weight p S * ·) (each S).sum_eq_one).trans (mul_one _)
  refine (statDist_mixture_le pos total each (P.law_dist (Basis.unit x))
    (Streaming.Bad id (Timed.fuse L)) (fun _ v => Streaming.faithful id L x hk P fit v)).trans ?_
  refine (Witnessed.prob_le pos noise (Streaming.witnessed id (Timed.fuse L)
    noise.rate_nonneg (fun _ => a))).trans ?_
  rw [Buffered.budget] at ok
  linarith only [ok]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

end

section

/-!
## Isolating a single data preparation in a clocked program

Choose arbitrarily high distance with small certified error
for both established policies. The third run changes only
the initial data-slot lookahead. Its error can approach one
half on the very same input under the same physical fault law.
No factory failure is discarded in any of the three runs.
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
variable {p ε : ℝ}

theorem unbounded_distance (hp : 0 < p) (h : p ≤ Buffered.rate) (M : ℕ) (he : 0 < ε) :
    ∃ K r, M ≤ K ∧ Buffered.budget K r 1 1 ≤ ε := by
  have u := (h.trans Buffered.rate_eq.le).trans Streaming.Comparison.rate_half
  obtain ⟨P,δ,_,hd,w⟩ := floor hp u (M + 2)
  obtain ⟨_,_,cap⟩ := Buffered.parameters
  let a := min (min ε (δ / 2)) 1
  obtain ⟨K,r,_,_,ok⟩ := cap 1 1 a (by unfold a;positivity) (min_le_right ..)
  refine ⟨K,r,?_,ok.trans ((min_le_left ..).trans (min_le_left ..))⟩
  by_contra! small
  let Z : Location K r 1 1 → Stamp := fun _ => Memory.Extraction.xStamp
  let b := uniform 1 (K + 2)
  obtain ⟨x,v⟩ := w b (fun i => by change K + 2 ≤ M + 2;omega) Z
  have bound : Accurate (n := 1) (k := 1) (by decide) (by unfold Timed.Fits;decide) K r b p a :=
    sufficient _ _ h ok
  have t := applies (by decide) (by unfold Timed.Fits; decide) hp (by linarith) bound P Z x
  have e : a ≤ δ / 2 := (min_le_left ..).trans (min_le_right ..)
  exact (lt_irrefl δ) (v.trans_lt (t.trans_lt (e.trans_lt (half_lt_self hd))))

def single (b d : ℕ) : Policy 1 := ⟨fun _ => b,d⟩

abbrev fitOne : Timed.Fits 1 := by unfold Timed.Fits;decide

theorem separation (hp : 0 < p) (h : p ≤ Buffered.rate) (he : 0 < ε) (B M : ℕ) :
    ∃ (P : Register.Logical.Circuit 1 (Bits 1) 1) (K r : ℕ), Reads P ∧ M ≤ K ∧ B < K + 2 ∧
      ∀ b ≤ B, ∀ Z : Location K r 1 1 → Stamp, ∃ x,
        let short := single b (K + 2)
        let target := P.law (Register.Logical.ket x)
        let fast := parallelLaw (by decide) fitOne P short Z p x
        let large := longLaw (by decide) fitOne P short Z p x
        let online := streamLaw (by decide) fitOne P short Z p x
        IsProbDist fast ∧ IsProbDist large ∧ IsProbDist online ∧
        1 / 2 - ε ≤ statDist fast target ∧ statDist large target ≤ ε ∧
          statDist online target ≤ ε / 2 := by
  have u := (h.trans Buffered.rate_eq.le).trans Streaming.Comparison.rate_half
  obtain ⟨P,N,a,g⟩ := one_input hp u B he
  obtain ⟨K,r,hK,ok⟩ := unbounded_distance hp h (max M (max N B)) he
  refine ⟨P,K,r,a,by omega,by omega,?_⟩
  intro b hb Z
  obtain ⟨x,v⟩ := g (by omega : N ≤ K) (single b (K + 2)) (fun _ => hb) Z
  obtain ⟨d,t,z,q⟩ := alternatives (by decide) fitOne P (single b (K + 2)) Z hp h ok x
  exact ⟨x,parallel_prob (by decide) fitOne P (single b (K + 2)) Z hp.le (by linarith) x,d,z,v,t,q⟩

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

end
