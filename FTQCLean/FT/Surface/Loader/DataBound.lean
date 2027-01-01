/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Loader.PhysicalInputs
import FTQCLean.FT.Surface.Trellis.Controller.Comparison
import FTQCLean.FT.Surface.Window.Controller.Parameters

/-!
# The least data and uniform lookaheads over all distances
-/

section

/-!
## A fixed deadline fails at the compiled logical output

The experiment uses an input-independent program reading every
bit. Each run has an ordinary physical output even on a failure.
The lower bound holds for every choice of the other marks, provided
they are fixed in advance and used in the same program for all inputs.
-/

open Finset Matrix SurfaceComputation
open ZFrame SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared
open Memory.Extraction (Stamp)

variable {K r n k : ℕ} {p : ℝ}

theorem worst (hp : 0 < p) (hu : p ≤ 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n k B : ℕ} (hk : 0 < k) (fit : Timed.Fits n)
      (P : Register.Logical.Circuit n (Bits n) k), Reads P →
      ∀ {K r : ℕ} (b : Policy n), (∀ i, b.data i ≤ B) →
        ∀ Z : Location K r n k → Stamp, ∃ x, IsProbDist (law hk fit P b Z p x) ∧
          1 - (1 - c * p ^ (2 * (B + 2))) ^ n ≤
            statDist (law hk fit P b Z p x) (P.law (Register.Logical.ket x)) := by
  have u : p ≤ 1 := by linarith
  obtain ⟨c,hc,_,bound⟩ := Loader.word_bound hp hu
  refine ⟨c,hc,?_⟩
  intro n k B hk fit P h K r b hb Z
  obtain ⟨x,e⟩ := bound (environment hk fit P b Z hp.le u) b.data hb
  refine ⟨x,normalized hk fit P b Z hp.le u x,?_⟩
  rw [represented hk fit P b Z hp.le u,h x]
  exact e

theorem floor (hp : 0 < p) (hu : p ≤ 1 / 2) (B : ℕ) :
    ∃ (P : Register.Logical.Circuit 1 (Bits 1) 1) (δ : ℝ), Reads P ∧ 0 < δ ∧
      ∀ {K r : ℕ} (b : Policy 1), (∀ i, b.data i ≤ B) →
        ∀ Z : Location K r 1 1 → Stamp,
          ∃ x, δ ≤ statDist (law (by decide) (by unfold Timed.Fits; decide) P b Z p x)
            (P.law (Register.Logical.ket x)) := by
  obtain ⟨c,hc,bound⟩ := worst hp hu
  obtain ⟨P,hP⟩ := exists_reader 1
  refine ⟨P,c * p ^ (2 * (B + 2)),hP,by positivity,?_⟩
  intro K r b hb Z
  obtain ⟨x,_,e⟩ := bound (by decide) (by unfold Timed.Fits; decide) P hP b hb Z
  rw [pow_one, sub_sub_cancel] at e
  exact ⟨x,e⟩

theorem fixed_failure (hp : 0 < p) (hu : p ≤ 1 / 2) (B : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀, ∀ n ≥ n₀, ∀ (hn : 0 < n) (fit : Timed.Fits n),
      ∃ P : Register.Logical.Circuit n (Bits n) n, Reads P ∧
        ∀ {K r : ℕ} (b : Policy n), (∀ i, b.data i ≤ B) →
          ∀ Z : Location K r n n → Stamp, ∃ x, IsProbDist (law hn fit P b Z p x) ∧
            1 - η < statDist (law hn fit P b Z p x) (P.law (Register.Logical.ket x)) := by
  have u : p ≤ 1 := by linarith
  obtain ⟨n₀,g⟩ := Loader.fixed_failure hp hu B hη
  refine ⟨n₀,?_⟩
  intro n h hn fit
  obtain ⟨P,hP⟩ := exists_reader n
  refine ⟨P,hP,?_⟩
  intro K r b hb Z
  obtain ⟨x,d,e⟩ := g n h _ b.data hb (environment hn fit P b Z hp.le u)
  refine ⟨x,?_⟩
  rw [represented hn fit P b Z hp.le u,hP x]
  exact ⟨d,e⟩

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

end

section

/-!
## Optimizing a lookahead cap in the timed compiler

In this experiment the compiler chooses distance, factory level
and all supply lookaheads before seeing the source, noise or input.
The target is uniform over all adaptive controllers and all
joint local-stochastic support laws admitted by the compiler. The
stock lookahead may be chosen independently or tied to a single
common value across every data and ancillary job.
-/

open Finset Matrix SurfaceComputation
open ZFrame SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared
open Memory.Extraction (Stamp)

variable {K r n k : ℕ} {p : ℝ}
variable {B : ℕ} {ε : ℝ} (hk : 0 < k) (fit : Timed.Fits n)

noncomputable def output {Ω Y : Type} [Fintype Ω] [DecidableEq Y] (b : Policy n)
    (P : Register.Logical.Circuit n Y k)
    (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)
    (μ : Ω → ℝ) (x : Bits n) (y : Y) :=
  ∑ ω, μ ω * physical path L fit hk P ω b x y

def Accurate (K r : ℕ) (b : Policy n) (p ε : ℝ) : Prop :=
  ∀ {Ω Y : Type} [Fintype Ω] [Fintype Y] [DecidableEq Y] (P : Register.Logical.Circuit n Y k)
    (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)
    (μ : Ω → ℝ), (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (fiberWeight path μ) (fun _ => p) →
    ∀ x, IsProbDist (output hk fit b P path L μ x) ∧
      statDist (output hk fit b P path L μ x) (P.law (Register.Logical.ket x)) ≤ ε

def Enough (p ε : ℝ) (B : ℕ) : Prop :=
  ∃ K r, ∃ b : Policy n, (∀ i, b.data i ≤ B) ∧ Accurate hk fit K r b p ε

def Common (p ε : ℝ) (w : ℕ) : Prop :=
  ∃ K r, Accurate hk fit K r (uniform n w) p ε

theorem includes (e : Common hk fit p ε B) : Enough hk fit p ε B := by
  obtain ⟨K,r,a⟩ := e
  exact ⟨K,r,uniform n B,fun _ => le_rfl,a⟩

theorem sufficient (h : p ≤ Buffered.rate) (ok : Buffered.budget K r n k ≤ ε) :
    Accurate hk fit K r (uniform n (K + 2)) p ε := by
  intro Ω Y instΩ instY eqY P path L μ pos faults x
  have e : output hk fit (uniform n (K + 2)) P path L μ x =
      Buffered.distribution path L x fit hk P μ := by
    funext y
    simp only [output, buffered, Buffered.distribution]
  rw [e]
  obtain ⟨a,_,g⟩ := Buffered.distribution_bound path L x fit hk P pos faults (fun _ => h)
  exact ⟨a,g.trans ok⟩

theorem applies {b : Policy n} (hp : 0 < p) (hu : p ≤ 1)
    (ok : Accurate hk fit K r b p ε) (P : Register.Logical.Circuit n (Bits n) k)
    (Z : Location K r n k → Stamp) (x : Bits n) :
    statDist (law hk fit P b Z p x) (P.law (Register.Logical.ket x)) ≤ ε :=
  (ok P id (labels hk b.data Z) (ToggleLaw.weight p)
    (faultWeight_nonneg (fun _ => hp.le) (fun _ => hu))
    (Streaming.Comparison.independent hp hu) x).2

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

end

section

/-!
## Matching logarithmic windows for the compiled word experiment

With n input bits and n instructions, n positive and odd, a
single choice must work for every controller. Reading all bits
gives the lower bound. Running the original compiler gives the
upper bound. The lower bound allows different lookaheads on
different data jobs, even at the optimizing distance. The upper
bound uses a common lookahead for every supply job.
-/

open Finset Matrix SurfaceComputation
open ZFrame SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared
open Memory.Extraction (Stamp)

variable {K r n k : ℕ} {p : ℝ}
variable {B : ℕ} {ε : ℝ}

theorem necessary (hp : 0 < p) (h : p ≤ Buffered.rate) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n B : ℕ} {ε : ℝ} (hn : 0 < n) (fit : Timed.Fits n),
      0 < ε → ε < 1 → Enough hn fit p ε B →
        Real.log ((1 - ε) * n * c / ε) ≤ 2 * (B + 2 : ℝ) * (-Real.log p) := by
  have hu := (h.trans Buffered.rate_eq.le).trans Streaming.Comparison.rate_half
  have u : p ≤ 1 := by linarith
  obtain ⟨c,hc,need⟩ := Loader.necessary hp hu
  refine ⟨c,hc,?_⟩
  intro n B ε hn fit pos small ok
  obtain ⟨K,r,b,hb,a⟩ := ok
  obtain ⟨P,reads⟩ := exists_reader n
  let Z : Location K r n n → Stamp := fun _ => Memory.Extraction.xStamp
  refine need (environment hn fit P b Z hp.le u) b.data hn pos small hb ?_
  intro x
  rw [← represented hn fit P b Z hp.le u, ← reads x]
  exact applies hn fit hp u a P Z x

theorem scale (hn : 0 < n) (hε : 0 < ε) (he : ε ≤ 1) :
    1 + Real.log ((max 1 (Sweep.steps n n) : ℕ) / ε) ≤
      1 + Real.log 24 + 2 * Real.log (n / ε) := by
  let N := max 1 (Sweep.steps n n)
  have le : N ≤ 24 * n ^ 2 := by
    refine max_le (by nlinarith) ?_
    unfold Sweep.steps Sweep.width
    have a : n / 2 + 1 + 1 ≤ 3 * n := by omega
    exact (Nat.mul_le_mul_right (8 * n) a).trans_eq (by ring)
  have ln : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from le_max_left ..)
  have bound : (N : ℝ) ≤ 24 * (n : ℝ) ^ 2 := by exact_mod_cast le
  have t : (N : ℝ) / ε ≤ 24 * (n / ε) ^ 2 := by
    rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ hε (by positivity), sq ε, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (by positivity) he).trans bound) hε.le
  have z := Real.log_le_log (div_pos (by linarith : (0 : ℝ) < N) hε) t
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at z
  change 1 + Real.log (N / ε) ≤ _
  push_cast at z
  linarith only [z]

theorem logarithmic (hp : 0 < p) (h : p ≤ Buffered.rate) :
    ∃ c L : ℝ, 0 < c ∧ 1 ≤ L ∧ ∀ {n : ℕ} {ε : ℝ} (hn : 0 < n) (fit : Timed.Fits n),
      0 < ε → ε < 1 → ∃ B W, IsLeast {w | Enough hn fit p ε w} B ∧
        IsLeast {w | Common hn fit p ε w} W ∧ B ≤ W ∧
        Real.log ((1 - ε) * n * c / ε) ≤ 2 * (B + 2 : ℝ) * (-Real.log p) ∧
        (W : ℝ) ≤ L * (1 + Real.log 24 + 2 * Real.log (n / ε)) := by
  classical
  obtain ⟨c,hc,need⟩ := necessary hp h
  obtain ⟨L,hL,choose⟩ := Buffered.parameters
  refine ⟨c,L,hc,hL,?_⟩
  intro n ε hn fit pos small
  obtain ⟨K,r,hd,_,ok⟩ := choose n n ε pos small.le
  have a : Common hn fit p ε (K + 2) := ⟨K,r,sufficient hn fit h ok⟩
  have u : ∃ w, Common hn fit p ε w := ⟨_,a⟩
  let W := Nat.find u
  have m : Common hn fit p ε W := Nat.find_spec u
  have e : ∃ w, Enough hn fit p ε w := ⟨W,includes hn fit m⟩
  let B := Nat.find e
  have g : Enough hn fit p ε B := Nat.find_spec e
  refine ⟨B,W,⟨g,fun _ hw => Nat.find_min' e hw⟩,⟨m,fun _ hw => Nat.find_min' u hw⟩,
    Nat.find_min' e (includes hn fit m),need hn fit pos small g,?_⟩
  have bound : (W : ℝ) ≤ ((K + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.find_min' u a
  exact (bound.trans hd).trans (mul_le_mul_of_nonneg_left (scale hn pos small.le) (by linarith))

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

end
