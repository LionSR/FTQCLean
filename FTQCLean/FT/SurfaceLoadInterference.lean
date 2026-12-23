/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceLoadCompilerResponse
import FTQCLean.FT.SurfaceLoadDataCap
import FTQCLean.FT.SurfaceLoadPhysicalInputs
import FTQCLean.FT.SurfaceLoadSizing

/-!
# Loss of input information in an adaptive interference experiment
-/

section

/-!
## Only varying coordinates need a short horizon

Coordinates common to the two words may be processed at
arbitrary lookahead. Even the number of these shared bits
is absent from the estimate.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Disclosure

open SurfaceComputation.Window FrameDem

open Track (Packet factor)

variable {m k : ℕ} {p : ℝ}
variable {B : ℕ} (b n : Fin k → ℕ) (x y : Loader.Bits k)

def changes := univ.filter fun i => x i ≠ y i

theorem difference {c : ℝ} (hc : c ≤ 1)
    (h : ∀ i, x i ≠ y i → factor p m (b i) (n i) ≤ c) :
    1 - shared b n x y p m ≤ (changes x y).card * c := by
  have a : (1 - c) ^ (changes x y).card ≤ shared b n x y p m := by
    rw [← prod_const]
    unfold changes
    rw [prod_filter]
    unfold shared
    refine prod_le_prod₀ (fun _ _ => ?_) fun i _ => ?_
    · split
      · exact sub_nonneg.mpr hc
      exact zero_le_one
    by_cases e : x i = y i
    · simp [e]
    rw [ite_eq_left e,ite_eq_right e]
    exact sub_le_sub_left (h i e) _
  have c₁ := one_add_mul_le_pow (show -2 ≤ -c by linarith) (changes x y).card
  rw [← sub_eq_add_neg] at c₁
  linarith only [a,c₁]

noncomputable def decay (p : ℝ) (B : ℕ) := p ^ (B + 2) / (2 * (gap B : ℝ))

theorem positive (hp : 0 < p) (B : ℕ) : 0 < decay p B := by
  have u : 0 < gap B := by unfold gap;omega
  unfold decay
  positivity

theorem exponent (hp : 0 < p) (hu : p ≤ 1 / 2) (bound : MassBound p m)
    {w l : ℕ} (fit : l + 2 * (w + 2) = m + 1) (hw : w ≤ B) :
    factor p m w l ≤ Real.exp (-(2 * decay p B * (m + 1 : ℝ))) := by
  have a := (cap_bound hp.le hu bound fit hw).2
  unfold Track.score capScore at a
  have t : 0 ≤ 1 - p ^ (B + 2) :=
    sub_nonneg.mpr (pow_le_one₀ hp.le (by linarith))
  have s : 1 - p ^ (B + 2) ≤ Real.exp (-(p ^ (B + 2))) :=
    by linarith only [Real.add_one_le_exp (-(p ^ (B + 2)))]
  refine le_trans ?_ ((pow_le_pow_left₀ t s (Track.population m B)).trans ?_)
  · linarith only [a]
  rw [← Real.exp_natCast_mul]
  apply Real.exp_le_exp.mpr
  have u : 0 < gap B := by unfold gap;omega
  have g : (m + 1 : ℝ) ≤ Track.population m B * (gap B : ℝ) := by
    exact_mod_cast Track.breadth m B
  unfold decay
  field_simp
  linarith only [g]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Disclosure

end

section

/-!
## Loss of input information for all finite output laws

Fix the cap only where the two input words differ. Even if
the rest of the register is prepared with arbitrarily long
lookahead, the final output laws approach one another,
uniformly over all subsequent adaptive programs, factory
levels, output alphabet sizes and running times.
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
open Disclosure (changes decay)
variable {p : ℝ}

theorem erasure_rate (hp : 0 < p) (hu : p ≤ 1 / 2) (B : ℕ) :
    ∃ N : ℕ, ∀ {K r n k : ℕ}, N ≤ K → ∀ {Y : Type} [Fintype Y] [DecidableEq Y]
      (hk : 0 < k) (fit : Timed.Fits n) (P : Register.Logical.Circuit n Y k)
      (b : Policy n) (Z : Location K r n k → Stamp) (x y : Bits n),
      (∀ i, x i ≠ y i → b.data i ≤ B) →
      statDist (parallelLaw hk fit P b Z p x) (parallelLaw hk fit P b Z p y) ≤
        (changes x y).card * Real.exp (-(2 * decay p B * ((K + 2 : ℕ) : ℝ))) := by
  obtain ⟨N,f⟩ := Track.mass_floor hp hu
  refine ⟨max N (2 * (B + 2)),?_⟩
  intro K r n k hK Y fi eq hk fit P b Z x y hb
  have h (i) (hi : x i ≠ y i) : 2 * (b.data i + 2) ≤ K + 2 := by
    have := hb i hi
    omega
  have s := Disclosure.positive hp B
  refine (contrast hk fit P b Z hp.le hu x y h).trans
    (Disclosure.difference _ _ _ _ (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) ?_)
  intro i hi
  have a := Disclosure.exponent hp hu (m := K + 1)
    (fun t => f (by omega : N ≤ K + 1) t) (Row.size_of (h i hi)) (hb i hi)
  rwa [show ((K + 2 : ℕ) : ℝ) = (↑(K + 1 : ℕ) + 1 : ℝ) by push_cast;ring]

theorem erasure (hp : 0 < p) (hu : p ≤ 1 / 2) (B : ℕ) :
    ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ {K r n k : ℕ}, N ≤ K →
      ∀ {Y : Type} [Fintype Y] [DecidableEq Y]
        (hk : 0 < k) (fit : Timed.Fits n) (P : Register.Logical.Circuit n Y k)
        (b : Policy n) (Z : Location K r n k → Stamp) (x y : Bits n),
      (∀ i, x i ≠ y i → b.data i ≤ B) →
      (changes x y).card ≤ Real.exp (c * ((K + 2 : ℕ) : ℝ)) →
      statDist (parallelLaw hk fit P b Z p x) (parallelLaw hk fit P b Z p y) ≤
        Real.exp (-(c * ((K + 2 : ℕ) : ℝ))) := by
  obtain ⟨N,h⟩ := erasure_rate hp hu B
  refine ⟨decay p B,N,Disclosure.positive hp B,?_⟩
  intro K r n k hK Y fi eq hk fit P b Z x y hb size
  refine (h hK hk fit P b Z x y hb).trans
    ((mul_le_mul_of_nonneg_right size (by positivity)).trans_eq ?_)
  rw [← Real.exp_add]
  congr 1
  ring

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

end

section

/-!
## Computing the amplitudes of an actual logical program

Use the existing columns on one qubit. The final measurement
projects and resets the qubit on each unnormalized branch.
-/

open Finset Matrix SurfaceComputation
open PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Interference

open SurfaceComputation.Window FrameDem

open Register.Logical (Circuit Gate ket read readColumn linear State)
open Register.Factory
open Register.Factory.Prepared

theorem two (f : F2 → ℝ) : ∑ i, f i = f 0 + f 1 := Fin.sum_univ_two f

theorem zero_ne : (0 : Bits 1) ≠ 1 := fun h => zero_ne_one (congrFun h 0)

theorem only (x : Bits 1) : x = 0 ∨ x = 1 := by
  rcases F2.eq_zero_or_eq_one (x 0) with h|h
  · left;funext i;rw [Subsingleton.elim i 0];exact h
  right;funext i;rw [Subsingleton.elim i 0];exact h

theorem expansion (f : Bits 1 → State 1) (v : State 1) :
    linear f v = v 0 • f 0 + v 1 • f 1 := by
  have t : (univ : Finset (Bits 1)) = {0,1} := by
    ext x
    simpa using only x
  rw [linear,t,sum_pair zero_ne]

theorem replace (x : Bits 1) (b : F2) : Function.update x 0 b = fun _ => b := by
  funext i
  rw [Subsingleton.elim i 0,Function.update_self]

theorem amplitude (x y : Bits 1) : ket x y = if y = x then 1 else 0 := by
  by_cases h : y = x
  · simp [ket,h]
  simp [ket,h]

noncomputable def s := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
noncomputable def z := Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)

theorem had (v : State 1) :
    (Gate.had 0).apply v 0 = (v 0 + v 1) * s ∧
    (Gate.had 0).apply v 1 = (v 0 - v 1) * s := by
  have a (x : Bits 1) : Function.update x 0 0 = 0 := replace x 0
  have b (x : Bits 1) : Function.update x 0 1 = 1 := replace x 1
  rw [Gate.apply,expansion]
  have t : (1 : F2).val = 1 := rfl
  constructor <;> simp [Gate.column,a,b,amplitude,Ne.symm zero_ne,s,t] <;> ring

theorem phase (v : State 1) :
    (Gate.phase 0).apply v 0 = v 0 ∧ (Gate.phase 0).apply v 1 = v 1 * z := by
  rw [Gate.apply,expansion]
  simp [Gate.column,amplitude,Ne.symm zero_ne,z]

theorem first (v : State 1) : read 0 0 v = v 0 • ket 0 := by
  have a (x : Bits 1) : Function.update x 0 0 = 0 := replace x 0
  rw [Register.Logical.read,expansion]
  simp [readColumn,a]

theorem second (v : State 1) : read 0 1 v = v 1 • ket 0 := by
  have a (x : Bits 1) : Function.update x 0 0 = 0 := replace x 0
  rw [Register.Logical.read,expansion]
  simp [readColumn,a]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Interference

end

section

/-!
## An input-dependent non-Clifford interference experiment

Interfere H, T and H on the private bit. Measure and reset,
then select H on zero and T on one. Only the second readout
is returned. Its law therefore depends on the first readout
through the gate chosen after the reset.
-/

open Finset Matrix SurfaceComputation
open PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Interference

open SurfaceComputation.Window FrameDem

open Register.Logical (Circuit Gate ket read readColumn linear State)
open Register.Factory
open Register.Factory.Prepared

def last (g : Gate 1) : Circuit 1 F2 2 :=
  .gate g (.measure 0 fun b => .output b)

def controlled : Circuit 1 F2 3 :=
  .measure 0 fun b => last (if b = 0 then .had 0 else .phase 0)

def program : Circuit 1 F2 6 :=
  .gate (.had 0) (.gate (.phase 0) (.gate (.had 0) controlled))

theorem scale : Complex.normSq s = 1 / 2 := by
  rw [s,Complex.normSq_inv,Complex.normSq_ofReal,Real.mul_self_sqrt (by norm_num),one_div]

theorem test (g : Gate 1) (v : State 1) :
    (last g).law v 1 = Complex.normSq (g.apply v 1) := by
  rw [last,Circuit.law,Circuit.law,two,Circuit.law,Circuit.law,
    ite_eq_right one_ne_zero,ite_eq_left rfl,zero_add,second,mass_smul,Basis.unit,mul_one]

theorem choice (v : State 1) : controlled.law v 1 = Complex.normSq (v 0) / 2 := by
  rw [controlled,Circuit.law,two,ite_eq_left rfl,ite_eq_right one_ne_zero,
    test,test,first,second,(had _).2,(phase _).2]
  simp only [Pi.smul_apply,smul_eq_mul,amplitude,ite_eq_right (Ne.symm zero_ne),↓reduceIte,
    mul_zero,mul_one,sub_zero,zero_mul,Complex.normSq_mul,scale,map_zero,add_zero]
  ring

theorem interference (v : State 1) :
    program.law v 1 = Complex.normSq ((v 0 + v 1) + (v 0 - v 1) * z) / 8 := by
  rw [program,Circuit.law,Circuit.law,Circuit.law,choice,(had _).1,(phase _).1,
    (phase _).2,(had _).1,(had _).2]
  rw [show (v 0 + v 1) * s + (v 0 - v 1) * s * z =
    ((v 0 + v 1) + (v 0 - v 1) * z) * s by ring]
  rw [Complex.normSq_mul,Complex.normSq_mul,scale]
  ring

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Interference

end

section

/-!
## Exact output law of the adaptive test

The two ideal probabilities differ by sqrt(2)/4. This is
a test of loading a private bit through a T injection in
superposition, including the reset and a subsequent branch.
-/

open Finset Matrix SurfaceComputation
open PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Interference

open SurfaceComputation.Window FrameDem

open Register.Logical (Circuit Gate ket read readColumn linear State)
open Register.Factory
open Register.Factory.Prepared

theorem components : Complex.normSq z = 1 ∧ z.re = Real.sqrt 2 / 2 := by
  constructor
  · rw [z,Complex.normSq_eq_norm_sq,Complex.norm_exp_ofReal_mul_I,one_pow]
  rw [z,Complex.exp_ofReal_mul_I_re,Real.cos_pi_div_four]

theorem zero_case : program.law (ket 0) 1 = (2 + Real.sqrt 2) / 8 := by
  rw [interference]
  rw [amplitude,amplitude,ite_eq_left rfl,ite_eq_right (Ne.symm zero_ne),add_zero,sub_zero,
    one_mul,Complex.normSq_add,components.1,map_one,one_mul,Complex.conj_re,components.2]
  ring

theorem one_case : program.law (ket 1) 1 = (2 - Real.sqrt 2) / 8 := by
  rw [interference]
  rw [amplitude,amplitude,ite_eq_right zero_ne,ite_eq_left rfl,zero_add,zero_sub,neg_mul,one_mul,
    ← sub_eq_add_neg,Complex.normSq_sub,components.1,map_one,one_mul,Complex.conj_re,components.2]
  ring

theorem signal :
    statDist (program.law (ket 0)) (program.law (ket 1)) = Real.sqrt 2 / 4 := by
  have t (u : Bits 1) : program.law (ket u) 0 + program.law (ket u) 1 = 1 :=
    (Fin.sum_univ_two _).symm.trans (program.law_dist (Basis.unit u)).sum_eq_one
  have a := Real.sqrt_nonneg 2
  have h₀ : program.law (ket 0) 0 - program.law (ket 1) 0 ≤ 0 := by
    linarith only [t 0,t 1,a,zero_case,one_case]
  have h₁ : 0 ≤ program.law (ket 0) 1 - program.law (ket 1) 1 := by
    linarith only [a,zero_case,one_case]
  rw [statDist,two,abs_of_nonpos h₀,abs_of_nonneg h₁]
  linarith only [t 0,t 1,zero_case,one_case]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Interference

end

section

/-!
## Two-point lower bound for the actual experiment

If the physical outputs cannot be distinguished for the two
possible preparations, one of them misses its target. The
ideal controller receives neither a copy of the private bit
nor the original preparation tape.
-/

open Finset Matrix SurfaceComputation
open PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Interference

open SurfaceComputation.Window FrameDem

open Register.Logical (Circuit Gate ket read readColumn linear State)
open Register.Factory
open Register.Factory.Prepared

open Memory.Extraction (Stamp)
variable {K r : ℕ} {p ε : ℝ}

theorem two_point (A : Bits 1 → F2 → ℝ) (h : statDist (A 0) (A 1) ≤ ε) :
    ∃ x, Real.sqrt 2 / 8 - ε / 2 ≤ statDist (A x) (program.law (ket x)) := by
  have a := statDist_triangle (program.law (ket 0)) (A 0) (program.law (ket 1))
  have b := statDist_triangle (A 0) (A 1) (program.law (ket 1))
  rw [signal,statDist_comm _ (A 0)] at a
  by_cases t : Real.sqrt 2 / 8 - ε / 2 ≤ statDist (A 0) (program.law (ket 0))
  · exact ⟨0,t⟩
  exact ⟨1,by linarith only [a,b,h,t]⟩

theorem lower (hp : 0 < p) (hu : p ≤ 1 / 2) (B : ℕ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ {K r : ℕ}, N ≤ K → ∀ b ≤ B,
      ∀ Z : Location K r 1 6 → Stamp,
        ∃ x, Real.sqrt 2 / 8 - ε / 2 ≤ statDist
          (parallelLaw (by decide) fitOne program (single b (K + 2)) Z p x)
          (program.law (ket x)) := by
  obtain ⟨c,N,hc,h⟩ := erasure hp hu B
  obtain ⟨M,t⟩ := exists_nat_gt (-Real.log ε / c)
  rw [div_lt_iff₀ hc] at t
  refine ⟨max M N,?_⟩
  intro K r hK b hb Z
  apply two_point
  refine (h (by omega : N ≤ K) (by decide) fitOne program (single b (K + 2)) Z 0 1
    (fun _ _ => hb) ?_).trans ?_
  · exact le_trans (show ((Lanes.Disclosure.changes (0 : Bits 1) 1).card : ℝ) ≤ 1 by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
      (Real.one_le_exp (by positivity))
  apply (Real.le_log_iff_exp_le he).mp
  have m : (M : ℝ) ≤ ((K + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ K + 2)
  linarith only [t,mul_le_mul_of_nonneg_left m hc.le]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Interference

end

section

/-!
## One adaptive program on four preparation policies

Only one data horizon changes between the short and original
runs. The logarithmic policy shortens all preparation jobs
at once. The streaming policy uses a persistent table. They
share the physical clock, marks and independent support law.
The estimate also holds for every allowed factory level.
-/

open Finset Matrix SurfaceComputation
open PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Interference

open SurfaceComputation.Window FrameDem

open Register.Logical (Circuit Gate ket read readColumn linear State)
open Register.Factory
open Register.Factory.Prepared

open Memory.Extraction (Stamp)
variable {K r : ℕ} {p ε : ℝ}

noncomputable def logLaw (b : ℕ) (Z : Location K r 1 6 → Stamp) (p ε : ℝ) :=
  output (by decide) fitOne (uniform 1 (Bounds.horizon K r 1 6 ε)) program id
    (multi (by decide) (single b (K + 2)).data Z) (ToggleLaw.weight p)

theorem separation (hp : 0 < p) (h : p ≤ Buffered.rate) (B : ℕ)
    (he : 0 < ε) (hu : ε ≤ 1) :
    ∃ N : ℕ, ∀ {K : ℕ}, N ≤ K → B < K + 2 ∧ (∃ r, Sizing.Fits K r) ∧
      ∀ r, Sizing.Fits K r → Bounds.horizon K r 1 6 ε ≤ Sizing.ceiling (K + 2) 6 ε ∧
      ∀ b ≤ B, ∀ Z : Location K r 1 6 → Stamp, ∃ x,
        let data := single b (K + 2)
        let target := program.law (ket x)
        let fast := parallelLaw (by decide) fitOne program data Z p x
        let large := longLaw (by decide) fitOne program data Z p x
        let online := streamLaw (by decide) fitOne program data Z p x
        let medium := logLaw b Z p ε x
        IsProbDist fast ∧ IsProbDist large ∧ IsProbDist online ∧ IsProbDist medium ∧
        Real.sqrt 2 / 8 - ε / 2 ≤ statDist fast target ∧
        statDist large target ≤ ε ∧ statDist online target ≤ ε / 2 ∧
        statDist medium target ≤ ε := by
  have u := (h.trans Buffered.rate_eq.le).trans Streaming.Comparison.rate_half
  obtain ⟨N,f⟩ := lower hp u B he
  obtain ⟨L,_,g⟩ := Sizing.all_distances N
  obtain ⟨M,t⟩ := exists_nat_gt (L * (1 + Real.log ((6 : ℕ) / ε)))
  refine ⟨max B M,?_⟩
  intro K hK
  have a : (M : ℝ) ≤ ((K + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ K + 2)
  obtain ⟨hN,_,good⟩ := g (by decide : 0 < 6) he hu (t.le.trans a)
  refine ⟨by omega,Sizing.level K,?_⟩
  intro r hr
  refine ⟨Sizing.upper (by decide) (by decide) hr he,?_⟩
  intro b hb Z
  have ok := good r hr 1 (by decide)
  obtain ⟨x,c⟩ := f hN b hb Z
  let w := single b (K + 2)
  have p1 : p ≤ 1 := by linarith
  obtain ⟨d,t,z,q⟩ := alternatives (by decide) fitOne program w Z hp h ok x
  obtain ⟨e,s⟩ := Bounds.sufficient (by decide) fitOne hp.le h he ok le_rfl program id
    (multi (by decide) w.data Z) (ToggleLaw.weight p)
    (faultWeight_nonneg (fun _ => hp.le) (fun _ => p1))
    (Streaming.Comparison.independent hp p1) x
  exact ⟨x,parallel_prob (by decide) fitOne program w Z hp.le p1 x,d,z,e,c,t,q,s⟩

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Interference

end
