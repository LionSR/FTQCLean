/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Placement

/-!
# Universality of the prime-field gate set

Every generator, its adjoint, storage and trace on five registers in three ticks, and Theorem 10;
Theorem 9 needs the scalar phases.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PrimeGates

noncomputable section

variable {p : ℕ} [Fact p.Prime]

local notation "F" => ZMod p
local notation "D" => ZMod p × ZMod p
local notation "T" => (ZMod p × ZMod p) × ZMod p

open Equiv
open PolynomialDensity ClosedSubgroupTangent LevelReduction

local notation "U₂" => Matrix.unitaryGroup (ZMod p × ZMod p) ℂ
local notation "U₃" => Matrix.unitaryGroup ((ZMod p × ZMod p) × ZMod p) ℂ
local notation "M₂" => Matrix (ZMod p × ZMod p) (ZMod p × ZMod p) ℂ
local notation "W" => Fin 5 → ZMod p
local notation "U₅" => Matrix.unitaryGroup (Fin 5 → ZMod p) ℂ

/-!
## Aharonov and Ben-Or, Theorem 10

For each prime p above three, positive words over a finite
subfamily of the gates in section 4.2 generate the projective
unitary group densely on five p-state systems. The symmetric
presentation adds only inverses represented by those words.
-/

theorem plane_universal (hp : 3 < p) : Universal (plane p) := by
  refine ⟨plane_inverse, ?_⟩
  let K := Subgroup.closure (plane p ∪ ScalarSet D)
  have hg : AllPhases K := fun _ h => Subgroup.subset_closure (.inr h)
  have hP : AllPerm K := fun e => Subgroup.subset_closure (.inl (.inl (.inl ⟨e, rfl⟩)))
  have hd : phase (1 : F) ∈ K := Subgroup.subset_closure (.inl (.inl (.inr ⟨_, rfl⟩)))
  have hf : fourier (1 : Fˣ) ∈ K := Subgroup.subset_closure (.inl (.inr ⟨_, rfl⟩))
  let d := fun x : D => QuditPauli.phaseChar p (1 * x.2)
  have hr := relative_phases_of_nonreal (root_nonreal hp) hP hd (d := d) rfl
    (a := (0, 1)) (b := (0, 0)) (by simp) (by simp [d, root])
    (by simp [d, AddChar.map_zero_eq_one])
  exact hr.dense (plane_large hp) hP hg hf mixes (a := (0, 0)) (b := (1, 0))
    (by simp) fourier_trace (residue hp)

theorem theorem10 (hp : 3 < p) :
    (native p).Finite ∧ Dense (Submonoid.closure (native p ∪ ScalarSet W) : Set U₅) ∧
    (symmetric p).Finite ∧ Universal (symmetric p) ∧
    ∀ g ∈ native p, g⁻¹ ∈ Submonoid.closure (native p) :=
  ⟨native_finite, positive hp (plane_universal hp), symmetric_finite,
    universal_of_plane hp (plane_universal hp), fun _ => inverse_word⟩

section

open ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame
open PolynomialMachine (cell twoCells threeCells registers)

local notation "Q" => fieldPorts p
local notation "C₁" => cell p
local notation "C₂" => Layout.pair (cell p) (cell p)
local notation "C₃" => Layout.pair (Layout.pair (cell p) (cell p)) (cell p)

/-!
## One-site gates with two paid storage locations

The target and both spectators are represented by three
distinct vertices. The diagonal character and Fourier
coefficient use exactly the field normalization of section 4.2.
-/

def onFirst (g : FieldGate p false) :=
  ((single g).par (single .idle) rfl).par (single .idle) rfl

def onSecond (g : FieldGate p false) :=
  ((single .idle).par (single g) rfl).par (single .idle) rfl

def wave (c : Fˣ) :=
  ((single .idle).par (turn c) rfl).par (single .idle) rfl

theorem onFirst_exact {g : FieldGate p false} {e : Perm F}
    (h : (single g).Exact (permutation e).val) :
    (onFirst g).Exact (permutation (extend (Equiv.prodCongr e (Equiv.refl _)))).val := by
  have he := (h.par idle_exact rfl).par idle_exact rfl
  rw [← CSSGates.identity_perm (X := F), CSSGates.parallel_perm,
    CSSGates.parallel_perm] at he
  exact he

theorem phase_exact (c : F) :
    ((single .idle).par (single (.phase c)) rfl).Exact (phase c).val := by
  have h := (idle_exact (p := p)).par (single_exact (.phase c)) rfl
  intro A ha
  rw [h _ ha]
  ext ⟨x, y⟩ ⟨u, v⟩
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply]
  change (if x = u then (1 : ℂ) else 0) *
    diagonal (FieldGate.linear c) ((cell p).unpack.symm y) ((cell p).unpack.symm v) =
      diagonal (fun z : D => QuditPauli.phaseChar p (c * z.2)) (x, y) (u, v)
  change (if x = u then (1 : ℂ) else 0) *
    (if (cell p).unpack.symm y = (cell p).unpack.symm v
    then QuditPauli.phaseChar p (c * y) else 0) = _
  have he : (cell p).unpack.symm y = (cell p).unpack.symm v ↔ y = v :=
    (cell p).unpack.symm.injective.eq_iff
  simp only [he, Matrix.diagonal_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem wave_exact (c : Fˣ) : (wave c).Exact (primitive (.fourier c)).val :=
  (idle_exact.par (turn_exact c) rfl).par idle_exact rfl

theorem onSecond_exact (c : F) : (onSecond (.phase c)).Exact (primitive (.phase c)).val :=
  (phase_exact c).par idle_exact rfl

/-!
## Two charged spectators and five distinct wire addresses

The port bijection and the basis permutation are related by
the wiring law for every external word, including states with
nonzero values on the three unused registers of a pair word.
-/

section

def twoPositions : (Unit ⊕ Unit) ≃ Fin 2 where
  toFun := Sum.elim (fun _ => 0) (fun _ => 1)
  invFun i := if i = 0 then .inl () else .inr ()
  left_inv := by intro i; cases i <;> rfl
  right_inv := by decide

def ordering : (((Unit ⊕ Unit) ⊕ Unit) ⊕ Fin 2) ≃ Fin 2 ⊕ Rest :=
  (Equiv.sumAssoc _ _ _).trans (twoPositions.sumCongr (Equiv.refl _))

variable (p)

def twoView : Wiring (registers p (Fin 2)) C₂ where
  ports := twoPositions
  basis := finTwoArrowEquiv _
  law x i := by cases i <;> rfl

def addresses (e : Slot) :
    Wiring (Script.bus Q (Ports.of (Fin 5))) (Layout.pair C₃ (registers p (Fin 2))) where
  ports := ordering.trans e.symm
  basis := active F e
  law x i := by rcases i with ((a | a) | a) | a <;> rfl

def stay :=
  let u := single (.idle : FieldGate p false)
  (u.par u rfl).route (twoView p) (twoView p)

def spectators := ((stay p).seq (stay p)).seq (stay p)

variable {p}

theorem stay_exact : (stay p).Exact 1 := by
  have h := ((idle_exact (p := p)).par idle_exact rfl).route (twoView p) (twoView p)
  rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv] at h
  exact h

theorem spectators_exact : (spectators p).Exact 1 := by
  have h := ((stay_exact (p := p)).seq stay_exact).seq stay_exact
  rw [Matrix.one_mul, Matrix.one_mul] at h
  exact h

end

/-!
## Realizing every native generator in one tick

Adding identities on inactive wires gives a uniform three-site
layout. The maximum number of occupied locations is three.
-/

section

def step : Basic p → Layer p
  | .shift c => onFirst (.shift c)
  | .scale u => onFirst (.scale u)
  | .swapXY => left p
  | .swapXZ => ends p
  | .toffoli => mulAdd p
  | .phase c => onSecond (.phase c)
  | .fourier c => wave c

theorem step_exact : ∀ x : Basic p, (step x).Exact (primitive x).val
  | .shift c => onFirst_exact (shift_exact c)
  | .scale u => onFirst_exact (scale_exact u)
  | .swapXY => left_exact
  | .swapXZ => ends_exact
  | .toffoli => mulAdd_exact
  | .phase c => onSecond_exact c
  | .fourier c => wave_exact c

theorem step_cost (g : Basic p) :
    (step g).time = 1 ∧ (step g).size ≤ 3 ∧ (step g).space = 3 := by
  cases g <;> refine ⟨rfl, ?_, rfl⟩ <;>
    first | exact le_rfl | exact show 2 ≤ 3 by decide | exact show 1 ≤ 3 by decide

variable (p)

def keep : Layer p := onFirst .idle

variable {p}

theorem keep_exact : (keep p).Exact 1 := by
  have h := ((idle_exact (p := p)).par idle_exact rfl).par idle_exact rfl
  rwa [Matrix.one_kronecker_one, Matrix.one_kronecker_one] at h

def pad (P : Layer p) := (P.seq (keep p)).seq (keep p)

theorem padded {P : Layer p} {U : U₃} (h : P.Exact U.val) :
    (pad P).Exact U.val := by
  have hp := (h.seq keep_exact).seq keep_exact
  rwa [Matrix.one_mul, Matrix.one_mul] at hp

end

/-!
## Single-site storage, blank and trace on the printed alphabet

A waiting program exists on every nonempty register. Each
one-site wait uses the explicit storage symbol.
-/

section

variable (p)

def laboratory : Target.SetUp Q := ⟨(0 : F), one, ∅⟩

def rest : Script (printed p) one one :=
  Net.gate (G := printed p) () ⟨.inl ⟨false, .idle⟩, trivial⟩

def blank : Script (printed p) start one :=
  Net.gate (G := printed p) () ⟨.inr Extra.blank, trivial⟩

def discard : Script (printed p) one start :=
  Net.gate (G := printed p) () ⟨.inr Extra.discard, trivial⟩

theorem rest_timed : (rest p).Timed := trivial

theorem rest_map : (rest p).ideal.map = LinearMap.id := CSSGates.idle_as Q one

theorem contains_lab : (printed p).Contains (Target.alphabet (laboratory p)) := by
  intro g
  change Target.Instruction (laboratory p) at g
  cases g with
  | apply u => exact (show False from u.property).elim
  | wait => exact Alphabet.contains_self (printed p) ⟨.inl ⟨false, .idle⟩, trivial⟩
  | fresh => exact Alphabet.contains_self (printed p) ⟨.inr Extra.blank, trivial⟩
  | discard => exact Alphabet.contains_self (printed p) ⟨.inr Extra.discard, trivial⟩

theorem pulses : (printed p).Pulses := by
  intro A h
  let B := Script.bus Q A
  let : Nonempty B.ports.Carrier := h
  let : Nonempty (fieldPorts p).Carrier := ⟨(0 : F)⟩
  let T₀ := laboratory p
  have hp := Script.pulse_of_line (Target.hold T₀ B) (Target.hold_time T₀ B)
    (Target.hold_exact T₀ B).line
  exact ⟨_, (contains_lab p).pulse hp⟩

end

end

/-!
## A uniform three-tick implementation of adjoints

Conjugating the target of the Toffoli by multiplication by
minus one subtracts the product. The other six adjoints
are each single letters.
-/

theorem shift_inverse (c : F) :
    (primitive (.shift c))⁻¹ = primitive (.shift (-c)) := by
  rw [primitive, primitive, ← permutation_inv]
  congr 1
  apply Equiv.ext
  rintro ⟨⟨x, y⟩, z⟩
  rfl

theorem scale_inverse (u : Fˣ) :
    (primitive (.scale u))⁻¹ = primitive (.scale u⁻¹) := by
  rw [primitive, primitive, ← permutation_inv]
  rfl

theorem pair_inverse :
    (primitive (.swapXY : Basic p))⁻¹ = primitive .swapXY := by
  rw [primitive, ← permutation_inv]
  rfl

theorem outside_inverse :
    (primitive (.swapXZ : Basic p))⁻¹ = primitive .swapXZ := by
  rw [primitive, ← permutation_inv]
  rfl

theorem toffoli_inverse :
    (primitive (.toffoli : Basic p))⁻¹ =
      primitive (.scale (-1)) * (primitive .toffoli * primitive (.scale (-1))) := by
  rw [primitive, primitive, ← permutation_inv, ← permutation_mul, ← permutation_mul]
  congr 1
  apply Equiv.ext
  rintro ⟨⟨x, y⟩, z⟩
  change ((x - y * z, y), z) =
    ((((-1 : Fˣ) : F) * (((-1 : Fˣ) : F) * x + y * z), y), z)
  simp [sub_eq_add_neg, add_comm]

section

open ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame
open PolynomialMachine (cell twoCells threeCells registers)

local notation "Q" => fieldPorts p
local notation "C₁" => cell p
local notation "C₂" => Layout.pair (cell p) (cell p)
local notation "C₃" => Layout.pair (Layout.pair (cell p) (cell p)) (cell p)

/-!
## Executing the symmetric alphabet on three sites

Each forward instruction and each inverse instruction receives
the same three-tick budget. Multiplication by minus one occupies
a target location and both control sites wait.
-/

def Installed (u : U₃) : Prop :=
  ∃ P : Layer p, P.Exact u.val ∧ P.time = 3 ∧ P.size ≤ 9 ∧ P.space = 3

theorem forward (x : Basic p) : Installed (primitive x) := by
  obtain ⟨ht, hs, hw⟩ := step_cost x
  refine ⟨pad (step x), padded (step_exact x), ?_, ?_, ?_⟩
  · change (step x).time + 1 + 1 = 3
    rw [ht]
  · change (((step x).net.events ++ (keep p).net.events) ++ (keep p).net.events).length ≤ 9
    rw [List.length_append, List.length_append]
    change (step x).size + 3 + 3 ≤ 9
    omega
  change max (max (step x).space 3) 3 = 3
  rw [hw]
  rfl

theorem subtract :
    Installed ((primitive (.toffoli : Basic p))⁻¹) := by
  rw [toffoli_inverse]
  have h := step_exact (Basic.scale (-1 : Fˣ))
  exact ⟨_, (h.seq (step_exact .toffoli)).seq h, rfl, show 7 ≤ 9 by decide, rfl⟩

theorem backward : ∀ x : Basic p, Installed ((primitive x)⁻¹)
  | .shift c => by rw [shift_inverse]; exact forward _
  | .scale u => by rw [scale_inverse]; exact forward _
  | .swapXY => by rw [pair_inverse]; exact forward _
  | .swapXZ => by rw [outside_inverse]; exact forward _
  | .toffoli => subtract
  | .phase c => by
    rw [primitive, ← map_inv, phase_inverse]
    exact forward (.phase (-c))
  | .fourier c => by
    rw [primitive, ← map_inv, fourier_inverse]
    exact forward (.fourier (-c))

/-!
## Three ticks and fifteen physical locations on five wires

Every inverse uses forward native hardware. The two spectator
wires contribute six of the locations.
-/

abbrev five := Ports.of (Fin 5)

theorem Installed.place {u : U₃} (h : Installed u) (e : Slot) :
    (printed p).Realizes
      (KrausFamily.single (located (active F e) u).val : Device Q five five) 3 15 := by
  obtain ⟨P, hp, ht, hs, hw⟩ := h
  let i := addresses p e
  have hd : P.time = (spectators p).time := ht
  let R := (P.par (spectators p) hd).route i i
  refine ⟨R.net, R.timed, ?_, ?_, ?_, ?_⟩
  · change max P.time 3 = 3
    rw [ht]
    rfl
  · change (P.net.events ++ (spectators p).net.events).length ≤ 15
    rw [List.length_append]
    change P.size + 6 ≤ 15
    omega
  · change P.space + 2 = arity five five
    rw [hw]
    decide
  have hx : R.Exact (located (active F e) u).val :=
    (hp.par spectators_exact hd).route i i
  exact hx.line.unitary_channel (u := located (active F e) u)

theorem realize (u : U₅) (hu : u ∈ symmetric p) :
    (printed p).Realizes (KrausFamily.single u.val : Device Q five five) 3 15 := by
  rcases hu with ⟨⟨e, g⟩, rfl⟩ | ⟨u, ⟨⟨e, g⟩, rfl⟩, rfl⟩
  · exact (forward g).place e
  have h := (backward g).place e
  rw [map_inv] at h
  exact h

/-!
## From projective universality to timed synthesis

The three-tick replacement includes the operations used for
dilation and channel synthesis. New wires wait only after
preparation and discarded wires wait only before the trace.
-/

section

variable (p)

def presentation : Target.SetUp Q where
  blank := (0 : F)
  arity := five
  letters := symmetric p

variable {p}

theorem valid (hp : 3 < p) : (presentation p).Valid :=
  ⟨inferInstanceAs (Nontrivial F), inferInstanceAs (Nontrivial (Fin 5)),
    (theorem10 hp).2.2.2.1⟩

theorem replaces : (printed p).Replaces (Target.alphabet (presentation p)) 3 15 := by
  intro g
  change Target.Instruction (presentation p) at g
  cases g with
  | apply u => exact realize u.val u.property
  | wait =>
    change (printed p).Realizes (KrausFamily.single (1 : Act Q one one)) 3 15
    refine ⟨((rest p).thenDo (rest p)).thenDo (rest p),
      ⟨⟨trivial, trivial⟩, trivial⟩, rfl, show 3 ≤ 15 by decide, rfl, ?_⟩
    rw [Script.ideal_then, Script.ideal_then, rest_map]
    exact (CSSGates.idle_as Q one).symm
  | fresh =>
    change (printed p).Realizes (blank p).ideal 3 15
    refine ⟨((blank p).thenDo (rest p)).thenDo (rest p),
      ⟨⟨trivial, trivial⟩, trivial⟩, rfl, show 3 ≤ 15 by decide, rfl, ?_⟩
    rw [Script.ideal_then, Script.ideal_then, rest_map]
    rfl
  | discard =>
    change (printed p).Realizes (discard p).ideal 3 15
    refine ⟨((rest p).thenDo (rest p)).thenDo (discard p),
      ⟨⟨trivial, trivial⟩, trivial⟩, rfl, show 3 ≤ 15 by decide, rfl, ?_⟩
    rw [Script.ideal_then, Script.ideal_then, rest_map]
    rfl

theorem complete (hp : 3 < p) : Script.Complete (printed p) :=
  replaces.complete (by decide) (by decide) (pulses p)
    (Target.complete (presentation p) (valid hp))

end

/-!
## Positive generators on the five physical registers

Each native matrix is the exact forward program on three
registers with two spectator waits. This execution uses
one clock tick and does not pad the adjoint presentation.
-/

abbrev Run (p : ℕ) [Fact p.Prime] :=
  Program (printed p) (Script.bus (fieldPorts p) five) (Script.bus (fieldPorts p) five)

theorem one_tick {u : U₅} (h : u ∈ native p) :
    ∃ P : Run p, P.Exact u.val ∧ P.time = 1 ∧ P.size ≤ 5 ∧ P.space = 5 := by
  obtain ⟨⟨e, g⟩, rfl⟩ := h
  obtain ⟨ht, hs, hw⟩ := step_cost g
  have hd : (step g).time = (stay p).time := ht
  let i := addresses p e
  exact ⟨_, ((step_exact g).par stay_exact hd).route i i,
    show max (step g).time 1 = 1 by rw [ht]; rfl,
    show ((step g).net.events ++ (stay p).net.events).length ≤ 5 by
      rw [List.length_append]
      change (step g).size + 2 ≤ 5
      omega,
    show (step g).space + 2 = 5 by rw [hw]⟩

theorem native_one : (1 : U₅) ∈ native p := by
  let e : Slot := Fintype.equivOfCardEq (by decide)
  have hh : (slide (fun _ => (0 : F))) = 1 := by
    apply Equiv.ext
    rintro ⟨⟨x, y⟩, z⟩
    change ((x + 0, y), z) = ((x, y), z)
    rw [add_zero]
  refine ⟨(e, .shift 0), ?_⟩
  change located (active F e) (permutation (slide (fun _ => (0 : F)))) = 1
  rw [hh, permutation_one, map_one]

/-!
## Theorem 10 on the output of the physical interpreter

Scalar factors act trivially on channels. The closure argument
uses finite forward programs with an explicit count for every
occupied location.
-/

def Runs (u : U₅) :=
  ∃ P : Run p, P.Line u.val ∧ 0 < P.time ∧ P.size ≤ 5 * P.time ∧ P.space = 5

theorem runs_native {u : U₅} (h : u ∈ native p) : Runs u := by
  obtain ⟨P, he, ht, hs, hw⟩ := one_tick h
  exact ⟨P, he.line, by omega, by omega, hw⟩

theorem runs_phase {u : U₅} (hu : u ∈ ScalarSet W) : Runs u := by
  obtain ⟨z, hz⟩ := hu
  have hne : z ≠ 0 := by
    intro h
    have he := Matrix.mem_unitaryGroup_iff'.mp u.property
    rw [hz, h, zero_smul, Matrix.mul_zero] at he
    exact zero_ne_one he
  obtain ⟨P, hp, ht, hs, hw⟩ := one_tick (native_one (p := p))
  refine ⟨P, ?_, by omega, by omega, hw⟩
  intro A ha
  refine ⟨z⁻¹, ?_⟩
  apply (hp A ha).trans
  change (1 : Matrix W W ℂ) = z⁻¹ • u.val
  rw [hz, inv_smul_smul₀ hne]

theorem Runs.mul {u v : U₅} (hu : Runs u) (hv : Runs v) : Runs (u * v) := by
  obtain ⟨P, hP, hp, hsp, hwp⟩ := hu
  obtain ⟨R, hR, hr, hsr, hwr⟩ := hv
  refine ⟨R.seq P, hR.seq hP, ?_, ?_, ?_⟩
  · rw [Program.seq_time]
    omega
  · rw [Program.seq_time]
    change (R.net.events ++ P.net.events).length ≤ _
    rw [List.length_append]
    exact (Nat.add_le_add hsr hsp).trans_eq (Nat.mul_add _ _ _).symm
  change max R.space P.space = 5
  rw [hwp, hwr, max_self]

theorem theorem10_native (hp : 3 < p) :
    Dense {u : U₅ | ∃ m : ℕ, 0 < m ∧ (printed p).Realizes
      (KrausFamily.single u.val : Device Q five five) m (5 * m)} := by
  let M : Submonoid U₅ :=
    ⟨⟨Set.ofPred Runs, Runs.mul⟩, runs_native native_one⟩
  have hs : Submonoid.closure (native p ∪ ScalarSet W) ≤ M :=
    Submonoid.closure_le.mpr (Set.union_subset (fun _ => runs_native) (fun _ => runs_phase))
  apply (theorem10 hp).2.1.mono
  intro u hu
  obtain ⟨P, he, ht, hs, hw⟩ : Runs u := hs hu
  exact ⟨P.time, ht, P.net, P.timed, rfl, hs, hw.trans (by decide),
    he.unitary_channel (u := u)⟩

end

end

end FTQCLean.AharonovBenOr.PrimeGates

/-!
## Why Theorem 9 needs the scalar phases from Definition 19

Changing the local representatives preserves projective universality.
Every placement then has determinant one even on a larger register.
A sign change on exactly one basis state is outside the closure.
-/

namespace FTQCLean.AharonovBenOr.PolynomialDensity

noncomputable section

variable {I A C Q : Type}
    [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    [Fintype C] [DecidableEq C] [Fintype Q] [DecidableEq Q]

local notation "Wd" => I → Q
local notation "M₁" => Matrix (I → Q) (I → Q) ℂ
local notation "U₁" => Matrix.unitaryGroup (I → Q) ℂ
local notation "U₀" => Matrix.unitaryGroup (A → Q) ℂ

variable {K : Subgroup (Matrix.unitaryGroup (I → Q) ℂ)} {i j : I} {x y : I → Q}

open ClosedSubgroupTangent
open scoped Matrix.Norms.L2Operator

variable [Nonempty Q] {S : Set (Matrix.unitaryGroup (A → Q) ℂ)}

theorem placed_det (g : U₁) (hg : g ∈ placements I C (representatives S)) :
    (g : M₁).det = 1 := by
  obtain ⟨e, u, hu, rfl⟩ := hg
  change (((u.val ⊗ₖ (1 : Matrix (C → Q) (C → Q) ℂ))).submatrix
    (cut Q e) (cut Q e)).det = _
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_kronecker, representatives_det _ hu,
    Matrix.det_one, one_pow, one_pow, one_mul]

theorem placements_not_dense (I C : Type) [Fintype I] [DecidableEq I]
    [Fintype C] [DecidableEq C] (S : Set U₀) :
    ¬Dense (Subgroup.closure (placements I C (representatives S)) :
      Set (Matrix.unitaryGroup (I → Q) ℂ)) := by
  let J := Matrix.unitaryGroup (I → Q) ℂ
  let G := Subgroup.closure (placements I C (representatives S))
  have h (g : J) (hg : g ∈ G) : g.val.det = 1 := by
    induction hg using Subgroup.closure_induction with
    | mem g hg => exact placed_det g hg
    | one => exact Matrix.det_one
    | mul a b _ _ ha hb => rw [Submonoid.coe_mul, Matrix.det_mul, ha, hb, one_mul]
    | inv a _ ha => rw [coe_inv', Matrix.det_conjTranspose, ha, star_one]
  have hc : IsClosed {g : J | g.val.det = 1} :=
    isClosed_eq continuous_subtypeVal.matrix_det continuous_const
  let i : I → Q := Classical.arbitrary _
  let V := axis i (-1) (by simp)
  intro hd
  have hv : V.val.det = 1 := closure_minimal (fun _ hg => h _ hg) hc (hd V)
  change (diagonal (mark i (-1))).det = 1 at hv
  rw [Matrix.det_diagonal, Finset.prod_eq_single i] at hv
  · norm_num [mark] at hv
  · intro j _ hj
    simp [mark, hj]
  simp

end

end FTQCLean.AharonovBenOr.PolynomialDensity
