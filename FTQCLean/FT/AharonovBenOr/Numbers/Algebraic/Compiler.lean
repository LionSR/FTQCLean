/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Digits
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Universality

/-!
# Compilation with algebraic matrix entries

Algebraic entries under placement, inversion and dilation, and the polynomial-time form of Theorem 8
for algebraic gate sets.
-/

/-!
## Algebraic entries under relabeling, inverse and determinant
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : ℕ}

open PolynomialDensity

namespace Algebraic

variable {E F N : Type}

theorem sum {f : N → ℂ} (s : Finset N) (h : ∀ i, IsAlgebraic ℤ (f i)) :
    IsAlgebraic ℤ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (isAlgebraic_zero (R := ℤ) (A := ℂ))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i).add ih

theorem prod {f : N → ℂ} (s : Finset N) (h : ∀ i, IsAlgebraic ℤ (f i)) :
    IsAlgebraic ℤ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (isAlgebraic_one (R := ℤ) (A := ℂ))
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i).mul ih

theorem mul [Fintype N] {U : Matrix E N ℂ} {V : Matrix N F ℂ}
    (h : Algebraic U) (g : Algebraic V) : Algebraic (U * V) := by
  intro i j
  rw [Matrix.mul_apply]
  exact sum _ fun k => (h i k).mul (g k j)

theorem scale {U : Matrix E F ℂ} {z : ℂ}
    (h : Algebraic U) (g : IsAlgebraic ℤ z) : Algebraic (z • U) :=
  fun i j => g.mul (h i j)

theorem one (E : Type) [DecidableEq E] : Algebraic (1 : Matrix E E ℂ) := by
  intro i j
  rw [Matrix.one_apply]
  split
  · exact isAlgebraic_one
  exact isAlgebraic_zero

variable [Fintype E] [DecidableEq E]

theorem inv {U : Matrix.unitaryGroup E ℂ} (h : Algebraic U.val) :
    Algebraic (U⁻¹).val :=
  fun i j => conj_algebraic (h j i)

theorem reindex [Fintype F] [DecidableEq F] (e : F ≃ E)
    {U : Matrix.unitaryGroup E ℂ} (h : Algebraic U.val) : Algebraic (relabel e U).val := by
  rw [relabel_apply]
  exact fun i j => h (e i) (e j)

theorem det {U : Matrix E E ℂ} (h : Algebraic U) : IsAlgebraic ℤ U.det := by
  rw [Matrix.det_apply]
  apply sum
  intro σ
  have hp := prod (f := fun i => U (σ i) i) Finset.univ (fun i => h (σ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he
  · simpa [he] using hp
  simpa [he] using hp.neg

end Algebraic

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime

section

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision

noncomputable section

section

variable {E : Type} [Fintype E] [DecidableEq E] {m d k : ℕ}

local notation "Mat" => Matrix E E ℂ
local notation "Un" => Matrix.unitaryGroup E ℂ
local notation "SU" => Matrix.specialUnitaryGroup (Fin d) ℂ
local notation "FMat" => Matrix (Fin d) (Fin d) ℂ

open scoped Matrix.Norms.L2Operator
open SolovayKitaev PolynomialDensity

variable {S : Set (Matrix.unitaryGroup E ℂ)} {e : Fin d ≃ E}
    {g : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ} {q : Data (Fin m) d}
    {A : Fin m → Matrix.unitaryGroup E ℂ} {on : Fin m → Bool}

/-!
## Every special-unitary lift of an algebraic matrix is algebraic

The determinant fixes the relevant power of the phase. We need
neither a principal root nor a numerical branch choice.
-/

section

open BitTime

theorem algebraic_lift [Nonempty (Fin d)] {U : SU} {V : FMat} {z : ℂ}
    (h : U.val = z • V) (hv : Algebraic V) : Algebraic U.val := by
  have hd := (Matrix.mem_specialUnitaryGroup_iff.mp U.property).2
  rw [h, Matrix.det_smul] at hd
  have he : z ^ Fintype.card (Fin d) = V.det⁻¹ := eq_inv_of_mul_eq_one_left hd
  rw [h]
  apply hv.scale
  apply IsAlgebraic.of_pow (Fintype.card_pos (α := Fin d))
  rw [he]
  exact hv.det.inv

theorem Addresses.algebraic [Nonempty E] (ha : Addresses S e g A on)
    (hs : ∀ U ∈ S, Algebraic U.val) : ∀ i, Algebraic (g i).val := by
  let : Nonempty (Fin d) := Nonempty.map e.symm inferInstance
  intro i
  obtain ⟨z, _, he⟩ := ha.letter i
  apply algebraic_lift he
  apply Algebraic.reindex
  cases hi : on i with
  | false =>
    rw [ha.idle i hi]
    exact Algebraic.one _
  | true => exact hs _ (ha.active i hi)

theorem lift_fixed [Nonempty E] (e : Fin d ≃ E) {V : Un} (h : Algebraic V.val) :
    ∃ (U : SU) (μ : ℂ), ‖μ‖ = 1 ∧ μ • U.val = (relabel e V).val ∧ Algebraic U.val := by
  let : Nonempty (Fin d) := Nonempty.map e.symm inferInstance
  obtain ⟨μ, hμ, hV⟩ := exists_phase_mem_specialUnitaryGroup (relabel e V)
  let U : Matrix.specialUnitaryGroup (Fin d) ℂ := ⟨_, hV⟩
  have hm : μ ≠ 0 := fun h => by simp [h] at hμ
  exact ⟨U, μ, hμ, smul_inv_smul₀ hm _, algebraic_lift (z := μ⁻¹) rfl (h.reindex e)⟩

end

/-!
## One finite program for an entire finite algebraic instruction set

The only input fields are an instruction index and unary precision.
The address book is fixed before the catalogue of targets.
-/

section

open BitTime Turing

variable {l : ℕ}

def AlgebraicSet (S : Set Un) := ∀ U ∈ S, Algebraic U.val

theorem Addresses.generate [Nonempty E] (ha : Addresses S e g A on)
    {V : Fin l → Matrix.unitaryGroup E ℂ}
    (hs : AlgebraicSet S) (hv : ∀ i, Algebraic (V i).val) (q : Data (Fin m) d) :
    ∃ t : Fin l → ℕ → Tape m d, Fast₂ (index l) unary (tape m d) t ∧
      ∀ i k, (t i k).1 = k ∧ ValidFor q e g (V i) (t i k) := by
  choose U μ hμ he hu using fun i => lift_fixed (V := V i) e (hv i)
  let t i := describe q g (U i)
  have h : Fast unary (array l (tape m d)) (fun k i => t i k) :=
    Fast.array fun i => describe_fast (U := U i) (g := g) q (ha.algebraic hs) (hu i)
  exact ⟨t, (Fast₂.apply _ _).comp (h.comp Fast.snd) Fast.fst,
    fun i k => ⟨rfl, U i, μ i, hμ i, he i, describe_valid q g (U i) k⟩⟩

def requestCode (l : ℕ) := both (index l) unary

theorem requestCode_inj (l : ℕ) : Function.Injective (requestCode l) :=
  both_inj (fun _ _ h => Fin.ext (unary_inj h)) unary_inj

theorem query_bound (l : ℕ) : Bound Prod.snd (length (requestCode l)) := by
  apply (Bound.affine _ 1 (2 * l + 1)).mono
  rintro ⟨i, k⟩
  simp only [length, requestCode, both, pair_length, index, unary_length]
  omega

theorem Addresses.run [Nonempty E] (ha : Addresses S e g A on)
    {V : Fin l → Matrix.unitaryGroup E ℂ}
    (hq : Ready q g) (hs : AlgebraicSet S) (hv : ∀ i, Algebraic (V i).val) :
    ∃ (t : Fin l → ℕ → Tape m d) (M : BitTime.Block) (p : Polynomial ℕ),
      Fast₂ (index l) unary (tape m d) t ∧
      Fast₂ (index l) unary (word m) (fun i k => emit q on (t i k)) ∧
      ∀ i k, (t i k).1 = k ∧ ValidFor q e g (V i) (t i k) ∧
        Nonempty (TM2OutputsInTime M.bundle (requestCode l (i, k))
          (some (word m (emit q on (t i k)))) (p.eval k)) := by
  obtain ⟨t, ht, hv⟩ := ha.generate (V := V) hs hv q
  have h := (emit_fast hq.offset.pos on).comp ht
  obtain ⟨M, p, hp⟩ := h.budget (query_bound l)
  exact ⟨t, M, p, ht, h, fun i k => ⟨(hv i k).1, (hv i k).2, hp (i, k)⟩⟩

end

/-!
## Polynomial Turing time for Theorem 8 with algebraic gate catalogues

The conclusion uses projective distance as required by Definition 19.
In particular no tape of real approximations is provided at runtime.
-/

section

open Turing BitTime

def Compiles (S : Set Un) (A : Fin m → Un) (B f : ℕ) :=
  ∀ {l : ℕ} (V : Fin l → Un), (∀ i, Algebraic (V i).val) →
    ∃ (w : Fin l → ℕ → List (Fin m)) (M : BitTime.Block) (p : Polynomial ℕ),
      Fast₂ (index l) unary (word m) w ∧
      ∀ i k, Nonempty (TM2OutputsInTime M.bundle (requestCode l (i, k))
          (some (word m (w i k))) (p.eval k)) ∧
        (∀ u ∈ (w i k).map A, u ∈ S) ∧
        (w i k).length ≤ B * (k + 1) ^ f ∧
        ∃ z : ℂ, ‖z‖ = 1 ∧ ‖z • ((w i k).map A).prod.val - (V i).val‖ < radius k

theorem Addresses.compiles [Nonempty E] (ha : Addresses S e g A on)
    (hq : Ready q g) (hs : AlgebraicSet S) : Compiles S A q.baseline (3 * q.fan + 1) := by
  intro l V hv
  obtain ⟨t, M, p, _, hf, h⟩ := ha.run (V := V) hq hs hv
  refine ⟨fun i k => emit q on (t i k), M, p, hf, fun i k => ?_⟩
  obtain ⟨hk, hv, hp⟩ := h i k
  refine ⟨hp, ha.mem _, ?_, ?_⟩
  · have hl := (clean_length on (machine q (t i k))).trans (hq.machine_length _)
    rw [hk] at hl
    exact hl
  have he := ha.correct hq hv
  rw [hk] at he
  exact he

theorem theorem8_algebraic [Nonempty E] (hu : Universal S) (hs : AlgebraicSet S) :
    ∃ (m : ℕ) (A : Fin m → Un) (B f : ℕ), Compiles S A B f := by
  obtain ⟨m, q, _, A, _, hq, ha⟩ := install hu (Fintype.equivFin E).symm
  exact ⟨m, A, _, _, ha.compiles hq hs⟩

end

end

section

open PolynomialDensity BitTime

/-!
## Algebraic implementation matrices for arbitrary placements
-/

section

variable {N A B : Type} [Fintype N] [DecidableEq N] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B]

theorem algebraic_placed (e : N ≃ A × B) {U : Matrix.unitaryGroup A ℂ}
    (h : Algebraic U.val) : Algebraic (located e U).val := by
  intro i j
  change IsAlgebraic ℤ (factor e U.val i j)
  rw [factor_entry]
  split
  · exact h _ _
  exact isAlgebraic_zero

theorem AlgebraicSet.relabeling (e : N ≃ A) {S : Set (Matrix.unitaryGroup A ℂ)}
    (h : AlgebraicSet S) : AlgebraicSet (relabel e '' S) := by
  rintro _ ⟨u, hu, rfl⟩
  exact (h u hu).reindex e

theorem AlgebraicSet.placed {Q : Type} [Fintype Q] [DecidableEq Q]
    {S : Set (Matrix.unitaryGroup (A → Q) ℂ)} (h : AlgebraicSet S) :
    AlgebraicSet (placements N B S) := by
  rintro _ ⟨e, u, hu, rfl⟩
  exact algebraic_placed _ (h _ hu)

theorem algebraic_perm (e : Equiv.Perm N) : Algebraic (permutation e).val := by
  intro i j
  change IsAlgebraic ℤ (ReversibleArithmetic.forwardMatrix e i j)
  rw [LevelReduction.forward_entry]
  split
  · exact isAlgebraic_one
  exact isAlgebraic_zero

omit [Fintype N] in
theorem algebraic_diag {v : N → ℂ} (h : ∀ i, IsAlgebraic ℤ (v i)) :
    Algebraic (Matrix.diagonal v) := by
  intro i j
  rw [Matrix.diagonal_apply]
  split
  · exact h i
  exact isAlgebraic_zero

theorem algebraic_axis (i : N) {z : ℂ} (h : IsAlgebraic ℤ z) (hz : ‖z‖ = 1) :
    Algebraic (axis i z hz).val := by
  apply algebraic_diag (v := mark i z)
  intro j
  unfold mark
  split
  · exact h
  exact isAlgebraic_one

omit [Fintype N] [DecidableEq N] [Fintype A] [DecidableEq A] in
theorem algebraic_tensor {U : Matrix N N ℂ} {V : Matrix A A ℂ}
    (hu : Algebraic U) (hv : Algebraic V) : Algebraic (U ⊗ₖ V) :=
  fun i j => (hu i.1 j.1).mul (hv i.2 j.2)

theorem algebraic_generators {Γ : Type} {f : Γ → Matrix.unitaryGroup N ℂ}
    (h : ∀ i, Algebraic (f i).val) :
    AlgebraicSet (Set.range f ∪ Set.range (fun i => (f i)⁻¹)) := by
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact h i
  exact (h i).inv

end

/-!
## Algebraicity of the installed field characters and Fourier matrices
-/

section

variable {p : ℕ} [Fact p.Prime]

theorem algebraic_character (x : ZMod p) : IsAlgebraic ℤ (QuditPauli.phaseChar p x) := by
  apply IsAlgebraic.of_pow (Nat.Prime.pos (Fact.out : Nat.Prime p))
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
    AddChar.map_zero_eq_one]
  exact isAlgebraic_one

theorem algebraic_radical {x : ℝ} (h : 0 ≤ x) (ha : IsAlgebraic ℤ x) :
    IsAlgebraic ℤ (Real.sqrt x) := by
  apply IsAlgebraic.of_pow (show 0 < 2 by decide)
  rwa [Real.sq_sqrt h]

theorem algebraic_weighted (c : (ZMod p)ˣ) : Algebraic (weightedFourier p c) := by
  intro y x
  rw [weightedFourier_apply]
  have h : IsAlgebraic ℤ (p : ℝ) := isAlgebraic_natCast p
  exact (cast_algebraic.mpr (algebraic_radical (by positivity) h)).inv.mul
    (algebraic_character _)

local instance algebraicPrime17 : Fact (Nat.Prime 17) := ⟨by decide⟩

theorem algebraic_basic {N : Type} [Fintype N] [DecidableEq N] (i : Core N) :
    Algebraic (basic N i).val := by
  rcases i with e | i | t
  · exact algebraic_perm e
  · exact algebraic_axis i (algebraic_character (1 : ZMod 17)) omega_norm
  exact algebraic_tensor (Algebraic.one N) (algebraic_weighted (1 : (ZMod 17)ˣ))

theorem algebraic_gates (N : Type) [Fintype N] [DecidableEq N] :
    AlgebraicSet (PolynomialDensity.gates N) :=
  algebraic_generators (f := basic N) algebraic_basic

end

end

end

end FTQCLean.AharonovBenOr.FinitePrecision

/-!
## A finite instruction selector for the timed physical compiler

The machine reads just the gate number and precision. The same
output addresses control the channel, workspace, duration and size.
-/

namespace FTQCLean.AharonovBenOr.LevelReduction.Program

noncomputable section

open PolynomialDensity FinitePrecision

variable {Q : Ports} {G : Alphabet Q} {X : Type} [Fintype X] [DecidableEq X]
  {L : Layout Q X} {S : Set (Matrix.unitaryGroup X ℂ)} {w k d : ℕ} {ε : ℝ}

local notation "Mat" => Matrix X X ℂ
local notation "Un" => Matrix.unitaryGroup X ℂ

open Turing FinitePrecision.BitTime

namespace Builder

variable (B : Builder G L S w)

def Effective :=
  ∀ {l : ℕ} (V : Fin l → Un), (∀ i, Algebraic (V i).val) →
    ∃ (u : Fin l → ℕ → List (Fin B.m)) (M : BitTime.Block) (p : Polynomial ℕ),
      Fast₂ (index l) unary (word B.m) u ∧
      ∀ i k, Nonempty (TM2OutputsInTime M.bundle (requestCode l (i, k))
          (some (word B.m (u i k))) (p.eval k)) ∧
        (u i k).length ≤ B.q.baseline * (k + 1) ^ B.degree ∧
        (∀ ε : ℝ, 0 < ε → k = request ε →
          (B.assemble (u i k)).Within w (budget (w * B.charge) B.degree ε) ∧
          Diamond ((B.assemble (u i k)).channel.map - (KrausFamily.single (V i).val).map) ε)

theorem timed_algebraic [Nonempty X] (hs : AlgebraicSet S) : B.Effective := by
  intro l V hv
  obtain ⟨t, M, p, _, hf, h⟩ := B.book.run (V := V) B.ready hs hv
  refine ⟨fun i k => emit B.q B.on (t i k), M, p, hf, fun i k => ?_⟩
  obtain ⟨hk, hv, hp⟩ := h i k
  refine ⟨hp, ?_, fun _ hε he => B.correct hε (hk.trans he) hv⟩
  have hl := (clean_length B.on (machine B.q (t i k))).trans (B.ready.machine_length _)
  rw [hk] at hl
  exact hl

end Builder

end

end FTQCLean.AharonovBenOr.LevelReduction.Program

/-!
## Physical compilation into arbitrary algebraic universal hardware
-/

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

open FinitePrecision

namespace Target

variable {Q : Ports} {X : Type} [Fintype X] [DecidableEq X]
    (T : SetUp Q) (L : Layout Q X) (C : Ports)

theorem algebraic_letters (ha : AlgebraicSet T.letters) : AlgebraicSet (letters T L C) :=
  ha.placed.relabeling _

variable [Nonempty C] [Nonempty L.ports]

theorem effective_builder (h : T.Valid) (ha : AlgebraicSet T.letters)
    (e : L.ports ≃ T.arity ⊕ C) :
    ∃ B : Program.Builder (alphabet T) L (letters T L C) (layerCost T L C),
      B.Effective := by
  let : Nonempty X := ⟨origin T L⟩
  obtain ⟨B⟩ := builder T L C h e
  exact ⟨B, B.timed_algebraic (algebraic_letters T L C ha)⟩

end Target

end

end FTQCLean.AharonovBenOr.LevelReduction

/-!
## Algebraic generation of the prime-field instruction addresses
-/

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

open ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame
open PolynomialMachine (cell twoCells threeCells registers)

local notation "Q" => fieldPorts p
local notation "C₁" => cell p
local notation "C₂" => Layout.pair (cell p) (cell p)
local notation "C₃" => Layout.pair (Layout.pair (cell p) (cell p)) (cell p)

open FinitePrecision FinitePrecision.BitTime

theorem algebraic_primitive (s : Basic p) : Algebraic (primitive s).val := by
  cases s with
  | shift | scale | swapXY | swapXZ | toffoli => exact algebraic_perm _
  | phase c =>
    apply algebraic_placed (Equiv.refl T) (U := phase c)
    exact algebraic_diag (v := fun x : D => QuditPauli.phaseChar p (c * x.2))
      (fun _ => algebraic_character _)
  | fourier c =>
    apply algebraic_placed (Equiv.refl T) (U := fourier c)
    exact algebraic_tensor (Algebraic.one F) (algebraic_weighted c)

theorem algebraic_native : AlgebraicSet (native p) := by
  rintro _ ⟨⟨e, t⟩, rfl⟩
  exact algebraic_placed (active F e) (U := primitive t) (algebraic_primitive t)

theorem algebraic_presentation : AlgebraicSet (presentation p).letters := by
  rintro g (h | ⟨u, hu, rfl⟩)
  · exact algebraic_native g h
  exact (algebraic_native u hu).inv

theorem theorem8_prime (hp : 3 < p) :
    ∃ (m : ℕ) (A : Fin m → U₅) (B f : ℕ), Compiles (symmetric p) A B f :=
  theorem8_algebraic (theorem10 hp).2.2.2.1 algebraic_presentation

end

end FTQCLean.AharonovBenOr.PrimeGates

/-!
## Matrix operations over a conjugation-closed subfield
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing

variable {α β γ : Type} {a : α → Bits} {b : β → Bits} {c : γ → Bits}
    {d k l m n t : ℕ} {x y z : ℂ}

variable {I J K : Type}

/-- The effective unitary extension only needs field operations and
complex conjugation. -/
def InField (S : Subfield ℂ) (A : Matrix I J ℂ) := ∀ i j, A i j ∈ S

variable {S : Subfield ℂ}

theorem InField.one (S : Subfield ℂ) (I : Type) [DecidableEq I] :
    InField S (1 : Matrix I I ℂ) := by
  intro i j
  rw [Matrix.one_apply]
  split
  · exact S.one_mem
  exact S.zero_mem

theorem InField.mul [Fintype J] {A : Matrix I J ℂ} {B : Matrix J K ℂ}
    (h : InField S A) (g : InField S B) : InField S (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact S.sum_mem fun k _ => S.mul_mem (h i k) (g k j)

def algebraicField : Subfield ℂ where
  carrier := {z | IsAlgebraic ℤ z}
  zero_mem' := isAlgebraic_zero
  one_mem' := isAlgebraic_one
  add_mem' := fun h g => IsAlgebraic.add h g
  mul_mem' := fun h g => IsAlgebraic.mul h g
  neg_mem' := fun h => IsAlgebraic.neg h
  inv_mem' := fun _ h => IsAlgebraic.inv h

theorem algebraicField_star : ∀ z ∈ algebraicField, star z ∈ algebraicField :=
  fun _ h => conj_algebraic h

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime.Column

noncomputable section

open scoped ComplexOrder

section

variable {N J : Type} [Fintype N] [DecidableEq N] [Fintype J] [DecidableEq J]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {x y z : N → ℂ}

/-!
## A complex rank-one unitary for matching columns

For x and y of unit norm put d = x − y and c = ⟨d,x⟩.
The factor c⁻¹ is total. Identical columns give the identity.
-/

def correction (v : N → ℂ) (c : ℂ) : Mat :=
  1 - c⁻¹ • vecMulVec v (star v)

omit [DecidableEq N] in
theorem identity (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1) :
    star (x - y) ⬝ᵥ (x - y) = star (x - y) ⬝ᵥ x + star (star (x - y) ⬝ᵥ x) := by
  rw [star_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hx, hy, star_sub,
    star_one, ← Matrix.star_dotProduct x y]
  abel

theorem cancel (c : ℂ) : star (c⁻¹) * c⁻¹ * (c + star c) = star (c⁻¹) + c⁻¹ := by
  by_cases h : c = 0
  · simp [h]
  have hs : star c ≠ 0 := star_ne_zero.mpr h
  rw [star_inv₀]
  field_simp

theorem correction_unitary {v : N → ℂ} {c : ℂ} (h : star v ⬝ᵥ v = c + star c) :
    correction v c ∈ Matrix.unitaryGroup N ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, correction,
    conjTranspose_sub, conjTranspose_one, conjTranspose_smul, conjTranspose_vecMulVec,
    star_star, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, h, vecMulVec_smul,
    smul_smul, smul_smul, cancel, add_smul]
  abel

theorem correction_mul (v : N → ℂ) (c : ℂ) (z : N → ℂ) :
    correction v c *ᵥ z = z - (c⁻¹ * (star v ⬝ᵥ z)) • v := by
  rw [correction, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    vecMulVec_mulVec, ← smul_smul]
  congr 2
  funext i
  exact mul_comm _ _

/-!
## The correction preserves matched columns and algebraic entries
-/

theorem correction_moves (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1) :
    correction (x - y) (star (x - y) ⬝ᵥ x) *ᵥ x = y := by
  rw [correction_mul]
  by_cases h : star (x - y) ⬝ᵥ x = 0
  · have hh := identity hx hy
    rw [h, star_zero, zero_add, dotProduct_star_self_eq_zero] at hh
    rw [hh, smul_zero, sub_zero]
    exact sub_eq_zero.mp hh
  rw [inv_mul_cancel₀ h, one_smul]
  abel

theorem correction_preserves (hx : star x ⬝ᵥ z = 0) (hy : star y ⬝ᵥ z = 0) (c : ℂ) :
    correction (x - y) c *ᵥ z = z := by
  rw [correction_mul, star_sub, sub_dotProduct, hx, hy, sub_zero, mul_zero, zero_smul,
    sub_zero]

def Entries (x : N → ℂ) := ∀ i, IsAlgebraic ℤ (x i)

theorem correction_entries (hx : Entries x) (hy : Entries y) :
    Algebraic (correction (x - y) (star (x - y) ⬝ᵥ x)) := by
  have h (i : N) : IsAlgebraic ℤ ((x - y) i) := (hx i).sub (hy i)
  have hc : IsAlgebraic ℤ (star (x - y) ⬝ᵥ x) :=
    Algebraic.sum _ fun i => (conj_algebraic (h i)).mul (hx i)
  intro i j
  exact ((Algebraic.one N) i j).sub
    (hc.inv.mul ((h i).mul (conj_algebraic (h j))))

theorem align (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1)
    (ha : Entries x) (hb : Entries y) :
    ∃ U : Un, Algebraic U.val ∧ U.val *ᵥ x = y ∧
      ∀ z : N → ℂ, star x ⬝ᵥ z = 0 → star y ⬝ᵥ z = 0 → U.val *ᵥ z = z :=
  ⟨⟨_, correction_unitary (identity hx hy)⟩, correction_entries ha hb,
    correction_moves hx hy, fun _ h g => correction_preserves h g _⟩

end

/-!
## Column alignment stays in the chosen subfield
-/

section

variable {N J : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {x y z : N → ℂ}

variable {S : Subfield ℂ}

theorem field_alignment (hs : ∀ z ∈ S, star z ∈ S)
    (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1)
    (ha : ∀ i, x i ∈ S) (hb : ∀ i, y i ∈ S) :
    ∃ U : Un, InField S U.val ∧ U.val *ᵥ x = y ∧
      ∀ z : N → ℂ, star x ⬝ᵥ z = 0 → star y ⬝ᵥ z = 0 → U.val *ᵥ z = z := by
  have h (i : N) : (x - y) i ∈ S := S.sub_mem (ha i) (hb i)
  have hc : star (x - y) ⬝ᵥ x ∈ S :=
    S.sum_mem fun i _ => S.mul_mem (hs _ (h i)) (ha i)
  refine ⟨⟨_, correction_unitary (identity hx hy)⟩, ?_,
    correction_moves hx hy, fun _ h g => correction_preserves h g _⟩
  intro i j
  exact S.sub_mem (InField.one S N i j)
    (S.mul_mem (S.inv_mem hc) (S.mul_mem (h i) (hs _ (h j))))

end

/-!
## Matching isometries over conjugation-closed coefficient fields
-/

section

variable {N J : Type} [Fintype N] [DecidableEq N] [DecidableEq J]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {x y z : N → ℂ}

variable {A D : Matrix N J ℂ}

omit [DecidableEq N] in
theorem columns (h : Aᴴ * A = 1) (i j : J) :
    star (A.col i) ⬝ᵥ A.col j = if i = j then 1 else 0 := by
  change (Aᴴ * A) i j = _
  rw [h, Matrix.one_apply]

theorem rotated (h : Aᴴ * A = 1) (U : Un) :
    (U.val * A)ᴴ * (U.val * A) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ,
    show U.valᴴ * U.val = 1 from Matrix.mem_unitaryGroup_iff'.mp U.property,
    Matrix.one_mul, h]

theorem extend_field {S : Subfield ℂ} (hs : ∀ z ∈ S, star z ∈ S)
    (ha : Aᴴ * A = 1) (hd : Dᴴ * D = 1)
    (ea : InField S A) (ed : InField S D)
    (s : Finset J) :
    ∃ U : Un, InField S U.val ∧ ∀ j ∈ s, (U.val * A).col j = D.col j := by
  induction s using Finset.induction with
  | empty => exact ⟨1, InField.one S N, by simp⟩
  | insert i s hi ih =>
    obtain ⟨U, hu, he⟩ := ih
    have ht := rotated ha U
    have hr := hu.mul ea
    obtain ⟨V, hv, hm, hp⟩ := field_alignment hs (x := (U.val * A).col i) (y := D.col i)
      (by simpa using columns ht i i) (by simpa using columns hd i i)
      (fun j => hr j i) (fun j => ed j i)
    refine ⟨V * U, hv.mul hu, fun j hj => ?_⟩
    rw [Submonoid.coe_mul, Matrix.mul_assoc, Matrix.col_mul_eq_mulVec_col]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hm
    have hn : i ≠ j := fun h => hi (h.symm ▸ hj)
    rw [he j hj]
    apply hp
    · rw [← he j hj, columns ht, ite_eq_right hn]
    rw [columns hd, ite_eq_right hn]

theorem extend (ha : Aᴴ * A = 1) (hd : Dᴴ * D = 1) (ea : Algebraic A) (ed : Algebraic D)
    (s : Finset J) :
    ∃ U : Un, Algebraic U.val ∧ ∀ j ∈ s, (U.val * A).col j = D.col j :=
  extend_field algebraicField_star ha hd ea ed s

theorem unitary_field [Finite J] {S : Subfield ℂ} (hs : ∀ z ∈ S, star z ∈ S)
    (ha : Aᴴ * A = 1) (hd : Dᴴ * D = 1)
    (ea : InField S A) (ed : InField S D) :
    ∃ U : Un, InField S U.val ∧ U.val * A = D := by
  let := Fintype.ofFinite J
  obtain ⟨U, hu, he⟩ := extend_field hs ha hd ea ed Finset.univ
  exact ⟨U, hu, Matrix.ext_col (fun j => he j (Finset.mem_univ _))⟩

theorem unitary [Finite J] (ha : Aᴴ * A = 1) (hd : Dᴴ * D = 1)
    (ea : Algebraic A) (ed : Algebraic D) :
    ∃ U : Un, Algebraic U.val ∧ U.val * A = D :=
  unitary_field algebraicField_star ha hd ea ed

end

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime.Column

/-!
## Subfield-preserving Stinespring dilation on the actual work layout
-/

namespace FTQCLean.AharonovBenOr.LevelReduction.Program

noncomputable section

open FinitePrecision FinitePrecision.BitTime

variable {Q : Ports} {G : Alphabet Q} {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {L : Layout Q X} {M : Layout Q (Y × Z)} {N : Layout Q Y}

def AlgebraicKraus (T : KrausFamily X Y) := ∀ i, Algebraic (T.op i)

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
theorem algebraic_inclusion (j : Y ↪ X) : Algebraic (basisInclusion j) :=
  fun a b => Algebraic.one X a (j b)

theorem field_environment {S : Subfield ℂ} (hs : ∀ z ∈ S, star z ∈ S)
    (P : Program G L M) (R : Program G M N)
    {A : Matrix (Y × Z) X ℂ} (ha : Aᴴ * A = 1)
    (hp : P.channel.map = (KrausFamily.single A).map)
    (hr : R.channel.map = (KrausFamily.traceRight Y Z).map)
    (T : KrausFamily X Y) (ht : T.IsTP) (ea : InField S A)
    (et : ∀ i, InField S (T.op i)) (j : T.Index ↪ Z) :
    ∃ U : Matrix.unitaryGroup (Y × Z) ℂ, InField S U.val ∧ realizes P R U = T.map := by
  classical
  let B := basisInclusion j
  have hb : Bᴴ * B = 1 := basisInclusion_isIsometry j
  let W := ((1 : Matrix Y Y ℂ) ⊗ₖ B) * stinespringVGen T.op
  have hw : Wᴴ * W = Aᴴ * A := by
    rw [ha, ← KrausFamily.isTP_iff_effect_eq_one.mp ht,
      ← KrausFamily.stinespringVGen_conjTranspose_mul]
    simp only [W, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (1 ⊗ₖ Bᴴ), ← mul_kronecker_mul, Matrix.one_mul, hb,
      one_kronecker_one, Matrix.one_mul]
  have ew : InField S W := by
    apply InField.mul
    · exact fun i k => S.mul_mem (InField.one S Y i.1 k.1)
        (InField.one S Z i.2 (j k.2))
    exact fun i k => et i.2 i.1 k
  obtain ⟨U, eu, hu⟩ := Column.unitary_field hs ha (hw.trans ha) ea ew
  refine ⟨U, eu, ?_⟩
  rw [realizes, hp, hr]
  apply LinearMap.ext
  intro D
  let V : Matrix (Y × Z) (Y × Z) ℂ := U
  have he : V * (A * D * Aᴴ) * Vᴴ = W * D * Wᴴ := by
    rw [← hu, conjTranspose_mul]
    simp only [V, Matrix.mul_assoc]
  have hf : W * D * Wᴴ = (1 ⊗ₖ B) *
      (stinespringVGen T.op * D * (stinespringVGen T.op)ᴴ) * (1 ⊗ₖ B)ᴴ := by
    simp only [W, conjTranspose_mul, Matrix.mul_assoc]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, KrausFamily.map_single,
    KrausFamily.map_single, KrausFamily.map_traceRight, he, hf,
    partialTraceRight_kronecker_conj_of_right_isometry _ _ hb, Matrix.one_mul,
    conjTranspose_one, Matrix.mul_one, KrausFamily.map_eq_partialTraceRight]

theorem algebraic_environment (P : Program G L M) (R : Program G M N)
    {A : Matrix (Y × Z) X ℂ} (ha : Aᴴ * A = 1)
    (hp : P.channel.map = (KrausFamily.single A).map)
    (hr : R.channel.map = (KrausFamily.traceRight Y Z).map)
    (T : KrausFamily X Y) (ht : T.IsTP) (ea : Algebraic A)
    (et : AlgebraicKraus T) (j : T.Index ↪ Z) :
    ∃ U : Matrix.unitaryGroup (Y × Z) ℂ, Algebraic U.val ∧ realizes P R U = T.map :=
  field_environment algebraicField_star P R ha hp hr T ht ea et j

end

end FTQCLean.AharonovBenOr.LevelReduction.Program

/-!
## The installed connected polynomial library has a timed instruction compiler
-/

namespace FTQCLean.AharonovBenOr.PolynomialMachine

noncomputable section

open LevelReduction ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame
open FinitePrecision

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

open PolynomialDensity

attribute [local instance] prime17

local notation "Q₁" => ZMod 17
local notation "G₁₇" => polynomialAlphabet 17
local notation "XQ" => X × ZMod 17
local notation "UQ" => Matrix.unitaryGroup (X × ZMod 17) ℂ
local notation "MQ" => Matrix (X × ZMod 17) (X × ZMod 17) ℂ

variable [Fintype X] [DecidableEq X] (L : Layout (fieldPorts 17) X) [Occupied L]

local notation "Wide" => L.pair (cell 17)

theorem effective_builder [Nontrivial X] :
    ∃ (w : ℕ) (B : Program.Builder G₁₇ Wide (PolynomialDensity.gates X) w),
      0 < w ∧ B.Effective := by
  have h : Program.Available G₁₇ Wide (insert 1 (PolynomialDensity.gates X)) := by
    rintro v (rfl | hv)
    · exact ⟨hold Wide, (hold_exact Wide).line⟩
    exact generator_line L v hv
  obtain ⟨w, hw, ⟨B⟩⟩ := h.builder gates_finite gates_universal
  exact ⟨w, B, hw, B.timed_algebraic (algebraic_gates X)⟩

end

end FTQCLean.AharonovBenOr.PolynomialMachine

/-!
## Algebraic generation of the five-qubit CSS instruction addresses
-/

namespace FTQCLean.AharonovBenOr.CSSGates

noncomputable section

open PolynomialDensity
open ClosedSubgroupTangent

local notation "U₁" => Matrix.unitaryGroup Bool ℂ
local notation "U₂" => Matrix.unitaryGroup (Bool × Bool) ℂ
local notation "U₃" => Matrix.unitaryGroup ((Bool × Bool) × Bool) ℂ

open FinitePrecision FinitePrecision.BitTime

theorem algebraic_hadamard : Algebraic hadamard := by
  have h : IsAlgebraic ℤ Complex.invSqrtTwo := by
    apply IsAlgebraic.of_pow (show 0 < 2 by decide)
    rw [pow_two, Complex.invSqrtTwo_mul_self]
    exact half_algebraic
  intro i j
  rw [hadamard, Matrix.of_apply]
  split
  · exact h.neg
  exact h

theorem algebraic_seed (s : Seed) : Algebraic (matrix s).val := by
  cases s with
  | rotate => exact algebraic_perm _
  | flip => exact algebraic_perm _
  | toffoli => exact algebraic_perm _
  | hadamards =>
    exact algebraic_tensor (algebraic_tensor algebraic_hadamard algebraic_hadamard)
      algebraic_hadamard
  | phase =>
    exact algebraic_tensor (Algebraic.one Pair)
      (algebraic_axis true i_algebraic Complex.norm_I)

theorem algebraic_presentation : AlgebraicSet presentation.letters :=
  (algebraic_generators (f := matrix) algebraic_seed).relabeling _

theorem algebraic_five : AlgebraicSet five := algebraic_presentation.placed

theorem theorem8_css :
    ∃ (m : ℕ) (A : Fin m → Matrix.unitaryGroup (Fin 5 → Bool) ℂ) (B f : ℕ),
      Compiles five A B f :=
  theorem8_algebraic five_universal algebraic_five

end

end FTQCLean.AharonovBenOr.CSSGates

end
