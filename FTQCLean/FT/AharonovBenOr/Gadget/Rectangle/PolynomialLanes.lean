/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialAffine
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialPhases
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialAssembly
import FTQCLean.FT.AharonovBenOr.Network.Induction.Stripe

/-!
# Charged field procedures for the recursive compiler

Each logical field gate uses two banks of physical recoveries and one
tick of one- or two-letter gates. The construction creates the last
tick itself, with one address per physical column. It takes no
equivalence or spread assumption about that tick.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open RecoveryFaultSets RecoveryLaneFault

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

local notation "W" => JointExtractionFault.Word I p
local notation "Q" => ZMod p
local notation "Pair" => WordPair I p
local notation "Log" => (ZMod p × ZMod p)
local notation "Op" => Matrix W Q ℂ
local notation "Rows" => Matrix Q W ℂ
local notation "Cols" => Matrix Pair Log ℂ
local notation "Both" => Matrix Pair Pair ℂ
local notation "Gate" => Matrix Log Log ℂ

open LevelReduction

local notation "Σp" => fieldPorts p
local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp

open FieldGate

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget) {b : Bool}

def angles (g : FieldGate p b) (i : I) := weighted (f.weights i) g

private theorem encoded_id {D S A : Ports} (c : Coding D S) :
    Encodes c (fun _ => (1 : Act D A A)) 1 := by
  refine ⟨fun _ => by simp, ?_⟩
  rw [weave_one, LevelReduction.blocks, Matrix.submatrix_one_equiv,
    Matrix.one_mul, Matrix.mul_one]

theorem lemma_one (g : FieldGate p b) :
    Encodes (f.polynomialCoding hp hk) (fun i => (f.angles g i).matrix) g.matrix := by
  cases g with
  | idle => exact encoded_id (A := one) (f.polynomialCoding hp hk)
  | shift a => exact f.encodes_shift hp hk a
  | scale a => exact f.encodes_scale hp hk a
  | plus =>
    have he := f.encodes_plus hp hk
    rw [← plus_matrix] at he
    exact he
  | minus => exact f.encodes_minus hp hk
  | reflect => exact f.encodes_reflect hp hk
  | swap => exact f.encodes_swap hp hk
  | phase a => exact f.encodes_phase hp hk a
  | coupled a => exact f.encodes_coupled hp hk a

variable (G : Alphabet (fieldPorts p)) {m : ℕ}

local instance rnlanesInst1 : Nonempty (positionsOf I).Carrier := inferInstanceAs (Nonempty I)

def lane (j : Γi ↪ Fin m) (g : FieldGate p b) :
    Stage (extend G) m Γi (width b) (width b) :=
  lay j _ fun i => port G (f.angles g i)

theorem lane_spec (j : Γi ↪ Fin m) (g : FieldGate p b) :
    Transverse j (fun i => (f.angles g i).matrix) (f.lane G j g) :=
  lay_spec j _ _

/-- Each width may use different relabellings of the recovery bank. -/
structure FieldBanks (m : ℕ) where
  first : ∀ b, Stage (extend G) m Γi (width b) (width b)
  second : ∀ b, Stage (extend G) m Γi (width b) (width b)
  slot : Bool → Γi ↪ Fin m
  front : ∀ b, f.RoutedRepair hp (first b)
  back : ∀ b, f.RoutedRepair hp (second b)

variable {f G hp} (B : f.FieldBanks hp G m)

def FieldBanks.protect (g : FieldGate p b) : Stage (extend G) m Γi (width b) (width b) :=
  (B.first b).thenDo ((B.second b).thenDo (f.lane G (B.slot b) g))

theorem FieldBanks.assemble (g : FieldGate p b) :
    f.Assembly hp hk (KrausFamily.single g.matrix) (B.protect g) :=
  .transverse (B.front b) (B.back b) (f.lane_spec G (B.slot b) g) (f.lemma_one hp hk g)

theorem FieldBanks.duration (g : FieldGate p b) :
    (B.protect g).ticks = (B.first b).ticks + ((B.second b).ticks + 1) := by
  rw [protect, Net.ticks, Net.ticks, (f.lane_spec G (B.slot b) g).ticks]

theorem FieldBanks.volume (g : FieldGate p b) :
    (B.protect g).events.length =
      (B.first b).events.length + ((B.second b).events.length + Fintype.card I) := by
  have hs := f.lane_spec G (B.slot b) g
  have he : (f.lane G (B.slot b) g).events.toFinset = univ.map (B.slot b) := by
    ext a
    rw [List.mem_toFinset, hs.used, Finset.mem_map]
    simp only [mem_univ, true_and]
  rw [protect, Net.events, Net.events, List.length_append, List.length_append,
    ← List.toFinset_card_of_nodup hs.once, he, Finset.card_map, Finset.card_univ]
  rfl

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
