/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialDiscard

/-!
# A recursive recipe book for the polynomial alphabet

Eight of the eleven numbered entries in §4.2 (including disposal)
are built here from one timed recovery. The remaining obligations
are flat recipes for blank preparation, Fourier and Toffoli. The
two label conventions for item 3 and an extra wait are both covered.
All recipes are circuits over this same finite set of devices.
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

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget) {n m : ℕ}

structure Part (m w z : ℕ) {A B : Ports} (V : Device Σp A B) where
  net : Stage (polynomialAlphabet p) m Γi A B
  assembled : f.Assembly hp hk V net
  once : net.events.Nodup
  timed : net.Timed
  ticks : net.ticks = w
  space : net.space ≤ max (Fintype.card A) (Fintype.card B) * z

/-- Exactly the outstanding symbols in the three-qudit variant. -/
structure Remaining (m w z : ℕ) where
  blank : f.Part hp hk m w z (Extra.blank (p := p)).operation
  fourier : ∀ a, f.Part hp hk m w z (Extra.fourier (p := p) a).operation
  toffoli : f.Part hp hk m w z (Extra.toffoli (p := p)).operation

namespace RecoveryCircuit

variable {f hp} (u : f.RecoveryCircuit hp (Extra.alphabet p) n)
    (e : Packing I n m)

def spanTime := u.net.ticks + (u.net.ticks + 1)

def spanSpace (extra : ℕ) := max (max u.net.space (Fintype.card I)) extra

def fieldPart (extra : ℕ) {b : Bool} (g : FieldGate p b) :
    f.Part hp hk m u.spanTime (u.spanSpace extra) (KrausFamily.single g.matrix) where
  net := (u.banks e).protect g
  assembled := (u.banks e).assemble hk g
  once := u.field_once e g
  timed := u.field_timed e g
  ticks := u.field_ticks e g
  space := by
    rw [field_space, max_self]
    exact Nat.mul_le_mul_left _ (le_max_left _ _)

def discardPart (extra : ℕ) :
    f.Part hp hk m u.spanTime (u.spanSpace extra) (Extra.discard (p := p)).operation where
  net := u.disposal e
  assembled := u.discard_assembly e hk
  once := u.discard_once e
  timed := u.discard_timed e
  ticks := u.discard_ticks e
  space := by
    change (u.disposal e).space ≤
      max (Fintype.card Unit) (Fintype.card Empty) * u.spanSpace extra
    rw [u.discard_space, Fintype.card_unit, Fintype.card_empty,
      max_eq_left (by decide : (0 : ℕ) ≤ 1), one_mul]
    exact le_max_left _ _

variable {hk} {extra : ℕ} (d : f.Remaining hp hk m u.spanTime (u.spanSpace extra))

def piece : (g : (polynomialAlphabet p).Symbol) →
    f.Part hp hk m u.spanTime (u.spanSpace extra) ((polynomialAlphabet p).gate g)
  | .inl ⟨_, g⟩ => u.fieldPart hk e extra g
  | .inr .blank => d.blank
  | .inr (.fourier a) => d.fourier a
  | .inr .toffoli => d.toffoli
  | .inr .discard => u.discardPart hk e extra

def library : Book (polynomialAlphabet p) Γi m where
  recipe g := (u.piece e d g).net

theorem schedule : (u.library e d).Schedule u.spanTime (u.spanSpace extra) where
  once g := (u.piece e d g).once
  timed g := (u.piece e d g).timed
  ticks g := (u.piece e d g).ticks
  space g := (u.piece e d g).space

theorem rule : (u.library e d).LocalRule f.nativeBoundary 1 :=
  f.assembly_rule hp hk _ (u.schedule e d) (fun g => (u.piece e d g).assembled)

end RecoveryCircuit

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
