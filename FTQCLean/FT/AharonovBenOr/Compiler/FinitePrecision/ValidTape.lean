/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Names
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Cutoff

/-!
# A finite contract for the compiler inputs
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision

noncomputable section

open scoped Matrix.Norms.L2Operator
open SolovayKitaev

variable {d n j k a b c m : ℕ} {Γ : Type}

local notation "N" => Fin d
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "SU" => Matrix.specialUnitaryGroup (Fin d) ℂ

variable {g : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ}
  {q : Data (Fin m) d} {U : Matrix.specialUnitaryGroup (Fin d) ℂ} {p : Tape m d}

structure Valid (q : Data (Fin m) d) (g : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ)
    (U : SU) (p : Tape m d) : Prop where
  gates : p.2.1.length = q.cutoff p.1 + 1
  target : p.2.2.length = q.cutoff p.1 + 1
  gate_name : ∀ i ≤ q.cutoff p.1, ∀ a, At i (Tape.x p i a) (g a).val
  target_name : ∀ i ≤ q.cutoff p.1, At i (Tape.y p i) U.val
  gate_size : ∀ i ≤ q.cutoff p.1, ∀ a, Small (Tape.x p i a) (2 ^ i)
  target_size : ∀ i ≤ q.cutoff p.1, Small (Tape.y p i) (2 ^ i)

def describe (q : Data (Fin m) d) (g : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ)
    (U : SU) (k : ℕ) := packet (input g) (name U.val) k (q.cutoff k)

theorem describe_valid (q : Data (Fin m) d)
    (g : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ) (U : SU) (k : ℕ) :
    Valid q g U (describe q g U k) := by
  constructor
  · exact List.length_ofFn
  · exact List.length_ofFn
  · intro i hi a
    change i ≤ q.cutoff k at hi
    rw [describe, packet_x _ _ _ hi]
    exact input_reads g i a
  · intro i hi
    change i ≤ q.cutoff k at hi
    rw [describe, packet_y _ _ _ hi]
    exact canonical _ _
  · intro i hi a
    change i ≤ q.cutoff k at hi
    rw [describe, packet_x _ _ _ hi]
    exact canonical_small _ _
  · intro i hi
    change i ≤ q.cutoff k at hi
    rw [describe, packet_y _ _ _ hi]
    exact canonical_small _ _

theorem Valid.extend (hp : Valid q g U p) :
    ∃ x y, Reads x g ∧ Names y U.val ∧
      (∀ i ≤ q.cutoff p.1, Tape.x p i = x i) ∧
      (∀ i ≤ q.cutoff p.1, Tape.y p i = y i) := by
  refine ⟨fun i => if i ≤ q.cutoff p.1 then Tape.x p i else input g i,
    fun i => if i ≤ q.cutoff p.1 then Tape.y p i else name U.val i, ?_, ?_, ?_, ?_⟩
  · intro i a
    dsimp only
    split
    · exact hp.gate_name _ (by assumption) a
    · exact input_reads g i a
  · intro i
    dsimp only
    split
    · exact hp.target_name _ (by assumption)
    · exact canonical _ _
  · exact fun i hi => (ite_eq_left hi).symm
  · exact fun i hi => (ite_eq_left hi).symm

end

end FTQCLean.AharonovBenOr.FinitePrecision
