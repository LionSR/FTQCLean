/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Codes.Cubature
import FTQCLean.FT.Reliability.Codes.Masked
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Three addressable qubits on sixteen sites

The matrix entries give the powers of the physical T gate required for
each logical qubit.
We check the character and signed column conditions by finite reduction.
-/

open Finset
open scoped ComplexConjugate

namespace Reliability.Cubature.Sixteen

abbrev Group8 := ZMod 8 × ZMod 8 × ZMod 8

def row1 : Fin 16 → ZMod 8 :=
  ![0, 0, 4, 1, 4, 5, 4, 2, 0, 4, 1, 0, 4, 2, 4, 2]

def row2 : Fin 16 → ZMod 8 :=
  ![4, 2, 0, 6, 4, 5, 1, 0, 4, 0, 0, 0, 4, 1, 2, 4]

def row3 : Fin 16 → ZMod 8 :=
  ![0, 4, 2, 1, 2, 4, 4, 4, 5, 0, 6, 4, 0, 1, 0, 0]

/-- Columns of phase powers. -/
def F (i : Fin 16) : Group8 := (row1 i, row2 i, row3 i)

def dot (a x : Group8) : ZMod 8 :=
  a.1 * x.1 + a.2.1 * x.2.1 + a.2.2 * x.2.2

/-- A difference between two binary labels in one coordinate. -/
def small (x : ZMod 8) : Prop := x = 0 ∨ x = 1 ∨ x = -1

instance (x : ZMod 8) : Decidable (small x) := by
  unfold small
  infer_instance

def close (x : Group8) : Prop := small x.1 ∧ small x.2.1 ∧ small x.2.2

instance (x : Group8) : Decidable (close x) := by
  unfold close
  infer_instance

theorem single : ∀ i, ¬close (F i) := by decide +kernel

theorem pair : ∀ i j, i ≠ j → ¬close (F i + F j) ∧ ¬close (F i - F j) := by
  decide +kernel

theorem test : ∀ a : Group8, a ≠ 0 →
    3 ≤ #{i | dot a (F i) = 4} := by
  decide +kernel

/-- Pair a phase request with a label. -/
noncomputable def request (a : Group8) : AddChar Group8 ℂ :=
  ZMod.stdAddChar.compAddMonoidHom
    { toFun := dot a
      map_zero' := by simp [dot]
      map_add' := by
        intro x y
        simp only [dot, Prod.fst_add, Prod.snd_add]
        ring }

theorem request_apply (a x : Group8) :
    request a x = ZMod.stdAddChar (dot a x) := rfl

theorem all_requests : Function.Bijective request := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, AddChar.card_eq.symm⟩
  intro a b he
  have eq (x : Group8) : dot a x = dot b x := by
    apply ZMod.injective_stdAddChar
    exact DFunLike.congr_fun he x
  exact Prod.ext (by simpa [dot] using eq (1,0,0))
    (Prod.ext (by simpa [dot] using eq (0,1,0)) (by simpa [dot] using eq (0,0,1)))

theorem half_turn : ZMod.stdAddChar (4 : ZMod 8) = -1 := by
  have hh : ZMod.stdAddChar (4 : ZMod 8) ^ 2 = 1 := by
    rw [sq, ← AddChar.map_add_eq_mul, show (4 : ZMod 8) + 4 = 0 by decide]
    exact AddChar.map_zero_eq_one _
  apply (sq_eq_one_iff.mp hh).resolve_left
  intro he
  have h : (4 : ZMod 8) = 0 := ZMod.injective_stdAddChar
    (he.trans (AddChar.map_zero_eq_one _).symm)
  exact (by decide : (4 : ZMod 8) ≠ 0) h

/-- Some column outside any two specified sites reverses the character. -/
theorem avoiding (S : Finset (Fin 16)) (hs : #S ≤ 2) : hits F S := by
  intro χ hχ
  obtain ⟨a, rfl⟩ := all_requests.surjective χ
  have ha : a ≠ 0 := by
    intro he
    subst a
    apply hχ
    exact DFunLike.ext _ _ fun x ↦ by simp [request_apply, dot]
  have bound : 3 ≤ #{i | dot a (F i) = 4} := test a ha
  have hsub : ¬({i | dot a (F i) = 4} : Finset (Fin 16)) ⊆ S := by
    intro hin
    have := (card_le_card hin).trans hs
    exact (by decide : ¬(3 : ℕ) ≤ 2) (bound.trans this)
  obtain ⟨i, hi, hout⟩ := not_subset.mp hsub
  refine ⟨i, hout, ?_⟩
  rw [request_apply, (mem_filter.mp hi).2, half_turn]


abbrev Input := Bool × Bool × Bool

def logical (x : Input) : Group8 := (Masked.bit x.1, Masked.bit x.2.1, Masked.bit x.2.2)

theorem logical_injective : Function.Injective logical := by
  have hb : Function.Injective Masked.bit := by
    intro x y
    cases x <;> cases y <;> decide
  intro x y h
  simp only [logical, Prod.mk.injEq, hb.eq_iff] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

theorem close_sub (x y : Input) : close (logical x - logical y) := by
  have h : ∀ a b, small (Masked.bit a - Masked.bit b) := by decide
  exact ⟨h x.1 y.1, h x.2.1 y.2.1, h x.2.2 y.2.2⟩

/-- The actual code, in the computational basis. -/
noncomputable def encode (z : Input) : Finset (Fin 16) → ℂ := flat F (logical z)

theorem orthonormal (z w : Input) :
    ∑ x, conj (encode z x) * encode w x = if z = w then 1 else 0 := by
  simpa only [encode, logical_injective.eq_iff] using
    isometry (avoiding ∅ (by simp)) (logical z) (logical w)

/-- Independent powers of T, for every choice of the three exponents. -/
theorem address (a : Group8) (z : Input) (x : Finset (Fin 16)) :
    (∏ i ∈ x, ZMod.stdAddChar (dot a (F i))) * encode z x =
      ZMod.stdAddChar (dot a (logical z)) * encode z x :=
  phase (flat_supported F (logical z)) (request a) x

/-- Every operator on at most two sites compresses to its normalized trace. -/
theorem detect (z w : Input) (S : Finset (Fin 16)) (hs : #S ≤ 2)
    (K : Finset (Fin 16) → Finset (Fin 16) → ℂ) (hK : actsOn S K) :
    entry (encode z) (encode w) K =
      if z = w then (∑ x, K x x) / Fintype.card (Finset (Fin 16)) else 0 := by
  have sep (x y) (hx : label F x = logical z) (hy : label F y = logical w)
      (ho : outside S x y) : x = y := by
    apply signed_two F close single (fun i j h ↦ (pair i j h).1)
      (fun i j h ↦ (pair i j h).2) hs ho
    · rw [hx, hy]
      exact close_sub z w
    rw [hx, hy]
    exact close_sub w z
  simpa only [encode, logical_injective.eq_iff] using flat_compression hK (avoiding S hs) sep


/-- Exactly three sites suffice to apply the first logical Z. -/
def oddSites : Finset (Fin 16) := {i | dot (4,0,0) (F i) = 4}

theorem three : #oddSites = 3 := by decide +kernel

theorem logical_z (z : Input) (x : Finset (Fin 16)) :
    parity oddSites x * encode z x = (if z.1 then -1 else 1) * encode z x := by
  have two : ∀ i, dot (4,0,0) (F i) = 4 ∨ dot (4,0,0) (F i) = 0 := by decide +kernel
  have lhs : parity oddSites x = ∏ i ∈ x, ZMod.stdAddChar (dot (4,0,0) (F i)) := by
    rw [parity_swap, parity]
    apply prod_congr rfl
    intro i _
    rcases two i with h | h
    · simp [oddSites, h, half_turn]
    · simp [oddSites, h, show (0 : ZMod 8) ≠ 4 by decide]
  rw [lhs, address]
  have h : dot (4,0,0) (logical z) = 4 * Masked.bit z.1 := by simp [dot, logical]
  rw [h]
  cases hz : z.1 <;> simp [Masked.bit, half_turn]


end Reliability.Cubature.Sixteen
