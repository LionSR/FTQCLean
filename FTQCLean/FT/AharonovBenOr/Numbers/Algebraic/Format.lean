/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Timed
import FTQCLean.FT.AharonovBenOr.Compiler.Circuit.CompilerPrecision

/-!
# A bit format for complete wiring and gate descriptions

Postfix tokens contain individual hardware symbols, serial composition,
parallel composition and explicit port permutations. Parallel nodes
record both changes between the chosen order and the concatenation
of the two branch orders. Internal fault tags are omitted.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision FinitePrecision.BitTime
open Turing

variable {Q A B C D : Ports} {G H : Alphabet Q} {I J E F : Type}
    {m n w t d : ℕ}

abbrev Route := ℕ × List ℕ × List ℕ
abbrev Token (E : Type) := E ⊕ Route

def routeCode := both unary (both (lists unary) (lists unary))
def tokenCode (a : E → Bits) := BitTime.union a routeCode
def file (a : E → Bits) := lists (tokenCode a)

def serial : Token E := .inr (0, [], [])

def position (A : Ports) (x : A) : ℕ := (Fintype.equivFin A x).val

def order (A : Ports) (f : A → ℕ) : List ℕ :=
  List.ofFn (fun i => f ((Fintype.equivFin A).symm i))

def portMap {A B : Ports} (e : A ≃ B) := order A fun x => position B (e x)

def portSum (A C : Ports) := order (side A C) fun x =>
  Sum.elim (position A) (fun y => Fintype.card A + position C y) x

def parallel (A B C D : Ports) : Token E := .inr (1, portSum A C, portSum B D)

def routing (i : C ≃ A) (o : D ≃ B) : Token E := .inr (2, portMap i, portMap o)

def encode : {A B : Ports} → Net G J A B → List (Token G.Symbol)
  | _, _, .gate _ g => [.inl g]
  | _, _, .thenDo u v => encode u ++ encode v ++ [serial]
  | _, _, .both (A := A) (B := B) (C := C) (D := D) u v =>
    encode u ++ encode v ++ [parallel A B C D]
  | _, _, .wires u i o => encode u ++ [routing i o]

theorem encode_index (u : Net G J A B) (f : J → I) : encode (u.index f) = encode u := by
  induction u <;> simp_all only [Net.index, encode]

theorem encode_forget (u : Net G J A B) : encode u.forget = encode u :=
  encode_index u _

theorem file_inj {a : E → Bits} (ha : Function.Injective a) : Function.Injective (file a) := by
  have hr : Function.Injective routeCode :=
    both_inj unary_inj (both_inj (lists_inj unary_inj) (lists_inj unary_inj))
  apply lists_inj
  intro x y he
  cases x <;> cases y <;> simp_all [tokenCode, BitTime.union, ha.eq_iff, hr.eq_iff]

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
