/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CompilerAlgebraicBank

/-!
# Printing the substituted circuit by a single pass over its postfix description
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision FinitePrecision.BitTime
open Turing

variable {Q A B C D : Ports} {G H : Alphabet Q} {I J E F : Type}
    {m n w t d : ℕ}

def symbol (e : E ≃ Fin n) (i : E) := index n (e i)

theorem symbol_inj (e : E ≃ Fin n) : Function.Injective (symbol e) :=
  fun _ _ h => e.injective (Fin.ext (unary_inj h))

theorem select {a : F → Bits} [Inhabited F] (e : E ≃ Fin n) {f : E → ℕ → F}
    (h : ∀ i, Fast unary a (f i)) : Fast₂ (symbol e) unary a f := by
  have he : Fast (symbol e) (index n) e :=
    (Fast.identity (index n)).change_input (g := e) (fun _ => rfl)
  have ht : Fast unary (array n a) (fun k j => f (e.symm j) k) :=
    Fast.array fun j => h _
  apply Fast₂.mk
  apply ((Fast₂.apply _ _).comp (ht.comp Fast.snd) (he.comp Fast.fst)).of_eq
  intro p
  simp

def substitute (v : E → ℕ → List (Token F)) (k : ℕ) (l : List (Token E)) : List (Token F) :=
  l.flatMap (Sum.elim (fun i => v i k) (fun r => [.inr r]))

theorem substitute_fast {a : E → Bits} {b : F → Bits}
    {v : E → ℕ → List (Token F)} (h : Fast₂ a unary (file b) v) :
    Fast₂ unary (file a) (file b) (substitute v) := by
  have hr : Fast₂ routeCode unary (file b) (fun r _ => [.inr r]) :=
    Fast₂.cons.comp ((Fast.inr routeCode).comp Fast.fst) (Fast.const [])
  have he := Fast₂.cases h hr
  apply Fast₂.mk
  exact Fast.snd.flatMap (he.comp Fast.snd (Fast.fst.comp Fast.fst))

namespace Bank

variable (R : Bank G H w d)

def body (g : G.Symbol) (k : ℕ) := encode ((R.impl k).body g)

theorem body_fast (e : G.Symbol ≃ Fin n) (b : H.Symbol → Bits) :
    Fast₂ (symbol e) unary (file b) R.body := by
  apply select
  intro i
  apply ((R.printed i).code b).of_eq
  exact fun _ => encode_forget _

theorem expand (u : Net G J A B) (k : ℕ) :
    substitute R.body k (encode u) = encode ((R.impl k).expand u) := by
  induction u with
  | gate j g =>
    simp only [Implementation.expand, encode, encode_index, substitute, List.flatMap_cons,
      Sum.elim_inl, List.flatMap_nil, List.append_nil, body]
  | thenDo u v hu hv | both u v hu hv =>
    simp only [substitute] at hu hv
    simp only [Implementation.expand, encode, substitute, List.flatMap_append, hu, hv,
      List.flatMap_cons, serial, parallel, Sum.elim_inr, List.flatMap_nil, List.append_nil]
  | wires u i o hu =>
    simp only [substitute] at hu
    simp only [Implementation.expand, encode, substitute, List.flatMap_append, hu,
      List.flatMap_cons, routing, Sum.elim_inr, List.flatMap_nil, List.append_nil]

end Bank

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
