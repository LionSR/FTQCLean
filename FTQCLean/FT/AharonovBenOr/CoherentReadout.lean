/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.SignedReadout
import FTQCLean.Circuit.DecodedTraceReadout
import FTQCLean.FT.Location.Basic

/-!
# General-noise decoded accuracy from a signed operator remainder

Under the physical good-path hypothesis, a trace-norm bound on the
signed bad part controls the entire decoded output law. This is the
final trace-to-probability step of the general-noise argument.
-/

open Matrix Finset
open scoped BigOperators
open FTQCLean.Readout

namespace FTQCLean.SignedExpansion

variable {Out : Type} [Fintype Out] [DecidableEq Out] {n : Nat}

/-- If the original and ideal outputs are normalized, the trace norm
of the signed bad output bounds the total variation of the decoded
readouts. The exact good-path premise is made on genuine physical
histories, not on their signed linear combinations. -/
theorem statDist_decodedDiagonal_le_bad_traceNorm
    {Loc : Type} [Fintype Loc] [DecidableEq Loc]
    {Slot : Loc → Type} [∀ l, AddCommGroup (Slot l)] [∀ l, Module ℝ (Slot l)]
    (eval : MultilinearMap (RingHom.id ℝ) Slot (Matrix (Fin n) (Fin n) ℂ))
    (decode : Fin n → Out) (scale : Loc → ℝ) (ideal actual : ∀ l, Slot l)
    (good : Finset (Finset Loc)) (p : Out → ℝ)
    (hp : IsProbDist p) (htrace : (eval actual).trace.re = 1)
    (hdown : ∀ F ∈ good, ∀ S ⊆ F, S ∈ good)
    (hgood : ∀ S ∈ good, decodedDiagonal decode (eval (S.piecewise actual ideal)) = p) :
    totalVariationDistance (decodedDiagonal decode (eval actual)) p ≤
      (∑ F ∈ goodᶜ, eval (markedInput scale ideal actual F)).traceNorm := by
  have htotal : ∑ o, decodedDiagonal decode (eval actual) o = 1 :=
    (decodedDiagonal_sum decode _).trans htrace
  exact (statDist_le_observed_bad_sum eval (decodedDiagonal decode) scale ideal actual good
    p hp htotal hdown hgood).trans (sum_abs_decodedDiagonal_le_traceNorm decode _)

/-- Source-facing formulation for a circuit with a genuine location
semantics. The exact good-history theorem is expressed using the
circuit's own support and physical-operation predicates. The latter
exclude zero and other non-normalized operators in the span. -/
theorem statDist_locCircuit_le_bad_traceNorm
    {Loc : Type} [Fintype Loc] [DecidableEq Loc]
    {Slot : Loc → Type} [∀ l, AddCommGroup (Slot l)] [∀ l, Module ℝ (Slot l)]
    (C : LocCircuit ℝ Slot (Matrix (Fin n) (Fin n) ℂ))
    (decode : Fin n → Out) (scale : Loc → ℝ) (ideal actual : ∀ l, Slot l)
    (good : Finset (Finset Loc)) (p : Out → ℝ)
    (hp : IsProbDist p) (htrace : (C.eval actual).trace.re = 1)
    (hideal : ∀ l, ideal l ∈ C.good l) (physical : ∀ l, Set (Slot l))
    (hphysIdeal : ∀ l, ideal l ∈ physical l) (hphysActual : ∀ l, actual l ∈ physical l)
    (hdown : ∀ F ∈ good, ∀ S ⊆ F, S ∈ good)
    (hgood : ∀ S ∈ good, ∀ f, C.Supported S f → (∀ l, f l ∈ physical l) →
      decodedDiagonal decode (C.eval f) = p) :
    totalVariationDistance (decodedDiagonal decode (C.eval actual)) p ≤
      (∑ F ∈ goodᶜ, C.eval (markedInput scale ideal actual F)).traceNorm :=
  statDist_decodedDiagonal_le_bad_traceNorm C.eval decode scale ideal actual good p
    hp htrace hdown (fun S hS =>
      hgood S hS _ (C.supported_piecewise S actual hideal) (fun l => by
        by_cases hl : l ∈ S
        · simpa [hl] using hphysActual l
        · simpa [hl] using hphysIdeal l))

end FTQCLean.SignedExpansion
