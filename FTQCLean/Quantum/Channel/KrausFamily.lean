/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Finite Kraus families

A quantum operation between finite-dimensional systems is given here by an operator-sum
representation: a finite family of Kraus operators `K i`, acting on a density matrix `ρ` by
`ρ ↦ ∑ i, K i * ρ * (K i)ᴴ`. A quantum channel is a family whose effect `∑ i, (K i)ᴴ * K i` is
the identity. Different families may give the same map; statements that depend only on the
map say so.

The basis types of the two systems live in `Type`, and the type of families lives in `Type 1`,
because a family carries its own index type. The structure and the definitions of this file
agree in names, fields and content with the finite Kraus families of the companion library of
channel theory, which this file stands in for.

Source: Gottesman, Section 1.2.3, Definition 1.1 (p. 10) and the operator-sum representation.

## Main definitions

* `KrausFamily α β`: a finite family of operators from the system with basis `α` to the system
  with basis `β`.
* `KrausFamily.map`: the linear map `ρ ↦ ∑ i, K i * ρ * (K i)ᴴ` on matrices.
* `KrausFamily.effect`: the matrix `∑ i, (K i)ᴴ * K i`.
* `KrausFamily.IsTP`, `KrausFamily.IsTraceNonincreasing`: the family is trace preserving (a
  quantum channel), or does not increase the trace.

## Main statements

* `KrausFamily.trace_map`: a trace-preserving family preserves the trace.
-/

open Matrix
open scoped ComplexOrder MatrixOrder

-- STAND-IN for the channel facade: the type of finite Kraus families of the companion library
-- with its definitions `single`, `adjoint`, `map`, `effect`, `IsTP`, `IsTraceNonincreasing`,
-- under the same names, with the same fields and the same content; nothing else is assumed.
-- When the companion library is a dependency this file is replaced by an import of it.
section StandIn

/-- A finite Kraus family from the system with basis `α` to the system with basis `β`:
matrices `op i` indexed by a finite type `Index`, with no normalization
(Gottesman, Definition 1.1, p. 10, in operator-sum form). -/
structure KrausFamily (α β : Type) : Type 1 where
  /-- The index type of the Kraus operators. -/
  Index : Type
  [fintype : Fintype Index]
  /-- The Kraus operators. -/
  op : Index → Matrix β α ℂ

attribute [instance] KrausFamily.fintype

namespace KrausFamily

variable {α β : Type}

/-- The family of one operator. -/
def single (V : Matrix β α ℂ) : KrausFamily α β :=
  ⟨Unit, fun _ ↦ V⟩

@[simp] theorem single_op (V : Matrix β α ℂ) (i : (single V).Index) : (single V).op i = V :=
  rfl

/-- The adjoint of a Kraus family: the adjoints of its operators, with the same index type. -/
def adjoint (K : KrausFamily α β) : KrausFamily β α :=
  ⟨K.Index, fun i ↦ (K.op i)ᴴ⟩

variable [Fintype α] [Fintype β]

/-- The map `ρ ↦ ∑ i, K i * ρ * (K i)ᴴ` of a Kraus family. -/
def map (K : KrausFamily α β) : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ where
  toFun ρ := ∑ i, K.op i * ρ * (K.op i)ᴴ
  map_add' ρ σ := by simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c ρ := by simp [Finset.smul_sum]

omit [Fintype β] in
theorem map_apply (K : KrausFamily α β) (ρ : Matrix α α ℂ) :
    K.map ρ = ∑ i, K.op i * ρ * (K.op i)ᴴ :=
  rfl

/-- The effect `∑ i, (K i)ᴴ * K i` of a Kraus family. -/
def effect (K : KrausFamily α β) : Matrix α α ℂ :=
  ∑ i, (K.op i)ᴴ * K.op i

omit [Fintype β] in
/-- The map of the family of one operator `V` is the conjugation by `V`. -/
theorem map_single (V : Matrix β α ℂ) (ρ : Matrix α α ℂ) : (single V).map ρ = V * ρ * Vᴴ :=
  (map_apply _ _).trans (Fintype.sum_unique (ι := Unit) _)

omit [Fintype α] in
theorem effect_single (V : Matrix β α ℂ) : (single V).effect = Vᴴ * V :=
  Fintype.sum_unique (ι := Unit) _

variable [DecidableEq α]

/-- A Kraus family is trace preserving, a quantum channel, when its effect `∑ i, (K i)ᴴ * K i`
is the identity (Gottesman, Definition 1.1, p. 10). -/
def IsTP (K : KrausFamily α β) : Prop :=
  ∑ i, (K.op i)ᴴ * K.op i = 1

omit [Fintype α] in
theorem isTP_iff_effect_eq_one {K : KrausFamily α β} : K.IsTP ↔ K.effect = 1 :=
  Iff.rfl

/-- A Kraus family is trace nonincreasing when its effect is at most the identity. -/
def IsTraceNonincreasing (K : KrausFamily α β) : Prop :=
  K.effect ≤ 1

omit [Fintype α] in
theorem IsTP.isTraceNonincreasing {K : KrausFamily α β} (h : K.IsTP) :
    K.IsTraceNonincreasing := by
  rw [IsTraceNonincreasing, isTP_iff_effect_eq_one.mp h]

/-- A trace-preserving Kraus family preserves the trace. -/
theorem trace_map {K : KrausFamily α β} (h : K.IsTP) (ρ : Matrix α α ℂ) :
    (K.map ρ).trace = ρ.trace := by
  rw [map_apply, trace_sum,
    Finset.sum_congr rfl fun i _ ↦ Matrix.trace_mul_cycle (K.op i) ρ (K.op i)ᴴ,
    ← trace_sum, ← Finset.sum_mul, show ∑ i, (K.op i)ᴴ * K.op i = 1 from h, Matrix.one_mul]

end KrausFamily

end StandIn
