/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceSyndromeOccurrences
import FTQCLean.FT.SurfaceSyndromeSeries

/-!
# Embed live physical occurrences in the padded repeated ledger

A CNOT appears once with both output marks. Every live idle appears
once. At entry and at the final wait only data are live. In one basis
the ancillas of the other basis have no address to charge.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

open LatticeSurgery.Seam.Parallel.Register.Factory.Layout

namespace Round

variable {P Z X : Type} [Fintype P] [Fintype Z] [Fintype X]
  [DecidableEq P] [DecidableEq Z] [DecidableEq X] (R : Round P Z X)

def atZ : Z ⊕ P ↪ Vertex P Z X where
  toFun := Sum.elim (fun c => .inr (.inl c)) Sum.inl
  inj' := by rintro (z|p) (w|q) h <;> simp_all

def atX : X ⊕ P ↪ Vertex P Z X where
  toFun := Sum.elim (fun c => .inr (.inr c)) Sum.inl
  inj' := by rintro (x|p) (w|q) h <;> simp_all

def Live : Beat → Type
  | .inl _ => P
  | .inr (.inl a) => R.sz.Occurrence a
  | .inr (.inr a) => R.sx.Occurrence a

def index : (b : Beat) → R.Live b ↪ Vertex P Z X
  | .inl _ => left _ _
  | .inr (.inl a) => (R.sz.locate a).trans atZ
  | .inr (.inr a) => (R.sx.locate a).trans atX

abbrev Events (T : ℕ) := (Σ p : Fin (T + 1) × Beat, R.Live p.2) ⊕ P

def embed (T : ℕ) : R.Events T ↪ Frames P X Z T × Beat where
  toFun
    | .inl ⟨(i, b), e⟩ => (frameOrder P Z X T (.inl (i, R.index b e)), b)
    | .inr q => (frameOrder P Z X T (.inr q), single)
  inj' := by
    rintro (⟨⟨i, a⟩, e⟩|p) (⟨⟨j, b⟩, f⟩|q) h
    · obtain ⟨d, rfl⟩ := Prod.mk.inj h
      have g := Sum.inl.inj ((frameOrder P Z X T).injective d)
      obtain ⟨rfl, k⟩ := Prod.mk.inj g
      rw [(R.index _).injective k]
    · exact (Sum.inl_ne_inr ((frameOrder P Z X T).injective (Prod.mk.inj h).1)).elim
    · exact (Sum.inl_ne_inr ((frameOrder P Z X T).injective (Prod.mk.inj h).1.symm)).elim
    · exact congrArg Sum.inr (Sum.inr.inj ((frameOrder P Z X T).injective (Prod.mk.inj h).1))

noncomputable instance eventsFinite (T : ℕ) : Fintype (R.Events T) :=
  Fintype.ofInjective (R.embed T) (R.embed T).injective

theorem volume (T : ℕ) :
    Fintype.card (R.Events T) ≤ 21 * Fintype.card (Frames P X Z T) := by
  have h := Fintype.card_le_of_injective (R.embed T) (R.embed T).injective
  rwa [Fintype.card_prod, beat_count, mul_comm] at h

end Round

end LatticeSurgery.Seam.Parallel.Memory.Extraction
