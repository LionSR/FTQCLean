/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Comparison
import QICLean.Channel.KrausMap.KrausFamilyEncoding

/-!
# A leakage reset for changing local dimension

The valid subspace is carried coherently. Outside it the decoder
returns a fixed symbol and keeps the discarded basis label in its
Kraus index. It is trace preserving on the entire receiving space.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X : Ports}

structure Adapter (Q T : Ports) where
  embed : Q ↪ T
  fallback : Q

namespace Adapter

variable (a : Adapter Q T)

def report (x : T) : Q :=
  if h : x ∈ Set.range a.embed then h.choose else a.fallback

abbrev Mark := Unit ⊕ {x // x ∉ Set.range a.embed}

def mark (x : T) : a.Mark :=
  if h : x ∈ Set.range a.embed then .inl () else .inr ⟨x, h⟩

theorem report_embed (x : Q) : a.report (a.embed x) = x := by
  have hx : a.embed x ∈ Set.range a.embed := ⟨x, rfl⟩
  rw [report, dite_eq_left hx]
  exact a.embed.injective hx.choose_spec

theorem mark_embed (x : Q) : a.mark (a.embed x) = .inl () :=
  dite_eq_left (show a.embed x ∈ Set.range a.embed from ⟨x, rfl⟩)

theorem unique {x y : T} (h : a.mark x = a.mark y) (g : a.report x = a.report y) :
    x = y := by
  by_cases hx : x ∈ Set.range a.embed <;> by_cases hy : y ∈ Set.range a.embed
  · obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    rw [report_embed, report_embed] at g
    rw [g]
  · simp [mark, hx, hy] at h
  · simp [mark, hx, hy] at h
  simpa [mark, hx, hy, Subtype.ext_iff] using h

def decoder : KrausFamily T Q := KrausFamily.decode a.embed a.fallback

theorem decoder_tp : a.decoder.IsTP := KrausFamily.isTP_decode _ _

theorem decoder_entry (j : a.Mark) (y : Q) (x : T) :
    a.decoder.op j y x = if j = a.mark x ∧ y = a.report x then 1 else 0 := by
  by_cases hx : x ∈ Set.range a.embed
  · obtain ⟨u, rfl⟩ := hx
    rw [mark_embed, report_embed]
    cases j with
    | inl t => simp [decoder, Matrix.basisInclusion, Matrix.one_apply, eq_comm]
    | inr b =>
      have hb : a.embed u ≠ b.val := fun h => b.property ⟨u, h⟩
      simp [decoder, Ne.symm hb]
  cases j with
  | inl t =>
    have hb : x ≠ a.embed y := fun h => hx ⟨y, h.symm⟩
    simp [decoder, Matrix.basisInclusion, hb, mark, hx]
  | inr b =>
    simp [decoder, Matrix.single_apply, mark, report, hx, Subtype.ext_iff, and_comm, eq_comm]

def cut : Boundary Q T where
  read D := ∃ j, D = a.decoder.op j
  write E := E = Matrix.basisInclusion a.embed
  pair := by
    rintro _ _ ⟨j, rfl⟩ rfl
    rcases j with t | b
    · exact ⟨1, (KrausFamily.decode_op_inl_mul _ _ t).trans (one_smul _ _).symm⟩
    exact ⟨0, (KrausFamily.decode_op_inr_mul _ _ b).trans (zero_smul _ _).symm⟩

end Adapter

end

end FTQCLean.AharonovBenOr.LevelReduction
