/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Backend

/-!
# Final resource accounting in source units

A dimension change can multiply the number of sites at either end.
Internal locations and elapsed time are charged at their actual
multipliers. Source workspace and input width remain separate.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

namespace Entrance

variable {X Y Z T : Ports} {U W : Alphabet X} {V : Alphabet T} {I I' J' : Type}
    {a c p l i j : ℕ}

structure Estimate (u : Net K J A B) (z : Net V I C D)
    (w d s m t p a k r b : ℕ) (ε : ℝ) : Prop where
  input : (Fintype.card C : ℝ) ≤ overhead w d s u.events.length ε (Fintype.card A) * a
  output : (Fintype.card D : ℝ) ≤ overhead w d s u.events.length ε (Fintype.card B) * a
  size : (z.events.length : ℝ) ≤ overhead w d m u.events.length ε u.events.length * k
  time : (z.ticks : ℝ) ≤ overhead w d t u.events.length ε u.ticks * r
  space : (z.space : ℝ) ≤ overhead w d p u.events.length ε u.space * b

theorem scale_bill (h : (i : ℝ) ≤ overhead w d s l ε (a * b)) (hj : j ≤ i * c) :
    (j : ℝ) ≤ overhead w d s l ε a * (↑(b * c) : ℝ) := by
  refine (Nat.cast_le.mpr hj).trans ?_
  rw [Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans ?_
  unfold overhead
  push_cast
  exact le_of_eq (by ring)

theorem scale_one (h : (i : ℝ) ≤ overhead w d s l ε a) (hj : j ≤ i * c) :
    (j : ℝ) ≤ overhead w d s l ε a * c := by
  refine (Nat.cast_le.mpr hj).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

theorem change_bill {u : Net K J A B} {x : Net U J' E F}
    {z : Net W I' Y Z} {v : Net V I C D}
    (h : Resources x z w d s m t p ε)
    (hi : Fintype.card E = Fintype.card A * a)
    (ho : Fintype.card F = Fintype.card B * a)
    (he : x.events.length = u.events.length) (ht : x.ticks = u.ticks)
    (hs : x.space = u.space * a)
    (hi' : Fintype.card C ≤ Fintype.card Y * c)
    (ho' : Fintype.card D ≤ Fintype.card Z * c)
    (he' : v.events.length ≤ z.events.length * k) (ht' : v.ticks ≤ z.ticks * r)
    (hs' : v.space ≤ z.space * b) :
    Estimate u v w d s m t p (a * c) k r (a * b) ε := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  rw [he, hi] at h₁
  rw [he, ho] at h₂
  rw [he] at h₃
  rw [he, ht] at h₄
  rw [he, hs] at h₅
  exact ⟨scale_bill h₁ hi', scale_bill h₂ ho', scale_one h₃ he', scale_one h₄ ht',
    scale_bill h₅ hs'⟩

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
