/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.DigitPress.Words
import FTQCLean.FT.AharonovBenOr.Computation.Press.Terminals

/-!
# Polynomial-time input and output programs for the two register conversions
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace DigitPress

open CircuitCode FinitePrecision.BitTime

variable {E : Ports} {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Seam Press

variable {V Y : Alphabet T} {g : Adapter Q (words E T)} {a : Adapter T (words X Q)}
    {Z : Installation W S H} {D : Transit.Backend Z g Y}
    [Nonempty S] [Nonempty X] [Nonempty E]

def Ends (_D : Transit.Backend Z g Y) (a : Adapter T (words X Q))
    (M : Printer V Y) (L R : Processor) (w d k : ℕ) :=
  ∀ {J : Type} {A B : Ports} (u : Net V J A B) (j : ℕ),
    let r := height w d (k * Fintype.card X) j u.events.length
    (∀ x : Wire A T, L.applies (T := T) M.read (query u j) (letters x)
      (broadcast (pins Z X E w d k (query u j)) (letters x))) ∧
    (∀ y : Wire (grid (region S r (grid B X)) E) T, R.applies (T := T) M.read (query u j)
      (symbols (hardware_order X S E r B) y) (letters (decodePins g a Z r B y)))

theorem terminals (D : Transit.Backend Z g Y) (a : Adapter T (words X Q))
    (M : Printer V Y) (w d k : ℕ) :
    ∃ L R : Processor, Ends D a M L R w d k := by
  let c := M.read
  let b := letterCode T
  let m := k * Fintype.card X
  have hp : Fast (wordInput T c) (input c) Prod.fst := Fast.fst
  have hw : Fast (wordInput T c) (lists b) Prod.snd := Fast.snd
  have hn : Fast (input c) unary (pins Z X E w d k) :=
    Fast₂.mul.comp (Fast₂.mul.comp (Fast.const (Fintype.card E))
      (repetitions_fast _ _ Z.code.goodPeriod c)) (Fast.const (Fintype.card X))
  obtain ⟨hl, hb⟩ := levels_fast (G := V) c w d m
  have ht := (duplicate_fast b).comp (hn.comp hp) hw
  have hy := decode_fast g a Z D.blank hw (hl.comp hp)
  obtain ⟨L, hL⟩ := processor T c (Bound.same _) ht
  have hh := (((Bound.same (length (input c))).mul (Bound.const _ (Fintype.card X))).mul
    (fixed_exp (Fintype.card S) hb)).mul (Bound.const _ (Fintype.card E))
  obtain ⟨R, hR⟩ := processor T c hh hy
  refine ⟨L, R, ?_⟩
  intro J A B u j r
  constructor
  · intro x
    apply hL (query u j) (letters x)
    rw [letters, symbols_length, length, query_length]
    omega
  intro y
  have hs : (symbols (hardware_order X S E r B) y).length ≤
      length (input c) (query u j) * Fintype.card X *
        Fintype.card S ^ levels (G := V) w d m (query u j) * Fintype.card E := by
    rw [symbols_length, grid_card, Entrance.region_count, grid_card, Press.levels_query, length,
      query_length]
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_right
    omega
  have hv := hR _ _ hs
  dsimp only at hv
  rw [Press.levels_query, decode_word] at hv
  exact hv

end DigitPress

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
