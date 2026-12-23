/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Processor

/-!
# Two uniform terminal programs for the exact installed clock and reader
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Press

open Stored CircuitCode FinitePrecision.BitTime

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Seam

variable [Nonempty S]

def Ends (Z : Installation W S H) (M : Printer G H) (L R : Processor) (w d k : ℕ) :=
  ∀ {J : Type} {A B : Ports} (u : Net G J A B) (j : ℕ),
    let r := height w d k j u.events.length
    (∀ x : Wire A Q, L.applies (T := Q) M.read (query u j) (letters x)
      (broadcast (pins Z w d k (query u j)) (letters x))) ∧
    (∀ y : Wire (region S r B) Q, R.applies (T := Q) M.read (query u j)
      (symbols ((natural_order B).region S r) y) (letters (Z.code.reader.ballot r B y)))

theorem terminals (Z : Installation W S H) (M : Printer G H) (w d k : ℕ) :
    ∃ L R : Processor, Ends Z M L R w d k := by
  let a := M.read
  let b := letterCode Q
  have hp : Fast (wordInput Q a) (input a) Prod.fst := Fast.fst
  have hw : Fast (wordInput Q a) (lists b) Prod.snd := Fast.snd
  have hn : Fast (input a) unary (pins Z w d k) :=
    repetitions_fast _ _ Z.code.goodPeriod a
  obtain ⟨hl, hb⟩ := levels_fast (G := G) a w d k
  have ht := (duplicate_fast b).comp (hn.comp hp) hw
  have hy := ballot_fast Z.code.reader W.blank (Fintype.equivFin Q) hw (hl.comp hp)
  obtain ⟨L, hL⟩ := processor Q a (Bound.same _) ht
  obtain ⟨R, hR⟩ := processor Q a ((Bound.same _).mul (fixed_exp (Fintype.card S) hb)) hy
  refine ⟨L, R, ?_⟩
  intro J A B u j r
  constructor
  · intro x
    apply hL (query u j) (letters x)
    rw [letters, symbols_length, length, query_length]
    omega
  intro y
  have hs : (symbols ((natural_order B).region S r) y).length ≤
      length (input a) (query u j) * Fintype.card S ^ levels (G := G) w d k (query u j) := by
    rw [symbols_length, Entrance.region_count, levels_query, length, query_length]
    apply Nat.mul_le_mul_right
    omega
  have hv := hR _ _ hs
  dsimp only at hv
  rw [levels_query, ballot_word] at hv
  exact hv

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
