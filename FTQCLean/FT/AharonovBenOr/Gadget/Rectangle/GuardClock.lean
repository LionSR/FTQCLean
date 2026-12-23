/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.BoundaryAbsorption
import FTQCLean.FT.AharonovBenOr.Gadget.Target.NativeCount

/-!
# Two corrections followed by one SUM on a single occurrence ledger

The first stage contains no transversal operation. Its shorter
alphabet is included in the full second-stage alphabet only to
reuse the physical recovery interpreter. There is no fault slot
or cost for a missing first SUM.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open RecoveryFaultSets RecoveryLaneFault

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

local notation "W" => JointExtractionFault.Word I p
local notation "Q" => ZMod p
local notation "Pair" => WordPair I p
local notation "Log" => (ZMod p × ZMod p)
local notation "Op" => Matrix W Q ℂ
local notation "Rows" => Matrix Q W ℂ
local notation "Cols" => Matrix Pair Log ℂ
local notation "Both" => Matrix Pair Pair ℂ
local notation "Gate" => Matrix Log Log ℂ

open Function.Embedding

section Clock

variable {X Y A : Type} [Fintype X] [Fintype Y] [DecidableEq A]

def twoWindows (inc : X ↪ Y) (c : X ⊕ Y ↪ A) (F : Finset A) : Finset (Y ⊕ Y) :=
  (hits c F).map (sumMap inc (Function.Embedding.refl Y))

theorem twoWindows_count [DecidableEq (Y ⊕ Y)] (inc : X ↪ Y) (c : X ⊕ Y ↪ A) (F : Finset A) :
    (hits inl (twoWindows inc c F)).card + (hits inr (twoWindows inc c F)).card =
      (hits c F).card := by
  have h (S : Finset (Y ⊕ Y)) :
      (hits inl S).card + (hits inr S).card = S.card := by
    have he : (univ.filter fun i => i ∈ S) = S := by ext; simp
    calc
      _ = (univ.filter fun i => i ∈ S).card := by
        conv_rhs => rw [card_filter, Fintype.sum_sum_type]
        rw [hits, hits, card_filter, card_filter]
        rfl
      _ = S.card := congrArg Finset.card he
  rw [h, twoWindows, card_map]

private theorem count_without_gate {S T U V : Type} [Fintype S] [Fintype T]
    [Fintype U] [Fintype V] :
    Fintype.card (((S ⊕ T) ⊕ U) ⊕ ((S ⊕ T ⊕ V) ⊕ U)) + Fintype.card V =
      2 * Fintype.card ((S ⊕ T ⊕ V) ⊕ U) := by
  simp only [Fintype.card_sum]
  omega

end Clock

abbrev FirstPass (w : Waits I p) :=
  ((Bool × (Σ b, I × f.FullPort b)) ⊕ IncomingClock (f.schedule w)) ⊕
    (Bool × Σ b, f.Internal (!b))

def firstInclude (w : Waits I p) : f.FirstPass w ↪ f.NativeClock w :=
  sumMap (sumMap (Function.Embedding.refl _) inl) (Function.Embedding.refl _)

abbrev GuardClock (w : Waits I p) := f.FirstPass w ⊕ f.NativeClock w

theorem guard_count (w : Waits I p) :
    Fintype.card (f.GuardClock w) + Fintype.card (SUMClock I p (fullSchedule I).order) =
      2 * Fintype.card (f.NativeClock w) :=
  count_without_gate

variable [Nonempty I] (hp : 0 < f.degree) {w : Waits I p} {A : Type} [DecidableEq A]
  (c : f.GuardClock (withTurns w) ↪ A) (F : Finset A)
  (d e : f.NativeStation (withTurns w))

open scoped Classical in
def protectedSUM : KrausFamily Pair Pair :=
  f.guardedSUM hp inl inr (twoWindows (f.firstInclude (withTurns w)) c F) d e

theorem protectedSUM_tp : (f.protectedSUM hp c F d e).IsTP := by
  classical
  unfold protectedSUM
  apply guardedSUM_tp

omit [Nonempty I] in
theorem handoff_mono {a b : ℕ} {T : Both} (h : a ≤ b)
    (ht : f.SumHandoff a T) : f.SumHandoff b T := by
  obtain ⟨L, R, Y, hl, hr, hy, hz⟩ := ht
  exact ⟨L, R, Y, hl, hr, f.pair_sector_mono h hy, hz⟩

theorem compressed_handoff
    [DecidableEq (f.NativeClock (withTurns w) ⊕ f.NativeClock (withTurns w))]
    (S : Finset (f.NativeClock (withTurns w) ⊕ f.NativeClock (withTurns w))) (n : ℕ)
    (hk : 0 < f.budget) (h : n ≤ 1) (he : (hits inl S).card + (hits inr S).card = n)
    (l : (f.guardedSUM hp inl inr S d e).Index) :
    f.SumHandoff n ((f.guardedSUM hp inl inr S d e).op l) :=
  f.handoff_mono ((Nat.le_add_left _ _).trans he.le)
    (f.guardedSUM_handoff hp inl inr S d e hk (he.le.trans h) l)

theorem protectedSUM_handoff (hk : 0 < f.budget) (h : (hits c F).card ≤ 1) :
    ∀ l, f.SumHandoff (hits c F).card ((f.protectedSUM hp c F d e).op l) := by
  classical
  unfold protectedSUM
  exact f.compressed_handoff hp d e _ _ hk h (twoWindows_count _ _ _)

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
