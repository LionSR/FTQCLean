/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.BoundaryRank
import FTQCLean.FT.AharonovBenOr.Gadget.Target.NativeExamples

/-!
# A normalized comparison decoder

A clean live recovery, followed by restriction to its proved range,
gives a decoder for arbitrary words. This is a mathematical comparison
map at a cut. It does not add an uncharged recovery to the device.
-/

open scoped Kronecker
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

/-- A decoder includes all hidden Kraus outcomes. -/
structure ReadDecoder where
  family : KrausFamily W Q
  complete : family.IsTP
  reads : ∀ i, f.Reads (family.op i)

theorem restrict_tp (K : KrausFamily W W) (h : K.IsTP) (L : K.Index → Rows)
    (hL : ∀ i, K.op i = f.encodeWord * L i) : (KrausFamily.mk K.Index L).IsTP := by
  change ∑ i, (K.op i)ᴴ * K.op i = 1 at h
  change ∑ i, (L i)ᴴ * L i = 1
  refine Eq.trans ?_ h
  exact sum_congr rfl fun i _ => by
    rw [hL, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc f.encodeWordᴴ,
      f.encodeWord_gram, Matrix.one_mul]

theorem decoder_from_reset (K : KrausFamily W W) (ht : K.IsTP)
    (hr : ∀ i, f.Resets (K.op i)) (hc : ∀ i, f.Confining 0 (K.op i)) :
    Nonempty f.ReadDecoder := by
  choose L hl he using fun i => f.reads_of_reset (hr i) (hc i)
  exact ⟨⟨KrausFamily.mk K.Index L, f.restrict_tp K ht L he, hl⟩⟩

theorem clean_decoder [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget) :
    Nonempty f.ReadDecoder := by
  classical
  let w : Waits I p := fun _ _ => []
  let c := Function.Embedding.refl (f.NativeClock (withTurns w))
  let d : f.NativeStation (withTurns w) :=
    ⟨fun _ z _ => f.omitHardware z 0, fun _ z => f.omitReserve z 0, f.skip _⟩
  have h : (hits c ∅).card = 0 := (quiet_hits c ∅).mpr fun _ => notMem_empty _
  refine f.decoder_from_reset (f.liveRepair hp c ∅ d false)
    (f.liveRepair_tp hp c ∅ d false) (f.liveRepair_reset hp c ∅ d h false) ?_
  intro i
  have hz : f.repairCharge c ∅ false = 0 :=
    Nat.eq_zero_of_le_zero ((f.repair_le c ∅ false).trans h.le)
  have he := f.liveRepair_confines ∅ hp c d false (h.le.trans (by decide)) hk i
  rwa [hz] at he

def comparisonDecoder [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget) : f.ReadDecoder :=
  Classical.choice (f.clean_decoder hp hk)

variable {f}

def ReadDecoder.pair (d : f.ReadDecoder) : KrausFamily Pair Log :=
  (d.family.prod d.family).reindex wireWordsEquiv.symm (Equiv.refl _)

theorem ReadDecoder.pair_tp (d : f.ReadDecoder) : d.pair.IsTP :=
  (d.complete.prod d.complete).reindex _ _

theorem ReadDecoder.pair_reads (d : f.ReadDecoder) (i : d.pair.Index)
    {E : Cols} {n : ℕ} (he : E ∈ f.pairSector n) (hn : n ≤ f.budget) :
    ∃ c : ℂ, d.pair.op i * E = c • (1 : Gate) :=
  f.read_pair (d.reads i.1) (d.reads i.2) he hn

theorem pack_gram {X Y : Type} (A : Matrix W X ℂ) (B : Matrix W Y ℂ) :
    (pack A B)ᴴ * pack A B = (Aᴴ * A) ⊗ₖ (Bᴴ * B) := by
  rw [Matrix.mul_kronecker_mul, ← Matrix.conjTranspose_kronecker]
  ext x y
  rw [Matrix.mul_apply, ← Equiv.sum_comp wireWordsEquiv]
  rfl

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
