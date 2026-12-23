/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.BoundaryTrace
import FTQCLean.FT.AharonovBenOr.Gadget.Repetition.QuantumChannel

/-!
# Arbitrary-input reduction for the whole protected SUM channel

At a comparison cut a bad neighbor is a normalized local channel
from a whole physical block to one logical qudit. The label still
contains both recovery records, the SUM record and the comparison
outcome. The healthy two-port conclusion is equality of channels
tensored with any finite reference.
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

def KeepsControl (K : KrausFamily (Q × W) Log) : Prop :=
  ∃ L : K.Index → Rows, (KrausFamily.mk K.Index L).IsTP ∧
    ∀ i, K.op i = logicalSUM p * ((1 : Matrix Q Q ℂ) ⊗ₖ L i)

def KeepsTarget (K : KrausFamily (W × Q) Log) : Prop :=
  ∃ L : K.Index → Rows, (KrausFamily.mk K.Index L).IsTP ∧
    ∀ i, K.op i = logicalSUM p * (L i ⊗ₖ (1 : Matrix Q Q ℂ))

def KeepsBoth (K : KrausFamily Log Log) : Prop :=
  ∀ (R : Type) [Fintype R] [DecidableEq R] (ρ : Matrix (Log × R) (Log × R) ℂ),
    (K.tensorRight R).map ρ = ((KrausFamily.single (logicalSUM p)).tensorRight R).map ρ

def ReducesPair (K : KrausFamily (W × W) Log) : Prop :=
  ∃ L R : K.Index → Rows, (KrausFamily.mk K.Index fun i => L i ⊗ₖ R i).IsTP ∧
    ∀ i, K.op i = logicalSUM p * (L i ⊗ₖ R i)

variable {f} (d : f.ReadDecoder) {K : KrausFamily (WordPair I p) (WordPair I p)}
    {n : ℕ} (ht : K.IsTP) (hh : ∀ i, f.SumHandoff n (K.op i)) (hn : n ≤ f.budget)

include ht hh hn

theorem ReadDecoder.keep_control :
    KeepsControl (d.compare K f.encodeWord (1 : Matrix W W ℂ)) := by
  let T := d.compare K f.encodeWord (1 : Matrix W W ℂ)
  have hT : T.IsTP := d.compare_tp K ht f.encodeWord_gram (by simp)
  have fact (i : T.Index) : ∃ L : Rows, T.op i =
      logicalSUM p * ((1 : Matrix Q Q ℂ) ⊗ₖ L) := by
    obtain ⟨Y, A, hy, he⟩ := f.keep_control (hh i.2.1) (f.encoder_mem _)
    obtain ⟨c, hc⟩ := d.pair_reads i.1 hy hn
    refine ⟨c • A, ?_⟩
    rw [show T.op i = _ from d.compare_op _ _ _ i, he, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hc, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
      Matrix.kronecker_smul, Matrix.mul_smul]
  choose L hL using fact
  exact ⟨L, strip_control (0 : Q) L (strip_isometry hT (logicalSUM_gram p) _ hL), hL⟩

theorem ReadDecoder.keep_target :
    KeepsTarget (d.compare K (1 : Matrix W W ℂ) f.encodeWord) := by
  let T := d.compare K (1 : Matrix W W ℂ) f.encodeWord
  have hT : T.IsTP := d.compare_tp K ht (by simp) f.encodeWord_gram
  have fact (i : T.Index) : ∃ L : Rows, T.op i =
      logicalSUM p * (L ⊗ₖ (1 : Matrix Q Q ℂ)) := by
    obtain ⟨Y, A, hy, he⟩ := f.keep_target (hh i.2.1) (f.encoder_mem _)
    obtain ⟨c, hc⟩ := d.pair_reads i.1 hy hn
    refine ⟨c • A, ?_⟩
    rw [show T.op i = _ from d.compare_op _ _ _ i, he, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hc, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
      Matrix.smul_kronecker, Matrix.mul_smul]
  choose L hL using fact
  exact ⟨L, strip_target (0 : Q) L (strip_isometry hT (logicalSUM_gram p) _ hL), hL⟩

theorem ReadDecoder.keep_both :
    KeepsBoth (d.compare K f.encodeWord f.encodeWord) := by
  have hT := d.compare_tp K ht f.encodeWord_gram f.encodeWord_gram
  intro R _ _ ρ
  refine Repetition.Quantum.channel_of_proportional (0, 0) _ _ hT ?_ ?_ ρ
  · rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, logicalSUM_gram]
  intro i
  obtain ⟨Y, hy, he⟩ := f.keep_both (hh i.2.1) (f.pair_encoder_mem _) (Nat.le_refl _)
  obtain ⟨c, hc⟩ := d.pair_reads i.1 hy hn
  change K.op i.2.1 * pack f.encodeWord f.encodeWord = _ at he
  refine ⟨c, ?_⟩
  rw [d.compare_op, he, ← Matrix.mul_assoc, hc, Matrix.smul_mul, Matrix.one_mul]

theorem ReadDecoder.reduce_pair :
    ReducesPair (d.compare K (1 : Matrix W W ℂ) (1 : Matrix W W ℂ)) := by
  let T := d.compare K (1 : Matrix W W ℂ) (1 : Matrix W W ℂ)
  have hT : T.IsTP := d.compare_tp K ht (by simp) (by simp)
  have fact (i : T.Index) : ∃ L R : Rows, T.op i = logicalSUM p * (L ⊗ₖ R) := by
    obtain ⟨A, B, Y, _, _, hy, he⟩ := hh i.2.1
    obtain ⟨c, hc⟩ := d.pair_reads i.1 hy hn
    refine ⟨c • A, B, ?_⟩
    rw [show T.op i = _ from d.compare_op _ _ _ i, he,
      Matrix.mul_assoc (_ * _) (inputPair A B), input_pack, Matrix.mul_one, Matrix.mul_one,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.smul_kronecker, Matrix.mul_smul]
  choose L R hL using fact
  exact ⟨L, R, strip_isometry hT (logicalSUM_gram p) (fun i => L i ⊗ₖ R i) hL, hL⟩

omit ht hh hn

/-- All four input cases share the actual protected operation and the
same analytical comparison at its output. -/
def BoundaryReduction (T : KrausFamily Pair Pair) : Prop :=
  T.IsTP ∧ KeepsControl (d.compare T f.encodeWord (1 : Matrix W W ℂ)) ∧
    KeepsTarget (d.compare T (1 : Matrix W W ℂ) f.encodeWord) ∧
    ReducesPair (d.compare T (1 : Matrix W W ℂ) (1 : Matrix W W ℂ)) ∧
    KeepsBoth (d.compare T f.encodeWord f.encodeWord)

theorem reduction_of_handoff (hT : K.IsTP) (h : ∀ i, f.SumHandoff n (K.op i))
    (hb : n ≤ f.budget) : BoundaryReduction d K :=
  ⟨hT, d.keep_control hT h hb, d.keep_target hT h hb, d.reduce_pair hT h hb, d.keep_both hT h hb⟩

variable (f)

theorem protectedSUM_channel [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget)
    {w : Waits I p} {A : Type} [DecidableEq A] (c : f.GuardClock (withTurns w) ↪ A)
    (F : Finset A) (a b : f.NativeStation (withTurns w)) (h : (hits c F).card ≤ 1) :
    BoundaryReduction (f.comparisonDecoder hp hk) (f.protectedSUM hp c F a b) :=
  reduction_of_handoff _ (f.protectedSUM_tp hp c F a b)
    (f.protectedSUM_handoff hp c F a b hk h) (h.trans hk)

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
