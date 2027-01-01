/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.Adaptive.Segments

/-!
# Feed-forward surface-code circuits of transversal `CNOT`, fold `H` and fold `S` layers

Zhou et al., arXiv:2406.17653v2, SI Theorem 10 with feed-forward (unit 16), and SI Theorem 11 for
the surface code. A **surface-code program** is a sequence of segments; each segment is a
joint-frame circuit of transversal `CNOT`, fold `H` and fold `S` layers on `B` fresh blocks of
`surfaceCode m` (`AFT.FoldCode.circuit` on `AFT.surfaceFoldCode m`), prepared in `|0⟩` or `|+⟩`
and measured transversally in the `Z` or `X` basis at the end of the segment. The layers and the
bases of the segment run at step `k` are arbitrary functions of the logical outputs decoded in the
earlier segments. So the blocks of a segment are measured at an intermediate time of the whole
computation, fresh blocks are prepared after the measurement, and later layers depend on the
decoded logical outcomes.

## Main definitions

* `AFT.SurfaceProgram`: the program, `AFT.SurfaceProgram.seg` the segment of a step and history.
* `AFT.SurfaceProgram.Decoding`: per branch, a Born-rule outcome law, a decoder and a fault
  distribution of the segment.
* `AFT.SurfaceProgram.noisyKernel`, `AFT.SurfaceProgram.idealKernel`: the law of the decoded and
  of the ideal outputs of the segment of a branch, from the Born rule.
* `AFT.SurfaceProgram.segModel`: the record model (stage model) of the segment of a branch.

## Main results

* `AFT.FOp.StabLaw.sum_bornDecodedDist`, `AFT.FOp.sum_bornIdealDist`: these laws are probability
  distributions.
* `AFT.FoldCode.card_mech_circuit`: the number of fault mechanisms of a circuit of `T` layers on
  `B` blocks is `(T + 2) · 2B · n + (T + 1) · 2B · r`.
* `AFT.SurfaceProgram.tvDist_seg_le`: **the branch-wise bound, uniformly over the branches**,
  derived from `AFT.FoldCode.surface_tvDist_born_le`.
* `AFT.SurfaceProgram.tvDist_le`: **SI Theorems 10 and 11 for surface-code feed-forward
  circuits**: the joint law of the decoded logical outputs of the first `N` segments is within
  `∑_{k < N} ((T_k + 2)·2B·n + (T_k + 1)·2B·r) / (72 e) · (p/p₀)^{(m+1)/2}` of the ideal joint law,
  with no branch-wise hypothesis.
* `AFT.SurfaceProgram.sum_seqLaw_noisy_snoc`: the prefix lemma for the decoded outputs.

**Scope restriction (segments measured completely):** every block of a segment is measured at the
end of that segment and the next segment starts on fresh blocks; no block is carried unmeasured
from one segment to the next, so no quantum state passes between segments, and magic-state inputs
are not modelled. The law of the outputs of the program is the composition of the Born-rule laws
of the segments (the segments act on disjoint fresh registers, with the noise of a segment
independent of the earlier noise given the history); it is not derived from one stabilizer
simulation of the whole program. Within a segment the noise model is that of
`FT/AlgorithmicFT/Fold/Joint.lean`. Documented in `docs/paper-gaps/zhou24_aft_adaptivity.tex`.
-/

open Matrix Finset
open ComposableFT (tvDist)

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace AFT

namespace FOp

variable {ι Mech : Type*} [Fintype ι] [DecidableEq ι] [Fintype Mech] [DecidableEq Mech]

/-- The ideal Born-rule output law of a circuit with an outcome law is nonnegative.
(2406.17653 SI §B) -/
theorem bornIdealDist_nonneg {C : List (FOp ι Mech)} {S : Subgroup (Pauli ι)} (L : StabLaw C S)
    {Out : Type*} [Fintype Out] [DecidableEq Out] (out : Matrix Out (Fin (nMeas C)) F2)
    (o : Out → F2) : 0 ≤ bornIdealDist C S out o := by
  unfold bornIdealDist
  refine Finset.sum_nonneg fun v _ => mul_nonneg ?_ (by split_ifs <;> norm_num)
  rw [L.law]
  exact frameLaw_nonneg _ _

/-- **The ideal Born-rule output law is a probability distribution.** (2406.17653 SI §B) -/
theorem sum_bornIdealDist {C : List (FOp ι Mech)} {S : Subgroup (Pauli ι)} (L : StabLaw C S)
    {Out : Type*} [Fintype Out] [DecidableEq Out] (out : Matrix Out (Fin (nMeas C)) F2) :
    ∑ o, bornIdealDist C S out o = 1 := by
  unfold bornIdealDist
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_one]
  simp_rw [L.law]
  exact sum_frameLaw _

namespace StabLaw

variable {C : List (FOp ι Mech)} {S : Subgroup (Pauli ι)} (L : StabLaw C S)

/-- The decoded Born-rule output law is nonnegative for a nonnegative fault distribution.
(2406.17653 SI §B) -/
theorem bornDecodedDist_nonneg {Det Out : Type*} [Fintype Det] [Fintype Out] [DecidableEq Out]
    (M : RecordModel (Fin (nMeas C)) (Fin L.k) Det Out Mech) {w : Finset Mech → ℝ}
    (hw : ∀ Φ, 0 ≤ w Φ) (dec : (Det → F2) → Mech → F2) (o : Out → F2) :
    0 ≤ L.bornDecodedDist M w dec o := by
  unfold bornDecodedDist
  refine Finset.sum_nonneg fun Φ _ => mul_nonneg (hw Φ)
    (Finset.sum_nonneg fun v _ => mul_nonneg ?_ (by split_ifs <;> norm_num))
  rw [L.law]
  exact frameLaw_nonneg _ _

/-- **The decoded Born-rule output law is a probability distribution** for a fault
distribution of total weight one. (2406.17653 SI §B) -/
theorem sum_bornDecodedDist {Det Out : Type*} [Fintype Det] [Fintype Out] [DecidableEq Out]
    (M : RecordModel (Fin (nMeas C)) (Fin L.k) Det Out Mech) {w : Finset Mech → ℝ}
    (hw : ∑ Φ, w Φ = 1) (dec : (Det → F2) → Mech → F2) :
    ∑ o, L.bornDecodedDist M w dec o = 1 := by
  unfold bornDecodedDist
  rw [Finset.sum_comm]
  have h : ∀ Φ : Finset Mech, ∑ o : Out → F2, ∑ v, probR (F2.indicator Φ) C S v *
      (if M.decodedOut dec v = o then (1 : ℝ) else 0) = 1 := by
    intro Φ
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_one]
    simp_rw [L.law]
    exact sum_frameLaw _
  simp_rw [← Finset.mul_sum, h, mul_one]
  exact hw

end StabLaw

end FOp

namespace FoldCode

variable {B : ℕ} {ι κ Lg : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype Lg] [DecidableEq Lg]

/-- The number of fault mechanisms of a joint-frame circuit of `T` layers on `B` blocks of a code
with `n` qubits and `r` checks per block: `(T + 2) · 2B · n` data faults and `(T + 1) · 2B · r`
readout faults (Zhou et al., arXiv:2406.17653v2, SI Theorem 10, the number of fault
locations). -/
def mechCount (B n r T : ℕ) : ℕ := (T + 2) * (B * 2 * n) + (T + 1) * (B * 2 * r)

/-- **The number of fault mechanisms of a circuit of concrete layers** (Zhou et al.,
arXiv:2406.17653v2, SI Theorem 10). -/
theorem card_mech_circuit (Q : FoldCode ι κ Lg) (ls : List (JLayer B)) (pb xb : Fin B → Bool) :
    Fintype.card (Q.circuit ls pb xb).Mech =
      mechCount B (Fintype.card ι) (Fintype.card κ) ls.length := by
  rw [Fintype.card_eq_nat_card]
  change Nat.card ((Fin (ls.length + 2) × (Fin B × Bool) × ι) ⊕
    (Fin (ls.length + 1) × (Fin B × Bool) × κ)) = _
  rw [Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod,
    Nat.card_prod]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_bool, mechCount]

/-- `mechCount` is monotone in the number of layers. (2406.17653 SI Thm 10) -/
theorem mechCount_mono (B n r : ℕ) {T T' : ℕ} (h : T ≤ T') :
    mechCount B n r T ≤ mechCount B n r T' :=
  Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))

end FoldCode

/-- The logical outputs of one segment on `B` blocks of the surface code: one bit for each virtual
block (`(b, false)` the `Z̄` readout, `(b, true)` the `X̄` readout of block `b`). -/
abbrev SegOut (B : ℕ) := (Fin B × Bool) × Unit → F2

/-- **A surface-code program with feed-forward** (Zhou et al., arXiv:2406.17653v2, SI Theorem 10
with feed-forward): at step `k`, with the decoded logical outputs `h` of the steps before, a
segment of the layers `layers k h` (transversal `CNOT`, fold `H`, fold `S`) on `B` fresh blocks of
`surfaceCode m`, prepared in `|+⟩` on `plusBlk k h` (in `|0⟩` on the others) and measured in the
`X` basis on `xMeasBlk k h` (in the `Z` basis on the others). -/
structure SurfaceProgram (m B : ℕ) where
  /-- The layers of the segment run at step `k` after the outputs `h`. -/
  layers : ∀ k : ℕ, (Fin k → SegOut B) → List (JLayer B)
  /-- The blocks prepared in `|+⟩`. -/
  plusBlk : ∀ k : ℕ, (Fin k → SegOut B) → Fin B → Bool
  /-- The blocks measured in the `X` basis. -/
  xMeasBlk : ∀ k : ℕ, (Fin k → SegOut B) → Fin B → Bool

namespace SurfaceProgram

variable {m B : ℕ} (P : SurfaceProgram m B)

/-- The segment of step `k` after the outputs `h`, as a joint-frame circuit. (2406.17653,
transversal realization) -/
noncomputable abbrev seg (k : ℕ) (h : Fin k → SegOut B) :
    JointCircuit B (SurfaceQubit m) (Fin (surfaceNumZ m)) Unit :=
  (surfaceFoldCode m).circuit (P.layers k h) (P.plusBlk k h) (P.xMeasBlk k h)

/-- **The decoding data of a program** (Zhou et al., arXiv:2406.17653v2, SI Definition *decoding
strategy*): for every step and history, a Born-rule outcome law of the segment (one exists,
`AFT.JointCircuit.nonempty_stabLaw`), a decoder of its record model and the distribution of its
fault sets. -/
structure Decoding where
  /-- The Born-rule outcome law of the segment. -/
  law : ∀ k h, FOp.StabLaw (LOp.circ (P.seg k h).ops) (LOp.zeroStab (Fin B × SurfaceQubit m))
  /-- The decoder of the segment. -/
  dec : ∀ k h, Decoder ((law k h).recordModel (P.seg k h).detP
    (FoldCode.surface_detOK m (P.layers k h) (P.plusBlk k h) (P.xMeasBlk k h))
    (P.seg k h).outP).problem
  /-- The distribution of the fault sets of the segment. -/
  w : ∀ k h, Finset (P.seg k h).Mech → ℝ

variable {P}

/-- **The record model of the segment of a branch** (the stage model of step `k`; Zhou et al.,
arXiv:2406.17653v2, SI Definition *decoding strategy*). -/
noncomputable abbrev segModel (D : P.Decoding) (k : ℕ) (h : Fin k → SegOut B) :=
  (D.law k h).recordModel (P.seg k h).detP
    (FoldCode.surface_detOK m (P.layers k h) (P.plusBlk k h) (P.xMeasBlk k h)) (P.seg k h).outP

/-- **The law of the decoded outputs of a segment** given the history (Born rule, decoder and
fault distribution of the branch). (2406.17653 SI Thm 10) -/
noncomputable def noisyKernel (D : P.Decoding) (k : ℕ) (h : Fin k → SegOut B) : SegOut B → ℝ :=
  (D.law k h).bornDecodedDist (segModel D k h) (D.w k h) (D.dec k h).decode

variable (P) in
/-- **The law of the ideal outputs of a segment** given the history (Born rule of the fault-free
segment). (2406.17653 SI Thm 10) -/
noncomputable def idealKernel (k : ℕ) (h : Fin k → SegOut B) : SegOut B → ℝ :=
  FOp.bornIdealDist (LOp.circ (P.seg k h).ops) (LOp.zeroStab (Fin B × SurfaceQubit m))
    (P.seg k h).outP

/-- The ideal kernel is nonnegative. (2406.17653 SI §B) -/
theorem idealKernel_nonneg (k : ℕ) (h : Fin k → SegOut B) (o : SegOut B) :
    0 ≤ P.idealKernel k h o :=
  FOp.bornIdealDist_nonneg (JointCircuit.nonempty_stabLaw (P.seg k h)).some _ o

/-- The ideal kernel is a probability distribution. (2406.17653 SI §B) -/
theorem sum_idealKernel (k : ℕ) (h : Fin k → SegOut B) : ∑ o, P.idealKernel k h o = 1 :=
  FOp.sum_bornIdealDist (JointCircuit.nonempty_stabLaw (P.seg k h)).some _

/-- The decoded kernel is nonnegative for a nonnegative fault distribution.
(2406.17653 SI §B) -/
theorem noisyKernel_nonneg (D : P.Decoding) {k : ℕ} {h : Fin k → SegOut B}
    (hw : ∀ Φ, 0 ≤ D.w k h Φ) (o : SegOut B) : 0 ≤ noisyKernel D k h o :=
  (D.law k h).bornDecodedDist_nonneg _ hw _ o

/-- The decoded kernel is a probability distribution for a fault distribution of weight one.
(2406.17653 SI §B) -/
theorem sum_noisyKernel (D : P.Decoding) {k : ℕ} {h : Fin k → SegOut B}
    (hw : ∑ Φ, D.w k h Φ = 1) : ∑ o, noisyKernel D k h o = 1 :=
  (D.law k h).sum_bornDecodedDist _ hw _

/-- The per-segment bound of SI Theorems 10 and 11 for a segment of at most `T` layers. -/
noncomputable def segBound (m B T : ℕ) (p : ℝ) : ℝ :=
  (FoldCode.mechCount B (Fintype.card (SurfaceQubit m)) (surfaceNumZ m) T : ℝ) /
      (72 * Real.exp 1) * (p / zhouThreshold 3 6) ^ (((m + 1 : ℕ) : ℝ) / 2)

/-- **The branch-wise bound, uniformly over the branches** (Zhou et al., arXiv:2406.17653v2, SI
Theorems 10 and 11): on every branch whose segment has at most `T` layers, with a minimum-weight
decoder and local stochastic noise of rate `0 ≤ p ≤ 3.8 · 10⁻⁸`, the decoded output law of the
segment is within `segBound m B T p` of its ideal law. The bound depends on the branch only
through `T`. -/
theorem tvDist_seg_le (D : P.Decoding) {k : ℕ} {h : Fin k → SegOut B}
    (hdec : (D.dec k h).IsMinWeight) {p : ℝ} (hw : IsLocalStochastic (D.w k h) fun _ => p)
    (hp0 : 0 ≤ p) (hp : p ≤ 38 / 10 ^ 9) {T : ℕ} (hT : (P.layers k h).length ≤ T) :
    tvDist (noisyKernel D k h) (P.idealKernel k h) ≤ segBound m B T p := by
  have h1 := FoldCode.surface_tvDist_born_le m (P.layers k h) (P.plusBlk k h) (P.xMeasBlk k h)
    (D.law k h) hdec hw hp0 hp
  refine h1.trans ?_
  rw [FoldCode.card_mech_circuit]
  unfold segBound
  have hX : 0 ≤ (p / zhouThreshold 3 6) ^ (((m + 1 : ℕ) : ℝ) / 2) :=
    Real.rpow_nonneg (div_nonneg hp0 (zhouThreshold_pos (by norm_num) (by norm_num)).le) _
  have hc : (FoldCode.mechCount B (Fintype.card (SurfaceQubit m)) (Fintype.card
      (Fin (surfaceNumZ m))) (P.layers k h).length : ℝ) ≤
      (FoldCode.mechCount B (Fintype.card (SurfaceQubit m)) (surfaceNumZ m) T : ℝ) := by
    rw [Fintype.card_fin]
    exact_mod_cast FoldCode.mechCount_mono _ _ _ hT
  gcongr

/-- **Zhou et al., arXiv:2406.17653v2, SI Theorems 10 and 11 for surface-code circuits with
feed-forward** (unit 16, segments measured completely). For a surface-code program whose segment
at step `k` has at most `T k` layers on every branch, decoded on every branch by a
minimum-weight decoder of its record model, under local stochastic noise of rate
`0 ≤ p ≤ 3.8 · 10⁻⁸` on every branch, the joint law of the decoded logical outputs of the first
`N` segments (each segment chosen by the decoded outputs before it) is within
`∑_{k < N} segBound m B (T k) p` of the joint law of the ideal outputs (each segment chosen by
the ideal outputs before it), in total variation; `segBound m B T p` is
`((T + 2) · 2B · n + (T + 1) · 2B · r) / (72 e) · (p/p₀)^{(m+1)/2}`, `p₀ = (1728 e)^{-2}`. No
branch-wise hypothesis remains: the bound on each branch is
`AFT.FoldCode.surface_tvDist_born_le`, and the branches are composed by
`AFT.tvDist_feedForward_le` (`AFT.tvDist_seqLaw_le`).

**Scope restriction (segments measured completely):** every block of a segment is measured at its
end and the next segment starts on fresh blocks; the joint law is the composition of the
Born-rule laws of the segments. See `docs/paper-gaps/zhou24_aft_adaptivity.tex`. -/
theorem tvDist_le (D : P.Decoding) (hdec : ∀ k h, (D.dec k h).IsMinWeight) {p : ℝ}
    (hw : ∀ k h, IsLocalStochastic (D.w k h) fun _ => p) (hp0 : 0 ≤ p) (hp : p ≤ 38 / 10 ^ 9)
    {T : ℕ → ℕ} (hT : ∀ k h, (P.layers k h).length ≤ T k) (N : ℕ) :
    tvDist (seqLaw (noisyKernel D) N) (seqLaw P.idealKernel N) ≤
      ∑ k ∈ range N, segBound m B (T k) p := by
  have h0 : ∀ k (h : Fin k → SegOut B) o, 0 ≤ noisyKernel D k h o :=
    fun k h o => noisyKernel_nonneg D (hw k h).nonneg o
  have h1 : ∀ k (h : Fin k → SegOut B), ∑ o, noisyKernel D k h o = 1 :=
    fun k h => sum_noisyKernel D (hw k h).sum_eq_one
  have h2 : ∀ k (h : Fin k → SegOut B), tvDist (noisyKernel D k h) (P.idealKernel k h) ≤
      segBound m B (T k) p :=
    fun k h => tvDist_seg_le D (hdec k h) (hw k h) hp0 hp (hT k h)
  exact tvDist_seqLaw_le h0 h1 P.idealKernel_nonneg P.sum_idealKernel h2 N

/-- **The prefix lemma for the decoded outputs** (Zhou et al., arXiv:2406.17653v2, SI Theorem 10
with feed-forward): the law of the decoded outputs of the first `N + 1` segments, summed over the
outputs of the last segment, is the law of the decoded outputs of the first `N` segments; the
decisions made after `N` segments do not change the law of what was committed before. -/
theorem sum_seqLaw_noisy_snoc (D : P.Decoding) {p : ℝ}
    (hw : ∀ k h, IsLocalStochastic (D.w k h) fun _ => p) (N : ℕ) (h : Fin N → SegOut B) :
    ∑ o, seqLaw (noisyKernel D) (N + 1) (Fin.snoc h o) = seqLaw (noisyKernel D) N h :=
  sum_seqLaw_snoc N (fun _ => sum_noisyKernel D (hw _ _).sum_eq_one) h

/-- The prefix lemma for the ideal outputs. (2406.17653 SI Thm 10, feed-forward) -/
theorem sum_seqLaw_ideal_snoc (N : ℕ) (h : Fin N → SegOut B) :
    ∑ o, seqLaw P.idealKernel (N + 1) (Fin.snoc h o) = seqLaw P.idealKernel N h :=
  sum_seqLaw_snoc N (fun _ => P.sum_idealKernel _ _) h

/-- **A non-adaptive sequence of surface-code segments** (Zhou et al., arXiv:2406.17653v2, SI
Theorems 10 and 11): with the segment of step `k` fixed in advance (the layers `ls k` with bases
`pb k`, `xb k`), the joint law of the decoded outputs of the first `N` segments is the product of
the laws of the segments and is within `∑_{k < N} segBound m B (ls k).length p` of the product of
the ideal laws. -/
theorem tvDist_const_le (ls : ℕ → List (JLayer B)) (pb xb : ℕ → Fin B → Bool)
    (D : (⟨fun k _ => ls k, fun k _ => pb k, fun k _ => xb k⟩ : SurfaceProgram m B).Decoding)
    (hdec : ∀ k h, (D.dec k h).IsMinWeight) {p : ℝ}
    (hw : ∀ k h, IsLocalStochastic (D.w k h) fun _ => p) (hp0 : 0 ≤ p) (hp : p ≤ 38 / 10 ^ 9)
    (N : ℕ) :
    tvDist (seqLaw (noisyKernel D) N)
        (seqLaw
          (⟨fun k _ => ls k, fun k _ => pb k, fun k _ => xb k⟩ : SurfaceProgram m B).idealKernel
          N) ≤
      ∑ k ∈ range N, segBound m B (ls k).length p :=
  tvDist_le D hdec hw hp0 hp (T := fun k => (ls k).length) (fun _ _ => le_rfl) N

end SurfaceProgram

end AFT
