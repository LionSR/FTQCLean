/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.Decoder.Circuit

/-!
# The staged decoder: consistency steps composed over `N` stages

Zhou et al., arXiv:2406.17653v2, SI Definition *decoding strategy* and the proof of SI Theorem 10,
decode a logical circuit in stages: stage `j` decodes the measurements up to the `j`-th logical
measurement, and the consistency step (`AFT.commit`) reconciles it with the values committed at
stage `j - 1`. The final bound is a union bound over the stages. Here this composition is proved
for `N` stages, in the total-variation form of `AFT.RecordModel.tvDist_noisyDist_le`.

The randomness of a shot (frame variables and faults) is an outcome `ω` of a finite space with
nonnegative weights `w`. For each shot, `b1 ω j` is the partial decoding of stage `j` and `o ω`
the true ideal logical outputs. The readout is a family `W` of reliable parities (`W i ᵥ* Λ = 0`),
which do not see frame images.

## Main results

* `AFT.sum_commit_bad_le`: **union bound over the stages**: the probability that the staged decoder
  aborts or ends away from the true outputs plus a frame image is at most the sum over the stages
  `j ≤ N` of the probabilities that stage `j` is wrong (up to a frame image) on its first `j`
  measurements.
* `AFT.tvDist_commit_le`: **the composed theorem**: the law of the committed reliable readout (with
  `none` the abort symbol) is within `∑_{j ≤ N} ε_j` of the ideal readout law in total variation,
  when stage `j` fails with probability at most `ε_j`; `AFT.tvDist_commit_le_uniform` with
  `ε_j = ε` gives `(N + 1) ε`. The laws are `fiberWeight X w`, and the coupling
  bound `TV(law X, law Y) ≤ Pr[X ≠ Y]` is `ComposableFT.tvDist_fiberWeight_le_of_agree`.

**Scope restriction (non-adaptive circuits):** the stages decode a fixed non-adaptive circuit. The
per-stage failure bounds `ε_j` are hypotheses here;
`FTQCLean/FT/AlgorithmicFT/Decoder/StageModels.lean` derives them from the record models of the
circuit truncated at each stage (`AFT.RecordModel.tvDist_commit_le_zhou`). See
`docs/paper-gaps/zhou24_aft_adaptivity.tex`.
-/

open Finset Matrix
open ComposableFT (tvDist)

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace AFT

/-! ### The union bound over the stages -/

section Stages

variable {Ω : Type*} [Fintype Ω] {N : ℕ} {G : Type*} [Fintype G]

open scoped Classical in
/-- **Union bound over the stages** (Zhou et al., arXiv:2406.17653v2, proof of SI Theorem 10,
non-adaptive form). The probability that the staged decoder aborts or ends away from the true
outputs plus a frame image is at most the sum over the stages `j ≤ N` of the probabilities that the
partial decoding of stage `j` is wrong, up to a frame image, on the first `j` measurements. -/
theorem sum_commit_bad_le (Λ : Matrix (Fin N) G F2) (b1 : Ω → ℕ → Fin N → F2)
    (o : Ω → Fin N → F2) {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) :
    ∑ ω with ¬ ∃ h, commit Λ (b1 ω) N = some (o ω + Λ *ᵥ h), w ω ≤
      ∑ j ∈ range (N + 1), ∑ ω with ¬ ∃ h, AgreeBelow j (b1 ω j) (o ω + Λ *ᵥ h), w ω := by
  set bad : ℕ → Ω → Prop := fun j ω => ¬ ∃ h, AgreeBelow j (b1 ω j) (o ω + Λ *ᵥ h)
  have hcover : ∀ ω, (¬ ∃ h, commit Λ (b1 ω) N = some (o ω + Λ *ᵥ h)) →
      1 ≤ ∑ j ∈ range (N + 1), (if bad j ω then (1 : ℝ) else 0) := by
    intro ω hω
    have : ∃ j ≤ N, bad j ω := by
      by_contra hno
      push Not at hno
      exact hω (commit_eq_some_of_forall Λ (b1 ω) (o ω) fun j hj => not_not.1 (hno j hj))
    obtain ⟨j, hj, hb⟩ := this
    calc (1 : ℝ) = if bad j ω then 1 else 0 := by simp [hb]
      _ ≤ ∑ j ∈ range (N + 1), (if bad j ω then (1 : ℝ) else 0) :=
        Finset.single_le_sum (f := fun j => if bad j ω then (1 : ℝ) else 0)
          (fun i _ => by split_ifs <;> norm_num) (Finset.mem_range.2 (by omega))
  calc ∑ ω with ¬ ∃ h, commit Λ (b1 ω) N = some (o ω + Λ *ᵥ h), w ω
      ≤ ∑ ω with ¬ ∃ h, commit Λ (b1 ω) N = some (o ω + Λ *ᵥ h),
          w ω * ∑ j ∈ range (N + 1), (if bad j ω then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun ω hω => ?_
        have := hcover ω (Finset.mem_filter.1 hω).2
        nlinarith [hw0 ω]
    _ ≤ ∑ ω, w ω * ∑ j ∈ range (N + 1), (if bad j ω then (1 : ℝ) else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ω _ _ =>
          mul_nonneg (hw0 ω) (Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num)
    _ = ∑ j ∈ range (N + 1), ∑ ω with bad j ω, w ω := by
        simp_rw [Finset.mul_sum, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ω _ => ?_
        split_ifs <;> simp

/-- The committed reliable readout of a shot: the reliable parities `W` of the committed outputs,
or `none` when the staged decoder aborts. -/
noncomputable def committedReadout {r : ℕ} (Λ : Matrix (Fin N) G F2) (W : Fin r → Fin N → F2)
    (b1 : ℕ → Fin N → F2) : Option (Fin r → F2) :=
  (commit Λ b1 N).map fun b i => W i ⬝ᵥ b

/-- The ideal reliable readout of a shot. -/
def idealReadout {r : ℕ} (W : Fin r → Fin N → F2) (o : Fin N → F2) : Option (Fin r → F2) :=
  some fun i => W i ⬝ᵥ o

/-- Reliable parities do not see frame images: a committed output `o + Λ h` gives the ideal
readout. -/
theorem committedReadout_eq_ideal {r : ℕ} {Λ : Matrix (Fin N) G F2} {W : Fin r → Fin N → F2}
    (hW : ∀ i, W i ᵥ* Λ = 0) {b1 : ℕ → Fin N → F2} {o : Fin N → F2} {h : G → F2}
    (hc : commit Λ b1 N = some (o + Λ *ᵥ h)) :
    committedReadout Λ W b1 = idealReadout W o := by
  rw [committedReadout, hc, Option.map_some, idealReadout]
  congr 1
  funext i
  rw [dotProduct_add, dotProduct_mulVec, hW i, zero_dotProduct, add_zero]

open scoped Classical in
/-- **The composed staged theorem** (Zhou et al., arXiv:2406.17653v2, SI Theorem 10, union bound
over the stages, non-adaptive form, total-variation conclusion with an abort symbol). If the
partial decoding of stage `j ≤ N` is wrong, up to a frame image, on its first `j` measurements
with probability at most `ε j`, then the law of the committed reliable readout (with `none` for an
abort) is within `∑_{j ≤ N} ε j` of the law of the ideal reliable readout. -/
theorem tvDist_commit_le {r : ℕ} (Λ : Matrix (Fin N) G F2) (W : Fin r → Fin N → F2)
    (hW : ∀ i, W i ᵥ* Λ = 0) (b1 : Ω → ℕ → Fin N → F2) (o : Ω → Fin N → F2) {w : Ω → ℝ}
    (hw0 : ∀ ω, 0 ≤ w ω) (ε : ℕ → ℝ)
    (hstage : ∀ j ≤ N, ∑ ω with ¬ ∃ h, AgreeBelow j (b1 ω j) (o ω + Λ *ᵥ h), w ω ≤ ε j) :
    tvDist (fiberWeight (fun ω => committedReadout Λ W (b1 ω)) w)
        (fiberWeight (fun ω => idealReadout W (o ω)) w) ≤
      ∑ j ∈ range (N + 1), ε j := by
  refine (ComposableFT.tvDist_fiberWeight_le_of_agree hw0 _ _).trans ?_
  refine le_trans ?_ ((sum_commit_bad_le Λ b1 o hw0).trans
    (Finset.sum_le_sum fun j hj => hstage j (by have := Finset.mem_range.1 hj; omega)))
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun ω hω => ?_) fun ω _ _ => hw0 ω
  rw [Finset.mem_filter] at hω ⊢
  refine ⟨Finset.mem_univ _, fun ⟨h, hc⟩ => hω.2 (committedReadout_eq_ideal hW hc)⟩

open scoped Classical in
/-- **The composed staged theorem, uniform stage bound**: with every stage failing with
probability at most `ε` (for instance `ε = |faults| / (4 e c r) · (p/p₀)^{⌈d/t⌉/2}` from
`AFT.RecordModel.tvDist_le_zhou`), the committed reliable readout is within `(N + 1) ε` of the
ideal readout in total variation. -/
theorem tvDist_commit_le_uniform {r : ℕ} (Λ : Matrix (Fin N) G F2) (W : Fin r → Fin N → F2)
    (hW : ∀ i, W i ᵥ* Λ = 0) (b1 : Ω → ℕ → Fin N → F2) (o : Ω → Fin N → F2) {w : Ω → ℝ}
    (hw0 : ∀ ω, 0 ≤ w ω) (ε : ℝ)
    (hstage : ∀ j ≤ N, ∑ ω with ¬ ∃ h, AgreeBelow j (b1 ω j) (o ω + Λ *ᵥ h), w ω ≤ ε) :
    tvDist (fiberWeight (fun ω => committedReadout Λ W (b1 ω)) w)
        (fiberWeight (fun ω => idealReadout W (o ω)) w) ≤ (N + 1) * ε := by
  have h := tvDist_commit_le Λ W hW b1 o hw0 (fun _ => ε) hstage
  rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h

end Stages

end AFT
