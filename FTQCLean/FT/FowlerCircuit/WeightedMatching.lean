/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.MatchingFailure
import FTQCLean.FT.Noise.LocalStochastic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Failure of weighted matching

A matching decoder can use that the lines of a matching graph have different error rates: it returns
a set of lines with the observed syndrome whose total *weight* is least, where unlikely lines have a
large weight. The usual weight of a line with error rate `q` is a multiple of `- log q`; if all
weights are equal, the decoder is the minimum-weight matching of Fowler (`1206.0800`, p. 2).

If the decoder fails, then the errors carry at least half of the weight of some simple path of lines
from the left to the right boundary. This file proves this fact, for a path that meets the boundary
only at its ends, and bounds the probability that such a path exists.

## Main definitions

* `Fowler.IsLeastWeightMatching ends vtx w dec`: decoders returning a set of lines of least weight.
* `Fowler.IsProperCrossing`: crossings that meet the left and the right boundary only at their ends.

## Main results

* `Fowler.exists_isLeastWeightMatching`: such decoders exist.
* `Fowler.IsMinWeightMatching.isLeastWeightMatching`: minimum-weight matching is the case of
  constant weights.
* `Fowler.IsLeastWeightMatching.exists_crossing`: a failure forces a proper crossing of which the
  errors carry at least half of the weight.
* `Fowler.prob_exists_halfWeight_le`: if the line `e` has error rate `q e` and weight `- log (y e)`,
  the probability that the errors carry half of the weight of some path of a family is at most the
  sum over the paths of the products of `y e + q e / y e`.
-/

open Finset

namespace Fowler

variable {W Line D : Type*}

/-- `dec` is a **least-weight matching decoder** for the weights `w`: on the syndrome of any set `E`
of lines it returns a set of lines with the same syndrome and with at most the weight of `E`. -/
def IsLeastWeightMatching [DecidableEq W] (ends : Line → W × W) (vtx : D → W) (w : Line → ℝ)
    (dec : (D → F2) → Finset Line) : Prop :=
  ∀ E : Finset Line, lineSyndrome ends vtx (dec (lineSyndrome ends vtx E)) =
      lineSyndrome ends vtx E ∧ ∑ e ∈ dec (lineSyndrome ends vtx E), w e ≤ ∑ e ∈ E, w e

/-- Least-weight matching decoders exist. -/
theorem exists_isLeastWeightMatching [DecidableEq W] [Finite Line] (ends : Line → W × W)
    (vtx : D → W) (w : Line → ℝ) :
    ∃ dec : (D → F2) → Finset Line, IsLeastWeightMatching ends vtx w dec := by
  classical
  have := Fintype.ofFinite Line
  have key : ∀ σ : D → F2, ∃ M : Finset Line, ∀ E, lineSyndrome ends vtx E = σ →
      lineSyndrome ends vtx M = σ ∧ ∑ e ∈ M, w e ≤ ∑ e ∈ E, w e := by
    intro σ
    by_cases h : ∃ E, lineSyndrome ends vtx E = σ
    · obtain ⟨E₀, h₀⟩ := h
      obtain ⟨M, hM, hmin⟩ := exists_min_image
        (univ.filter fun E : Finset Line => lineSyndrome ends vtx E = σ) (fun E => ∑ e ∈ E, w e)
        ⟨E₀, mem_filter.2 ⟨mem_univ _, h₀⟩⟩
      exact ⟨M, fun E hE => ⟨(mem_filter.1 hM).2, hmin E (mem_filter.2 ⟨mem_univ _, hE⟩)⟩⟩
    · exact ⟨∅, fun E hE => absurd ⟨E, hE⟩ h⟩
  choose dec hdec using key
  exact ⟨dec, fun E => hdec _ E rfl⟩

/-- Minimum-weight matching is least-weight matching for constant weights. -/
theorem IsMinWeightMatching.isLeastWeightMatching [DecidableEq W] {ends : Line → W × W}
    {vtx : D → W} {dec : (D → F2) → Finset Line} (h : IsMinWeightMatching ends vtx dec) {c : ℝ}
    (hc : 0 ≤ c) : IsLeastWeightMatching ends vtx (fun _ => c) dec := by
  intro E
  refine ⟨(h E).1, ?_⟩
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (h E).2) hc

/-! ### Proper crossings -/

/-- A crossing that meets the left boundary only at its first and the right boundary only at its
last vertex. -/
structure IsProperCrossing (ends : Line → W × W) (left right : W → Prop) {m : ℕ}
    (v : Fin (m + 1) → W) (e : Fin m → Line) : Prop
    extends IsCrossing ends left right v e where
  /-- Only the first vertex is on the left boundary. -/
  eq_zero_of_left : ∀ j, left (v j) → j = 0
  /-- Only the last vertex is on the right boundary. -/
  eq_last_of_right : ∀ j, right (v j) → j = Fin.last m

/-- A set of lines that contains a crossing contains a proper crossing: the shortest one. -/
theorem exists_isProperCrossing {ends : Line → W × W} {left right : W → Prop} {E : Finset Line}
    (h : ∃ (m : ℕ) (v : Fin (m + 1) → W) (e : Fin m → Line),
      IsCrossing ends left right v e ∧ ∀ i, e i ∈ E) :
    ∃ (m : ℕ) (v : Fin (m + 1) → W) (e : Fin m → Line),
      IsProperCrossing ends left right v e ∧ ∀ i, e i ∈ E := by
  classical
  obtain ⟨v, e, hc, he⟩ := Nat.find_spec h
  have hmin := fun k hk => Nat.find_min h (m := k) hk
  generalize Nat.find h = m at v e hc he hmin
  refine ⟨m, v, e, ⟨hc, fun j hj => ?_, fun j hj => ?_⟩, he⟩
  · by_contra h0
    have hj0 : 0 < j.val := Nat.pos_of_ne_zero fun h1 => h0 (Fin.ext h1)
    have hjm := j.isLt
    refine hmin (m - j.val) (by omega) ⟨fun i => v ⟨j.val + i.val, by omega⟩,
      fun i => e ⟨j.val + i.val, by omega⟩, ⟨?_, ?_, ?_, ?_⟩, fun i => he _⟩
    · simpa using hj
    · have h2 : (⟨j.val + (Fin.last (m - j.val)).val, by simp; omega⟩ : Fin (m + 1)) =
          Fin.last m := Fin.ext (by simp; omega)
      rw [h2]
      exact hc.right_last
    · intro i i' hi
      have h2 := congrArg Fin.val (hc.injective hi)
      exact Fin.ext (by simpa using h2)
    · intro i
      exact hc.step ⟨j.val + i.val, by omega⟩
  · by_contra h0
    have hjm : j.val < m := by
      have h1 : j.val ≠ m := fun h2 => h0 (Fin.ext h2)
      have := j.isLt
      omega
    refine hmin j.val hjm ⟨fun i => v ⟨i.val, by omega⟩, fun i => e ⟨i.val, by omega⟩,
      ⟨hc.left_first, hj, ?_, ?_⟩, fun i => he _⟩
    · intro i i' hi
      have h2 := congrArg Fin.val (hc.injective hi)
      exact Fin.ext h2
    · intro i
      exact hc.step ⟨i.val, by omega⟩

/-- **A failure of least-weight matching forces a proper crossing of which the errors carry at least
half of the weight.** The errors sit on the lines `E`, and the correction has a different left
parity. -/
theorem IsLeastWeightMatching.exists_crossing [Fintype W] [DecidableEq W] [DecidableEq Line]
    {ends : Line → W × W} {vtx : D → W} {left right : W → Prop} [DecidablePred left]
    {w : Line → ℝ} (hw : ∀ e, 0 ≤ w e) {dec : (D → F2) → Finset Line}
    (hdec : IsLeastWeightMatching ends vtx w dec)
    (hcov : ∀ v, left v ∨ right v ∨ ∃ d, vtx d = v) (hl : ∀ d, ¬ left (vtx d))
    (hr : ∀ d, ¬ right (vtx d)) (E : Finset Line)
    (hfail : leftParity ends left (dec (lineSyndrome ends vtx E)) ≠ leftParity ends left E) :
    ∃ (m : ℕ) (v : Fin (m + 1) → W) (e : Fin m → Line),
      IsProperCrossing ends left right v e ∧
        ∑ l ∈ univ.image e \ E, w l ≤ ∑ l ∈ univ.image e ∩ E, w l := by
  obtain ⟨hs, hc⟩ := hdec E
  set M := dec (lineSyndrome ends vtx E)
  obtain ⟨m, v, e, hcr, hsub⟩ := exists_isProperCrossing
    (exists_isCrossing_of_leftParity_ne_zero (left := left)
      (right := right) hcov (E := symmDiff M E) (ends := ends) (vtx := vtx)
      (by rw [lineSyndrome_symmDiff, hs]; funext d; exact CharTwo.add_self_eq_zero _)
      (by
        rw [leftParity_symmDiff]
        intro h
        exact hfail (CharTwo.add_eq_zero.1 h)))
  refine ⟨m, v, e, hcr, ?_⟩
  set P := univ.image e
  have hPsyn : lineSyndrome ends vtx P = 0 := by
    funext d
    change ∑ l ∈ univ.image e, lineInc ends l (vtx d) = 0
    rw [hcr.toIsCrossing.sum_lineInc,
      ite_eq_right fun h : v 0 = vtx d => hl d (h ▸ hcr.left_first),
      ite_eq_right fun h : v (Fin.last m) = vtx d => hr d (h ▸ hcr.right_last), add_zero]
  have hPsub : P ⊆ symmDiff M E := by
    intro l hl
    obtain ⟨i, -, rfl⟩ := mem_image.1 hl
    exact hsub i
  have hle : ∑ l ∈ M, w l ≤ ∑ l ∈ symmDiff M P, w l := by
    have h := (hdec (symmDiff M P)).2
    rwa [lineSyndrome_symmDiff, hPsyn, add_zero, hs] at h
  have h1 : ∑ l ∈ symmDiff M P, w l = ∑ l ∈ M \ P, w l + ∑ l ∈ P \ M, w l := by
    rw [symmDiff_def]
    exact sum_union disjoint_sdiff_sdiff
  have h2 : ∑ l ∈ M ∩ P, w l + ∑ l ∈ M \ P, w l = ∑ l ∈ M, w l := sum_inter_add_sum_sdiff M P w
  have h3 : ∑ l ∈ P \ E, w l ≤ ∑ l ∈ M ∩ P, w l := by
    refine sum_le_sum_of_subset_of_nonneg (fun l hl' => ?_) fun l _ _ => hw l
    obtain ⟨hlP, hlE⟩ := mem_sdiff.1 hl'
    rcases mem_symmDiff.1 (hPsub hlP) with ⟨h, -⟩ | ⟨h, -⟩
    · exact mem_inter.2 ⟨h, hlP⟩
    · exact absurd h hlE
  have h4 : ∑ l ∈ P \ M, w l ≤ ∑ l ∈ P ∩ E, w l := by
    refine sum_le_sum_of_subset_of_nonneg (fun l hl' => ?_) fun l _ _ => hw l
    obtain ⟨hlP, hlM⟩ := mem_sdiff.1 hl'
    rcases mem_symmDiff.1 (hPsub hlP) with ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h hlM
    · exact mem_inter.2 ⟨hlP, h⟩
  linarith

/-! ### The probability of a path with half of its weight on errors -/

/-- **The union bound over the paths and their sets of errors.** The lines of a path carry errors
with rates `q`, and the weight of the line `e` is `- log (y e)`. -/
theorem prob_exists_halfWeight_le [Fintype Line] [DecidableEq Line] {ν : Finset Line → ℝ}
    {q y : Line → ℝ} (hν : IsLocalStochastic ν q) (hy : ∀ e, 0 < y e)
    (𝓒 : Finset (Finset Line)) (A : Finset Line → Prop) [DecidablePred A]
    (hA : ∀ E, A E → ∃ P ∈ 𝓒,
      ∑ e ∈ P \ E, -Real.log (y e) ≤ ∑ e ∈ P ∩ E, -Real.log (y e)) :
    ∑ E with A E, ν E ≤ ∑ P ∈ 𝓒, ∏ e ∈ P, (q e / y e + y e) := by
  let F : Finset Line → Finset Line → ℝ := fun P S => (∏ e ∈ S, (y e)⁻¹) * ∏ e ∈ P \ S, y e
  have hF : ∀ P S, 0 ≤ F P S := fun P S =>
    mul_nonneg (prod_nonneg fun e _ => inv_nonneg.2 (hy e).le) (prod_nonneg fun e _ => (hy e).le)
  have hexp : ∀ S : Finset Line, ∏ e ∈ S, y e = Real.exp (-∑ e ∈ S, -Real.log (y e)) := by
    intro S
    rw [sum_neg_distrib, neg_neg, Real.exp_sum]
    exact prod_congr rfl fun e _ => (Real.exp_log (hy e)).symm
  have h1 : ∀ E, A E → 1 ≤ ∑ P ∈ 𝓒, ∑ S ∈ P.powerset, if S ⊆ E then F P S else 0 := by
    intro E hE
    obtain ⟨P, hP, hle⟩ := hA E hE
    have hnn : ∀ P S, 0 ≤ if S ⊆ E then F P S else 0 := fun P S => by
      split_ifs; exacts [hF P S, le_rfl]
    refine le_trans ?_ (single_le_sum (f := fun P => ∑ S ∈ P.powerset, if S ⊆ E then F P S else 0)
      (fun P _ => sum_nonneg fun S _ => hnn P S) hP)
    refine le_trans ?_ (single_le_sum (f := fun S => if S ⊆ E then F P S else 0)
      (fun S _ => hnn P S) (mem_powerset.2 (inter_subset_left : P ∩ E ⊆ P)))
    rw [ite_eq_left inter_subset_right]
    change 1 ≤ (∏ e ∈ P ∩ E, (y e)⁻¹) * ∏ e ∈ P \ (P ∩ E), y e
    rw [prod_inv_distrib, sdiff_inter_self_left, hexp, hexp, ← Real.exp_neg, ← Real.exp_add]
    exact Real.one_le_exp (by linarith)
  calc ∑ E with A E, ν E
      ≤ ∑ E, ν E * ∑ P ∈ 𝓒, ∑ S ∈ P.powerset, if S ⊆ E then F P S else 0 := by
        rw [sum_filter]
        refine sum_le_sum fun E _ => ?_
        split_ifs with hE
        · exact le_mul_of_one_le_right (hν.nonneg E) (h1 E hE)
        · exact mul_nonneg (hν.nonneg E) (sum_nonneg fun P _ => sum_nonneg fun S _ => by
            split_ifs; exacts [hF P S, le_rfl])
    _ = ∑ P ∈ 𝓒, ∑ S ∈ P.powerset, F P S * ∑ E with S ⊆ E, ν E := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun P _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun S _ => ?_
        rw [sum_filter]
        refine sum_congr rfl fun E _ => ?_
        split_ifs
        · exact mul_comm _ _
        · simp
    _ ≤ ∑ P ∈ 𝓒, ∑ S ∈ P.powerset, F P S * ∏ e ∈ S, q e :=
        sum_le_sum fun P _ => sum_le_sum fun S _ =>
          mul_le_mul_of_nonneg_left (hν.sum_superset_le S) (hF P S)
    _ = _ := by
        refine sum_congr rfl fun P _ => ?_
        rw [prod_add]
        refine sum_congr rfl fun S _ => ?_
        change (∏ e ∈ S, (y e)⁻¹) * (∏ e ∈ P \ S, y e) * ∏ e ∈ S, q e = _
        simp only [div_eq_mul_inv, prod_mul_distrib]
        ring

end Fowler
