/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.RelativeCyclePeierls
import FTQCLean.FT.Counting.Peierls
import FTQCLean.Codes.Quantum.ToricDecoding

/-!
# The two-dimensional threshold on the toric decoding objects

Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §5.3, the case of perfect syndrome
measurement (`q = 0`, eq. (threshold_iso_2)), stated on the library's objects for one round of
perfect measurement: the toric code `toricCode L hL`, its vertex syndrome `boundary` and the
library's minimum-weight decoder `minCorrection` (`FTQCLean.Codes.Quantum.ToricDecoding`).

The edges of the `L × L` torus are the links of a graph on the sites (`edgeEnds`), in which the
syndrome of an error is the parity of its endpoints (`boundary_indicator`), every site meets at
most four edges (`degreeIn_edgeEnds_le_four`) and every closed set of edges with nonzero winding
has at least `L` edges (`card_le_of_winding`). The generic Peierls bound for minimum-cost
decoding (`LabelledCycles.sum_logical_le_of_minCost`) then gives

* `prob_minCorrection_failure_le`: for local stochastic `Z` errors of rate `0 < p ≤ 1/2` with
  `6 √(p (1 - p)) < 1` (so `p < 0.0286`), minimum-weight decoding leaves a logical error with
  probability at most `(4/3) L² (6 √(p (1 - p))) ^ L / (1 - 6 √(p (1 - p)))`, for every `L ≥ 2`.
* `prob_minWeight_failure_le`: the same for every decoder returning a correction of the same
  syndrome and minimum weight.

This removes the scope restriction of `Toric.Spacetime.prob_logicalFailure_le_planeTail`, which
states the bound on the spacetime model with one noisy readout round.

**Local fix (constants):** the non-backtracking count `4 · 3 ^ (ℓ - 1)` replaces DKLP's
connective constant `μ₂ ≈ 2.638`, giving `p < 0.0286` in place of `0.0373`. Documented in
`docs/paper-gaps/dklp_path_counting.tex`.
-/

open Finset LabelledCycles
open scoped symmDiff

namespace Toric

variable {L : ℕ}

/-- The two sites joined by an edge of the torus: a horizontal edge `(a, b)` joins `(a, b)` and
`(a - 1, b)`, a vertical one joins `(a, b)` and `(a, b + 1)`, as in `boundary`. -/
private def edgeEnds : Edge L → Site L × Site L
  | .inl (a, b) => ((a, b), ((finRotate L).symm a, b))
  | .inr (a, b) => ((a, b), (a, finRotate L b))

/-- The syndrome of one edge is the mark of its two ends. -/
private theorem boundary_single [NeZero L] (q : Edge L) :
    boundary (Pi.single q 1) = edgeMark edgeEnds q := by
  funext ⟨x, y⟩
  rcases q with ⟨a, b⟩ | ⟨a, b⟩ <;>
    simp [boundary, edgeEnds, EndpointPairing.mark, Pi.single_apply, Prod.ext_iff,
      eq_sub_iff_add_eq, sub_eq_iff_eq_add]

/-- **The syndrome is the endpoint parity.** -/
theorem boundary_indicator [NeZero L] (S : Finset (Edge L)) :
    boundary (F2.indicator S) = marks edgeEnds S := by
  have h : F2.indicator S = ∑ q ∈ S, Pi.single q 1 := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h, map_sum]
  simp only [boundary_single, marks]

private theorem rotate_ne (hL : 2 ≤ L) (i : Fin L) : finRotate L i ≠ i := by
  intro heq
  have := i.neZero
  have h := congrArg Fin.val heq
  rw [finRotate_apply] at h
  simp only [Fin.val_add] at h
  have h1 : ((1 : Fin L) : ℕ) = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  rw [h1] at h
  by_cases hi : i.val + 1 < L
  · rw [Nat.mod_eq_of_lt hi] at h
    omega
  · have hi' : i.val + 1 = L := by omega
    rw [hi', Nat.mod_self] at h
    omega

/-- Every edge has two distinct ends. -/
private theorem edgeEnds_ne (hL : 2 ≤ L) (q : Edge L) : (edgeEnds q).1 ≠ (edgeEnds q).2 := by
  rcases q with ⟨a, b⟩ | ⟨a, b⟩
  · intro h
    have h' : a = (finRotate L).symm a := congrArg Prod.fst h
    exact rotate_ne hL a (by rw [h', Equiv.apply_symm_apply, ← h'])
  · intro h
    have h' : b = finRotate L b := congrArg Prod.snd h
    exact rotate_ne hL b h'.symm

/-- The type of an edge: horizontal or vertical. -/
def edgeType : Edge L → Fin 2 := Sum.elim (fun _ => 0) fun _ => 1

/-- Every site meets at most four edges (DKLP §5.3: degree `2d = 4` of the square lattice). -/
theorem degreeIn_edgeEnds_le_four [NeZero L] (x : Site L) :
    degreeIn edgeEnds (univ : Finset (Edge L)) x ≤ 4 := by
  refine degreeIn_le_of_type edgeEnds univ edgeType ?_ ?_ x
  · rintro (⟨a, b⟩ | ⟨a, b⟩) (⟨a', b'⟩ | ⟨a', b'⟩) hty h <;>
      simp_all [edgeType, edgeEnds]
  · rintro (⟨a, b⟩ | ⟨a, b⟩) (⟨a', b'⟩ | ⟨a', b'⟩) hty h <;>
      simp_all [edgeType, edgeEnds, Prod.ext_iff, sub_left_inj, add_left_inj]

private theorem indicator_symmDiff (A B : Finset (Edge L)) :
    F2.indicator (A ∆ B) = F2.indicator A + F2.indicator B := by
  funext i
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [ha, hb, mem_symmDiff, F2.add_self]

private theorem indicator_union {A B : Finset (Edge L)} (h : Disjoint A B) :
    F2.indicator (A ∪ B) = F2.indicator A + F2.indicator B := by
  funext i
  by_cases ha : i ∈ A
  · have hb : i ∉ B := disjoint_left.mp h ha
    simp [ha, hb]
  · by_cases hb : i ∈ B <;> simp [ha, hb]

/-- A set of edges with no boundary vertices is relatively closed exactly when its syndrome
vanishes. -/
private theorem isRelClosed_iff [NeZero L] (S : Finset (Edge L)) :
    IsRelClosed edgeEnds (fun _ => False) S ↔ boundary (F2.indicator S) = 0 := by
  rw [boundary_indicator]
  constructor
  · intro h
    funext v
    exact h v id
  · intro h v _
    rw [h]
    rfl

/-- **Distance.** A closed set of edges with nonzero winding has at least `L` edges. -/
theorem card_le_of_winding (hL : 2 ≤ L) (cut : Site L) {S : Finset (Edge L)}
    (closed : boundary (F2.indicator S) = 0) (wind : winding cut (F2.indicator S) ≠ 0) :
    L ≤ S.card := by
  have : NeZero L := ⟨by omega⟩
  have hd : (toricCode L hL).ZDistGE L :=
    CSSCode.le_zDistance_iff.mp (by rw [zDistance_toricCode])
  by_contra hlt
  push Not at hlt
  have mem : F2.indicator S + 0 ∈ (toricCode L hL).C_Z := by
    apply hd
    · rw [add_zero]
      exact (mem_dual_xStabilizers_iff hL _).2 closed
    · rw [add_zero, F2.hammingNorm_indicator]
      exact hlt
  exact wind (by simpa using ((correction_iff hL cut _ 0).mp mem).2)

/-- **Two-dimensional threshold for any minimum-weight decoder** (DKLP §5.3, perfect syndrome
measurement). Let `dec` return, for each error set `F`, an edge set with the same syndrome and
the fewest edges. For local stochastic errors of rate `0 < p ≤ 1/2` and `6 √(p (1 - p)) < 1`,
the residual has nonzero winding (a logical error) with probability at most
`(4/3) L² (6 √(p (1 - p))) ^ L / (1 - 6 √(p (1 - p)))`. -/
theorem prob_minWeight_failure_le {w : Finset (Edge L) → ℝ} {p : ℝ}
    (noise : IsLocalStochastic w fun _ => p) (hL : 2 ≤ L) (cut : Site L) (hp : 0 < p)
    (hp2 : p ≤ 1 / 2) (hr : 6 * Real.sqrt (p * (1 - p)) < 1)
    (dec : Finset (Edge L) → Finset (Edge L))
    (hsyn : ∀ F, boundary (F2.indicator (dec F)) = boundary (F2.indicator F))
    (hmin : ∀ F G, boundary (F2.indicator G) = boundary (F2.indicator F) →
      (dec F).card ≤ G.card) :
    ∑ F with winding cut (F2.indicator (F ∆ dec F)) ≠ 0, w F ≤
      4 / 3 * L ^ 2 * (6 * Real.sqrt (p * (1 - p))) ^ L /
        (1 - 6 * Real.sqrt (p * (1 - p))) := by
  classical
  have : NeZero L := ⟨by omega⟩
  set s := Real.sqrt (p * (1 - p))
  set b := Real.sqrt ((1 - p) / p) with hbdef
  have hq : 1 ≤ (1 - p) / p := by rw [le_div_iff₀ hp]; linarith
  have hb : 1 ≤ b := Real.one_le_sqrt.mpr hq
  have odds : p * b ^ (2 * 1) = 1 - p := by
    rw [mul_one, Real.sq_sqrt (by linarith)]
    field_simp
  have h6 : ((3 : ℕ) : ℝ) * (2 * s) = 6 * s := by push_cast; ring
  have closedF (F G : Finset (Edge L)) :
      IsRelClosed edgeEnds (fun _ => False) (F ∆ G) ↔
        boundary (F2.indicator G) = boundary (F2.indicator F) := by
    rw [isRelClosed_iff, indicator_symmDiff, map_add, add_eq_zero_iff_eq_neg,
      show -boundary (F2.indicator G) = boundary (F2.indicator G) from
        funext fun _ => F2.neg_eq _, eq_comm]
  have bound := sum_logical_le_of_minCost edgeEnds (edgeEnds_ne hL) (fun _ => False) (D := 3)
    (by norm_num) degreeIn_edgeEnds_le_four (fun _ => 1) noise hb (u := 2 * s) (by positivity)
    (fun _ => momentFactor_le_of_odds hp.le le_rfl hb odds) (by rw [h6]; exact hr) dec
    (fun F => (closedF F (dec F)).mpr (hsyn F))
    (fun F G hG => by
      simp only [labelCost, sum_const, smul_eq_mul, mul_one]
      exact hmin F G ((closedF F G).mp hG))
    (fun S => winding cut (F2.indicator S))
    (fun A B hAB => by rw [indicator_union hAB, map_add]) (ℓ := L) (by omega)
    (fun S closed wind => card_le_of_winding hL cut ((isRelClosed_iff S).mp closed) wind)
  rw [h6] at bound
  refine bound.trans (le_of_eq ?_)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

open scoped Classical in
/-- **Two-dimensional threshold on the library's decoder** (DKLP §5.3, eq. (threshold_iso_2)
with the crude count). For local stochastic `Z` errors of rate `0 < p ≤ 1/2` with
`6 √(p (1 - p)) < 1`, minimum-weight decoding of one perfect syndrome (`minCorrection`) leaves a
logical error (`e + c ∉ C_Z`) with probability at most
`(4/3) L² (6 √(p (1 - p))) ^ L / (1 - 6 √(p (1 - p)))`, for every `L ≥ 2`. -/
theorem prob_minCorrection_failure_le {w : Finset (Edge L) → ℝ} {p : ℝ}
    (noise : IsLocalStochastic w fun _ => p) (hL : 2 ≤ L) (hp : 0 < p) (hp2 : p ≤ 1 / 2)
    (hr : 6 * Real.sqrt (p * (1 - p)) < 1) :
    ∑ F with F2.indicator F + minCorrection hL (boundary (F2.indicator F)) ∉
        (toricCode L hL).C_Z, w F ≤
      4 / 3 * L ^ 2 * (6 * Real.sqrt (p * (1 - p))) ^ L /
        (1 - 6 * Real.sqrt (p * (1 - p))) := by
  classical
  have : NeZero L := ⟨by omega⟩
  let cut : Site L := (0, 0)
  let dec (F : Finset (Edge L)) : Finset (Edge L) :=
    F2.support (minCorrection hL (boundary (F2.indicator F)))
  have syn (F : Finset (Edge L)) :
      boundary (minCorrection hL (boundary (F2.indicator F))) = boundary (F2.indicator F) := by
    rw [← checks_mulVec_eq_boundary hL, minCorrection]
    exact LinearCode.mulVec_minWeightDecoder ⟨F2.indicator F, checks_mulVec_eq_boundary hL _⟩
  have hsyn (F : Finset (Edge L)) :
      boundary (F2.indicator (dec F)) = boundary (F2.indicator F) := by
    simp only [dec, F2.indicator_support]
    exact syn F
  have hmin (F G : Finset (Edge L)) (hG : boundary (F2.indicator G) = boundary (F2.indicator F)) :
      (dec F).card ≤ G.card := by
    simp only [dec, F2.card_support]
    rw [← F2.hammingNorm_indicator G]
    exact LinearCode.hammingNorm_minWeightDecoder_le (by rw [checks_mulVec_eq_boundary, hG])
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun F hF => ?_)
    fun F _ _ => noise.nonneg F) (prob_minWeight_failure_le noise hL cut hp hp2 hr dec hsyn hmin)
  simp only [mem_filter, mem_univ, true_and] at hF ⊢
  rw [indicator_symmDiff]
  simp only [dec, F2.indicator_support]
  intro h0
  apply hF
  rw [correction_iff hL cut]
  refine ⟨(syn F).symm, ?_⟩
  rw [map_add, CharTwo.add_eq_zero] at h0
  exact h0

end Toric
