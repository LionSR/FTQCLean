/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Recovery.AccessFidelity

/-!
# A finite shared-dimension bound for two decoders

Two arbitrary decodings of the same encoded state, with overlapping
access of dimension `W`, have entanglement fidelities summing to at
most `1 + W/M`, where `M` is the logical dimension. For disjoint access
this gives the quantitative no-cloning bound. For arbitrary access it
is a finite-error form of the quantum Singleton argument.
-/

open Finset
open scoped ComplexConjugate

namespace Capacity.Access

noncomputable section

variable {T : Type} [Fintype T]

theorem energy_add (u v : T → ℂ) :
    vecNormSq (u + v) = vecNormSq u + vecNormSq v + 2 * (bracket u v).re := by
  simp only [vecNormSq_eq_sum_norm_sq,bracket,Pi.add_apply,Complex.re_sum,Complex.sq_norm,
    Complex.normSq_add,sum_add_distrib,← mul_sum]

theorem bracket_add (u v w : T → ℂ) :
    bracket u (v + w) = bracket u v + bracket u w := by
  simp only [bracket,Pi.add_apply,map_add,mul_add,sum_add_distrib]

/-- Estimate the sum of two scores against the same input. -/
private theorem two_scores {u v w : T → ℂ} {a b M W : ℝ}
    (hv : bracket u v = a) (hw : bracket u w = b)
    (ha : vecNormSq v ≤ M * a) (hb : vecNormSq w ≤ M * b)
    (hp : ‖bracket v w‖ ≤ W * ((a + b) / 2))
    (hM : 0 ≤ M) (hW : 0 ≤ W) :
    a + b ≤ (M + W) * vecNormSq u := by
  have hu := vecNormSq_nonneg u
  have hh : vecNormSq (v + w) ≤ (M + W) * (a + b) := by
    rw [energy_add]
    linarith only [ha,hb,(Complex.re_le_norm (bracket v w)).trans hp]
  have he := (cauchy u (v+w)).trans (mul_le_mul_of_nonneg_left hh hu)
  rw [bracket_add,hv,hw,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,sq_abs] at he
  rcases lt_or_ge 0 (a+b) with h|h
  · exact le_of_mul_le_mul_right (by linarith only [he]) h
  exact h.trans (mul_nonneg (add_nonneg hM hW) hu)

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K] [Nonempty K]
  {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- **Pairwise quantum Singleton inequality.** The common system
is exactly the set of sites lost in neither experiment. -/
theorem score_add_le {enc : KrausFamily K (∀ i, X i)} (he : enc.IsTP) (L R : Finset ι)
    {D : KrausFamily (Part X (fun i => i ∉ L)) K} (hd : D.IsTP)
    {E : KrausFamily (Part X (fun i => i ∉ R)) K} (hf : E.IsTP) :
    score enc L D + score enc R E ≤
      1 + Fintype.card (Part X (fun i => i ∉ L ∧ i ∉ R)) / (Fintype.card K : ℝ) := by
  let u := input enc
  let z := apply (Register.cut X L) D u
  let r := apply (Register.cut X R) E u
  have h := two_scores (response_score (Register.cut X L) (D := D) u)
    (response_score (Register.cut X R) (D := E) u)
    (pull_energy _ hd z) (pull_energy _ hf r)
    (overlap_pull (cutRegions X L R) hd hf z r) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  unfold u at h
  rw [input_energy he] at h
  rw [score_eq,score_eq,← add_div]
  refine (div_le_div_of_nonneg_right h (by positivity)).trans_eq ?_
  field_simp

end

end Capacity.Access
