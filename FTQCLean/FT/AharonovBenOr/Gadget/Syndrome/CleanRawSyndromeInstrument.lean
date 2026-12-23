/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Clean uniform SUM extraction with complete raw reports

A clean target amplitude is evaluated at the inverse SUM coordinate. For a uniform
kernel target, each fixed raw word therefore multiplies data amplitudes by a
constant on one syndrome fiber and zero elsewhere. Repeating extraction without
modifying the data yields one *common* syndrome on every nonzero branch, even for
data entangled with another register. No independence of input errors is assumed.
-/

namespace FTQCLean.AharonovBenOr.CleanRawSyndromeInstrument

open scoped BigOperators Matrix ComplexOrder

variable {W S B R : Type*} [AddCommGroup W] [AddCommGroup S]
variable (check : W →+ S)

/-- Pointwise action of the clean controlled addition on a data wavefunction
with a product target. The input target label is raw minus data. -/
def sumAmplitude (target : W → ℂ) (ψ : W × R → ℂ) (raw : W) (x : W × R) : ℂ :=
  target (raw - x.1) * ψ x

open Classical in
/-- Uniform target on the kernel of the classical check. -/
noncomputable def target (c : ℂ) (x : W) : ℂ :=
  if check x = 0 then c else 0

open Classical in
theorem target_sub (c : ℂ) (raw x : W) :
    target check c (raw - x) = if check raw = check x then c else 0 := by
  simp [target, map_sub, sub_eq_zero]

theorem sumAmplitude_ne_zero_common {c : ℂ} {ψ : W × R → ℂ}
    {raw : W} {x : W × R} (h : sumAmplitude (target check c) ψ raw x ≠ 0) :
    check raw = check x.1 := by
  by_contra hn
  apply h
  simp [sumAmplitude, target_sub, hn]

section Repeated

variable [Fintype B]

/-- Diagonal multiplier for a complete fixed tuple of private raw words. -/
noncomputable def rawMultiplier (c : ℂ) (raw : B → W) (x : W) : ℂ :=
  ∏ b : B, target check c (raw b - x)

open Classical in
theorem rawMultiplier_eq (c : ℂ) (raw : B → W) (x : W) :
    rawMultiplier check c raw x =
      if ∀ b, check (raw b) = check x then c ^ Fintype.card B else 0 := by
  classical
  by_cases h : ∀ b, check (raw b) = check x
  · simp [rawMultiplier, target_sub, h]
  · obtain ⟨b, hb⟩ := not_forall.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp [target_sub, hb])

/-- Incompatible reports vanish as an operator, including on entangled inputs. -/
theorem incompatible_multiplier (c : ℂ) (raw : B → W) {b b' : B}
    (h : check (raw b) ≠ check (raw b')) (x : W) :
    rawMultiplier check c raw x = 0 := by
  classical
  rw [rawMultiplier_eq]
  exact ite_eq_right (fun hs => h ((hs b).trans (hs b').symm))

theorem common_coset_of_ne_zero {c : ℂ} {raw : B → W} {x : W}
    (h : rawMultiplier check c raw x ≠ 0) (b : B) :
    raw b - x ∈ check.ker := by
  classical
  change check (raw b - x) = 0
  rw [map_sub, sub_eq_zero]
  by_contra hn
  apply h
  rw [rawMultiplier_eq]
  exact ite_eq_right (fun hs => hn (hs b))

/-- A lane decision based only on the syndrome has the same value in
every lane on the support of a fixed-word branch. -/
theorem common_private_decision {D : Type*} (decideReport : S → D)
    {c : ℂ} {raw : B → W} {x : W}
    (h : rawMultiplier check c raw x ≠ 0) (b : B) :
    decideReport (check (raw b)) = decideReport (check x) := by
  have hh : check (raw b - x) = 0 := common_coset_of_ne_zero check h b
  rw [map_sub, sub_eq_zero] at hh
  rw [hh]

/-- Unnormalized complete-report branch on a joint data-reference operator. -/
noncomputable def branch (c : ℂ) (raw : B → W)
    (ρ : Matrix (W × R) (W × R) ℂ) : Matrix (W × R) (W × R) ℂ :=
  fun i j => rawMultiplier check c raw i.1 * ρ i j * star (rawMultiplier check c raw j.1)

theorem incompatible_branch (c : ℂ) (raw : B → W) {b b' : B}
    (h : check (raw b) ≠ check (raw b')) (ρ : Matrix (W × R) (W × R) ℂ) :
    branch check c raw ρ = 0 := by
  ext i j
  simp [branch, incompatible_multiplier check c raw h]

theorem branch_support (c : ℂ) (raw : B → W) (ρ : Matrix (W × R) (W × R) ℂ)
    {i j : W × R} (b : B) (h : check (raw b) ≠ check i.1 ∨ check (raw b) ≠ check j.1) :
    branch check c raw ρ i j = 0 := by
  classical
  rcases h with hi | hj
  · have hh : ¬ ∀ a, check (raw a) = check i.1 := fun hs => hi (hs b)
    simp [branch, rawMultiplier_eq, hh]
  · have hh : ¬ ∀ a, check (raw a) = check j.1 := fun hs => hj (hs b)
    simp [branch, rawMultiplier_eq, hh]

variable [Fintype W]

omit [Fintype B] in
open Classical in
/-- The kernel cardinality gives the exact raw target normalization factor. -/
theorem target_norm_factor (c : ℂ) :
    (∑ r : W, target check c r * star (target check c r)) =
      (Fintype.card {r : W // check r = 0} : ℂ) * (c * star c) := by
  classical
  calc
    _ = ∑ r : W, if check r = 0 then c * star c else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases h : check r = 0 <;> simp [target, h]
    _ = ∑ _r ∈ Finset.univ.filter (fun r : W => check r = 0), c * star c :=
      (Finset.sum_filter _ _).symm
    _ = ∑ _r : {r : W // check r = 0}, c * star c := by
      simpa only [Finset.subtype_univ] using (Finset.sum_subtype_eq_sum_filter
        (s := Finset.univ) (p := fun r : W => check r = 0) (fun _ => c * star c)).symm
    _ = _ := by simp [nsmul_eq_mul]

/-- Translation of the raw label is a bijection for each data word. -/
theorem translated_norm (c : ℂ) (x : W)
    (h : ∑ r : W, target check c r * star (target check c r) = 1) :
    ∑ r : W, target check c (r - x) * star (target check c (r - x)) = 1 := by
  calc
    _ = ∑ r : W, target check c r * star (target check c r) :=
      Fintype.sum_equiv (Equiv.subRight x) _ _ (fun _ => rfl)
    _ = 1 := h

/-- Summing over all raw tuples gives unit total probability pointwise.
The n-fold factorization sums over the full report space, not over
a postselected set and not over an independent physical fault law. -/
theorem total_multiplier_norm [DecidableEq B] (c : ℂ) (x : W)
    (h : ∑ r : W, target check c r * star (target check c r) = 1) :
    ∑ raw : B → W, rawMultiplier check c raw x * star (rawMultiplier check c raw x) = 1 := by
  classical
  let f : W → ℂ := fun r => target check c (r - x)
  calc
    _ = ∑ raw : B → W, ∏ b : B, f (raw b) * star (f (raw b)) := by
      apply Finset.sum_congr rfl
      intro raw _
      change (∏ b : B, f (raw b)) * (starRingEnd ℂ) (∏ b : B, f (raw b)) = _
      rw [map_prod, Finset.prod_mul_distrib]
      rfl
    _ = ∏ _b : B, ∑ r : W, f r * star (f r) :=
      (Fintype.prod_sum (κ := fun _ : B => W) (fun _ r => f r * star (f r))).symm
    _ = 1 := by
      have hh : ∑ r : W, f r * star (f r) = 1 := translated_norm check c x h
      rw [hh]
      exact Finset.prod_const_one

omit [Fintype W] in
theorem branch_posSemidef [Finite W] {c : ℂ} {raw : B → W}
    {ρ : Matrix (W × R) (W × R) ℂ} (h : ρ.PosSemidef) [Finite R] :
    (branch check c raw ρ).PosSemidef := by
  classical
  let : Fintype W := Fintype.ofFinite W
  let : Fintype R := Fintype.ofFinite R
  let D : Matrix (W × R) (W × R) ℂ := Matrix.diagonal
    (fun x => rawMultiplier check c raw x.1)
  have he : D * ρ * Dᴴ = branch check c raw ρ := by
    ext i j
    rw [show Dᴴ = Matrix.diagonal (fun x => star (rawMultiplier check c raw x.1)) by
      exact Matrix.diagonal_conjTranspose _]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rfl
  rw [← he]
  simpa only [Matrix.conjTranspose_conjTranspose] using h.conjTranspose_mul_mul_same Dᴴ

/-- Exact, non-postselected trace preservation for the complete instrument. -/
theorem sum_branch_trace [DecidableEq B] [Fintype R] (c : ℂ) (ρ : Matrix (W × R) (W × R) ℂ)
    (h : ∑ r : W, target check c r * star (target check c r) = 1) :
    ∑ raw : B → W, (branch check c raw ρ).trace = ρ.trace := by
  classical
  simp only [Matrix.trace, Matrix.diag, branch]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = (∑ raw : B → W, rawMultiplier check c raw i.1 *
        star (rawMultiplier check c raw i.1)) * ρ i i := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = ρ i i := by rw [total_multiplier_norm check c i.1 h, one_mul]

open Classical in
/-- Keeping no raw outcomes retains the full joint matrix block within a
syndrome, and removes only cross-syndrome coherences. -/
theorem sum_branch_entry [DecidableEq B] [Nonempty B] (c : ℂ) (ρ : Matrix (W × R) (W × R) ℂ)
    (h : ∑ r : W, target check c r * star (target check c r) = 1) (i j : W × R) :
    (∑ raw : B → W, branch check c raw ρ i j) =
      if check i.1 = check j.1 then ρ i j else 0 := by
  classical
  by_cases hs : check i.1 = check j.1
  · have hm (raw : B → W) :
        rawMultiplier check c raw j.1 = rawMultiplier check c raw i.1 := by
      simp only [rawMultiplier_eq, hs]
    calc
      _ = (∑ raw : B → W, rawMultiplier check c raw i.1 *
          star (rawMultiplier check c raw i.1)) * ρ i j := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro raw _
        rw [branch, hm raw]
        ring
      _ = _ := by rw [total_multiplier_norm check c i.1 h, one_mul, ite_eq_left hs]
  · rw [ite_eq_right hs]
    obtain ⟨b⟩ := ‹Nonempty B›
    apply Finset.sum_eq_zero
    intro raw _
    apply branch_support check c raw ρ b
    by_cases hr : check (raw b) = check i.1
    · exact Or.inr (fun hr' => hs (hr.symm.trans hr'))
    · exact Or.inl hr

end Repeated
end FTQCLean.AharonovBenOr.CleanRawSyndromeInstrument
