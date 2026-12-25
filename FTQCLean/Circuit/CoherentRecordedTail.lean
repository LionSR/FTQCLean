/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Matrix.Mul
import QICLean.Algebra.PartialTrace

/-!
# Report-dependent tails on coherently expanded branches

The next operation can depend on the *fine* physical record. A vector
expansion within a single Kraus branch is coherent. Distinct Kraus
branches, in contrast, are summed as outer products, even when mapped
to the same reported outcome.
-/

open Matrix
open scoped Matrix

namespace FTQCLean.CoherentRecordedTail

variable {E A B J L S F : Type}

/-- Retain the report, and then apply the specified continuation column. -/
noncomputable def branch [Fintype A] (T : E → J → Matrix B A ℂ)
    (v : E → A → ℂ) (e : E) (j : J) : B → ℂ :=
  T e j *ᵥ v e

/-- Linear extension must be taken before forming a conditional density. -/
theorem branch_apply_expansion [Fintype A] [Fintype L]
    (T : E → J → Matrix B A ℂ) (v : E → A → ℂ)
    (c : E → L → ℂ) (w : E → L → A → ℂ) (e : E) (j : J)
    (h : ∀ a, v e a = ∑ l, c e l * w e l a) (b : B) :
    branch T v e j b = ∑ l, c e l * ((T e j *ᵥ w e l) b) := by
  simp only [branch, mulVec, dotProduct, h, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Support after a continuation can be proved on every coherent summand;
there is no requirement that the input be a mixture of those summands. -/
theorem branch_zero_off_support [Fintype A] [Fintype L]
    (T : E → J → Matrix B A ℂ) (v : E → A → ℂ)
    (c : E → L → ℂ) (w : E → L → A → ℂ) (e : E) (j : J)
    (h : ∀ a, v e a = ∑ l, c e l * w e l a) (keep : B → Prop)
    (hkeep : ∀ l b, ¬ keep b → (T e j *ᵥ w e l) b = 0)
    (b : B) (hb : ¬ keep b) : branch T v e j b = 0 := by
  rw [branch_apply_expansion T v c w e j h]
  simp [fun l => hkeep l b hb]

/-- Discarding the fine record and the scratch register is an incoherent
sum; summing the amplitudes over either would describe a different map. -/
noncomputable def output [Fintype E] [Fintype J] [Fintype S] [DecidableEq F]
    (report : E → J → F) (z : E → J → B × S → ℂ)
    (f : F) : Matrix B B ℂ :=
  fun x y => ∑ e, ∑ j, if report e j = f then
    ∑ s, z e j (x, s) * star (z e j (y, s))
  else 0

/-- A common logical/reference factor survives the continuation and the
coarse report. The phase and interference of different terms of a *single*
fine branch reside in its scratch amplitude. -/
theorem output_factor [Fintype E] [Fintype J] [Fintype S] [DecidableEq F]
    (report : E → J → F) (z : E → J → B × S → ℂ) (f : F)
    (u : B → ℂ) (g : E → J → S → ℂ)
    (h : ∀ e j x s, report e j = f → z e j (x, s) = u x * g e j s) :
    output report z f = fun x y =>
      (∑ e, ∑ j, if report e j = f then ∑ s, g e j s * star (g e j s) else 0) *
        (u x * star (u y)) := by
  ext x y
  simp only [output, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : report e j = f
  · simp only [ite_eq_left hj, Finset.sum_mul, h e j _ _ hj, star_mul]
    apply Finset.sum_congr rfl
    intro s _
    ring
  · simp [hj]

/-- If each coherent term factors with the same logical/reference vector,
the scratch amplitudes add with their original complex coefficients. -/
theorem branch_factor [Fintype A] [Fintype L]
    (T : E → J → Matrix (B × S) A ℂ) (v : E → A → ℂ)
    (c : E → L → ℂ) (w : E → L → A → ℂ) (e : E) (j : J)
    (h : ∀ a, v e a = ∑ l, c e l * w e l a) (u : B → ℂ) (g : L → S → ℂ)
    (hT : ∀ l b s, (T e j *ᵥ w e l) (b, s) = u b * g l s) (b : B) (s : S) :
    branch T v e j (b, s) = u b * ∑ l, c e l * g l s := by
  rw [branch_apply_expansion T v c w e j h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [hT]
  ring

/-- Exact reduced output given an on-sector column certificate for each
physical tail. No claim is made for omitted outcomes, and no completeness
or statistical independence is needed for this identity. -/
theorem output_of_expansion [Fintype A] [Fintype E] [Fintype J] [Fintype L]
    [Fintype S] [DecidableEq F]
    (T : E → J → Matrix (B × S) A ℂ) (v : E → A → ℂ)
    (c : E → L → ℂ) (w : E → L → A → ℂ)
    (h : ∀ e a, v e a = ∑ l, c e l * w e l a)
    (report : E → J → F) (f : F) (u : B → ℂ) (g : E → J → L → S → ℂ)
    (hT : ∀ e j l b s, report e j = f →
      (T e j *ᵥ w e l) (b, s) = u b * g e j l s) :
    output report (branch T v) f = fun x y =>
      (∑ e, ∑ j, if report e j = f then
        ∑ s, (∑ l, c e l * g e j l s) * star (∑ l, c e l * g e j l s) else 0) *
        (u x * star (u y)) := by
  refine output_factor report _ f u _ ?_
  intro e j x s hj
  exact branch_factor T v c w e j (h e) u (g e j) (fun l b t => hT e j l b t hj) x s


/-- Agreement only on the accepted fine records suffices. Neither branch
vectors nor continuation operators on a rejected record need to agree. -/
theorem output_congr [Fintype E] [Fintype J] [Fintype S] [DecidableEq F]
    (report : E → J → F) (z z' : E → J → B × S → ℂ) (f : F)
    (h : ∀ e j, report e j = f → z e j = z' e j) :
    output report z f = output report z' f := by
  ext x y
  simp only [output]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : report e j = f <;> simp [hj, h]

/-- Every reduced entry outside the certified sector vanishes. This
guard does not require the in-sector action to preserve logical coherence. -/
theorem output_zero_off_support [Fintype E] [Fintype J] [Fintype S] [DecidableEq F]
    (report : E → J → F) (z : E → J → B × S → ℂ) (f : F) (keep : B → Prop)
    (h : ∀ e j b s, report e j = f → ¬ keep b → z e j (b, s) = 0)
    (x y : B) (ho : ¬ keep x ∨ ¬ keep y) :
    output report z f x y = 0 := by
  simp only [output]
  apply Finset.sum_eq_zero
  intro e _
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : report e j = f
  · rcases ho with hx | hy
    · simp [hj, fun s => h e j x s hj hx]
    · simp [hj, fun s => h e j y s hj hy]
  · simp [hj]

/-- Couple the sector certificate to an arbitrary report-dependent tail.
The certified union of sites can depend on both actual fine indices. -/
theorem output_zero_of_expansion [Fintype A] [Fintype E] [Fintype J] [Fintype L]
    [Fintype S] [DecidableEq F]
    (T : E → J → Matrix (B × S) A ℂ) (v : E → A → ℂ)
    (c : E → L → ℂ) (w : E → L → A → ℂ)
    (h : ∀ e a, v e a = ∑ l, c e l * w e l a)
    (report : E → J → F) (f : F)
    (keep : E → J → B → Prop) (x y : B)
    (hT : ∀ e j l b s, report e j = f → ¬ keep e j b →
      (T e j *ᵥ w e l) (b, s) = 0)
    (ho : ∀ e j, report e j = f → ¬ keep e j x ∨ ¬ keep e j y) :
    output report (branch T v) f x y = 0 := by
  simp only [output]
  apply Finset.sum_eq_zero
  intro e _
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : report e j = f
  · have hz (b : B) (s : S) (hb : ¬ keep e j b) :
        branch T v e j (b, s) = 0 :=
      branch_zero_off_support T v c w e j (h e) (fun b => keep e j b.1)
        (fun l ⟨b, s⟩ hneg => hT e j l b s hj hneg) (b, s) hb
    rcases ho e j hj with hx | hy
    · simp [hj, fun s => hz x s hx]
    · simp [hj, fun s => hz y s hy]
  · simp [hj]


/-- The entrywise reduced output is the ordinary partial trace of the
selected, unnormalized Kraus sum. No renormalization is performed as
the computation moves from the prefix to the continuation. -/
theorem output_eq_partialTrace [Fintype A] [Fintype E] [Fintype J] [Fintype S]
    [DecidableEq F] (T : E → J → Matrix (B × S) A ℂ) (v : E → A → ℂ)
    (report : E → J → F) (f : F) :
    output report (branch T v) f =
      (∑ e, ∑ j, if report e j = f then
        T e j * vecMulVec (v e) (star (v e)) * (T e j)ᴴ else 0).partialTraceRight := by
  ext x y
  simp only [partialTraceRight_apply, Matrix.sum_apply, output]
  let q (e : E) (j : J) (s : S) : ℂ :=
    (if report e j = f then T e j * vecMulVec (v e) (star (v e)) * (T e j)ᴴ
      else 0) (x, s) (y, s)
  change _ = ∑ s, ∑ e, ∑ j, q e j s
  calc
    _ = ∑ e, ∑ j, ∑ s, q e j s := by
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : report e j = f
      · simp only [q, ite_eq_left hj, mul_vecMulVec, vecMulVec_mul, ← star_mulVec]
        rfl
      · simp [q, hj]
    _ = ∑ e, ∑ s, ∑ j, q e j s := by
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- On a factorizing accepted outcome the scalar is a real squared norm.
In particular the conditional result must not be asserted on a zero-weight
branch, even when some individual terms have nonzero amplitudes. -/
theorem output_factor_real [Fintype E] [Fintype J] [Fintype S] [DecidableEq F]
    (report : E → J → F) (z : E → J → B × S → ℂ) (f : F)
    (u : B → ℂ) (g : E → J → S → ℂ)
    (h : ∀ e j x s, report e j = f → z e j (x, s) = u x * g e j s) :
    ∃ r : ℝ, 0 ≤ r ∧ output report z f = (r : ℂ) • vecMulVec u (star u) := by
  let r : ℝ := ∑ e, ∑ j, if report e j = f then ∑ s, Complex.normSq (g e j s) else 0
  refine ⟨r, ?_, ?_⟩
  · apply Finset.sum_nonneg
    intro e _
    apply Finset.sum_nonneg
    intro j _
    split
    · exact Finset.sum_nonneg fun s _ => Complex.normSq_nonneg _
    · exact le_rfl
  · rw [output_factor report z f u g h]
    ext x y
    have hc (e : E) (j : J) :
        (if report e j = f then ∑ s, g e j s * star (g e j s) else 0) =
          ((if report e j = f then ∑ s, Complex.normSq (g e j s) else 0 : ℝ) : ℂ) := by
      by_cases hj : report e j = f
      · simp only [ite_eq_left hj, Complex.ofReal_sum]
        apply Finset.sum_congr rfl
        intro s _
        exact Complex.mul_conj _
      · simp [hj]
    simp only [hc, r, Complex.ofReal_sum, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
    rfl


/-- Select the actual raw record before applying a record-dependent
continuation. Entries on other fiber inputs vanish at the operator level. -/
noncomputable def maskInput [DecidableEq F] (raw : A → F) (f : F)
    (T : Matrix B A ℂ) : Matrix B A ℂ :=
  fun b a => if raw a = f then T b a else 0

/-- Operator masking is exactly projection of the input vector onto the
true record fiber, not a renormalized conditional input. -/
theorem maskInput_mulVec [DecidableEq F] [Fintype A] (raw : A → F) (f : F)
    (T : Matrix B A ℂ) (v : A → ℂ) :
    maskInput raw f T *ᵥ v = T *ᵥ fun a => if raw a = f then v a else 0 := by
  funext b
  simp only [mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : raw a = f <;> simp [maskInput, ha]

/-- Masking a fine report neither mixes its coherent terms nor projects
the reference. The selector may ignore any live reference coordinate. -/
theorem masked_branch_apply_expansion [Fintype A] [Fintype L] [DecidableEq F]
    (raw : A → F) (report : E → J → F)
    (T : E → J → Matrix B A ℂ) (v : E → A → ℂ)
    (c : E → L → ℂ) (w : E → L → A → ℂ) (e : E) (j : J)
    (h : ∀ a, v e a = ∑ l, c e l * w e l a) (b : B) :
    branch (fun e j => maskInput raw (report e j) (T e j)) v e j b =
      ∑ l, c e l * ((T e j *ᵥ fun a => if raw a = report e j then w e l a else 0) b) := by
  rw [branch_apply_expansion _ v c w e j h]
  simp only [maskInput_mulVec]

/-- Applying the same raw flag twice does not add another fault location
or another postselection weight. This purely algebraic identity also
requires no bound on a noise law. -/
@[simp] theorem maskInput_idem [DecidableEq F] (raw : A → F) (f : F)
    (T : Matrix B A ℂ) :
    maskInput raw f (maskInput raw f T) = maskInput raw f T := by
  ext b a
  by_cases ha : raw a = f <;> simp [maskInput, ha]


/-- Coarsening groups *densities*, not amplitudes. A relabeling may merge
multiple fine reports, but each physical pair of alternatives contributes
only once to the grouped output. -/
theorem output_pushforward {G : Type} [Fintype F] [Fintype E] [Fintype J] [Fintype S]
    [DecidableEq F] [DecidableEq G] (report : E → J → F)
    (encode : F → G) (z : E → J → B × S → ℂ) (g : G) :
    output (fun e j => encode (report e j)) z g =
      ∑ f with encode f = g, output report z f := by
  ext x y
  simp only [output, Matrix.sum_apply, Finset.sum_filter]
  let q (e : E) (j : J) : ℂ := ∑ s, z e j (x, s) * star (z e j (y, s))
  let a (f : F) (e : E) (j : J) :=
    if encode f = g then if report e j = f then q e j else 0 else 0
  have hf (f : F) : (if encode f = g then ∑ e, ∑ j, if report e j = f then q e j else 0
        else 0) = ∑ e, ∑ j, a f e j := by
    by_cases h : encode f = g <;> simp [h, a]
  change (∑ e, ∑ j, if encode (report e j) = g then q e j else 0) = _
  calc
    _ = ∑ e, ∑ j, ∑ f, a f e j := by
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single (report e j)]
      · simp [a]
      · intro f _ h
        simp [a, Ne.symm h]
      · simp
    _ = ∑ e, ∑ f, ∑ j, a f e j := by
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ f, ∑ e, ∑ j, a f e j := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun f _ => (hf f).symm


/-- The factor can be divided out only for a positive-weight record.
For a unit vector on the retained register this gives the normalized
logical/reference density. -/
theorem normalize_factor {r : ℝ} (hr : 0 < r)
    (ρ : Matrix B B ℂ) (u : B → ℂ) (hρ : ρ = (r : ℂ) • vecMulVec u (star u)) :
    ((r : ℂ)⁻¹) • ρ = vecMulVec u (star u) := by
  have hc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [hρ, smul_smul, inv_mul_cancel₀ hc, one_smul]

end FTQCLean.CoherentRecordedTail
