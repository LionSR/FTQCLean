/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.BoundMagic.Register
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Weyl operators, Weyl channels and the set `B_n` on qudits

The qudit version of `FTQCLean.Quantum.BoundMagic.Basic`, after Luo (arXiv:2611.41046): on `n`
qudits of dimension `d` the Weyl operators are `W_{(a,b)} = X^a Z^b`, with
`X^a |s⟩ = |s + a⟩` and `Z^b |s⟩ = χ(b · s) |s⟩`, `χ(k) = e^{2π i k / d}`. A Weyl channel is
`E_p(X) = ∑_v p_v W_v X W_v†`, and it is PPT when `T ∘ E_p` is completely positive. The set `B_n`
is the convex hull of the outputs of PPT Weyl channels.

## Main statements

* `BoundMagicQudit.weyl_mul_conjTranspose`, `conjTranspose_mul_weyl`: Weyl operators are unitary.
* `BoundMagicQudit.transpose_conj_weyl`: `(W_{(a,b)} X W_{(a,b)}†)ᵀ = W_{(a,-b)} Xᵀ W_{(a,-b)}†`.
* `BoundMagicQudit.transpose_weylChannel`: `(E_p X)ᵀ = E_{p ∘ flip} (Xᵀ)`.
-/

open Matrix
open scoped ComplexOrder

namespace BoundMagicQudit

variable {d : ℕ} [NeZero d]

/-- The character `χ(k) = e^{2π i k / d}` of `ZMod d`. -/
noncomputable def chi (k : ZMod d) : ℂ := ZMod.stdAddChar k

theorem chi_add (a b : ZMod d) : chi (a + b) = chi a * chi b :=
  AddChar.map_add_eq_mul ZMod.stdAddChar a b

@[simp] theorem chi_zero : chi (0 : ZMod d) = 1 := AddChar.map_zero_eq_one ZMod.stdAddChar

theorem star_chi (k : ZMod d) : star (chi k) = chi (-k) := by
  rw [chi, chi, AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply, ← Circle.coe_inv,
    Circle.coe_inv_eq_conj]
  rfl

theorem star_chi_mul_chi (k : ZMod d) : star (chi k) * chi k = 1 := by
  rw [star_chi, ← chi_add, neg_add_cancel, chi_zero]

theorem chi_ne_zero (k : ZMod d) : chi k ≠ 0 := by
  intro h
  have := star_chi_mul_chi k
  rw [h, mul_zero] at this
  exact zero_ne_one this

variable (d) in
/-- Operators on the qudits `ι`. -/
abbrev Op (ι : Type*) := Matrix (ι → ZMod d) (ι → ZMod d) ℂ

variable (d) in
/-- Labels of Weyl operators: pairs `(a, b)` of an `X` part and a `Z` part. -/
abbrev Lab (ι : Type*) := (ι → ZMod d) × (ι → ZMod d)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Weyl operator `W_{(a,b)} = X^a Z^b`: `|s⟩ ↦ χ(b · s) |s + a⟩`. -/
noncomputable def weyl (v : Lab d ι) : Op d ι :=
  Matrix.of fun t s => if t = s + v.1 then chi (v.2 ⬝ᵥ s) else 0

omit [DecidableEq ι] in
theorem weyl_apply (v : Lab d ι) (t s : ι → ZMod d) :
    weyl v t s = if t = s + v.1 then chi (v.2 ⬝ᵥ s) else 0 := rfl

theorem conjTranspose_mul_weyl (v : Lab d ι) : (weyl v)ᴴ * weyl v = 1 := by
  ext s s'
  simp only [Matrix.mul_apply, conjTranspose_apply]
  rw [Finset.sum_eq_single (s + v.1)]
  · by_cases h : s = s'
    · subst h
      simp only [weyl_apply, one_apply_eq, ↓reduceIte]
      exact star_chi_mul_chi _
    · have h' : ¬ s + v.1 = s' + v.1 := fun e => h (add_right_cancel e)
      simp [weyl_apply, h', h]
  · intro t _ ht; simp [weyl_apply, ht]
  · simp

theorem weyl_mul_conjTranspose (v : Lab d ι) : weyl v * (weyl v)ᴴ = 1 :=
  mul_eq_one_comm.1 (conjTranspose_mul_weyl v)

omit [DecidableEq ι] in
/-- The entrywise conjugate of `W_{(a,b)}` is `W_{(a,-b)}`. -/
theorem map_star_weyl (v : Lab d ι) : (weyl v).map star = weyl (v.1, -v.2) := by
  ext t s
  simp only [Matrix.map_apply, weyl_apply, neg_dotProduct]
  split_ifs <;> simp [star_chi]

/-- **Transposing a Weyl conjugation**: `(W X W†)ᵀ = W̄ Xᵀ W̄†` with `W̄ = W_{(a,-b)}`. -/
theorem transpose_conj_weyl (v : Lab d ι) (X : Op d ι) :
    (weyl v * X * (weyl v)ᴴ)ᵀ = weyl (v.1, -v.2) * Xᵀ * (weyl (v.1, -v.2))ᴴ := by
  have h1 : ((weyl v)ᴴ)ᵀ = (weyl v).map star := by
    ext t s; simp [conjTranspose_apply]
  have h2 : (weyl v)ᵀ = ((weyl v).map star)ᴴ := by
    ext t s; simp [conjTranspose_apply]
  rw [transpose_mul, transpose_mul, h1, h2, map_star_weyl, Matrix.mul_assoc]

/-- The conjugation of a matrix by a Weyl operator, entrywise. -/
theorem weyl_conj_apply (v : Lab d ι) (M : Op d ι)
    (t s : ι → ZMod d) :
    (weyl v * M * (weyl v)ᴴ) t s = chi (v.2 ⬝ᵥ (t - s)) * M (t - v.1) (s - v.1) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (s - v.1)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (t - v.1)]
    · simp only [weyl_apply, conjTranspose_apply, sub_add_cancel, ite_true, star_chi]
      rw [mul_comm (chi _) (M _ _), mul_assoc, ← chi_add, mul_comm]
      congr 2
      simp only [dotProduct_sub]
      ring
    · intro b _ hb
      rw [weyl_apply, ite_eq_right_of_eq_false _ _
        (eq_false fun h => hb (by rw [h, add_sub_cancel_right])), zero_mul]
    · simp
  · intro b _ hb
    rw [conjTranspose_apply, weyl_apply,
      ite_eq_right_of_eq_false _ _ (eq_false fun h => hb (by rw [h, add_sub_cancel_right])),
      star_zero, mul_zero]
  · simp


/-- A character of a finite sum is the product of the characters. -/
theorem chi_sum {α : Type*} (s : Finset α) (f : α → ZMod d) :
    chi (∑ i ∈ s, f i) = ∏ i ∈ s, chi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add, ih]

/-- The character sum `∑_b χ(b c) = d [c = 0]`. -/
theorem sum_chi_mul (c : ZMod d) : ∑ b : ZMod d, chi (b * c) = if c = 0 then (d : ℂ) else 0 := by
  have := AddChar.sum_mulShift (ψ := ZMod.stdAddChar) c (ZMod.isPrimitive_stdAddChar d)
  simpa [chi, ZMod.card] using this

/-- The character sum `∑_b χ(b · c) = d^n [c = 0]`. -/
theorem sum_chi_dotProduct (c : ι → ZMod d) :
    ∑ b : ι → ZMod d, chi (b ⬝ᵥ c) = if c = 0 then (d : ℂ) ^ Fintype.card ι else 0 := by
  have e : ∀ b : ι → ZMod d, chi (b ⬝ᵥ c) = ∏ i, chi (b i * c i) := fun b => chi_sum _ _
  simp_rw [e]
  rw [← Fintype.prod_sum (fun i (x : ZMod d) => chi (x * c i))]
  simp_rw [sum_chi_mul]
  split_ifs with hc
  · simp [hc]
  · obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra h; push Not at h; exact hc (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-! ### Weyl channels -/

/-- The Weyl channel with error rates `p`: `X ↦ ∑ v, p v W_v X W_v†`. -/
noncomputable def weylChannel (p : Lab d ι → ℝ) (X : Op d ι) : Op d ι :=
  ∑ v, (p v : ℂ) • (weyl v * X * (weyl v)ᴴ)

theorem weylChannel_add (p : Lab d ι → ℝ) (X Y : Op d ι) :
    weylChannel p (X + Y) = weylChannel p X + weylChannel p Y := by
  simp only [weylChannel, mul_add, add_mul, smul_add, Finset.sum_add_distrib]

theorem weylChannel_smul (p : Lab d ι → ℝ) (c : ℂ) (X : Op d ι) :
    weylChannel p (c • X) = c • weylChannel p X := by
  simp only [weylChannel, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, smul_comm c]

theorem weylChannel_sum {α : Type*} (p : Lab d ι → ℝ) (s : Finset α) (X : α → Op d ι) :
    weylChannel p (∑ a ∈ s, X a) = ∑ a ∈ s, weylChannel p (X a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weylChannel]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, weylChannel_add, ih]

/-- The flip `(a, b) ↦ (a, -b)` of Weyl labels. -/
def flip (v : Lab d ι) : Lab d ι := (v.1, -v.2)

omit [NeZero d] [Fintype ι] [DecidableEq ι] in
theorem flip_flip (v : Lab d ι) : flip (flip v) = v := by simp [flip]

/-- **The transpose of a Weyl channel**: `(E_p X)ᵀ = E_{p ∘ flip}(Xᵀ)`. -/
theorem transpose_weylChannel (p : Lab d ι → ℝ) (X : Op d ι) :
    (weylChannel p X)ᵀ = weylChannel (p ∘ flip) Xᵀ := by
  simp only [weylChannel, transpose_sum, transpose_smul, transpose_conj_weyl, Function.comp]
  exact Fintype.sum_equiv ⟨flip, flip, flip_flip, flip_flip⟩ _ _ fun v => by
    simp [flip]

theorem trace_weylChannel (p : Lab d ι → ℝ) (X : Op d ι) :
    (weylChannel p X).trace = (∑ v, p v : ℝ) * X.trace := by
  simp only [weylChannel, trace_sum, trace_smul, smul_eq_mul]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, conjTranspose_mul_weyl, Matrix.one_mul]

/-! ### PPT Weyl channels and the set `B_n` -/

/-- A **PPT Weyl channel**: the error rates form a probability distribution and `T ∘ E_p` is
completely positive (arXiv:2611.41046, eq. (6) and the PPT condition). -/
structure IsPPTWeyl (p : Lab d ι → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ p v
  sum_eq_one : ∑ v, p v = 1
  ppt : BoundMagic.IsKraus fun X : Op d ι => (weylChannel p X)ᵀ

/-- A density matrix: positive semidefinite of trace one. -/
def IsState (ρ : Op d ι) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- The output of a PPT Weyl channel on a state is a state. -/
theorem IsState.weylChannel {p : Lab d ι → ℝ}
    (hp : IsPPTWeyl p) {ω : Op d ι} (hω : IsState ω) : IsState (weylChannel p ω) :=
  ⟨posSemidef_sum _ fun v _ => (hω.1.mul_mul_conjTranspose_same (weyl v)).smul
      (Complex.zero_le_real.2 (hp.nonneg v)),
    by rw [trace_weylChannel, hp.sum_eq_one, hω.2]; simp⟩

variable (d ι) in
/-- The outputs `E(ω)` of PPT Weyl channels `E` on states `ω`. -/
noncomputable def pptOutputs : Set (Op d ι) :=
  {ρ | ∃ p ω, IsPPTWeyl p ∧ IsState ω ∧ ρ = weylChannel p ω}

variable (d ι) in
/-- The set `B_n` of arXiv:2611.41046 (Lemma 2): the convex hull of the outputs of PPT Weyl
channels on the qudits `ι`. -/
noncomputable def boundSet : Set (Op d ι) := convexHull ℝ (pptOutputs d ι)

theorem convex_boundSet : Convex ℝ (boundSet d ι) := convex_convexHull ℝ _

theorem subset_boundSet : pptOutputs d ι ⊆ boundSet d ι := subset_convexHull ℝ _

end BoundMagicQudit
