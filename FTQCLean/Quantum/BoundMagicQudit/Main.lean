/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.BoundMagicQudit.Example
import FTQCLean.Quantum.BoundMagicQudit.Pure
import FTQCLean.Quantum.BoundMagicQudit.Reach

/-!
# A Wigner-negative state from which no pure magic state can be distilled exactly

The converse of Veitch–Ferrie–Gross–Emerson (New J. Phys. 14, 113011 (2012), arXiv:1201.1256)
asks whether every qudit state with a negative discrete Wigner function can be distilled to a
pure magic state by stabilizer operations. arXiv:2611.41046 (Section 4) answers no for every odd
`d ≥ 5`. This file proves the following form of that answer.

For every odd `d ≥ 5` there is a single-qudit state `σ` with `W_σ(0) = -1/(4d) < 0` such that
no stabilizer protocol (`Reach`: any number of copies of `σ`, `|0⟩` ancillas, tensor products,
Clifford unitaries, computational-basis measurements with postselection, relabelling, classical
mixing) applied to copies of `σ` outputs, on any nonempty register, a positive multiple of a
pure state `|ψ⟩⟨ψ|` with `ψ` not an eigenvector of a nontrivial Weyl operator.

## What is stronger and what is not proved

* The protocol may postselect on any measurement outcomes and use any number of copies.
* Only **exact** output of a pure state is excluded. Distillation in the usual sense asks for
  fidelity tending to one; excluding that needs the closedness of `B_n` (compactness of the set
  of PPT Weyl channels), which is not formalized here.
* The excluded targets are the pure states that are not eigenvectors of any `W_u`, `u ≠ 0`.
  For prime `d` and one qudit, these are exactly the non-stabilizer pure states. For several
  qudits or composite `d`, some non-stabilizer pure states are Weyl eigenvectors, and this file
  says nothing about them; arXiv:2611.41046 reduces general targets to one qudit, and that
  reduction is not formalized.
-/

open Matrix
open scoped ComplexOrder
open BoundMagic

namespace BoundMagicQudit

variable {d : ℕ} [NeZero d]

/-- **No exact distillation of a Weyl-free pure state from `B`**: from any input in `B`, no
stabilizer protocol outputs a positive multiple of `|ψ⟩⟨ψ|` for a unit vector `ψ` that is not an
eigenvector of any Weyl operator `W_u`, `u ≠ 0`. -/
theorem Reach.ne_smul_proj {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] {ρ₀ : Op d ι₀}
    (h₀ : ρ₀ ∈ boundSet d ι₀) (hd : (1 : ZMod d) ≠ 0) {κ : Type} [Fintype κ] [DecidableEq κ]
    [Nonempty κ] {X : Op d κ} (hX : Reach ρ₀ κ X) {ψ : (κ → ZMod d) → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) (hmagic : ∀ u : Lab d κ, u ≠ 0 → ∀ c : ℂ, weyl u *ᵥ ψ ≠ c • ψ)
    {c : ℝ} (hc : 0 < c) : X ≠ (c : ℂ) • proj ψ := by
  intro hXψ
  obtain ⟨c', -, ρ, hρ, rfl⟩ := hX.isInCone h₀
  obtain ⟨i⟩ := ‹Nonempty κ›
  have hst : (0 : κ → ZMod d) ≠ Pi.single i 1 := fun h => hd (by
    have := congrFun h i; simpa using this.symm)
  have htr : (c' : ℂ) = c := by
    have := congrArg Matrix.trace hXψ
    have hp : (proj ψ).trace = 1 := by
      rw [← hψ]
      simp [proj, Matrix.trace, vecMulVec_apply, dotProduct, mul_comm]
    rwa [trace_smul, trace_smul, trace_of_mem_boundSet hρ, hp, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one] at this
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  rw [htr] at hXψ
  have hρψ : ρ = proj ψ := smul_right_injective _ hc0 hXψ
  obtain ⟨u, hu, c'', hc''⟩ := exists_weyl_eigen_of_mem_boundSet hst hψ (hρψ ▸ hρ)
  exact hmagic u hu c'' hc''

theorem weyl_mulVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (v : Lab d ι)
    (ψ : (ι → ZMod d) → ℂ) (t : ι → ZMod d) :
    (weyl v *ᵥ ψ) t = chi (v.2 ⬝ᵥ (t - v.1)) * ψ (t - v.1) := by
  rw [mulVec, dotProduct, Finset.sum_eq_single (t - v.1)]
  · simp [weyl_apply]
  · intro s _ hs
    have : t ≠ s + v.1 := fun h => hs (by rw [h, add_sub_cancel_right])
    rw [weyl_apply, ite_eq_right_of_eq_false _ _ (eq_false this), zero_mul]
  · simp

/-- The single-qudit state `(|0⟩ + |1⟩)/√2`. -/
noncomputable def plus01 : (Unit → ZMod d) → ℂ :=
  fun s => if s = k 0 ∨ s = k 1 then ((Real.sqrt 2)⁻¹ : ℝ) else 0

omit [NeZero d] in
theorem plus01_k (x : ZMod d) :
    plus01 (k x) = if x = 0 ∨ x = 1 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
  simp [plus01]

theorem sq_plus01 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem unit_plus01 (h1 : (1 : ZMod d) ≠ 0) :
    star plus01 ⬝ᵥ (plus01 : (Unit → ZMod d) → ℂ) = 1 := by
  have e : ∀ x : ZMod d, star (plus01 (k x)) * plus01 (k x) =
      (if x = 0 then 1 / 2 else 0) + (if x = 1 then 1 / 2 else 0) := by
    intro x
    rw [plus01_k]
    by_cases h0 : x = 0
    · subst h0; simp [Ne.symm h1, Complex.conj_ofReal, sq_plus01]
    by_cases h1' : x = 1
    · subst h1'; simp [h1, Complex.conj_ofReal, sq_plus01]
    · simp [h0, h1']
  rw [dotProduct, sum_k]
  simp only [Pi.star_apply, e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  norm_num

/-- **`(|0⟩ + |1⟩)/√2` is not an eigenvector of any nontrivial Weyl operator** when `2 ≠ 0` in
`ZMod d`; for prime `d ≥ 3` it is therefore a non-stabilizer (magic) state. -/
theorem plus01_not_eigen (h2 : (2 : ZMod d) ≠ 0) (u : Lab d Unit) (hu : u ≠ 0) (c : ℂ) :
    weyl u *ᵥ plus01 ≠ c • plus01 := by
  intro h
  have h1 := one_ne_zero_of_two h2
  set a := u.1 ()
  set b := u.2 ()
  have hr : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; positivity
  have hent : ∀ t : ZMod d, chi (b * (t - a)) * plus01 (k (t - a)) = c * plus01 (k t) := by
    intro t
    have := congrFun h (k t)
    rw [weyl_mulVec_apply, Pi.smul_apply, smul_eq_mul] at this
    have e1 : k t - u.1 = k (t - a) := rfl
    have e2 : u.2 ⬝ᵥ k (t - a) = b * (t - a) := by simp [dotProduct, a, b, k]
    rw [e1, e2] at this
    exact this
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      intro hb
      apply hu
      ext x
      · cases x; simpa using ha
      · cases x; simpa using hb
    have h0 := hent 0
    have h1' := hent 1
    simp only [ha, sub_self, sub_zero, mul_zero, chi_zero, one_mul, mul_one, plus01_k, true_or,
      or_true, ite_true] at h0 h1'
    have hc : c = 1 := by
      have := mul_right_cancel₀ hr (h0.symm.trans (one_mul _).symm)
      exact this
    have h1'' : chi b * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      simpa [hc] using h1'
    have : chi b = chi (0 : ZMod d) := by
      rw [chi_zero]; exact mul_right_cancel₀ hr h1''
    exact hb (ZMod.injective_stdAddChar this)
  by_cases ha1 : a = -1
  · have := hent (-1)
    have hm1 : ¬ ((-1 : ZMod d) = 0 ∨ (-1 : ZMod d) = 1) := by
      rintro (h | h)
      · exact h1 (by linear_combination -h)
      · exact h2 (by linear_combination -h)
    rw [ha1, sub_self, plus01_k, plus01_k] at this
    simp only [hm1, true_or, ite_true, ite_false, mul_zero] at this
    exact mul_ne_zero (chi_ne_zero _) hr this
  · have := hent (a + 1)
    have hm : ¬ (a + 1 = 0 ∨ a + 1 = 1) := by
      rintro (h | h)
      · exact ha1 (by linear_combination h)
      · exact ha (by linear_combination h)
    rw [add_sub_cancel_left, plus01_k, plus01_k] at this
    simp only [hm, or_true, ite_true, ite_false, mul_zero] at this
    exact mul_ne_zero (chi_ne_zero _) hr this

omit [NeZero d] in
theorem natCast_ne_zero_of_lt {m : ℕ} (hm : 0 < m) (hmd : m < d) : ((m : ℕ) : ZMod d) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact absurd (Nat.le_of_dvd hm h) (by omega)

/-- **A counterexample to the converse of Veitch–Ferrie–Gross–Emerson, for exact distillation**
(arXiv:2611.41046, Section 4 and Lemma 2): for every odd `d ≥ 5` there is a single-qudit state
`σ` whose discrete Wigner function is negative, `W_σ(0) = -1/(4d)`, such that no stabilizer
protocol on any number of copies of `σ`, with postselection, outputs on a nonempty register a
positive multiple of a pure state `|ψ⟩⟨ψ|` with `ψ` not an eigenvector of a nontrivial Weyl
operator. -/
theorem wigner_negative_not_distillable (hodd : Odd d) (h5 : 5 ≤ d) :
    ∃ σ : Op d Unit, IsState σ ∧ wigner σ 0 = -1 / (4 * d) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] [Nonempty κ] (X : Op d κ), Reach σ κ X →
        ∀ ψ : (κ → ZMod d) → ℂ, star ψ ⬝ᵥ ψ = 1 →
          (∀ u : Lab d κ, u ≠ 0 → ∀ c : ℂ, weyl u *ᵥ ψ ≠ c • ψ) →
          ∀ c : ℝ, 0 < c → X ≠ (c : ℂ) • proj ψ := by
  obtain ⟨σ, hσB, hσ, hW⟩ := exists_wigner_neg_mem_boundSet hodd h5
  have h1 : (1 : ZMod d) ≠ 0 := by
    simpa using natCast_ne_zero_of_lt (d := d) (m := 1) one_pos (by omega)
  refine ⟨σ, hσ, hW, fun κ _ _ _ X hX ψ hψ hmagic c hc => ?_⟩
  exact hX.ne_smul_proj hσB h1 hψ hmagic hc

/-- **The same with an explicit target**: from copies of the Wigner-negative state `σ`, no
stabilizer protocol outputs a positive multiple of `(|0⟩ + |1⟩)(⟨0| + ⟨1|)/2`, which is a
non-stabilizer state for prime `d`. -/
theorem wigner_negative_not_distillable_plus01 (hodd : Odd d) (h5 : 5 ≤ d) :
    ∃ σ : Op d Unit, IsState σ ∧ wigner σ 0 = -1 / (4 * d) ∧
      ∀ X : Op d Unit, Reach σ Unit X → ∀ c : ℝ, 0 < c → X ≠ (c : ℂ) • proj plus01 := by
  obtain ⟨σ, hσ, hW, h⟩ := wigner_negative_not_distillable hodd h5
  have h1 : (1 : ZMod d) ≠ 0 := by
    simpa using natCast_ne_zero_of_lt (d := d) (m := 1) one_pos (by omega)
  have h2 : (2 : ZMod d) ≠ 0 := by
    simpa using natCast_ne_zero_of_lt (d := d) (m := 2) two_pos (by omega)
  exact ⟨σ, hσ, hW, fun X hX c hc =>
    h Unit X hX plus01 (unit_plus01 h1) (plus01_not_eigen h2) c hc⟩

end BoundMagicQudit
