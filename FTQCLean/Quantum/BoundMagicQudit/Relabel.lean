/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.BoundMagicQudit.Clifford

/-!
# Relabelling qudits keeps a state in `B`

The qudit version of `FTQCLean.Quantum.BoundMagic.Relabel`. A bijection `e : κ ≃ κ'` of qudit
labels moves an operator on the qudits `κ` to the qudits `κ'` by the permutation matrix
`P_e : |s⟩ ↦ |s ∘ e.symm⟩`. It maps Weyl operators to Weyl operators and PPT Weyl channels to
PPT Weyl channels, so `B_κ` is mapped onto `B_{κ'}`. This is the bookkeeping that lets
stabilizer protocols act on any qudits of a register (implicit in arXiv:2611.41046, Lemma 2,
and arXiv:2611.34872, Theorem 1, since `B_n` is defined for `n` labelled qudits).

## Main statements

* `BoundMagicQudit.relabelMat_mul_weyl`: `P_e W_v P_eᴴ = W_{e(v)}`.
* `BoundMagicQudit.relabel_mem_boundSet`: `ρ ∈ B_κ` implies `P_e ρ P_eᴴ ∈ B_{κ'}`.
-/

open Matrix
open scoped ComplexOrder

namespace BoundMagicQudit

variable {d : ℕ} [NeZero d] {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']

variable (d) in
/-- The permutation matrix `|s⟩ ↦ |s ∘ e.symm⟩` of a relabelling `e : κ ≃ κ'` of qudits. -/
def relabelMat (e : κ ≃ κ') : Matrix (κ' → ZMod d) (κ → ZMod d) ℂ :=
  Matrix.of fun t s => if s = t ∘ e then 1 else 0

/-- The relabelled Weyl label. -/
def relabelLab (e : κ ≃ κ') (v : Lab d κ) : Lab d κ' := (v.1 ∘ e.symm, v.2 ∘ e.symm)

omit [NeZero d] [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] in
theorem relabelLab_symm (e : κ ≃ κ') (v : Lab d κ) :
    relabelLab e.symm (relabelLab e v) = v := by
  ext i <;> simp [relabelLab]

omit [NeZero d] [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] in
theorem relabelLab_symm' (e : κ ≃ κ') (w : Lab d κ') :
    relabelLab e (relabelLab e.symm w) = w := by
  ext i <;> simp [relabelLab]

/-- The relabelling of Weyl labels as an equivalence. -/
def relabelLabEquiv (e : κ ≃ κ') : Lab d κ ≃ Lab d κ' where
  toFun := relabelLab e
  invFun := relabelLab e.symm
  left_inv := relabelLab_symm e
  right_inv := relabelLab_symm' e

omit [Fintype κ'] [DecidableEq κ'] in
theorem relabelMat_mul_mul_conjTranspose_apply (e : κ ≃ κ') (A : Op d κ) (t t' : κ' → ZMod d) :
    (relabelMat d e * A * (relabelMat d e)ᴴ) t t' = A (t ∘ e) (t' ∘ e) := by
  simp only [Matrix.mul_apply, conjTranspose_apply, relabelMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (t' ∘ e)]
  · rw [Finset.sum_eq_single (t ∘ e)] <;> simp (config := { contextual := true })
  · intro b _ hb; simp [hb]
  · simp

omit [DecidableEq κ] in
theorem conjTranspose_relabelMat_mul (e : κ ≃ κ') :
    (relabelMat d e)ᴴ * relabelMat d e = 1 := by
  ext s s'
  simp only [Matrix.mul_apply, conjTranspose_apply, relabelMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (s ∘ e.symm)]
  · have h1 : (s ∘ e.symm) ∘ e = s := by funext i; simp
    simp only [h1, ↓reduceIte, star_one, one_mul]
    by_cases hs : s = s'
    · subst hs; simp
    · simp [hs, Ne.symm hs]
  · intro b _ hb
    have : ¬ s = b ∘ e := fun h => hb (by rw [h]; funext i; simp)
    simp [this]
  · simp

omit [DecidableEq κ'] in
theorem relabelMat_mul_conjTranspose (e : κ ≃ κ') : relabelMat d e * (relabelMat d e)ᴴ = 1 := by
  ext t t'
  have h := relabelMat_mul_mul_conjTranspose_apply e (1 : Op d κ) t t'
  rw [Matrix.mul_one] at h
  rw [h]
  have : t ∘ e = t' ∘ e ↔ t = t' :=
    ⟨fun h => by funext i; simpa using congrFun h (e.symm i), fun h => h ▸ rfl⟩
  simp only [Matrix.one_apply, this]

omit [NeZero d] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] in
theorem transpose_relabelMat (e : κ ≃ κ') : (relabelMat d e)ᵀ = (relabelMat d e)ᴴ := by
  ext s t; simp only [transpose_apply, conjTranspose_apply, relabelMat, Matrix.of_apply]
  split_ifs <;> simp

omit [DecidableEq κ'] in
/-- `P_e W_v P_eᴴ = W_{e(v)}`. -/
theorem relabelMat_mul_weyl (e : κ ≃ κ') (v : Lab d κ) :
    relabelMat d e * weyl v * (relabelMat d e)ᴴ = weyl (relabelLab e v) := by
  ext t t'
  rw [relabelMat_mul_mul_conjTranspose_apply, weyl_apply, weyl_apply]
  have hc : (t ∘ e = t' ∘ e + v.1) ↔ (t = t' + (relabelLab e v).1) := by
    constructor
    · intro h; funext i; simpa [relabelLab] using congrFun h (e.symm i)
    · intro h; funext i; simpa [relabelLab] using congrFun h (e i)
  have hd : v.2 ⬝ᵥ (t' ∘ e) = (relabelLab e v).2 ⬝ᵥ t' := by
    simp only [dotProduct, relabelLab, Function.comp]
    exact Fintype.sum_equiv e _ _ fun i => by simp
  simp only [hc, hd]

/-- Relabelling a Weyl channel output: `P_e E_p(ω) P_eᴴ = E_{p ∘ e⁻¹}(P_e ω P_eᴴ)`. -/
theorem relabelMat_weylChannel (e : κ ≃ κ') (p : Lab d κ → ℝ) (ω : Op d κ) :
    relabelMat d e * weylChannel p ω * (relabelMat d e)ᴴ =
      weylChannel (fun w => p (relabelLab e.symm w)) (relabelMat d e * ω * (relabelMat d e)ᴴ) := by
  have key : ∀ v, relabelMat d e * (weyl v * ω * (weyl v)ᴴ) * (relabelMat d e)ᴴ =
      weyl (relabelLab e v) * (relabelMat d e * ω * (relabelMat d e)ᴴ) *
        (weyl (relabelLab e v))ᴴ := by
    intro v
    rw [← relabelMat_mul_weyl]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (relabelMat d e)ᴴ (relabelMat d e), conjTranspose_relabelMat_mul,
      Matrix.one_mul, ← Matrix.mul_assoc (relabelMat d e)ᴴ (relabelMat d e),
      conjTranspose_relabelMat_mul, Matrix.one_mul]
  simp only [weylChannel, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, key]
  exact Fintype.sum_equiv (relabelLabEquiv e) _ _ fun v => by
    simp [relabelLabEquiv, relabelLab_symm]

theorem IsPPTWeyl.relabel (e : κ ≃ κ') {p : Lab d κ → ℝ} (hp : IsPPTWeyl p) :
    IsPPTWeyl (fun w => p (relabelLab e.symm w)) where
  nonneg w := hp.nonneg _
  sum_eq_one := by
    rw [← hp.sum_eq_one]
    exact Fintype.sum_equiv (relabelLabEquiv e).symm _ _ fun w => rfl
  ppt := by
    have h := hp.ppt.conj_comp (relabelMat d e) (relabelMat d e)ᴴ
    refine (funext fun X => ?_ : (fun X => (weylChannel (fun w => p (relabelLab e.symm w))
      X)ᵀ) = fun X => relabelMat d e * (weylChannel p ((relabelMat d e)ᴴ * X *
        (relabelMat d e)ᴴᴴ))ᵀ * (relabelMat d e)ᴴ) ▸ h
    have hX :
        X = relabelMat d e * ((relabelMat d e)ᴴ * X * relabelMat d e) * (relabelMat d e)ᴴ := by
      simp only [← Matrix.mul_assoc, relabelMat_mul_conjTranspose, Matrix.one_mul]
      rw [Matrix.mul_assoc, relabelMat_mul_conjTranspose, Matrix.mul_one]
    conv_lhs => rw [hX, ← relabelMat_weylChannel]
    rw [conjTranspose_conjTranspose, transpose_mul, transpose_mul, transpose_relabelMat,
      ← transpose_relabelMat, transpose_transpose, transpose_relabelMat]
    simp only [Matrix.mul_assoc]

/-- Relabelling the qudits maps `B_κ` into `B_{κ'}`. -/
theorem relabel_mem_boundSet (e : κ ≃ κ') {ρ : Op d κ} (hρ : ρ ∈ boundSet d κ) :
    relabelMat d e * ρ * (relabelMat d e)ᴴ ∈ boundSet d κ' := by
  have himg : conjLin (relabelMat d e) '' pptOutputs d κ ⊆ pptOutputs d κ' := by
    rintro _ ⟨_, ⟨p, ω, hp, hω, rfl⟩, rfl⟩
    exact ⟨_, _, hp.relabel e, hω.conj (conjTranspose_relabelMat_mul e),
      relabelMat_weylChannel e p ω⟩
  have : conjLin (relabelMat d e) ρ ∈ conjLin (relabelMat d e) '' boundSet d κ := ⟨ρ, hρ, rfl⟩
  rw [boundSet, LinearMap.image_convexHull] at this
  exact convexHull_mono himg this

end BoundMagicQudit
