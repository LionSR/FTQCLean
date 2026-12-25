/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.BoundMagicQudit.Basic
import FTQCLean.Quantum.BoundMagic.Clifford

/-!
# `B_n` on qudits is closed under Clifford unitaries and contains `|0…0⟩`

The qudit version of `FTQCLean.Quantum.BoundMagic.Clifford` (arXiv:2611.41046, Lemma 2): a
Clifford unitary conjugates every Weyl operator to a phase times a Weyl operator, so it maps a
PPT Weyl channel to a PPT Weyl channel; and `|0…0⟩` is the output of the fully dephasing channel,
which is PPT.

## Main statements

* `BoundMagicQudit.conj_mem_boundSet`: `B_n` is closed under Clifford unitaries.
* `BoundMagicQudit.zeroState_mem_pptOutputs`: `|0…0⟩⟨0…0| ∈ B_n`.
-/

open Matrix
open scoped ComplexOrder

namespace BoundMagicQudit

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A Clifford unitary: a unitary that conjugates every Weyl operator to a phase times a Weyl
operator. -/
structure IsClifford (U : Op d ι) : Prop where
  conjTranspose_mul_self : Uᴴ * U = 1
  mul_conjTranspose_self : U * Uᴴ = 1
  conj_weyl : ∀ v, ∃ w, ∃ c : ℂ, star c * c = 1 ∧ U * weyl v * Uᴴ = c • weyl w

/-- The conjugation `X ↦ A X Aᴴ` as a real-linear map. -/
noncomputable def conjLin {α β : Type*} [Fintype α] (A : Matrix β α ℂ) :
    Matrix α α ℂ →ₗ[ℝ] Matrix β β ℂ where
  toFun X := A * X * Aᴴ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.smul_mul]

/-- A conjugate of a state by a matrix with `Aᴴ A = 1` is a state. -/
theorem IsState.conj {κ : Type*} [Fintype κ] [DecidableEq κ] {ω : Op d ι} (hω : IsState ω)
    {A : Matrix (κ → ZMod d) (ι → ZMod d) ℂ} (hA : Aᴴ * A = 1) : IsState (A * ω * Aᴴ) := by
  refine ⟨hω.1.mul_mul_conjTranspose_same A, ?_⟩
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hA, Matrix.one_mul, hω.2]

/-- The pushforward of error rates along a map of Weyl labels. -/
def pushforward (f : Lab d ι → Lab d ι) (p : Lab d ι → ℝ) (w : Lab d ι) : ℝ :=
  ∑ v ∈ Finset.univ.filter (fun v => f v = w), p v

theorem sum_pushforward_mul {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (f : Lab d ι → Lab d ι) (p : Lab d ι → ℝ) (g : Lab d ι → M) :
    ∑ w, pushforward f p w • g w = ∑ v, p v • g (f v) := by
  classical
  simp only [pushforward, Finset.sum_smul]
  rw [← Finset.sum_fiberwise Finset.univ f (fun v => p v • g (f v))]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v hv => ?_
  rw [(Finset.mem_filter.1 hv).2]

/-- The label of the conjugated Weyl operator. -/
noncomputable def IsClifford.labelMap {U : Op d ι} (hU : IsClifford U) (v : Lab d ι) :
    Lab d ι := (hU.conj_weyl v).choose

/-- Conjugating a Weyl channel by a Clifford unitary gives the Weyl channel with the pushforward
error rates. -/
theorem IsClifford.conj_weylChannel {U : Op d ι} (hU : IsClifford U) (p : Lab d ι → ℝ)
    (X : Op d ι) :
    U * weylChannel p X * Uᴴ = weylChannel (pushforward hU.labelMap p) (U * X * Uᴴ) := by
  have key : ∀ v, U * (weyl v * X * (weyl v)ᴴ) * Uᴴ =
      weyl (hU.labelMap v) * (U * X * Uᴴ) * (weyl (hU.labelMap v))ᴴ := by
    intro v
    obtain ⟨c, hc, h⟩ := (hU.conj_weyl v).choose_spec
    have e : U * (weyl v * X * (weyl v)ᴴ) * Uᴴ =
        (U * weyl v * Uᴴ) * (U * X * Uᴴ) * (U * weyl v * Uᴴ)ᴴ := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU.conjTranspose_mul_self, Matrix.one_mul,
        ← Matrix.mul_assoc Uᴴ U, hU.conjTranspose_mul_self, Matrix.one_mul]
    rw [e, h, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, hc, one_smul]
    rfl
  have hl : ∀ Y : Op d ι, ∀ c : ℝ, (c : ℂ) • Y = c • Y := fun Y c => by
    rw [← Complex.coe_smul]
  simp only [weylChannel, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    key, hl]
  rw [sum_pushforward_mul]

/-- Clifford conjugation maps PPT Weyl channels to PPT Weyl channels. -/
theorem IsClifford.isPPTWeyl_pushforward {U : Op d ι} (hU : IsClifford U) {p : Lab d ι → ℝ}
    (hp : IsPPTWeyl p) : IsPPTWeyl (pushforward hU.labelMap p) where
  nonneg w := Finset.sum_nonneg fun v _ => hp.nonneg v
  sum_eq_one := by
    rw [← hp.sum_eq_one]
    have := sum_pushforward_mul hU.labelMap p (fun _ => (1 : ℝ))
    simpa using this
  ppt := by
    have h := hp.ppt.conj_comp (Uᴴ)ᵀ Uᴴ
    refine (show (fun X : Op d ι => (weylChannel (pushforward hU.labelMap p) X)ᵀ) =
      fun X => (Uᴴ)ᵀ * (weylChannel p (Uᴴ * X * Uᴴᴴ))ᵀ * ((Uᴴ)ᵀ)ᴴ from ?_) ▸ h
    funext X
    have hX : X = U * (Uᴴ * X * U) * Uᴴ := by
      simp only [← Matrix.mul_assoc, hU.mul_conjTranspose_self, Matrix.one_mul]
      rw [Matrix.mul_assoc, hU.mul_conjTranspose_self, Matrix.mul_one]
    rw [conjTranspose_conjTranspose]
    conv_lhs => rw [hX, ← hU.conj_weylChannel]
    rw [transpose_mul, transpose_mul, ← Matrix.mul_assoc]
    congr 1
    ext i j
    simp

/-- **`B_n` is closed under Clifford unitaries** (arXiv:2611.41046, Lemma 2). -/
theorem conj_mem_boundSet {U : Op d ι} (hU : IsClifford U) {ρ : Op d ι}
    (hρ : ρ ∈ boundSet d ι) : U * ρ * Uᴴ ∈ boundSet d ι := by
  have himg : conjLin U '' pptOutputs d ι ⊆ pptOutputs d ι := by
    rintro _ ⟨_, ⟨p, ω, hp, hω, rfl⟩, rfl⟩
    exact ⟨pushforward hU.labelMap p, U * ω * Uᴴ, hU.isPPTWeyl_pushforward hp,
      hω.conj hU.conjTranspose_mul_self, hU.conj_weylChannel p ω⟩
  have : conjLin U ρ ∈ conjLin U '' boundSet d ι := ⟨ρ, hρ, rfl⟩
  rw [boundSet, LinearMap.image_convexHull] at this
  exact convexHull_mono himg this

/-! ### The fully dephasing channel and the all-zero state -/

theorem IsKraus.of_fintype {α β R : Type*} [Fintype α] [Fintype β] [Fintype R]
    {f : Matrix α α ℂ → Matrix β β ℂ} (K : R → Matrix β α ℂ)
    (h : ∀ X, f X = ∑ r, K r * X * (K r)ᴴ) : BoundMagic.IsKraus f :=
  BoundMagic.IsKraus.of_fintype K h

variable (d ι) in
/-- The error rates of the fully dephasing channel: uniform on the `Z`-type Weyl operators. -/
noncomputable def dephasing (v : Lab d ι) : ℝ :=
  if v.1 = 0 then ((d : ℝ) ^ Fintype.card ι)⁻¹ else 0

/-- The fully dephasing channel keeps the diagonal of its input. -/
theorem weylChannel_dephasing (X : Op d ι) :
    weylChannel (dephasing d ι) X = diagonal fun s => X s s := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  ext t s
  simp only [weylChannel, Matrix.sum_apply, Matrix.smul_apply, weyl_conj_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single 0]
  · simp only [dephasing, ite_true, sub_zero]
    push_cast
    simp only [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum, sum_chi_dotProduct,
      diagonal_apply, sub_eq_zero]
    split_ifs with h
    · subst h; field_simp
    · simp
  · intro a _ ha
    simp [dephasing, ha]
  · simp

theorem isPPTWeyl_dephasing : IsPPTWeyl (dephasing d ι) where
  nonneg v := by unfold dephasing; split_ifs <;> positivity
  sum_eq_one := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single 0]
    · simp only [dephasing, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        ZMod.card, nsmul_eq_mul]
      push_cast
      exact mul_inv_cancel₀ (by have := NeZero.ne d; positivity)
    · intro a _ ha; simp [dephasing, ha]
    · simp
  ppt := by
    refine IsKraus.of_fintype (fun s : ι → ZMod d => Matrix.single s s (1 : ℂ)) fun X => ?_
    rw [weylChannel_dephasing, diagonal_transpose]
    simp only [conjTranspose_single, star_one, single_mul_mul_single, one_mul, mul_one]
    ext t u
    rw [Matrix.sum_apply, diagonal_apply, Finset.sum_eq_single t]
    · by_cases h : t = u <;> simp [h]
    · intro b _ hb; simp only [Matrix.single_apply]; split_ifs with h1
      · exact absurd h1.1 hb
      · rfl
    · simp

variable (d ι) in
/-- The all-zero state `|0…0⟩⟨0…0|`. -/
noncomputable def zeroState : Op d ι := Matrix.single 0 0 1

theorem isState_zeroState : IsState (zeroState d ι) := by
  refine ⟨?_, by simp [zeroState]⟩
  have : zeroState d ι = vecMulVec (Pi.single 0 1) (star (Pi.single 0 1)) := by
    ext t s
    simp [zeroState, vecMulVec_apply, Matrix.single_apply, Pi.single_apply]
    by_cases h : t = 0 <;> by_cases h' : s = 0 <;> simp [h, h', eq_comm]
  rw [this]
  exact posSemidef_vecMulVec_self_star _

/-- `|0…0⟩⟨0…0| ∈ B_n`: it is the output of the fully dephasing channel on itself. -/
theorem zeroState_mem_pptOutputs : zeroState d ι ∈ pptOutputs d ι := by
  refine ⟨dephasing d ι, zeroState d ι, isPPTWeyl_dephasing, isState_zeroState, ?_⟩
  rw [weylChannel_dephasing]
  ext t s
  by_cases h : t = s
  · subst h; rw [diagonal_apply_eq]
  · rw [diagonal_apply_ne _ h]; simp only [zeroState, Matrix.single_apply]
    split_ifs with h1
    · exact absurd (h1.1.symm.trans h1.2) h
    · rfl

variable (d ι) in
/-- The pure stabilizer states: Clifford images of the all-zero state. -/
def pureStab : Set (Op d ι) := {ρ | ∃ U, IsClifford U ∧ ρ = U * zeroState d ι * Uᴴ}

variable (d ι) in
/-- The stabilizer polytope `STAB_n`: the convex hull of the pure stabilizer states. -/
noncomputable def stabSet : Set (Op d ι) := convexHull ℝ (pureStab d ι)

/-- `STAB_n ⊆ B_n` (arXiv:2611.41046, Lemma 2). -/
theorem stabSet_subset_boundSet : stabSet d ι ⊆ boundSet d ι := by
  refine convexHull_min ?_ convex_boundSet
  rintro _ ⟨U, hU, rfl⟩
  exact conj_mem_boundSet hU (subset_boundSet zeroState_mem_pptOutputs)

end BoundMagicQudit
