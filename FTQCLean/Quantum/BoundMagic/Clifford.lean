/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.BoundMagic.Basic

/-!
# `B_n` is closed under Clifford unitaries and contains the stabilizer polytope

Theorem 1 (ii) and the first half of (vi) of Kitzinger–Eisert–Kunjwal (arXiv:2611.34872).

* (ii) If `ρ ∈ B_n` and `U` is a Clifford unitary then `U ρ U† ∈ B_n`. The conjugated channel
  `Ad_U ∘ E ∘ Ad_U†` is again a Pauli channel, and `T ∘ Ad_U = Ad_Ū ∘ T`, so it is again PPT.
* (vi) `STAB_n ⊆ B_n`: the all-zero state is the output of the fully dephasing channel, which is
  a PPT Pauli channel, and every pure stabilizer state is a Clifford image of it.

A Clifford unitary is taken here in the paper's sense: a unitary that conjugates every Pauli
operator to a Pauli operator up to sign. Pure stabilizer states are the Clifford images of
`|0…0⟩⟨0…0|`, and `STAB_n` is their convex hull (the paper's Preliminaries).

## Main definitions

* `BoundMagic.IsClifford`, `BoundMagic.zeroState`, `BoundMagic.pureStab`, `BoundMagic.stabSet`.
* `BoundMagic.dephasing`: the error rates of the fully dephasing channel.

## Main statements

* `BoundMagic.conj_mem_boundSet`: Theorem 1 (ii).
* `BoundMagic.stabSet_subset_boundSet`: Theorem 1 (vi), `STAB_n ⊆ B_n`.
-/

open Matrix
open scoped ComplexOrder

namespace BoundMagic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Clifford unitaries -/

/-- A Clifford unitary: a unitary that conjugates every Hermitian Pauli matrix to plus or minus
a Hermitian Pauli matrix (the normalizer of the Pauli group, arXiv:2611.34872,
Preliminaries). -/
structure IsClifford (U : Op ι) : Prop where
  conjTranspose_mul_self : Uᴴ * U = 1
  mul_conjTranspose_self : U * Uᴴ = 1
  conj_pauli : ∀ v, ∃ w, U * pauli v * Uᴴ = pauli w ∨ U * pauli v * Uᴴ = -pauli w

/-- Conjugation `X ↦ A X Aᴴ` as a real-linear map. -/
noncomputable def conjLin {α β : Type*} [Fintype α] (A : Matrix β α ℂ) :
    Matrix α α ℂ →ₗ[ℝ] Matrix β β ℂ where
  toFun X := A * X * Aᴴ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.smul_mul]

theorem conjLin_apply {α β : Type*} [Fintype α] (A : Matrix β α ℂ) (X : Matrix α α ℂ) :
    conjLin A X = A * X * Aᴴ := rfl

/-- A conjugate of a state by a matrix with `Aᴴ A = 1` is a state. -/
theorem IsState.conj {κ : Type*} [Fintype κ] [DecidableEq κ] {ω : Op ι} (hω : IsState ω)
    {A : Matrix (κ → F2) (ι → F2) ℂ} (hA : Aᴴ * A = 1) : IsState (A * ω * Aᴴ) := by
  refine ⟨hω.1.mul_mul_conjTranspose_same A, ?_⟩
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hA, Matrix.one_mul, hω.2]

/-- The pushforward of error rates along the map `f` of Pauli labels. -/
def pushforward (f : Symp ι F2 → Symp ι F2) (p : Symp ι F2 → ℝ) (w : Symp ι F2) : ℝ :=
  ∑ v ∈ Finset.univ.filter (fun v => f v = w), p v

theorem sum_pushforward_mul {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (f : Symp ι F2 → Symp ι F2) (p : Symp ι F2 → ℝ) (g : Symp ι F2 → M) :
    ∑ w, pushforward f p w • g w = ∑ v, p v • g (f v) := by
  simp only [pushforward, Finset.sum_smul]
  rw [← Finset.sum_fiberwise Finset.univ f (fun v => p v • g (f v))]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v hv => ?_
  rw [(Finset.mem_filter.1 hv).2]

theorem IsClifford.choose_spec {U : Op ι} (hU : IsClifford U) (v : Symp ι F2) :
    U * pauli v * Uᴴ = pauli (hU.conj_pauli v).choose ∨
      U * pauli v * Uᴴ = -pauli (hU.conj_pauli v).choose :=
  (hU.conj_pauli v).choose_spec

/-- The Pauli labels of the conjugated Pauli matrices. -/
noncomputable def IsClifford.labelMap {U : Op ι} (hU : IsClifford U) (v : Symp ι F2) :
    Symp ι F2 := (hU.conj_pauli v).choose

/-- Conjugating a Pauli channel by a Clifford unitary gives the Pauli channel with the
pushforward error rates: `U E(X) U† = E'(U X U†)`. -/
theorem IsClifford.conj_pauliChannel {U : Op ι} (hU : IsClifford U) (p : Symp ι F2 → ℝ)
    (X : Op ι) :
    U * pauliChannel p X * Uᴴ = pauliChannel (pushforward hU.labelMap p) (U * X * Uᴴ) := by
  have key : ∀ v, U * (pauli v * X * pauli v) * Uᴴ =
      pauli (hU.labelMap v) * (U * X * Uᴴ) * pauli (hU.labelMap v) := by
    intro v
    have e : U * (pauli v * X * pauli v) * Uᴴ =
        (U * pauli v * Uᴴ) * (U * X * Uᴴ) * (U * pauli v * Uᴴ) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU.conjTranspose_mul_self, Matrix.one_mul,
        ← Matrix.mul_assoc Uᴴ U, hU.conjTranspose_mul_self, Matrix.one_mul]
    rw [e]
    rcases hU.choose_spec v with h | h <;> rw [h] <;> simp [IsClifford.labelMap]
  have hl : ∀ Y : Op ι, ∀ c : ℝ, (c : ℂ) • Y = c • Y := fun Y c => by
    rw [← Complex.coe_smul]
  simp only [pauliChannel, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    key, hl]
  rw [sum_pushforward_mul]

/-- Clifford conjugation maps PPT Pauli channels to PPT Pauli channels. -/
theorem IsClifford.isPPTPauli_pushforward {U : Op ι} (hU : IsClifford U) {p : Symp ι F2 → ℝ}
    (hp : IsPPTPauli p) : IsPPTPauli (pushforward hU.labelMap p) where
  nonneg w := Finset.sum_nonneg fun v _ => hp.nonneg v
  sum_eq_one := by
    rw [← hp.sum_eq_one]
    have := sum_pushforward_mul hU.labelMap p (fun _ => (1 : ℝ))
    simpa using this
  ppt := by
    -- `T ∘ Ad_U ∘ E ∘ Ad_U† = Ad_Ū ∘ (T ∘ E) ∘ Ad_U†`
    have h := hp.ppt.conj_comp (Uᴴ)ᵀ Uᴴ
    refine (show (fun X : Op ι => (pauliChannel (pushforward hU.labelMap p) X)ᵀ) =
      fun X => (Uᴴ)ᵀ * (pauliChannel p (Uᴴ * X * Uᴴᴴ))ᵀ * ((Uᴴ)ᵀ)ᴴ from ?_) ▸ h
    funext X
    have hX : X = U * (Uᴴ * X * U) * Uᴴ := by
      simp only [← Matrix.mul_assoc, hU.mul_conjTranspose_self, Matrix.one_mul]
      rw [Matrix.mul_assoc, hU.mul_conjTranspose_self, Matrix.mul_one]
    rw [conjTranspose_conjTranspose]
    conv_lhs => rw [hX, ← hU.conj_pauliChannel]
    rw [transpose_mul, transpose_mul, ← Matrix.mul_assoc]
    congr 1
    ext i j
    simp

/-- **Theorem 1 (ii)** of arXiv:2611.34872: `B_n` is closed under Clifford unitaries. -/
theorem conj_mem_boundSet {U : Op ι} (hU : IsClifford U) {ρ : Op ι} (hρ : ρ ∈ boundSet ι) :
    U * ρ * Uᴴ ∈ boundSet ι := by
  have himg : conjLin U '' pptOutputs ι ⊆ pptOutputs ι := by
    rintro _ ⟨_, ⟨p, ω, hp, hω, rfl⟩, rfl⟩
    exact ⟨pushforward hU.labelMap p, U * ω * Uᴴ, hU.isPPTPauli_pushforward hp,
      hω.conj hU.conjTranspose_mul_self, hU.conj_pauliChannel p ω⟩
  have : conjLin U ρ ∈ conjLin U '' boundSet ι := ⟨ρ, hρ, rfl⟩
  rw [boundSet, LinearMap.image_convexHull] at this
  exact convexHull_mono himg this

/-! ### Kraus maps with an arbitrary finite index -/

theorem IsKraus.of_fintype {α β R : Type*} [Fintype α] [Fintype β] [Fintype R]
    {f : Matrix α α ℂ → Matrix β β ℂ} (K : R → Matrix β α ℂ)
    (h : ∀ X, f X = ∑ r, K r * X * (K r)ᴴ) : IsKraus f := by
  classical
  refine ⟨Fintype.card R, fun i => K ((Fintype.equivFin R).symm i), fun X => ?_⟩
  rw [h]
  exact (Fintype.sum_equiv (Fintype.equivFin R) _ _ fun r => by simp).trans rfl

/-! ### Sums over Pauli labels and the character sum -/

/-- A sum over binary symplectic vectors is a double sum over their `x` and `z` parts. -/
theorem sum_symp {M : Type*} [AddCommMonoid M] (g : Symp ι F2 → M) :
    ∑ v, g v = ∑ x : ι → F2, ∑ z : ι → F2, g (Symp.mk x z) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun v => (Symp.x v, Symp.z v)
      invFun := fun xz => Symp.mk xz.1 xz.2
      left_inv := fun v => Symp.mk_x_z v
      right_inv := fun xz => by simp } _ _ fun v => by simp

/-- The character sum `∑_b (-1)^{b · v} = 2^n [v = 0]`. -/
theorem sum_neg_one_pow_dotProduct {κ : Type*} [Fintype κ] [DecidableEq κ] (v : κ → F2) :
    ∑ b : κ → F2, (-1 : ℂ) ^ (b ⬝ᵥ v).val =
      if v = 0 then (2 : ℂ) ^ Fintype.card κ else 0 := by
  classical
  split_ifs with hv
  · subst hv
    simp
  · obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    have h1 : (Pi.single i (1 : F2)) ⬝ᵥ v = 1 := by
      rw [single_dotProduct, one_mul]
      exact F2.eq_one_of_ne_zero hi
    set T := ∑ b : κ → F2, (-1 : ℂ) ^ (b ⬝ᵥ v).val
    have hT : T = -T := by
      calc T = ∑ b : κ → F2, (-1 : ℂ) ^ ((b + Pi.single i 1) ⬝ᵥ v).val :=
            (Fintype.sum_equiv (Equiv.addRight (Pi.single i 1)) _ _ fun _ => rfl).symm
        _ = -T := by
          simp only [add_dotProduct, neg_one_pow_val_add, h1,
            show (1 : ZMod 2).val = 1 from rfl, pow_one, mul_neg_one, Finset.sum_neg_distrib, T]
    have : (2 : ℂ) * T = 0 := by linear_combination hT
    simpa using this

/-! ### The fully dephasing channel and the all-zero state -/

/-- A Pauli matrix without `X` part is diagonal. -/
theorem pauli_of_x_eq_zero (z : ι → F2) :
    pauli (Symp.mk 0 z) = diagonal fun s => (-1) ^ (z ⬝ᵥ s).val := by
  have hY : Pauli.numY (Symp.mk (0 : ι → F2) z) = 0 := by
    simp [Pauli.numY]
  ext t s
  rw [pauli_apply, hY, diagonal_apply]
  by_cases h : t = s <;> simp [h]

/-- The error rates of the fully dephasing channel `Δ^{⊗n}`: uniform on the `Z`-type Pauli
operators. -/
noncomputable def dephasing (ι : Type*) [Fintype ι] (v : Symp ι F2) : ℝ :=
  if Symp.x v = 0 then ((2 : ℝ) ^ Fintype.card ι)⁻¹ else 0

/-- The fully dephasing channel keeps the diagonal of its input. -/
theorem pauliChannel_dephasing (X : Op ι) :
    pauliChannel (dephasing ι) X = diagonal fun s => X s s := by
  rw [pauliChannel, sum_symp]
  have hx : ∀ x : ι → F2, ∑ z : ι → F2, (dephasing ι (Symp.mk x z) : ℂ) •
      (pauli (Symp.mk x z) * X * pauli (Symp.mk x z)) =
      if x = 0 then ∑ z : ι → F2, ((2 : ℂ) ^ Fintype.card ι)⁻¹ •
        (pauli (Symp.mk 0 z) * X * pauli (Symp.mk 0 z)) else 0 := by
    intro x
    by_cases h : x = 0
    · subst h; simp [dephasing]
    · simp [dephasing, h]
  simp only [hx, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ext t s
  simp only [Matrix.sum_apply, Matrix.smul_apply, pauli_of_x_eq_zero, diagonal_mul,
    mul_diagonal, smul_eq_mul, diagonal_apply]
  have : ∀ z : ι → F2, (-1 : ℂ) ^ (z ⬝ᵥ t).val * X t s * (-1) ^ (z ⬝ᵥ s).val =
      (-1) ^ (z ⬝ᵥ (t + s)).val * X t s := by
    intro z; rw [dotProduct_add, neg_one_pow_val_add]; ring
  simp only [this, ← Finset.mul_sum, ← Finset.sum_mul, sum_neg_one_pow_dotProduct]
  have hts : t + s = 0 ↔ t = s := by
    constructor
    · intro h; funext i; have := congrFun h i
      simp only [Pi.add_apply, Pi.zero_apply] at this
      revert this; generalize t i = a; generalize s i = b; revert a b; decide
    · rintro rfl; funext i; simp [CharTwo.add_self_eq_zero]
  by_cases h : t = s
  · subst h; simp [hts.2 rfl]
  · simp [h, mt hts.1 h]

theorem isPPTPauli_dephasing : IsPPTPauli (dephasing ι) where
  nonneg v := by unfold dephasing; split_ifs <;> positivity
  sum_eq_one := by
    rw [sum_symp, Finset.sum_comm]
    have h : ∀ y : ι → F2, ∑ x : ι → F2, dephasing ι (Symp.mk x y) =
        ((2 : ℝ) ^ Fintype.card ι)⁻¹ := by
      intro y
      rw [Finset.sum_eq_single 0]
      · simp [dephasing]
      · intro b _ hb; simp [dephasing, hb]
      · simp
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  ppt := by
    refine IsKraus.of_fintype (fun s : ι → F2 => Matrix.single s s (1 : ℂ)) fun X => ?_
    rw [pauliChannel_dephasing, diagonal_transpose]
    simp only [conjTranspose_single, star_one, single_mul_mul_single, one_mul, mul_one]
    ext t u
    rw [Matrix.sum_apply, diagonal_apply, Finset.sum_eq_single t]
    · by_cases h : t = u <;> simp [h]
    · intro b _ hb; simp only [Matrix.single_apply]; split_ifs with h1
      · exact absurd h1.1 hb
      · rfl
    · simp

/-- The all-zero state `|0…0⟩⟨0…0|`. -/
noncomputable def zeroState (ι : Type*) [Fintype ι] [DecidableEq ι] : Op ι :=
  Matrix.single 0 0 1

theorem isState_zeroState : IsState (zeroState ι) := by
  refine ⟨?_, by simp [zeroState]⟩
  have : zeroState ι = vecMulVec (Pi.single 0 1) (star (Pi.single 0 1)) := by
    ext t s
    simp [zeroState, vecMulVec_apply, Matrix.single_apply, Pi.single_apply]
    by_cases h : t = 0 <;> by_cases h' : s = 0 <;> simp [h, h', eq_comm]
  rw [this]
  exact posSemidef_vecMulVec_self_star _

theorem zeroState_mem_pptOutputs : zeroState ι ∈ pptOutputs ι := by
  refine ⟨dephasing ι, zeroState ι, isPPTPauli_dephasing, isState_zeroState, ?_⟩
  rw [pauliChannel_dephasing]
  ext t s
  by_cases h : t = s
  · subst h; rw [diagonal_apply_eq]
  · rw [diagonal_apply_ne _ h]; simp only [zeroState, Matrix.single_apply]
    split_ifs with h1
    · exact absurd (h1.1.symm.trans h1.2) h
    · rfl

/-- The pure stabilizer states: Clifford images of the all-zero state. -/
def pureStab (ι : Type*) [Fintype ι] [DecidableEq ι] : Set (Op ι) :=
  {ρ | ∃ U, IsClifford U ∧ ρ = U * zeroState ι * Uᴴ}

/-- The stabilizer polytope `STAB_n`: the convex hull of the pure stabilizer states. -/
noncomputable def stabSet (ι : Type*) [Fintype ι] [DecidableEq ι] : Set (Op ι) :=
  convexHull ℝ (pureStab ι)

/-- **Theorem 1 (vi)**, first part, of arXiv:2611.34872: `STAB_n ⊆ B_n`. -/
theorem stabSet_subset_boundSet : stabSet ι ⊆ boundSet ι := by
  refine convexHull_min ?_ convex_boundSet
  rintro _ ⟨U, hU, rfl⟩
  exact conj_mem_boundSet hU (subset_boundSet zeroState_mem_pptOutputs)

end BoundMagic
