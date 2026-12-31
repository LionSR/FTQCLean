/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.BoundMagicQudit.StabPrime

/-!
# Multi-qudit converse to the Veitch–Ferrie–Gross–Emerson conjecture

`FTQCLean.Quantum.BoundMagicQudit.Gap` proves a fidelity gap for Wigner-negative bound-magic
states against pure targets that are not eigenvectors of any nontrivial Weyl operator, and
`FTQCLean.Quantum.BoundMagicQudit.StabPrime` removes that hypothesis for a single qudit of odd
prime dimension. On several qudits, however, a non-stabilizer pure state can still be an
eigenvector of a nontrivial Weyl operator (for example `|ψ⟩ ⊗ |0⟩` with `|ψ⟩` magic).

This file closes that gap for every finite register of qudits of odd prime dimension `d`:

* **Clifford closure operations**: `IsClifford.one`, `IsClifford.conjTranspose`,
  `IsClifford.tensor`, `IsClifford.relabel`, single-wire Clifford embeddings (`wireOp`), and
  invertible linear basis permutations (`permOp`, `elimZEquiv`).
* **Reduction of nontrivial Weyl operators to a single-wire `Z` power**
  (`exists_clifford_conj_single_Z`): for odd prime `d` and any nonzero Weyl label `u`, some
  multi-qudit Clifford conjugates `W_u` to a phase times `Z_i^r` (`r ≠ 0`) on one wire `i`.
* **Register-peeling reduction** (`exists_clifford_peel_unit`): every multi-qudit non-stabilizer
  pure state that is a nontrivial Weyl eigenvector is Clifford-equivalent (after relabelling) to
  `ψ' ⊗ |x₀⟩` with `ψ'` a non-stabilizer pure state on one fewer qudit.
* **Pure states of `B_n` are stabilizer states** (`proj_mem_boundSet_iff_pureStab`): for every
  odd prime `d` and every finite register `κ`, a pure state lies in `boundSet d κ` if and only
  if it lies in `pureStab d κ` (arXiv:2611.41046, Lemma 2, for all `n` qudits).
* **Multi-qudit fidelity gap and VFGE counterexample**
  (`exists_fidelity_gap_mem_boundSet`, `Reach.exists_fidelity_gap_of_not_pureStab`,
  `wigner_negative_not_distillable_prime_all`, `wigner_negative_exact_not_distillable_prime_all`):
  for every odd prime `d ≥ 5`, there is a single-qudit state `σ` with `W_σ(0) = -1/(4d)` that
  cannot be distilled (asymptotically or exactly) to **any** multi-qudit pure non-stabilizer
  state on any finite register `κ`, verifying the full multi-qudit claim of Luo
  (arXiv:2611.41046, Section 4) against the conjecture of Veitch–Ferrie–Gross–Emerson
  (New J. Phys. 14, 113011 (2012), arXiv:1201.1256v4, Section V).

## Scope

* Composite odd dimensions `d` (where `ZMod d` has zero divisors) and `d = 3` (where the
  Wigner-negative bound-magic example `σ` is not constructed) remain outside the scope of this
  file; note that `exists_fidelity_gap_mem_boundSet`, `proj_mem_boundSet_iff_pureStab`, and
  `Reach.exists_fidelity_gap_of_not_pureStab` hold for every odd prime `d ≥ 3`.
-/

open Matrix
open scoped ComplexOrder
open BoundMagic

namespace BoundMagicQudit

universe u

variable {d : ℕ} [NeZero d]

/-! ### Helper lemmas on Weyl labels, `boundSet`, and relabelling -/

section RectHelpers

theorem fidelity_conj_isometry {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    {A : Matrix β α ℂ} (hA : Aᴴ * A = 1) (X : Matrix α α ℂ) (v : α → ℂ) :
    star (A *ᵥ v) ⬝ᵥ (A * X * Aᴴ) *ᵥ (A *ᵥ v) = star v ⬝ᵥ X *ᵥ v := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  simp only [← Matrix.mul_assoc]
  rw [hA, Matrix.one_mul, Matrix.mul_assoc X, hA, Matrix.mul_one]

theorem proj_mulVec_rect {α β : Type*} [Fintype α] (A : Matrix β α ℂ) (v : α → ℂ) :
    proj (A *ᵥ v) = A * proj v * Aᴴ := by
  rw [proj, proj, star_mulVec, mul_vecMulVec, vecMulVec_mul]

end RectHelpers

section BasicHelpers

variable {ι κ κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype κ'] [DecidableEq κ']

omit [DecidableEq κ] in
/-- Two Weyl operators that are scalar multiples of each other have the same label. -/
theorem eq_of_weyl_eq_smul {v w : Lab d κ} {c : ℂ}
    (h : weyl v = c • weyl w) : v = w := by
  classical
  have h0 : (weyl v) v.1 0 = (c • weyl w) v.1 0 := congrFun (congrFun h v.1) 0
  simp only [weyl_apply, zero_add, dotProduct_zero, chi_zero, ite_true, Matrix.smul_apply,
    smul_eq_mul] at h0
  have hv1 : v.1 = w.1 := by
    by_contra hne
    rw [ite_eq_right hne, mul_zero] at h0
    exact one_ne_zero h0
  have hc1 : c = 1 := by
    simp only [hv1, ↓reduceIte, mul_one] at h0
    exact h0.symm
  ext j
  · exact congrFun hv1 j
  · have hj := congrFun (congrFun h (Pi.single j 1 + v.1)) (Pi.single j 1)
    simp only [weyl_apply, hv1, ite_true, Matrix.smul_apply, hc1, one_smul] at hj
    have hd : ∀ b : κ → ZMod d, b ⬝ᵥ Pi.single j (1 : ZMod d) = b j := by
      intro b
      simp [dotProduct, Pi.single_apply]
    rw [hd, hd] at hj
    exact ZMod.injective_stdAddChar hj

/-- Every element of `boundSet d κ` is positive semidefinite. -/
theorem posSemidef_of_mem_boundSet {ρ : Op d κ} (hρ : ρ ∈ boundSet d κ) : ρ.PosSemidef := by
  have hconv : Convex ℝ {X : Op d κ | X.PosSemidef} := by
    intro X hX Y hY a b ha hb _
    change (a • X + b • Y).PosSemidef
    rw [← Complex.coe_smul, ← Complex.coe_smul]
    exact (hX.smul (by exact_mod_cast ha)).add (hY.smul (by exact_mod_cast hb))
  refine convexHull_min ?_ hconv hρ
  rintro _ ⟨p, ω, hp, hω, rfl⟩
  exact (IsState.weylChannel hp hω).1

omit [NeZero d] [DecidableEq κ] [DecidableEq κ'] in
theorem conjTranspose_relabelMat (e : κ ≃ κ') :
    (relabelMat d e)ᴴ = relabelMat d e.symm := by
  ext s t
  simp only [conjTranspose_apply, relabelMat, Matrix.of_apply]
  have hiff : s = t ∘ e ↔ t = s ∘ e.symm :=
    ⟨fun h => by funext i; simp [h], fun h => by funext i; simp [h]⟩
  by_cases hs : s = t ∘ e
  · rw [ite_eq_left hs, ite_eq_left (hiff.1 hs), star_one]
  · rw [ite_eq_right hs, ite_eq_right (mt hiff.2 hs), star_zero]

omit [Fintype κ'] [DecidableEq κ'] in
theorem relabelMat_mulVec_apply (e : κ ≃ κ') (φ : (κ → ZMod d) → ℂ) (t : κ' → ZMod d) :
    (relabelMat d e *ᵥ φ) t = φ (t ∘ e) := by
  rw [mulVec, dotProduct, Finset.sum_eq_single (t ∘ e)]
  · simp [relabelMat]
  · intro s _ hs; simp [relabelMat, hs]
  · simp

omit [DecidableEq κ'] in
theorem zeroState_eq_relabel (e : κ ≃ κ') :
    relabelMat d e * zeroState d κ * (relabelMat d e)ᴴ = zeroState d κ' := by
  classical
  ext t t'
  rw [relabelMat_mul_mul_conjTranspose_apply, zeroState, zeroState, Matrix.single_apply,
    Matrix.single_apply]
  have hz : ∀ u : κ' → ZMod d, (0 : κ → ZMod d) = u ∘ e ↔ (0 : κ' → ZMod d) = u := fun u =>
    ⟨fun h => funext fun j => by simpa using congrFun h (e.symm j),
     fun h => by rw [← h]; rfl⟩
  simp only [hz]

omit [NeZero d] [DecidableEq ι] [DecidableEq κ] in
theorem tensorOp_zeroState :
    tensorOp (zeroState d ι) (zeroState d κ) = zeroState d (ι ⊕ κ) := by
  have h0 : Sum.elim (0 : ι → ZMod d) (0 : κ → ZMod d) = 0 := by
    funext x; cases x <;> rfl
  rw [zeroState, zeroState, zeroState, ← h0, single_elim]

/-- On an empty register every unit vector defines the unique pure stabilizer state. -/
theorem proj_mem_pureStab_of_isEmpty [IsEmpty κ] {ψ : (κ → ZMod d) → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) : proj ψ ∈ pureStab d κ := by
  have h1 : IsClifford (1 : Op d κ) := by
    have := isClifford_weyl (d := d) (ι := κ) 0
    rwa [weyl_zero] at this
  refine ⟨1, h1, ?_⟩
  rw [Matrix.one_mul, conjTranspose_one, Matrix.mul_one]
  have h0 : star (ψ 0) * ψ 0 = 1 := by
    rw [← hψ, dotProduct, Finset.sum_eq_single (0 : κ → ZMod d)
      (fun s _ hs => absurd (Subsingleton.elim s 0) hs) (fun h => absurd (Finset.mem_univ 0) h)]
    rfl
  ext s t
  rw [Subsingleton.elim s 0, Subsingleton.elim t 0]
  simp only [proj, vecMulVec_apply, Pi.star_apply, zeroState, Matrix.single_apply,
    and_self, ↓reduceIte]
  rw [mul_comm, h0]

theorem nonempty_of_not_pureStab {ψ : (κ → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (hns : proj ψ ∉ pureStab d κ) : Nonempty κ := by
  by_contra h
  have : IsEmpty κ := not_nonempty_iff.mp h
  exact hns (proj_mem_pureStab_of_isEmpty hψ)

end BasicHelpers

/-! ### Multi-qudit Clifford group closure operations -/

section CliffordOps

variable {ι κ κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype κ'] [DecidableEq κ']

theorem IsClifford.one : IsClifford (1 : Op d κ) := by
  have := isClifford_weyl (d := d) (ι := κ) 0
  rwa [weyl_zero] at this

theorem IsClifford.labelMap_injective {U : Op d κ} (hU : IsClifford U) :
    Function.Injective hU.labelMap := by
  intro v₁ v₂ hEq
  obtain ⟨c₁, hc₁, h₁⟩ := (hU.conj_weyl v₁).choose_spec
  obtain ⟨c₂, hc₂, h₂⟩ := (hU.conj_weyl v₂).choose_spec
  change U * weyl v₁ * Uᴴ = c₁ • weyl (hU.labelMap v₁) at h₁
  change U * weyl v₂ * Uᴴ = c₂ • weyl (hU.labelMap v₂) at h₂
  rw [hEq] at h₁
  have hconj : U * weyl v₁ * Uᴴ = (c₁ * star c₂) • (U * weyl v₂ * Uᴴ) := by
    rw [h₁, h₂, smul_smul, mul_assoc, hc₂, mul_one]
  have hweyl : weyl v₁ = (c₁ * star c₂) • weyl v₂ := by
    have := congrArg (fun M => Uᴴ * M * U) hconj
    simp only [Matrix.mul_smul, Matrix.smul_mul] at this
    have hsimp : ∀ M : Op d κ, Uᴴ * (U * M * Uᴴ) * U = M := fun M => by
      simp only [← Matrix.mul_assoc, hU.conjTranspose_mul_self, Matrix.one_mul]
      rw [Matrix.mul_assoc M, hU.conjTranspose_mul_self, Matrix.mul_one]
    rwa [hsimp, hsimp] at this
  exact eq_of_weyl_eq_smul hweyl

theorem IsClifford.conjTranspose {U : Op d κ} (hU : IsClifford U) : IsClifford Uᴴ where
  conjTranspose_mul_self := by rw [conjTranspose_conjTranspose]; exact hU.mul_conjTranspose_self
  mul_conjTranspose_self := by rw [conjTranspose_conjTranspose]; exact hU.conjTranspose_mul_self
  conj_weyl w := by
    have hsurj := Finite.surjective_of_injective hU.labelMap_injective
    obtain ⟨v, hv⟩ := hsurj w
    obtain ⟨c, hc, h⟩ := (hU.conj_weyl v).choose_spec
    change U * weyl v * Uᴴ = c • weyl (hU.labelMap v) at h
    rw [hv] at h
    refine ⟨v, star c, ?_, ?_⟩
    · rw [star_star, mul_comm]; exact hc
    · rw [conjTranspose_conjTranspose]
      have := congrArg (fun M => star c • (Uᴴ * M * U)) h
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hc, one_smul] at this
      have hsimp : Uᴴ * (U * weyl v * Uᴴ) * U = weyl v := by
        simp only [← Matrix.mul_assoc, hU.conjTranspose_mul_self, Matrix.one_mul]
        rw [Matrix.mul_assoc (weyl v), hU.conjTranspose_mul_self, Matrix.mul_one]
      rw [hsimp] at this
      exact this.symm

theorem IsClifford.tensor {U : Op d ι} {V : Op d κ} (hU : IsClifford U) (hV : IsClifford V) :
    IsClifford (tensorOp U V) where
  conjTranspose_mul_self := by
    rw [conjTranspose_tensorOp, tensorOp_mul, hU.conjTranspose_mul_self, hV.conjTranspose_mul_self,
      tensorOp_one]
  mul_conjTranspose_self := by
    rw [conjTranspose_tensorOp, tensorOp_mul, hU.mul_conjTranspose_self, hV.mul_conjTranspose_self,
      tensorOp_one]
  conj_weyl u := by
    obtain ⟨w₁, c₁, hc₁, h₁⟩ := hU.conj_weyl (leftLab u)
    obtain ⟨w₂, c₂, hc₂, h₂⟩ := hV.conj_weyl (rightLab u)
    refine ⟨joinLab w₁ w₂, c₁ * c₂, ?_, ?_⟩
    · rw [star_mul', show star c₁ * star c₂ * (c₁ * c₂) = (star c₁ * c₁) * (star c₂ * c₂) by ring,
        hc₁, hc₂, one_mul]
    · rw [← joinLab_left_right u, weyl_joinLab, conjTranspose_tensorOp, tensorOp_mul,
        tensorOp_mul, h₁, h₂, tensorOp_smul_left, tensorOp_smul_right, smul_smul, weyl_joinLab]

theorem IsClifford.relabel (e : κ ≃ κ') {U : Op d κ} (hU : IsClifford U) :
    IsClifford (relabelMat d e * U * (relabelMat d e)ᴴ) where
  conjTranspose_mul_self := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (relabelMat d e)ᴴ (relabelMat d e), conjTranspose_relabelMat_mul,
      Matrix.one_mul, ← Matrix.mul_assoc Uᴴ U, hU.conjTranspose_mul_self, Matrix.one_mul,
      relabelMat_mul_conjTranspose]
  mul_conjTranspose_self := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (relabelMat d e)ᴴ (relabelMat d e), conjTranspose_relabelMat_mul,
      Matrix.one_mul, ← Matrix.mul_assoc U Uᴴ, hU.mul_conjTranspose_self, Matrix.one_mul,
      relabelMat_mul_conjTranspose]
  conj_weyl v := by
    obtain ⟨w, c, hc, h⟩ := hU.conj_weyl (relabelLab e.symm v)
    refine ⟨relabelLab e w, c, hc, ?_⟩
    have hv : weyl v = relabelMat d e * weyl (relabelLab e.symm v) * (relabelMat d e)ᴴ := by
      rw [relabelMat_mul_weyl, relabelLab_symm']
    rw [hv]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (relabelMat d e)ᴴ (relabelMat d e), conjTranspose_relabelMat_mul,
      Matrix.one_mul, ← Matrix.mul_assoc (relabelMat d e)ᴴ (relabelMat d e),
      conjTranspose_relabelMat_mul, Matrix.one_mul,
      ← Matrix.mul_assoc U (weyl (relabelLab e.symm v)),
      ← Matrix.mul_assoc (U * weyl (relabelLab e.symm v)) Uᴴ, h,
      Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, relabelMat_mul_weyl]

/-! ### Single-wire Clifford embedding -/

/-- Splitting wire `i` off the register `κ` as `{j // j ≠ i} ⊕ Unit`. -/
def splitEquiv (i : κ) : κ ≃ {j : κ // j ≠ i} ⊕ Unit where
  toFun j := if h : j = i then Sum.inr () else Sum.inl ⟨j, h⟩
  invFun := Sum.elim Subtype.val (fun _ => i)
  left_inv j := by
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  right_inv x := by
    cases x with
    | inl j => simp [j.property]
    | inr u => cases u; simp

/-- Embedding a single-qudit operator `U` on wire `i` of the register `κ`. -/
def wireOp (i : κ) (U : Op d Unit) : Op d κ :=
  relabelMat d (splitEquiv i).symm * tensorOp (1 : Op d {j : κ // j ≠ i}) U *
    (relabelMat d (splitEquiv i).symm)ᴴ

theorem isClifford_wireOp (i : κ) {U : Op d Unit} (hU : IsClifford U) :
    IsClifford (wireOp i U) :=
  (IsClifford.one.tensor hU).relabel (splitEquiv i).symm

theorem wireOp_conj_weyl (i : κ) {U : Op d Unit} {a b : κ → ZMod d} {a' b' : ZMod d} {c : ℂ}
    (hU : U * weyl (lab1 (a i) (b i)) * Uᴴ = c • weyl (lab1 a' b')) :
    wireOp i U * weyl (a, b) * (wireOp i U)ᴴ =
      c • weyl (Function.update a i a', Function.update b i b') := by
  let e := splitEquiv i
  let vRest : Lab d {j : κ // j ≠ i} := (fun j => a j.val, fun j => b j.val)
  have hrel : relabelLab e (a, b) = joinLab vRest (lab1 (a i) (b i)) := by
    ext x <;> cases x with
    | inl j => simp [relabelLab, joinLab, vRest, e, splitEquiv]
    | inr u => cases u; simp [relabelLab, joinLab, lab1, k, e, splitEquiv]
  have hrel' : relabelLab e.symm (joinLab vRest (lab1 a' b')) =
      (Function.update a i a', Function.update b i b') := by
    ext j
    · by_cases hj : j = i
      · subst hj; simp [relabelLab, joinLab, lab1, k, e, splitEquiv]
      · simp [relabelLab, joinLab, vRest, e, splitEquiv, hj]
    · by_cases hj : j = i
      · subst hj; simp [relabelLab, joinLab, lab1, k, e, splitEquiv]
      · simp [relabelLab, joinLab, vRest, e, splitEquiv, hj]
  have hw : weyl (a, b) = relabelMat d e.symm * weyl (joinLab vRest (lab1 (a i) (b i))) *
      (relabelMat d e.symm)ᴴ := by
    rw [← hrel, relabelMat_mul_weyl, relabelLab_symm]
  rw [wireOp, hw]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (relabelMat d e.symm)ᴴ (relabelMat d e.symm),
    conjTranspose_relabelMat_mul, Matrix.one_mul,
    ← Matrix.mul_assoc (relabelMat d e.symm)ᴴ (relabelMat d e.symm),
    conjTranspose_relabelMat_mul, Matrix.one_mul,
    weyl_joinLab,
    ← Matrix.mul_assoc (tensorOp 1 U), ← Matrix.mul_assoc (tensorOp 1 U * tensorOp _ _),
    conjTranspose_tensorOp, tensorOp_mul, tensorOp_mul, conjTranspose_one, Matrix.one_mul,
    Matrix.mul_one, hU, tensorOp_smul_right, ← weyl_joinLab,
    Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, relabelMat_mul_weyl, hrel']

/-! ### Linear basis-permutation Cliffords -/

/-- The permutation matrix `|s⟩ ↦ |e s⟩` of a bijection `e` of basis configurations. -/
def permOp (e : (κ → ZMod d) ≃ (κ → ZMod d)) : Op d κ :=
  Matrix.of fun t s => if t = e s then 1 else 0

theorem conjTranspose_permOp_mul (e : (κ → ZMod d) ≃ (κ → ZMod d)) :
    (permOp e)ᴴ * permOp e = 1 := by
  ext s s'
  simp only [Matrix.mul_apply, conjTranspose_apply, permOp, Matrix.of_apply]
  rw [Finset.sum_eq_single (e s)]
  · by_cases h : s = s'
    · subst h; simp
    · have he : e s ≠ e s' := fun h' => h (e.injective h')
      simp [h, he]
  · intro t _ ht; simp [ht]
  · simp

theorem permOp_mul_conjTranspose (e : (κ → ZMod d) ≃ (κ → ZMod d)) :
    permOp e * (permOp e)ᴴ = 1 := by
  ext t t'
  simp only [Matrix.mul_apply, conjTranspose_apply, permOp, Matrix.of_apply]
  rw [Finset.sum_eq_single (e.symm t)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
    by_cases h : t = t'
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro s _ hs
    have : t ≠ e s := fun h => hs (by rw [h, Equiv.symm_apply_apply])
    simp [this]
  · simp

theorem permOp_conj_weyl (e : (κ → ZMod d) ≃ (κ → ZMod d))
    (hadd : ∀ s₁ s₂, e (s₁ + s₂) = e s₁ + e s₂)
    (eDual : (κ → ZMod d) → (κ → ZMod d))
    (hdual : ∀ c t, c ⬝ᵥ e.symm t = eDual c ⬝ᵥ t) (v : Lab d κ) :
    permOp e * weyl v * (permOp e)ᴴ = weyl (e v.1, eDual v.2) := by
  ext t t'
  simp only [Matrix.mul_apply, conjTranspose_apply, permOp, Matrix.of_apply]
  rw [Finset.sum_eq_single (e.symm t')]
  · rw [Finset.sum_eq_single (e.symm t)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul, star_one, mul_one, weyl_apply]
      have hiff : e.symm t = e.symm t' + v.1 ↔ t = t' + e v.1 := by
        constructor
        · intro h
          have := congrArg e h
          rwa [Equiv.apply_symm_apply, hadd, Equiv.apply_symm_apply] at this
        · intro h
          apply e.injective
          rw [Equiv.apply_symm_apply, hadd, Equiv.apply_symm_apply, h]
      rw [hdual]
      simp only [hiff]
    · intro y _ hy
      have : t ≠ e y := fun h => hy (by rw [h, Equiv.symm_apply_apply])
      simp [this]
    · simp
  · intro x _ hx
    have : t' ≠ e x := fun h => hx (by rw [h, Equiv.symm_apply_apply])
    simp [this]
  · simp

theorem isClifford_permOp (e : (κ → ZMod d) ≃ (κ → ZMod d))
    (hadd : ∀ s₁ s₂, e (s₁ + s₂) = e s₁ + e s₂)
    (eDual : (κ → ZMod d) → (κ → ZMod d))
    (hdual : ∀ c t, c ⬝ᵥ e.symm t = eDual c ⬝ᵥ t) :
    IsClifford (permOp e) where
  conjTranspose_mul_self := conjTranspose_permOp_mul e
  mul_conjTranspose_self := permOp_mul_conjTranspose e
  conj_weyl v := ⟨(e v.1, eDual v.2), 1, by simp, by
    rw [one_smul]; exact permOp_conj_weyl e hadd eDual hdual v⟩

/-- Elementary invertible linear map sending `b ⬝ᵥ s` to coordinate `i`, so its dual sends `b`
to `Pi.single i (b i)`. -/
def elimZEquiv [Fact d.Prime] (b : κ → ZMod d) (i : κ) (hb : b i ≠ 0) :
    (κ → ZMod d) ≃ (κ → ZMod d) where
  toFun s j := if j = i then (b i)⁻¹ * (b ⬝ᵥ s) else s j
  invFun t j := if j = i then t i - (b i)⁻¹ * ∑ k ∈ Finset.univ.erase i, b k * t k else t j
  left_inv s := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [↓reduceIte]
      have hdot : b ⬝ᵥ s = b j * s j + ∑ k ∈ Finset.univ.erase j, b k * s k := by
        simp [dotProduct]
      have hsum : ∑ k ∈ Finset.univ.erase j, b k * (if k = j then (b j)⁻¹ * (b ⬝ᵥ s) else s k) =
          ∑ k ∈ Finset.univ.erase j, b k * s k :=
        Finset.sum_congr rfl fun k hk => by rw [ite_eq_right (Finset.ne_of_mem_erase hk)]
      rw [hsum, hdot, mul_add, add_sub_cancel_right, inv_mul_cancel_left₀ hb]
    · simp [hj]
  right_inv t := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [↓reduceIte]
      have hdot : b ⬝ᵥ (fun k => if k = j then
            t j - (b j)⁻¹ * ∑ l ∈ Finset.univ.erase j, b l * t l else t k) = b j * t j := by
        rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        simp only [↓reduceIte]
        have hsum : ∑ k ∈ Finset.univ.erase j, b k * (if k = j then
              t j - (b j)⁻¹ * ∑ l ∈ Finset.univ.erase j, b l * t l else t k) =
            ∑ k ∈ Finset.univ.erase j, b k * t k :=
          Finset.sum_congr rfl fun k hk => by rw [ite_eq_right (Finset.ne_of_mem_erase hk)]
        rw [hsum, mul_sub, ← mul_assoc, mul_inv_cancel₀ hb, one_mul, sub_add_cancel]
      rw [hdot, inv_mul_cancel_left₀ hb]
    · simp [hj]

omit [NeZero d] in
theorem elimZEquiv_add [Fact d.Prime] (b : κ → ZMod d) (i : κ) (hb : b i ≠ 0)
    (s₁ s₂ : κ → ZMod d) :
    elimZEquiv b i hb (s₁ + s₂) = elimZEquiv b i hb s₁ + elimZEquiv b i hb s₂ := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [elimZEquiv, Equiv.coe_fn_mk, Pi.add_apply, ↓reduceIte, dotProduct_add, mul_add]
  · simp [elimZEquiv, hj]

/-- The dual linear map of `(elimZEquiv b i hb).symm`. -/
def elimZDual [Fact d.Prime] (b : κ → ZMod d) (i : κ) (c : κ → ZMod d) : κ → ZMod d :=
  fun k => if k = i then c i else c k - c i * (b i)⁻¹ * b k

omit [NeZero d] in
theorem elimZEquiv_dual [Fact d.Prime] (b : κ → ZMod d) (i : κ) (hb : b i ≠ 0)
    (c t : κ → ZMod d) :
    c ⬝ᵥ (elimZEquiv b i hb).symm t = elimZDual b i c ⬝ᵥ t := by
  simp only [dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [elimZEquiv, Equiv.coe_fn_symm_mk, elimZDual, ↓reduceIte]
  have h1 : ∑ k ∈ Finset.univ.erase i, c k * (if k = i then
        t i - (b i)⁻¹ * ∑ l ∈ Finset.univ.erase i, b l * t l else t k) =
      ∑ k ∈ Finset.univ.erase i, c k * t k :=
    Finset.sum_congr rfl fun k hk => by rw [ite_eq_right (Finset.ne_of_mem_erase hk)]
  have h2 : ∑ k ∈ Finset.univ.erase i, (if k = i then c i else c k - c i * (b i)⁻¹ * b k) * t k =
      ∑ k ∈ Finset.univ.erase i, c k * t k -
        c i * ((b i)⁻¹ * ∑ k ∈ Finset.univ.erase i, b k * t k) := by
    have hcongr : ∑ k ∈ Finset.univ.erase i,
          (if k = i then c i else c k - c i * (b i)⁻¹ * b k) * t k =
        ∑ k ∈ Finset.univ.erase i, (c k * t k - c i * (b i)⁻¹ * (b k * t k)) :=
      Finset.sum_congr rfl fun k hk => by
        rw [ite_eq_right (Finset.ne_of_mem_erase hk)]; ring
    rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_assoc]
  rw [h1, h2]
  ring

omit [NeZero d] [Fintype κ] in
theorem elimZDual_self [Fact d.Prime] (b : κ → ZMod d) (i : κ) (hb : b i ≠ 0) :
    elimZDual b i b = Pi.single i (b i) := by
  funext k
  by_cases hk : k = i
  · subst hk; simp [elimZDual]
  · simp only [elimZDual, hk, ↓reduceIte, Pi.single_eq_of_ne hk]
    rw [mul_inv_cancel₀ hb, one_mul, sub_self]

/-! ### Reducing any nontrivial Weyl operator to a single-wire `Z` power -/

/-- Step 1: clear the `X`-component on a finite set of wires `S` using single-wire Cliffords. -/
theorem exists_clifford_clear_X_on (hp : d.Prime) (h2 : (2 : ZMod d) ≠ 0) :
    ∀ (S : Finset κ) (u : Lab d κ),
      ∃ V : Op d κ, IsClifford V ∧ ∃ w : Lab d κ, ∃ c : ℂ, star c * c = 1 ∧
        V * weyl u * Vᴴ = c • weyl w ∧ ∀ i ∈ S, w.1 i = 0 := by
  have := Fact.mk hp
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro u
    exact ⟨1, IsClifford.one, u, 1, by simp, by simp, by simp⟩
  | @insert j S hj ih =>
    intro u
    obtain ⟨V, hV, w, c, hc, hVw, hS⟩ := ih u
    by_cases hwj : w.1 j = 0
    · refine ⟨V, hV, w, c, hc, hVw, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi'
      · exact hwj
      · exact hS i hi'
    · have hu1 : (w.1 j, w.2 j) ≠ (0, 0) := fun h0 => hwj (Prod.mk.inj h0).1
      obtain ⟨U, hU, b', -, c', hc', hUc⟩ := exists_clifford_conj_Z (isUnit_iff_ne_zero.2 h2) hu1
        (Or.inr (isUnit_iff_ne_zero.2 hwj))
      have hU' : Uᴴ * weyl (lab1 (w.1 j) (w.2 j)) * Uᴴᴴ = c'⁻¹ • weyl (lab1 0 b') := by
        rw [conjTranspose_conjTranspose]
        have h1 := congrArg (fun M => c'⁻¹ • (Uᴴ * M * U)) hUc
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hc',
          one_smul] at h1
        have hsimp : Uᴴ * (U * weyl (lab1 0 b') * Uᴴ) * U = weyl (lab1 0 b') := by
          simp only [← Matrix.mul_assoc, hU.conjTranspose_mul_self, Matrix.one_mul]
          rw [Matrix.mul_assoc (weyl _), hU.conjTranspose_mul_self, Matrix.mul_one]
        rw [hsimp] at h1
        exact h1.symm
      have hc'norm : star c'⁻¹ * c'⁻¹ = 1 := by
        have hnorm : (Uᴴ * weyl (lab1 (w.1 j) (w.2 j)) * Uᴴᴴ)ᴴ *
            (Uᴴ * weyl (lab1 (w.1 j) (w.2 j)) * Uᴴᴴ) = 1 := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc U Uᴴ, hU.mul_conjTranspose_self, Matrix.one_mul,
            ← Matrix.mul_assoc (weyl _)ᴴ (weyl _), conjTranspose_mul_weyl, Matrix.one_mul,
            hU.conjTranspose_mul_self]
        rw [hU', conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          conjTranspose_mul_weyl] at hnorm
        have h00 := congrFun (congrFun hnorm 0) 0
        simpa using h00
      refine ⟨wireOp j Uᴴ * V, (isClifford_wireOp j hU.conjTranspose).mul hV,
        (Function.update w.1 j 0, Function.update w.2 j b'), c * c'⁻¹, ?_, ?_, ?_⟩
      · rw [star_mul', show star c * star c'⁻¹ * (c * c'⁻¹) =
          (star c * c) * (star c'⁻¹ * c'⁻¹) by ring, hc, hc'norm, one_mul]
      · rw [conjTranspose_mul,
          show wireOp j Uᴴ * V * weyl u * (Vᴴ * (wireOp j Uᴴ)ᴴ) =
            wireOp j Uᴴ * (V * weyl u * Vᴴ) * (wireOp j Uᴴ)ᴴ by simp only [Matrix.mul_assoc],
          hVw, Matrix.mul_smul, Matrix.smul_mul, wireOp_conj_weyl j hU', smul_smul]
      · intro i hi
        rcases Finset.mem_insert.1 hi with rfl | hi'
        · simp
        · have hij : i ≠ j := fun h => hj (h ▸ hi')
          simp [hij, hS i hi']

/-- **Every nontrivial multi-qudit Weyl operator is Clifford-conjugate to a single-wire `Z`
power** when `d` is an odd prime: `U W_u U† = c · W_{(0, Pi.single i r)}` with `r ≠ 0`. -/
theorem exists_clifford_conj_single_Z (hp : d.Prime) (h2 : (2 : ZMod d) ≠ 0)
    {u : Lab d κ} (hu : u ≠ 0) :
    ∃ (U : Op d κ) (i : κ) (r : ZMod d) (c : ℂ),
      IsClifford U ∧ r ≠ 0 ∧ star c * c = 1 ∧
      U * weyl u * Uᴴ = c • weyl (0, Pi.single i r) := by
  have := Fact.mk hp
  obtain ⟨V, hV, w, c, hc, hVw, hw1⟩ := exists_clifford_clear_X_on hp h2 Finset.univ u
  have hw1_zero : w.1 = 0 := funext fun i => hw1 i (Finset.mem_univ i)
  have hw_ne : w ≠ 0 := by
    intro hw0
    rw [hw0, weyl_zero] at hVw
    have h1 : weyl u = c • weyl (0 : Lab d κ) := by
      rw [weyl_zero]
      have := congrArg (fun M => Vᴴ * M * V) hVw
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hV.conjTranspose_mul_self] at this
      have hsimp : Vᴴ * (V * weyl u * Vᴴ) * V = weyl u := by
        simp only [← Matrix.mul_assoc, hV.conjTranspose_mul_self, Matrix.one_mul]
        rw [Matrix.mul_assoc (weyl u), hV.conjTranspose_mul_self, Matrix.mul_one]
      rwa [hsimp] at this
    exact hu (eq_of_weyl_eq_smul h1)
  have hw2_ne : w.2 ≠ 0 := fun h0 => hw_ne (Prod.ext hw1_zero h0)
  obtain ⟨i, hi⟩ : ∃ i : κ, w.2 i ≠ 0 := by
    by_contra h; push Not at h; exact hw2_ne (funext h)
  let e := elimZEquiv w.2 i hi
  have heClif : IsClifford (permOp e) :=
    isClifford_permOp e (elimZEquiv_add w.2 i hi) (elimZDual w.2 i) (elimZEquiv_dual w.2 i hi)
  have he0 : e 0 = 0 := by
    funext j; by_cases hj : j = i <;> simp [e, elimZEquiv, hj]
  refine ⟨permOp e * V, i, w.2 i, c, heClif.mul hV, hi, hc, ?_⟩
  rw [conjTranspose_mul,
    show permOp e * V * weyl u * (Vᴴ * (permOp e)ᴴ) =
      permOp e * (V * weyl u * Vᴴ) * (permOp e)ᴴ by simp only [Matrix.mul_assoc],
    hVw, Matrix.mul_smul, Matrix.smul_mul,
    permOp_conj_weyl e (elimZEquiv_add w.2 i hi) (elimZDual w.2 i) (elimZEquiv_dual w.2 i hi),
    hw1_zero, he0, elimZDual_self w.2 i hi]

end CliffordOps

/-! ### Register-peeling reduction for multi-qudit Weyl eigenvectors -/

section Peel

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- An eigenvector of a single-wire `Z` power `W_{(0, Pi.single i r)}` (`r ≠ 0`, `d` prime)
is supported on a single computational basis value on wire `i`. -/
theorem eq_zero_of_single_Z_eigen (hp : d.Prime) {i : κ} {r : ZMod d} (hr : r ≠ 0)
    {φ : (κ → ZMod d) → ℂ} (hφ : star φ ⬝ᵥ φ = 1) {μ : ℂ}
    (h : weyl (0, Pi.single i r) *ᵥ φ = μ • φ) :
    ∃ x₀ : ZMod d, ∀ s : κ → ZMod d, s i ≠ x₀ → φ s = 0 := by
  have := Fact.mk hp
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, φ s₀ ≠ 0 := by
    by_contra hc
    push Not at hc
    have h0 : φ = 0 := funext hc
    rw [h0, dotProduct_zero] at hφ
    exact zero_ne_one hφ
  have hact : ∀ s, chi (r * s i) * φ s = μ * φ s := by
    intro s
    have hs := congrFun h s
    rw [weyl_mulVec_apply, Pi.smul_apply, smul_eq_mul, sub_zero] at hs
    have hdot : Pi.single i r ⬝ᵥ s = r * s i := by
      simp [dotProduct, Pi.single_apply]
    rwa [hdot] at hs
  have hμ : μ = chi (r * s₀ i) := mul_right_cancel₀ hs₀ (hact s₀).symm
  refine ⟨s₀ i, fun s hs => ?_⟩
  have h1 := hact s
  rw [hμ] at h1
  have hsub : (chi (r * s i) - chi (r * s₀ i)) * φ s = 0 := by
    rw [sub_mul, h1, sub_self]
  rcases mul_eq_zero.1 hsub with hchi | h0
  · exfalso
    exact hs (mul_left_cancel₀ hr (ZMod.injective_stdAddChar (sub_eq_zero.1 hchi)))
  · exact h0

/-- **Register-peeling reduction**: if a multi-qudit non-stabilizer pure state `ψ` (odd prime `d`)
is an eigenvector of some nontrivial Weyl operator `W_u`, then some Clifford `U` and wire `i`
split off wire `i` as a computational basis state `|x₀⟩`, leaving a non-stabilizer pure state
`ψ'` on the remaining wires `{j // j ≠ i}`. -/
theorem exists_clifford_peel_unit (hp : d.Prime) (h2 : (2 : ZMod d) ≠ 0)
    {ψ : (κ → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (hns : proj ψ ∉ pureStab d κ)
    {u : Lab d κ} (hu : u ≠ 0) {lam : ℂ} (h : weyl u *ᵥ ψ = lam • ψ) :
    ∃ (i : κ) (U : Op d κ) (x₀ : ZMod d) (ψ' : ({j : κ // j ≠ i} → ZMod d) → ℂ),
      IsClifford U ∧ star ψ' ⬝ᵥ ψ' = 1 ∧ proj ψ' ∉ pureStab d {j : κ // j ≠ i} ∧
      relabelMat d (splitEquiv i) *ᵥ (U *ᵥ ψ) = embed {j : κ // j ≠ i} (k x₀) *ᵥ ψ' := by
  obtain ⟨U, i, r, c, hU, hr, hc, hUc⟩ := exists_clifford_conj_single_Z hp h2 hu
  let φ := U *ᵥ ψ
  have hφ1 : star φ ⬝ᵥ φ = 1 := by
    simp only [φ]
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU.conjTranspose_mul_self, one_mulVec, hψ]
  have hφZ : weyl (0, Pi.single i r) *ᵥ φ = (star c * lam) • φ := by
    have heq : c • (weyl (0, Pi.single i r) *ᵥ φ) = lam • φ := by
      rw [← smul_mulVec, ← hUc]
      simp only [φ, mulVec_mulVec]
      rw [Matrix.mul_assoc (U * weyl u) Uᴴ U, hU.conjTranspose_mul_self, Matrix.mul_one,
        ← mulVec_mulVec, h, mulVec_smul]
    have := congrArg (star c • ·) heq
    rwa [smul_smul, hc, one_smul, smul_smul] at this
  obtain ⟨x₀, hx₀⟩ := eq_zero_of_single_Z_eigen hp hr hφ1 hφZ
  let κ' := {j : κ // j ≠ i}
  let e := splitEquiv i
  let ψ' : (κ' → ZMod d) → ℂ := fun a => φ (Sum.elim a (k x₀) ∘ e)
  have hfactor : relabelMat d e *ᵥ φ = embed κ' (k x₀) *ᵥ ψ' := by
    funext t
    rw [relabelMat_mulVec_apply, mulVec, dotProduct]
    by_cases ht : t ∘ Sum.inr = k x₀
    · rw [Finset.sum_eq_single (t ∘ Sum.inl)]
      · have hteq : t = Sum.elim (t ∘ Sum.inl) (k x₀) := by
          rw [← ht]; exact (Sum.elim_comp_inl_inr t).symm
        rw [embed_apply, ite_eq_left hteq, one_mul]
        dsimp only [ψ']
        rw [← hteq]
      · intro a _ ha
        have : t ≠ Sum.elim a (k x₀) := fun h => ha (by rw [h]; rfl)
        simp [embed_apply, this]
      · simp
    · have hti : (t ∘ e) i ≠ x₀ := by
        intro hEq
        apply ht
        funext u'
        cases u'
        simpa [e, splitEquiv, k] using hEq
      rw [hx₀ (t ∘ e) hti, Finset.sum_eq_zero]
      intro a _
      have : t ≠ Sum.elim a (k x₀) := fun h => ht (by rw [h]; rfl)
      simp [embed_apply, this]
  have hψ'1 : star ψ' ⬝ᵥ ψ' = 1 := by
    have h1 : star (embed κ' (k x₀) *ᵥ ψ') ⬝ᵥ (embed κ' (k x₀) *ᵥ ψ') = star ψ' ⬝ᵥ ψ' := by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_embed_mul_embed]
      simp
    have h2' : star (relabelMat d e *ᵥ φ) ⬝ᵥ (relabelMat d e *ᵥ φ) = star φ ⬝ᵥ φ := by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_relabelMat_mul,
        one_mulVec]
    rw [← h1, ← hfactor, h2', hφ1]
  have hψ'ns : proj ψ' ∉ pureStab d κ' := by
    rintro ⟨V, hV, hproj'⟩
    have hsingle : Matrix.single (k x₀) (k x₀) (1 : ℂ) =
        weyl (lab1 x₀ 0) * zeroState d Unit * (weyl (lab1 x₀ 0))ᴴ := by
      have hvec : weyl (lab1 x₀ 0) *ᵥ Pi.single (0 : Unit → ZMod d) 1 = Pi.single (k x₀) 1 := by
        funext t
        rw [eq_k t, weyl_lab1_mulVec_apply]
        simp [Pi.single_apply, k, sub_eq_zero, funext_iff]
      rw [zeroState_eq_proj, ← proj_mulVec_eq, hvec]
      ext a b
      simp only [proj, vecMulVec_apply, Pi.star_apply, Pi.single_apply, Matrix.single_apply]
      by_cases ha : a = k x₀ <;> by_cases hb : b = k x₀ <;> simp [ha, hb, eq_comm]
    have hprojRel : proj (relabelMat d e *ᵥ φ) =
        tensorOp V (weyl (lab1 x₀ 0)) * zeroState d (κ' ⊕ Unit) *
          (tensorOp V (weyl (lab1 x₀ 0)))ᴴ := by
      rw [hfactor, proj_mulVec_rect, embed_mul_mul_conjTranspose, hproj', hsingle,
        ← tensorOp_zeroState, conjTranspose_tensorOp, tensorOp_mul, tensorOp_mul]
    let W : Op d κ := Uᴴ * (relabelMat d e.symm * tensorOp V (weyl (lab1 x₀ 0)) *
      (relabelMat d e.symm)ᴴ)
    have hW : IsClifford W :=
      hU.conjTranspose.mul ((hV.tensor (isClifford_weyl _)).relabel e.symm)
    refine hns ⟨W, hW, ?_⟩
    have hψeq : ψ = Uᴴ *ᵥ ((relabelMat d e)ᴴ *ᵥ (relabelMat d e *ᵥ φ)) := by
      have hφeq : φ = (relabelMat d e)ᴴ *ᵥ (relabelMat d e *ᵥ φ) := by
        rw [mulVec_mulVec, conjTranspose_relabelMat_mul, one_mulVec]
      rw [← hφeq]
      simp only [φ, mulVec_mulVec, hU.conjTranspose_mul_self, one_mulVec]
    rw [hψeq, proj_mulVec_rect, proj_mulVec_rect, hprojRel, conjTranspose_relabelMat]
    have hZ0 : relabelMat d e.symm * zeroState d (κ' ⊕ Unit) * (relabelMat d e.symm)ᴴ =
        zeroState d κ := zeroState_eq_relabel e.symm
    rw [← hZ0]
    simp only [W, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (relabelMat d e.symm)ᴴ (relabelMat d e.symm),
      conjTranspose_relabelMat_mul, Matrix.one_mul,
      ← Matrix.mul_assoc (relabelMat d e.symm)ᴴ (relabelMat d e.symm),
      conjTranspose_relabelMat_mul, Matrix.one_mul]
  exact ⟨i, U, x₀, ψ', hU, hψ'1, hψ'ns, hfactor⟩

end Peel

/-! ### Fidelity gap on `B_n`, pure states of `B_n`, and multi-qudit VFGE converse -/

/-- Strong-induction worker for `exists_fidelity_gap_mem_boundSet`. -/
private theorem exists_fidelity_gap_mem_boundSet_aux (hp : d.Prime) (h2 : (2 : ZMod d) ≠ 0) :
    ∀ (n : ℕ) {κ : Type u} [Fintype κ] [DecidableEq κ], Fintype.card κ = n →
      ∀ {ψ : (κ → ZMod d) → ℂ}, star ψ ⬝ᵥ ψ = 1 → proj ψ ∉ pureStab d κ →
        ∃ ε : ℝ, 0 < ε ∧ ∀ ρ ∈ boundSet d κ, (star ψ ⬝ᵥ ρ *ᵥ ψ).re ≤ 1 - ε := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro κ _ _ hcard ψ hψ hns
    have : Nonempty κ := nonempty_of_not_pureStab hψ hns
    by_cases hmagic : ∀ u : Lab d κ, u ≠ 0 → ∀ c : ℂ, weyl u *ᵥ ψ ≠ c • ψ
    · obtain ⟨μ, hμ1, hμ⟩ := exists_overlap_lt_one hψ hmagic
      have h1 : (1 : ZMod d) ≠ 0 := one_ne_zero_of_two h2
      obtain ⟨i⟩ := ‹Nonempty κ›
      have hst : (0 : κ → ZMod d) ≠ Pi.single i 1 := fun h => h1 (by
        have := congrFun h i; simpa using this.symm)
      refine ⟨(1 - μ) / 2, by linarith, fun ρ hρ => ?_⟩
      have hle := re_fidelity_le_of_mem_boundSet hst hψ hμ hρ
      linarith
    · push Not at hmagic
      obtain ⟨u, hu, lam, hlam⟩ := hmagic
      obtain ⟨i, U, x₀, ψ', hU, hψ'1, hψ'ns, hfactor⟩ :=
        exists_clifford_peel_unit hp h2 hψ hns hu hlam
      have hlt : Fintype.card {j : κ // j ≠ i} < n := by
        rw [← hcard]
        exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
          (by rintro ⟨⟨x, hx⟩, h⟩; exact hx h)
      obtain ⟨ε, hε, hgap⟩ := ih _ hlt rfl hψ'1 hψ'ns
      refine ⟨ε, hε, fun ρ hρ => ?_⟩
      let e := splitEquiv i
      let ρ' : Op d ({j : κ // j ≠ i} ⊕ Unit) :=
        relabelMat d e * (U * ρ * Uᴴ) * (relabelMat d e)ᴴ
      have hρ'B : ρ' ∈ boundSet d ({j : κ // j ≠ i} ⊕ Unit) :=
        relabel_mem_boundSet e (conj_mem_boundSet hU hρ)
      have hρ'PSD : ρ'.PosSemidef := posSemidef_of_mem_boundSet hρ'B
      have hptB : partialTrace ρ' ∈ boundSet d {j : κ // j ≠ i} :=
        partialTrace_mem_boundSet hρ'B
      have hfid_eq : star ψ ⬝ᵥ ρ *ᵥ ψ =
          star ψ' ⬝ᵥ ((embed {j : κ // j ≠ i} (k x₀))ᴴ * ρ' *
            embed {j : κ // j ≠ i} (k x₀)) *ᵥ ψ' := by
        have h1 : star ψ ⬝ᵥ ρ *ᵥ ψ = star (U *ᵥ ψ) ⬝ᵥ (U * ρ * Uᴴ) *ᵥ (U *ᵥ ψ) :=
          (fidelity_conj_isometry hU.conjTranspose_mul_self ρ ψ).symm
        have h2' : star (U *ᵥ ψ) ⬝ᵥ (U * ρ * Uᴴ) *ᵥ (U *ᵥ ψ) =
            star (relabelMat d e *ᵥ (U *ᵥ ψ)) ⬝ᵥ ρ' *ᵥ (relabelMat d e *ᵥ (U *ᵥ ψ)) :=
          (fidelity_conj_isometry (conjTranspose_relabelMat_mul e) (U * ρ * Uᴴ) (U *ᵥ ψ)).symm
        rw [h1, h2', hfactor, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
          ← Matrix.mul_assoc]
      have hle_pt : (star ψ ⬝ᵥ ρ *ᵥ ψ).re ≤ (star ψ' ⬝ᵥ partialTrace ρ' *ᵥ ψ').re := by
        rw [hfid_eq, partialTrace_eq_sum, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
        exact Finset.single_le_sum
          (f := fun y => (star ψ' ⬝ᵥ ((embed {j : κ // j ≠ i} y)ᴴ * ρ' *
            embed {j : κ // j ≠ i} y) *ᵥ ψ').re)
          (fun y _ => (hρ'PSD.conjTranspose_mul_mul_same _).re_dotProduct_nonneg ψ')
          (Finset.mem_univ (k x₀))
      exact hle_pt.trans (hgap (partialTrace ρ') hptB)

/-- **Multi-qudit fidelity gap on `B_n`**: for every odd prime `d`, every finite register `κ`,
and every pure non-stabilizer state `ψ` (`|ψ⟩⟨ψ| ∉ pureStab d κ`), there is `ε > 0` such that
`Re ⟨ψ|ρ|ψ⟩ ≤ 1 - ε` for every `ρ ∈ boundSet d κ`. -/
theorem exists_fidelity_gap_mem_boundSet (hp : d.Prime) (h2 : (2 : ZMod d) ≠ 0)
    {κ : Type u} [Fintype κ] [DecidableEq κ] {ψ : (κ → ZMod d) → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) (hns : proj ψ ∉ pureStab d κ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ ∈ boundSet d κ, (star ψ ⬝ᵥ ρ *ᵥ ψ).re ≤ 1 - ε :=
  exists_fidelity_gap_mem_boundSet_aux hp h2 (Fintype.card κ) rfl hψ hns

/-- **Pure states of `B_n` are exactly the pure stabilizer states** (arXiv:2611.41046, Lemma 2,
for every finite number of qudits of odd prime dimension `d`): for every unit vector `ψ` on a
finite register `κ`, `|ψ⟩⟨ψ| ∈ boundSet d κ` if and only if `|ψ⟩⟨ψ| ∈ pureStab d κ`. -/
theorem proj_mem_boundSet_iff_pureStab (hp : d.Prime) (h2 : (2 : ZMod d) ≠ 0)
    {κ : Type u} [Fintype κ] [DecidableEq κ] {ψ : (κ → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    proj ψ ∈ boundSet d κ ↔ proj ψ ∈ pureStab d κ := by
  constructor
  · intro hB
    by_contra hns
    obtain ⟨ε, hε, hgap⟩ := exists_fidelity_gap_mem_boundSet hp h2 hψ hns
    have hle := hgap (proj ψ) hB
    have h1 : star ψ ⬝ᵥ proj ψ *ᵥ ψ = 1 := by simp [proj_mulVec, hψ]
    rw [h1, Complex.one_re] at hle
    linarith
  · intro hS
    exact stabSet_subset_boundSet (subset_convexHull ℝ (pureStab d κ) hS)

/-- **Multi-qudit fidelity gap for stabilizer protocols from any input in `B`**: for every odd
prime `d`, every input `ρ₀ ∈ boundSet d ι₀`, every finite register `κ`, and every pure
non-stabilizer target `ψ` (`|ψ⟩⟨ψ| ∉ pureStab d κ`), there is `ε > 0` such that every operator
`X` reachable by stabilizer operations from copies of `ρ₀` satisfies
`Re ⟨ψ|X|ψ⟩ ≤ (1 - ε) Tr X`. -/
theorem Reach.exists_fidelity_gap_of_not_pureStab (hp : d.Prime) (h2 : (2 : ZMod d) ≠ 0)
    {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] {ρ₀ : Op d ι₀} (h₀ : ρ₀ ∈ boundSet d ι₀)
    {κ : Type} [Fintype κ] [DecidableEq κ] {ψ : (κ → ZMod d) → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) (hns : proj ψ ∉ pureStab d κ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ X : Op d κ, Reach ρ₀ κ X →
      (star ψ ⬝ᵥ X *ᵥ ψ).re ≤ (1 - ε) * X.trace.re := by
  obtain ⟨ε, hε, hgap⟩ := exists_fidelity_gap_mem_boundSet hp h2 hψ hns
  refine ⟨ε, hε, fun X hX => ?_⟩
  obtain ⟨c, hc, ρ, hρ, rfl⟩ := hX.isInCone h₀
  rw [trace_smul, trace_of_mem_boundSet hρ, smul_mulVec, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, mul_one, Complex.re_ofReal_mul, Complex.ofReal_re, mul_comm _ c]
  exact mul_le_mul_of_nonneg_left (hgap ρ hρ) hc

/-- **The Veitch–Ferrie–Gross–Emerson conjecture fails for all multi-qudit targets of prime
dimension `d ≥ 5`** (a Lean verification of the full multi-qudit claim of Luo, arXiv:2611.41046,
Section 4, against Veitch–Ferrie–Gross–Emerson, New J. Phys. 14, 113011 (2012),
arXiv:1201.1256v4, Section V).

For every prime `d ≥ 5`, there is a single-qudit state `σ` with `W_σ(0) = -1/(4d) < 0` such that
for **every** finite register `κ` and **every** pure non-stabilizer state `ψ` on `κ` (whether or
not `ψ` is a Weyl eigenvector), there is `ε > 0` with `Re ⟨ψ|X|ψ⟩ ≤ (1 - ε) Tr X` for every
operator `X` produced by stabilizer operations from any number of copies of `σ`. -/
theorem wigner_negative_not_distillable_prime_all (hp : d.Prime) (h5 : 5 ≤ d) :
    ∃ σ : Op d Unit, IsState σ ∧ wigner σ 0 = -1 / (4 * d) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (ψ : (κ → ZMod d) → ℂ),
        star ψ ⬝ᵥ ψ = 1 → proj ψ ∉ pureStab d κ →
        ∃ ε : ℝ, 0 < ε ∧ ∀ X : Op d κ, Reach σ κ X →
          (star ψ ⬝ᵥ X *ᵥ ψ).re ≤ (1 - ε) * X.trace.re := by
  have hodd : Odd d := hp.odd_of_ne_two (by omega)
  have h2 : (2 : ZMod d) ≠ 0 := by
    simpa using ZMod.natCast_ne_zero_of_lt (N := d) (n := 2) two_pos (by omega)
  obtain ⟨σ, hσB, hσ, hW⟩ := exists_wigner_neg_mem_boundSet hodd h5
  exact ⟨σ, hσ, hW, fun κ _ _ ψ hψ hns =>
    Reach.exists_fidelity_gap_of_not_pureStab hp h2 hσB hψ hns⟩

/-- **Exact multi-qudit non-distillability** for every prime `d ≥ 5`: from copies of the
Wigner-negative state `σ`, no stabilizer protocol outputs a positive multiple of any
multi-qudit pure non-stabilizer state `|ψ⟩⟨ψ|`. -/
theorem wigner_negative_exact_not_distillable_prime_all (hp : d.Prime) (h5 : 5 ≤ d) :
    ∃ σ : Op d Unit, IsState σ ∧ wigner σ 0 = -1 / (4 * d) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (X : Op d κ), Reach σ κ X →
        ∀ ψ : (κ → ZMod d) → ℂ, star ψ ⬝ᵥ ψ = 1 → proj ψ ∉ pureStab d κ →
          ∀ c : ℝ, 0 < c → X ≠ (c : ℂ) • proj ψ := by
  obtain ⟨σ, hσ, hW, hall⟩ := wigner_negative_not_distillable_prime_all hp h5
  refine ⟨σ, hσ, hW, fun κ _ _ X hX ψ hψ hns c hc hEq => ?_⟩
  obtain ⟨ε, hε, hgap⟩ := hall κ ψ hψ hns
  have hle := hgap X hX
  rw [hEq, smul_mulVec, dotProduct_smul, proj_mulVec, hψ, one_smul, smul_eq_mul,
    hψ, mul_one, Complex.ofReal_re, trace_smul] at hle
  have htr : (proj ψ).trace = 1 := by
    rw [← hψ]; simp [proj, Matrix.trace, vecMulVec_apply, dotProduct, mul_comm]
  rw [htr, smul_eq_mul, mul_one, Complex.ofReal_re] at hle
  nlinarith

end BoundMagicQudit
