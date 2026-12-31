/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.BoundMagicQudit.Gap

/-!
# Weyl eigenvectors of one qudit of prime dimension are stabilizer states

For one qudit of odd prime dimension `d`, every eigenvector `ψ` of a Weyl operator `W_u`,
`u ≠ 0`, is a stabilizer state: `|ψ⟩⟨ψ| = V |0⟩⟨0| V†` for a Clifford unitary `V`
(`proj_mem_pureStab_of_weyl_eigen`). The proof:

* the Weyl operators, the phase gates `diag χ(γ s·s)` and the Fourier matrix are Clifford
  (`isClifford_weyl`, `isClifford_phaseGate`, `isClifford_fourier`);
* `W_{(a,b)}` with `a ≠ 0` is Clifford-conjugate to a multiple of `Z^{-a}` by
  `S_γ F`, `γ = b/(2a)` (`exists_clifford_conj_Z`);
* the eigenvectors of `Z^b`, `b ≠ 0`, are multiples of basis vectors, because `χ` is injective
  and `ZMod d` is a field (`eq_smul_single_of_Z_eigen`).

With `wigner_negative_fidelity_gap`, this gives the counterexample to the conjecture of
Veitch–Ferrie–Gross–Emerson for every non-stabilizer one-qudit target
(`wigner_negative_not_distillable_prime`), verifying the claim of Luo, arXiv:2611.41046,
Section 4, for prime `d ≥ 5`.

## Not proved here

* Multi-qudit targets, and composite `d`.
-/

open Matrix
open scoped ComplexOrder
open BoundMagic

namespace BoundMagicQudit

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Clifford unitaries -/

theorem IsClifford.mul {U V : Op d ι} (hU : IsClifford U) (hV : IsClifford V) :
    IsClifford (U * V) where
  conjTranspose_mul_self := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU.conjTranspose_mul_self,
      Matrix.one_mul, hV.conjTranspose_mul_self]
  mul_conjTranspose_self := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V, hV.mul_conjTranspose_self,
      Matrix.one_mul, hU.mul_conjTranspose_self]
  conj_weyl v := by
    obtain ⟨w, c, hc, h⟩ := hV.conj_weyl v
    obtain ⟨w', c', hc', h'⟩ := hU.conj_weyl w
    refine ⟨w', c * c', ?_, ?_⟩
    · rw [star_mul', show star c * star c' * (c * c') = (star c * c) * (star c' * c') by ring,
        hc, hc', one_mul]
    · rw [conjTranspose_mul, show U * V * weyl v * (Vᴴ * Uᴴ) = U * (V * weyl v * Vᴴ) * Uᴴ by
        simp only [Matrix.mul_assoc], h, Matrix.mul_smul, Matrix.smul_mul, h', smul_smul]

theorem weyl_conj_weyl (v w : Lab d ι) :
    weyl v * weyl w * (weyl v)ᴴ = chi (v.2 ⬝ᵥ w.1 - w.2 ⬝ᵥ v.1) • weyl w := by
  ext t s
  rw [weyl_conj_apply, Matrix.smul_apply, weyl_apply, weyl_apply, smul_eq_mul]
  by_cases h : t = s + w.1
  · rw [ite_eq_left (by rw [h]; abel), ite_eq_left h, ← chi_add, ← chi_add, h]
    congr 1
    simp only [dotProduct_sub, dotProduct_add]
    ring
  · rw [ite_eq_right (fun h' => h (by rw [sub_eq_iff_eq_add] at h'; rw [h']; abel)), ite_eq_right h]
    simp

theorem isClifford_weyl (v : Lab d ι) : IsClifford (weyl v) where
  conjTranspose_mul_self := conjTranspose_mul_weyl v
  mul_conjTranspose_self := weyl_mul_conjTranspose v
  conj_weyl w := ⟨w, _, star_chi_mul_chi _, weyl_conj_weyl v w⟩

/-- The phase gate `S_γ = diag χ(γ s·s)`. -/
noncomputable def phaseGate (γ : ZMod d) : Op d ι := diagonal fun s => chi (γ * (s ⬝ᵥ s))

theorem phaseGate_conj_weyl (γ : ZMod d) (v : Lab d ι) :
    phaseGate γ * weyl v * (phaseGate γ)ᴴ =
      chi (γ * (v.1 ⬝ᵥ v.1)) • weyl (v.1, v.2 + (2 * γ) • v.1) := by
  ext t s
  simp only [phaseGate, diagonal_conjTranspose, diagonal_mul, mul_diagonal, Matrix.smul_apply,
    weyl_apply, smul_eq_mul, Pi.star_apply, star_chi]
  by_cases h : t = s + v.1
  · simp only [h, ite_true, ← chi_add]
    congr 1
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, smul_eq_mul, dotProduct_comm v.1 s]
    ring
  · simp [h]

theorem isClifford_phaseGate (γ : ZMod d) : IsClifford (phaseGate (ι := ι) γ) where
  conjTranspose_mul_self := by
    ext t s
    simp only [phaseGate, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_apply,
      Matrix.one_apply, Pi.star_apply]
    split_ifs with h
    · exact star_chi_mul_chi _
    · rfl
  mul_conjTranspose_self := by
    ext t s
    simp only [phaseGate, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_apply,
      Matrix.one_apply, Pi.star_apply]
    split_ifs with h
    · rw [mul_comm]; exact star_chi_mul_chi _
    · rfl
  conj_weyl v := ⟨_, _, star_chi_mul_chi _, phaseGate_conj_weyl γ v⟩

variable (d ι) in
/-- The normalization `d^{-n/2}` of the Fourier matrix. -/
noncomputable def fnorm : ℂ := ((Real.sqrt ((d : ℝ) ^ Fintype.card ι))⁻¹ : ℝ)

omit [NeZero d] [DecidableEq ι] in
theorem fnorm_sq : fnorm d ι * fnorm d ι = ((d : ℂ) ^ Fintype.card ι)⁻¹ := by
  rw [fnorm, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  push_cast; rfl

omit [NeZero d] [DecidableEq ι] in
theorem star_fnorm : star (fnorm d ι) = fnorm d ι := by
  rw [fnorm, Complex.star_def, Complex.conj_ofReal]

/-- The Fourier matrix `F_{ts} = d^{-n/2} χ(t·s)`. -/
noncomputable def fourier : Op d ι := fnorm d ι • Matrix.of fun t s => chi (t ⬝ᵥ s)

theorem fourier_conj_apply (M : Op d ι) (t s : ι → ZMod d) :
    (fourier * M * fourierᴴ : Op d ι) t s =
      fnorm d ι * fnorm d ι * ∑ x, ∑ y, chi (t ⬝ᵥ x) * M x y * chi (-(s ⬝ᵥ y)) := by
  simp only [fourier, Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, of_apply,
    smul_eq_mul, star_mul', star_fnorm, star_chi, Finset.sum_mul, Finset.mul_sum, dotProduct_comm s]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

theorem fourier_mul_conjTranspose : fourier * (fourierᴴ : Op d ι) = 1 := by
  have h := fourier_conj_apply (d := d) (ι := ι) 1
  rw [Matrix.mul_one] at h
  ext t s
  rw [h]
  have hd : (d : ℂ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne d))
  have e : ∀ x : ι → ZMod d, ∑ y, chi (t ⬝ᵥ x) * (1 : Op d ι) x y * chi (-(s ⬝ᵥ y)) =
      chi (x ⬝ᵥ (t - s)) := by
    intro x
    rw [Finset.sum_eq_single x (fun y _ hy => by simp [Ne.symm hy]) (by simp),
      Matrix.one_apply_eq, mul_one, ← chi_add]
    congr 1
    simp only [dotProduct, Pi.sub_apply, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_congr rfl fun x _ => e x, sum_chi_dotProduct, fnorm_sq, Matrix.one_apply]
  simp only [sub_eq_zero]
  split_ifs
  · exact inv_mul_cancel₀ hd
  · simp

theorem fourier_conj_weyl (v : Lab d ι) :
    fourier * weyl v * (fourierᴴ : Op d ι) = chi (-(v.1 ⬝ᵥ v.2)) • weyl (-v.2, v.1) := by
  have hd : (d : ℂ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne d))
  ext t s
  rw [fourier_conj_apply, Finset.sum_comm]
  have e : ∀ y : ι → ZMod d, ∑ x, chi (t ⬝ᵥ x) * weyl v x y * chi (-(s ⬝ᵥ y)) =
      chi (t ⬝ᵥ v.1) * chi (y ⬝ᵥ (t + v.2 - s)) := by
    intro y
    rw [Finset.sum_eq_single (y + v.1) (fun x _ hx => by simp [weyl_apply, hx]) (by simp),
      weyl_apply, ite_eq_left rfl, ← chi_add, ← chi_add, ← chi_add]
    congr 1
    simp only [dotProduct, Pi.add_apply, Pi.sub_apply, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_congr rfl fun y _ => e y, ← Finset.mul_sum, sum_chi_dotProduct, fnorm_sq]
  simp only [Matrix.smul_apply, weyl_apply, smul_eq_mul]
  by_cases h : t = s + -v.2
  · have h' : t + v.2 - s = 0 := by rw [h]; abel
    rw [ite_eq_left h', ite_eq_left h, ← chi_add, h]
    rw [show (s + -v.2) ⬝ᵥ v.1 = -(v.1 ⬝ᵥ v.2) + v.1 ⬝ᵥ s by
      simp only [add_dotProduct, neg_dotProduct, dotProduct_comm s, dotProduct_comm v.2]; ring]
    field_simp
  · have h' : t + v.2 - s ≠ 0 := fun h' => h (by
      rw [sub_eq_zero] at h'; rw [← h']; abel)
    rw [ite_eq_right h', ite_eq_right h]
    simp

theorem fourier_conjTranspose_mul : (fourierᴴ : Op d ι) * fourier = 1 :=
  mul_eq_one_comm.1 fourier_mul_conjTranspose

theorem isClifford_fourier : IsClifford (fourier : Op d ι) where
  conjTranspose_mul_self := fourier_conjTranspose_mul
  mul_conjTranspose_self := fourier_mul_conjTranspose
  conj_weyl v := ⟨_, _, star_chi_mul_chi _, fourier_conj_weyl v⟩

/-! ### Projectors and Clifford images -/

theorem proj_mulVec_eq (U : Op d ι) (e : (ι → ZMod d) → ℂ) :
    proj (U *ᵥ e) = U * proj e * Uᴴ := by
  rw [proj, proj, star_mulVec, mul_vecMulVec, vecMulVec_mul]

omit [NeZero d] [Fintype ι] [DecidableEq ι] in
theorem proj_smul {c : ℂ} (hc : star c * c = 1) (w : (ι → ZMod d) → ℂ) :
    proj (c • w) = proj w := by
  ext i j
  simp only [proj, vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul']
  linear_combination (w i * star (w j)) * hc

omit [NeZero d] [DecidableEq ι] in
theorem zeroState_eq_proj : zeroState d ι = proj (Pi.single 0 1) := by
  ext t s
  simp only [zeroState, proj, vecMulVec_apply, Matrix.single_apply, Pi.star_apply,
    Pi.single_apply]
  by_cases h : t = 0 <;> by_cases h' : s = 0 <;> simp [h, h', eq_comm]

/-! ### One qudit of prime dimension -/

/-- The Weyl label `(a, b)` of one qudit. -/
def lab1 (a b : ZMod d) : Lab d Unit := (k a, k b)

theorem weyl_lab1_mulVec_apply (a b : ZMod d) (ψ : (Unit → ZMod d) → ℂ) (t : ZMod d) :
    (weyl (lab1 a b) *ᵥ ψ) (k t) = chi (b * (t - a)) * ψ (k (t - a)) := by
  rw [weyl_mulVec_apply]
  simp [lab1, dotProduct, k_sub]

/-- **Every nontrivial Weyl operator of one qudit is Clifford-conjugate to a power of `Z`**
(for `2` invertible). -/
theorem exists_clifford_conj_Z (h2 : IsUnit (2 : ZMod d)) {a b : ZMod d} (hu : (a, b) ≠ (0, 0))
    (ha : a = 0 ∨ IsUnit a) :
    ∃ U : Op d Unit, IsClifford U ∧ ∃ b' : ZMod d, b' ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧
      U * weyl (lab1 0 b') * Uᴴ = c • weyl (lab1 a b) := by
  rcases ha with ha | ha
  · subst ha
    have hb : b ≠ 0 := fun hb => hu (by rw [hb])
    refine ⟨1, ?_, b, hb, 1, one_ne_zero, by simp⟩
    have := isClifford_weyl (0 : Lab d Unit)
    rwa [weyl_zero] at this
  · have ha0 : a ≠ 0 := by
      rintro rfl
      have h01 : (0 : ZMod d) = 1 := isUnit_zero_iff.1 ha
      exact hu (by rw [show b = 0 by rw [← mul_one b, ← h01, mul_zero]])
    obtain ⟨a', haa'⟩ := ha.exists_right_inv
    obtain ⟨t, ht⟩ := h2.exists_right_inv
    set γ := b * a' * t
    refine ⟨phaseGate γ * fourier, (isClifford_phaseGate γ).mul isClifford_fourier, -a,
      neg_ne_zero.2 ha0, chi (γ * (k a ⬝ᵥ k a)), chi_ne_zero _, ?_⟩
    rw [conjTranspose_mul, show phaseGate γ * fourier * weyl (lab1 0 (-a)) * (fourierᴴ *
      (phaseGate γ)ᴴ) = phaseGate γ * (fourier * weyl (lab1 0 (-a)) * fourierᴴ) *
      (phaseGate γ)ᴴ by simp only [Matrix.mul_assoc], fourier_conj_weyl]
    have e1 : (-(lab1 (d := d) 0 (-a)).2, (lab1 (d := d) 0 (-a)).1) = (k a, 0) := by
      ext <;> simp [lab1, k]
    have e2 : chi (-((lab1 (d := d) 0 (-a)).1 ⬝ᵥ (lab1 (d := d) 0 (-a)).2)) = 1 := by
      simp [lab1, k, dotProduct]
    rw [e1, e2, one_smul, phaseGate_conj_weyl]
    congr 2
    ext x
    · rfl
    · simp only [lab1, k, zero_add, Pi.smul_apply, smul_eq_mul]
      rw [show 2 * γ * a = b * (a * a') * (2 * t) by simp only [γ]; ring, haa', ht]
      ring

/-- An eigenvector of `Z^b`, `b ≠ 0`, of one qudit of prime dimension is a multiple of a
computational basis vector. -/
theorem eq_smul_single_of_Z_eigen (hp : d.Prime) {b : ZMod d} (hb : b ≠ 0)
    {φ : (Unit → ZMod d) → ℂ} (hφ : φ ≠ 0) {μ : ℂ} (h : weyl (lab1 0 b) *ᵥ φ = μ • φ) :
    ∃ x : ZMod d, φ = φ (k x) • Pi.single (k x) 1 := by
  have := Fact.mk hp
  obtain ⟨s, hs⟩ : ∃ s, φ s ≠ 0 := by
    by_contra hc; push Not at hc; exact hφ (funext hc)
  refine ⟨s (), funext fun t => ?_⟩
  rw [eq_k t]
  have ht := congrFun h (k (t ()))
  have hx := congrFun h (k (s ()))
  rw [weyl_lab1_mulVec_apply, sub_zero, Pi.smul_apply, smul_eq_mul] at ht hx
  rw [← eq_k s] at hx
  by_cases hts : t () = s ()
  · rw [hts, ← eq_k s]; simp
  · have hne : chi (b * t ()) ≠ chi (b * s ()) := fun h' => hts (by
      have := ZMod.injective_stdAddChar h'
      exact mul_left_cancel₀ hb this)
    have hμ : μ = chi (b * s ()) := mul_right_cancel₀ hs hx.symm
    rw [hμ] at ht
    have : (chi (b * t ()) - chi (b * s ())) * φ (k (t ())) = 0 := by rw [sub_mul, ht, sub_self]
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd (sub_eq_zero.1 h0) hne
    · rw [h0, Pi.smul_apply]
      simp [k_inj, hts]

/-- **For one qudit of odd prime dimension, an eigenvector of a nontrivial Weyl operator is a
stabilizer state.** -/
theorem proj_mem_pureStab_of_weyl_eigen (hp : d.Prime) (h2 : (2 : ZMod d) ≠ 0)
    {ψ : (Unit → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {u : Lab d Unit} (hu : u ≠ 0) {lam' : ℂ}
    (h : weyl u *ᵥ ψ = lam' • ψ) : proj ψ ∈ pureStab d Unit := by
  have := Fact.mk hp
  have hu' : (u.1 (), u.2 ()) ≠ (0, 0) := fun h0 => hu (by
    ext x <;> cases x
    · exact (Prod.mk.inj h0).1
    · exact (Prod.mk.inj h0).2)
  have hlab : u = lab1 (u.1 ()) (u.2 ()) := rfl
  obtain ⟨U, hU, b', hb', c, hc, hUc⟩ := exists_clifford_conj_Z (isUnit_iff_ne_zero.2 h2) hu'
    (by by_cases h0 : u.1 () = 0
        · exact Or.inl h0
        · exact Or.inr (isUnit_iff_ne_zero.2 h0))
  rw [← hlab] at hUc
  set φ := Uᴴ *ᵥ ψ
  have hφU : U *ᵥ φ = ψ := by
    simp only [φ, mulVec_mulVec, hU.mul_conjTranspose_self, one_mulVec]
  -- `Z^{b'} φ = c⁻¹ λ φ`
  have hZ : weyl (lab1 0 b') *ᵥ φ = (c * lam') • φ := by
    have e : weyl (lab1 0 b') = Uᴴ * (c • weyl u) * U := by
      rw [← hUc]
      simp only [← Matrix.mul_assoc, hU.conjTranspose_mul_self, Matrix.one_mul]
      rw [Matrix.mul_assoc _ Uᴴ U, hU.conjTranspose_mul_self, Matrix.mul_one]
    rw [e, Matrix.mul_smul, Matrix.smul_mul, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hφU, h,
      mulVec_smul, smul_smul]
  have hφ0 : φ ≠ 0 := by
    intro h0
    rw [h0, mulVec_zero] at hφU
    rw [← hφU] at hψ
    simp at hψ
  obtain ⟨x, hx⟩ := eq_smul_single_of_Z_eigen hp hb' hφ0 hZ
  have hφ1 : star (φ (k x)) * φ (k x) = 1 := by
    have : star φ ⬝ᵥ φ = 1 := by
      simp only [φ]
      rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec,
        hU.mul_conjTranspose_self, one_mulVec, hψ]
    rw [hx] at this
    simpa [dotProduct, Pi.single_apply] using this
  refine ⟨U * weyl (lab1 x 0), hU.mul (isClifford_weyl _), ?_⟩
  rw [← hφU, hx, mulVec_smul, proj_smul hφ1, proj_mulVec_eq, zeroState_eq_proj,
    ← proj_mulVec_eq, ← proj_mulVec_eq, ← mulVec_mulVec]
  congr 2
  funext t
  rw [eq_k t, weyl_lab1_mulVec_apply]
  simp [Pi.single_apply, k, sub_eq_zero, funext_iff]

/-- **The Veitch–Ferrie–Gross–Emerson conjecture fails for one-qudit targets of prime
dimension `d ≥ 5`** (a Lean verification of Luo's claim, arXiv:2611.41046, Section 4).
Veitch–Ferrie–Gross–Emerson (New J. Phys. 14, 113011 (2012), arXiv:1201.1256v4, Section V)
write that "it is not yet known whether every negatively represented state is distillable",
and "we conjecture this to be the case."

There is a single-qudit state `σ` with `W_σ(0) = -1/(4d)` such that for every pure
non-stabilizer state `ψ` of one qudit (`|ψ⟩⟨ψ|` is not a Clifford image of `|0⟩⟨0|`) there is
`ε > 0` with `Re ⟨ψ|X|ψ⟩ ≤ (1 - ε) Tr X` for every operator `X` that stabilizer operations
produce from any number of copies of `σ`. So `σ` is not distillable to any one-qudit magic
state. -/
theorem wigner_negative_not_distillable_prime (hp : d.Prime) (h5 : 5 ≤ d) :
    ∃ σ : Op d Unit, IsState σ ∧ wigner σ 0 = -1 / (4 * d) ∧
      ∀ ψ : (Unit → ZMod d) → ℂ, star ψ ⬝ᵥ ψ = 1 → proj ψ ∉ pureStab d Unit →
        ∃ ε : ℝ, 0 < ε ∧ ∀ X : Op d Unit, Reach σ Unit X →
          (star ψ ⬝ᵥ X *ᵥ ψ).re ≤ (1 - ε) * X.trace.re := by
  have hodd : Odd d := hp.odd_of_ne_two (by omega)
  have h2 : (2 : ZMod d) ≠ 0 := by
    simpa using ZMod.natCast_ne_zero_of_lt (d := d) (m := 2) two_pos (by omega)
  obtain ⟨σ, hσ, hW, h⟩ := wigner_negative_fidelity_gap hodd h5
  refine ⟨σ, hσ, hW, fun ψ hψ hns => h Unit ψ hψ fun u hu c hc => hns ?_⟩
  exact proj_mem_pureStab_of_weyl_eigen hp h2 hψ hu hc

end BoundMagicQudit
