/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.BoundMagicQudit.Basic
import Mathlib.Analysis.Matrix.PosDef

/-!
# Pure states in the qudit set `B_n`

If `|ψ⟩⟨ψ| ∈ B_n`, then `ψ` is an eigenvector of a Weyl operator `W_u` with `u ≠ 0`
(`exists_weyl_eigen_of_mem_boundSet`). For one qudit of prime dimension these eigenvectors are
exactly the stabilizer states; this is the step "pure states of `B_n` are stabilizer states" of
arXiv:2611.41046, Lemma 2, in the form needed to exclude a pure target.

The proof: a pure state is extremal among states, so some PPT Weyl output `E_p(ω)` in the convex
combination equals `|ψ⟩⟨ψ|` (`fidelity_le_one`, `eq_proj_of_fidelity`); then `W_v ω W_v† =
|ψ⟩⟨ψ|` for every `v` in the support of `p`. The support has two labels `v ≠ w`, since
`X ↦ (W_v X W_v†)ᵀ` is never completely positive (`not_isKraus_transpose_weyl`, by the Choi
functional); hence `W_v† ψ ∝ W_w† ψ`, and `ψ` is an eigenvector of `W_w W_v† ∝ W_{w-v}`.

## Main statements

* `BoundMagicQudit.fidelity_le_one`, `BoundMagicQudit.eq_proj_of_fidelity`.
* `BoundMagicQudit.weyl_mul_conjTranspose_weyl`: `W_w W_v† = χ(-(w₂ - v₂)·v₁) W_{w-v}`.
* `BoundMagicQudit.not_isKraus_transpose_weyl`, `BoundMagicQudit.IsPPTWeyl.exists_ne`.
* `BoundMagicQudit.exists_weyl_eigen_of_mem_boundSet`.
-/

open Matrix
open scoped ComplexOrder

namespace BoundMagicQudit

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The projector `|φ⟩⟨φ|`. -/
def proj (φ : n → ℂ) : Matrix n n ℂ := vecMulVec φ (star φ)

omit [DecidableEq n] in
theorem proj_mulVec (φ x : n → ℂ) : proj φ *ᵥ x = (star φ ⬝ᵥ x) • φ := by
  ext i
  simp [proj, mulVec, vecMulVec_apply, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]

omit [DecidableEq n] in
theorem trace_mul_proj (ω : Matrix n n ℂ) (φ : n → ℂ) :
    (ω * proj φ).trace = star φ ⬝ᵥ ω *ᵥ φ := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, proj, vecMulVec_apply, dotProduct,
    mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

omit [DecidableEq n] in
theorem proj_mul_proj {φ : n → ℂ} (hφ : star φ ⬝ᵥ φ = 1) : proj φ * proj φ = proj φ := by
  simp only [proj, vecMulVec_mul_vecMulVec, hφ, one_smul]

omit [Fintype n] [DecidableEq n] in
theorem isHermitian_proj (φ : n → ℂ) : (proj φ).IsHermitian := by
  simp [proj, IsHermitian, conjTranspose_vecMulVec]

/-- For a state `ω` and a unit vector `φ`, the matrix `(1 - |φ⟩⟨φ|) ω (1 - |φ⟩⟨φ|)` is
positive semidefinite of trace `1 - ⟨φ|ω|φ⟩`. -/
theorem trace_compl (ω : Matrix n n ℂ) {φ : n → ℂ} (hφ : star φ ⬝ᵥ φ = 1) :
    ((1 - proj φ) * ω * (1 - proj φ)).trace = ω.trace - star φ ⬝ᵥ ω *ᵥ φ := by
  rw [Matrix.trace_mul_cycle, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - proj φ)]
  have : (1 - proj φ) * (1 - proj φ) = 1 - proj φ := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, proj_mul_proj hφ]; simp
  rw [this, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_mul_comm,
    trace_mul_proj]

omit [DecidableEq n] in
theorem proj_mul_mul_proj (ω : Matrix n n ℂ) (φ : n → ℂ) :
    proj φ * ω * proj φ = (star φ ⬝ᵥ ω *ᵥ φ) • proj φ := by
  unfold proj
  rw [vecMulVec_mul, vecMulVec_mul_vecMulVec, ← dotProduct_mulVec]
  ext i j
  rw [Matrix.smul_apply, vecMulVec_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul]
  ring

theorem compl_proj_posSemidef {ω : Matrix n n ℂ} (hω : ω.PosSemidef) (φ : n → ℂ) :
    ((1 - proj φ) * ω * (1 - proj φ)).PosSemidef := by
  have h : (1 - proj φ)ᴴ = 1 - proj φ := by
    rw [conjTranspose_sub, conjTranspose_one, (isHermitian_proj φ).eq]
  have := hω.mul_mul_conjTranspose_same (1 - proj φ)
  rwa [h] at this

omit [DecidableEq n] in
/-- **Fidelity is at most one**: `⟨φ|ω|φ⟩ ≤ 1` for a state `ω` and a unit vector `φ`. -/
theorem fidelity_le_one {ω : Matrix n n ℂ} (hω : ω.PosSemidef) (htr : ω.trace = 1) {φ : n → ℂ}
    (hφ : star φ ⬝ᵥ φ = 1) : star φ ⬝ᵥ ω *ᵥ φ ≤ 1 := by
  classical
  have := (compl_proj_posSemidef hω φ).trace_nonneg
  rw [trace_compl ω hφ, htr] at this
  exact sub_nonneg.1 this

omit [DecidableEq n] in
/-- **A state of fidelity one with a pure state is that pure state.** -/
theorem eq_proj_of_fidelity {ω : Matrix n n ℂ} (hω : ω.PosSemidef) (htr : ω.trace = 1)
    {φ : n → ℂ} (hφ : star φ ⬝ᵥ φ = 1) (h1 : star φ ⬝ᵥ ω *ᵥ φ = 1) : ω = proj φ := by
  classical
  have hQ : (1 - proj φ) * ω * (1 - proj φ) = 0 := by
    rw [← (compl_proj_posSemidef hω φ).trace_eq_zero_iff, trace_compl ω hφ, htr, h1, sub_self]
  have hB : (1 - proj φ)ᴴ = 1 - proj φ := by
    rw [conjTranspose_sub, conjTranspose_one, (isHermitian_proj φ).eq]
  have hωB : ω * (1 - proj φ) = 0 := by
    refine ext_of_mulVec_single fun i => ?_
    rw [zero_mulVec, ← mulVec_mulVec]
    rw [← hω.dotProduct_mulVec_zero_iff]
    have : star ((1 - proj φ) *ᵥ Pi.single i 1) ⬝ᵥ ω *ᵥ ((1 - proj φ) *ᵥ Pi.single i 1) =
        star (Pi.single i (1 : ℂ)) ⬝ᵥ ((1 - proj φ) * ω * (1 - proj φ)) *ᵥ Pi.single i 1 := by
      rw [star_mulVec, ← dotProduct_mulVec, hB, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec]
    rw [this, hQ, zero_mulVec, dotProduct_zero]
  have e1 : ω = ω * proj φ := by
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hωB; exact hωB
  have e2 : ω = proj φ * ω := by
    have := congrArg conjTranspose e1
    rwa [conjTranspose_mul, hω.1.eq, (isHermitian_proj φ).eq] at this
  calc ω = proj φ * ω := e2
    _ = proj φ * (ω * proj φ) := by rw [← e1]
    _ = proj φ := by rw [← Matrix.mul_assoc, proj_mul_mul_proj ω φ, h1, one_smul]

/-! ### Weyl operators -/

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `W_w W_v† = χ(-(w₂ - v₂)·v₁) W_{w - v}`. -/
theorem weyl_mul_conjTranspose_weyl (v w : Lab d ι) :
    weyl w * (weyl v)ᴴ = chi (-((w.2 - v.2) ⬝ᵥ v.1)) • weyl (w - v) := by
  ext t s
  rw [Matrix.mul_apply, Finset.sum_eq_single (s - v.1)]
  · simp only [weyl_apply, conjTranspose_apply, sub_add_cancel, ite_true, star_chi,
      Matrix.smul_apply, smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
    have e : (t = s - v.1 + w.1) ↔ (t = s + (w.1 - v.1)) := by
      rw [show s + (w.1 - v.1) = s - v.1 + w.1 by abel]
    split_ifs with h1 h2 h2
    · rw [← chi_add, ← chi_add]
      congr 1
      simp only [dotProduct_sub, sub_dotProduct]
      ring
    · exact absurd (e.1 h1) h2
    · exact absurd (e.2 h2) h1
    · simp
  · intro b _ hb
    have h' : s ≠ b + v.1 := fun h => hb (by rw [h, add_sub_cancel_right])
    simp [weyl_apply, conjTranspose_apply, h']
  · simp

/-! ### No PPT Weyl channel is a single unitary -/

section Choi

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `∑_{s,t} (A† M(|s⟩⟨t|) A)_{st} = ⟨vec A| J(M) |vec A⟩` for the Choi matrix `J(M)`. -/
noncomputable def choiFun (M : Matrix α α ℂ → Matrix α α ℂ) (A : Matrix α α ℂ) : ℂ :=
  ∑ s, ∑ t, (Aᴴ * M (Matrix.single s t 1) * A) s t

theorem choiFun_nonneg {M : Matrix α α ℂ → Matrix α α ℂ} (hM : BoundMagic.IsKraus M)
    (A : Matrix α α ℂ) : 0 ≤ choiFun M A := by
  obtain ⟨r, K, hK⟩ := hM
  have key : ∀ i s t, (Aᴴ * (K i * Matrix.single s t 1 * (K i)ᴴ) * A : Matrix α α ℂ) s t =
      (Aᴴ * K i) s s * star ((Aᴴ * K i) t t) := by
    intro i s t
    rw [show Aᴴ * (K i * Matrix.single s t 1 * (K i)ᴴ) * A =
      (Aᴴ * K i) * Matrix.single s t 1 * ((K i)ᴴ * A) by simp only [Matrix.mul_assoc]]
    rw [Matrix.mul_apply, Finset.sum_eq_single t]
    · rw [Matrix.mul_apply, Finset.sum_eq_single s]
      · simp [Matrix.mul_apply, conjTranspose_apply, star_sum, mul_comm]
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · intro b _ hb; simp [Matrix.mul_apply, Ne.symm hb]
    · simp
  have h : choiFun M A = ∑ i, (Aᴴ * K i).trace * star ((Aᴴ * K i).trace) := by
    calc choiFun M A
        = ∑ s, ∑ t, ∑ i, (Aᴴ * K i) s s * star ((Aᴴ * K i) t t) := by
          simp only [choiFun, hK, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, key]
      _ = ∑ s, ∑ i, ∑ t, (Aᴴ * K i) s s * star ((Aᴴ * K i) t t) :=
          Finset.sum_congr rfl fun s _ => Finset.sum_comm
      _ = ∑ i, ∑ s, ∑ t, (Aᴴ * K i) s s * star ((Aᴴ * K i) t t) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ => by
          simp only [Matrix.trace, Matrix.diag, star_sum, Finset.sum_mul_sum]
  rw [h]
  exact Finset.sum_nonneg fun i _ => by
    rw [Complex.star_def, Complex.mul_conj]; exact_mod_cast Complex.normSq_nonneg _

end Choi

/-- The summand of the Choi functional of `X ↦ (W_v X W_v†)ᵀ`. -/
theorem choiFun_entry (v : Lab d ι) (A : Op d ι) (s t : ι → ZMod d) :
    (Aᴴ * (weyl v * Matrix.single s t (1 : ℂ) * (weyl v)ᴴ)ᵀ * A : Op d ι) s t =
      star (A (t + v.1) s) * chi (v.2 ⬝ᵥ (s - t)) * A (s + v.1) t := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (s + v.1)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (t + v.1)]
    · rw [transpose_apply, weyl_conj_apply]
      simp [conjTranspose_apply]
    · intro b _ hb
      have : t ≠ b - v.1 := fun h => hb (by rw [h, sub_add_cancel])
      rw [transpose_apply, weyl_conj_apply]
      simp [this]
    · simp
  · intro b _ hb
    have : s ≠ b - v.1 := fun h => hb (by rw [h, sub_add_cancel])
    rw [Matrix.mul_apply, Finset.sum_eq_zero, zero_mul]
    intro x _
    rw [transpose_apply, weyl_conj_apply]
    simp [this]
  · simp

/-- The test matrix `|s₀ + a⟩⟨t₀| - χ(b·(s₀ - t₀)) |t₀ + a⟩⟨s₀|` for the label `v = (a, b)`. -/
noncomputable def witness (v : Lab d ι) (s₀ t₀ : ι → ZMod d) : Op d ι :=
  Matrix.single (s₀ + v.1) t₀ 1 + Matrix.single (t₀ + v.1) s₀ (-chi (v.2 ⬝ᵥ (s₀ - t₀)))

/-- The Choi functional of `X ↦ (W_v X W_v†)ᵀ` on the test matrix is `-2`. -/
theorem choiFun_witness (v : Lab d ι) {s₀ t₀ : ι → ZMod d} (hst : s₀ ≠ t₀) :
    choiFun (fun X : Op d ι => (weyl v * X * (weyl v)ᴴ)ᵀ) (witness v s₀ t₀) = -2 := by
  set c := chi (v.2 ⬝ᵥ (s₀ - t₀))
  set A : Op d ι := witness v s₀ t₀
  have hc : star c * c = 1 := star_chi_mul_chi _
  have hc' : c * chi (v.2 ⬝ᵥ (t₀ - s₀)) = 1 := by
    rw [← chi_add, show v.2 ⬝ᵥ (s₀ - t₀) + v.2 ⬝ᵥ (t₀ - s₀) = 0 by
      simp only [dotProduct_sub]; ring, chi_zero]
  have hA : ∀ x y, A (x + v.1) y = (if x = s₀ ∧ y = t₀ then 1 else 0) +
      if x = t₀ ∧ y = s₀ then -c else 0 := by
    intro x y
    simp only [A, witness, Matrix.add_apply, Matrix.single_apply, add_left_inj]
    congr 1 <;> congr 1 <;> exact propext ⟨fun h => ⟨h.1.symm, h.2.symm⟩,
      fun h => ⟨h.1.symm, h.2.symm⟩⟩
  have ht : ∀ s t, star (A (t + v.1) s) * chi (v.2 ⬝ᵥ (s - t)) * A (s + v.1) t =
      (if s = s₀ ∧ t = t₀ then -1 else 0) + (if s = t₀ ∧ t = s₀ then -1 else 0) := by
    intro s t
    rw [hA, hA]
    by_cases h1 : s = s₀ ∧ t = t₀
    · obtain ⟨rfl, rfl⟩ := h1
      have := hc
      simp only [c, dotProduct_sub, Complex.star_def] at this
      simpa [hst, Ne.symm hst, c, dotProduct_sub] using this
    by_cases h2 : s = t₀ ∧ t = s₀
    · obtain ⟨rfl, rfl⟩ := h2
      simpa [hst, Ne.symm hst, dotProduct_sub, mul_comm] using hc'
    have h1' : ¬ (t = s₀ ∧ s = t₀) := fun h => h2 ⟨h.2, h.1⟩
    have h2' : ¬ (t = t₀ ∧ s = s₀) := fun h => h1 ⟨h.2, h.1⟩
    simp only [h1, h2, h1', h2', ite_false]
    simp
  simp only [choiFun, choiFun_entry, ht, Finset.sum_add_distrib, ite_and]
  norm_num

/-- **The transposition composed with a Weyl unitary is not completely positive**, as soon as
there are two different computational basis states. -/
theorem not_isKraus_transpose_weyl (v : Lab d ι) {s₀ t₀ : ι → ZMod d} (hst : s₀ ≠ t₀) :
    ¬ BoundMagic.IsKraus fun X : Op d ι => (weyl v * X * (weyl v)ᴴ)ᵀ := by
  intro hK
  have := choiFun_nonneg hK (witness v s₀ t₀)
  rw [choiFun_witness v hst] at this
  norm_num [Complex.le_def] at this

/-- A PPT Weyl channel is not a single Weyl unitary: two labels carry positive weight. -/
theorem IsPPTWeyl.exists_ne {p : Lab d ι → ℝ} (hp : IsPPTWeyl p) {s₀ t₀ : ι → ZMod d}
    (hst : s₀ ≠ t₀) (v : Lab d ι) : ∃ w, w ≠ v ∧ 0 < p w := by
  by_contra h
  push Not at h
  have h0 : ∀ w, w ≠ v → p w = 0 := fun w hw => le_antisymm (h w hw) (hp.nonneg w)
  have h1 : p v = 1 := by
    rw [← hp.sum_eq_one, Finset.sum_eq_single v (fun w _ hw => h0 w hw) (by simp)]
  have he : ∀ X : Op d ι, weylChannel p X = weyl v * X * (weyl v)ᴴ := by
    intro X
    rw [weylChannel, Finset.sum_eq_single v (fun w _ hw => by rw [h0 w hw]; simp) (by simp),
      h1]
    simp
  apply not_isKraus_transpose_weyl v hst
  simpa only [he] using hp.ppt

/-- `⟨ψ|E_p(ω)|ψ⟩ = ∑_v p_v ⟨W_v†ψ|ω|W_v†ψ⟩`. -/
theorem fidelity_weylChannel (p : Lab d ι → ℝ) (ω : Op d ι) (ψ : (ι → ZMod d) → ℂ) :
    star ψ ⬝ᵥ weylChannel p ω *ᵥ ψ =
      ∑ v, (p v : ℂ) * (star ((weyl v)ᴴ *ᵥ ψ) ⬝ᵥ ω *ᵥ ((weyl v)ᴴ *ᵥ ψ)) := by
  simp only [weylChannel, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec,
    mulVec_mulVec, dotProduct_mulVec]

theorem unit_conjTranspose_weyl_mulVec (v : Lab d ι) {ψ : (ι → ZMod d) → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) : star ((weyl v)ᴴ *ᵥ ψ) ⬝ᵥ ((weyl v)ᴴ *ᵥ ψ) = 1 := by
  rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec,
    weyl_mul_conjTranspose, one_mulVec, hψ]

omit [DecidableEq n] in
/-- Equal rank-one projectors come from proportional vectors. -/
theorem eq_smul_of_proj_eq {a b : n → ℂ} (ha : star a ⬝ᵥ a = 1) (h : proj a = proj b) :
    a = (star b ⬝ᵥ a) • b := by
  have := congrArg (· *ᵥ a) h
  simp only [proj_mulVec, ha, one_smul] at this
  exact this

/-- **A PPT Weyl output of fidelity one with a pure state**: if `⟨ψ|E_p(ω)|ψ⟩ = 1` for a PPT
Weyl channel, a state `ω` and a unit vector `ψ`, then `ψ` is an eigenvector of a Weyl operator
`W_u` with `u ≠ 0`. -/
theorem exists_weyl_eigen_of_fidelity {p : Lab d ι → ℝ} (hp : IsPPTWeyl p) {ω : Op d ι}
    (hω : IsState ω) {s₀ t₀ : ι → ZMod d} (hst : s₀ ≠ t₀) {ψ : (ι → ZMod d) → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) (h1 : star ψ ⬝ᵥ weylChannel p ω *ᵥ ψ = 1) :
    ∃ u : Lab d ι, u ≠ 0 ∧ ∃ c : ℂ, weyl u *ᵥ ψ = c • ψ := by
  set φ : Lab d ι → (ι → ZMod d) → ℂ := fun v => (weyl v)ᴴ *ᵥ ψ
  have hφ : ∀ v, star (φ v) ⬝ᵥ φ v = 1 := fun v => unit_conjTranspose_weyl_mulVec v hψ
  have hle : ∀ v, star (φ v) ⬝ᵥ ω *ᵥ φ v ≤ 1 := fun v => fidelity_le_one hω.1 hω.2 (hφ v)
  -- every label in the support has fidelity one
  have hsum : ∑ v, (p v : ℂ) * (1 - star (φ v) ⬝ᵥ ω *ᵥ φ v) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [← fidelity_weylChannel, h1, ← Complex.ofReal_sum, hp.sum_eq_one]
    simp
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun v _ =>
    mul_nonneg (Complex.zero_le_real.2 (hp.nonneg v)) (sub_nonneg.2 (hle v))).1 hsum
  have hone : ∀ v, 0 < p v → ω = proj (φ v) := by
    intro v hv
    have := hterm v (Finset.mem_univ v)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (Complex.ofReal_eq_zero.1 h) hv.ne'
    · exact eq_proj_of_fidelity hω.1 hω.2 (hφ v) (sub_eq_zero.1 h).symm
  -- two labels in the support
  obtain ⟨v, hv⟩ : ∃ v, 0 < p v := by
    by_contra h
    push Not at h
    have : ∑ v, p v ≤ 0 := Finset.sum_nonpos fun v _ => h v
    rw [hp.sum_eq_one] at this
    norm_num at this
  obtain ⟨w, hwv, hw⟩ := hp.exists_ne hst v
  have hvw := eq_smul_of_proj_eq (hφ v) ((hone v hv).symm.trans (hone w hw))
  -- `W_w W_v† ψ = λ ψ`
  refine ⟨w - v, sub_ne_zero.2 hwv, (star (φ w) ⬝ᵥ φ v) * star (chi (-((w.2 - v.2) ⬝ᵥ v.1))),
    ?_⟩
  have e : weyl w *ᵥ φ v = (star (φ w) ⬝ᵥ φ v) • ψ := by
    conv_lhs => rw [hvw]
    rw [mulVec_smul]
    simp only [φ, mulVec_mulVec, weyl_mul_conjTranspose, one_mulVec]
  have e2 : weyl w *ᵥ φ v = chi (-((w.2 - v.2) ⬝ᵥ v.1)) • (weyl (w - v) *ᵥ ψ) := by
    simp only [φ, mulVec_mulVec, weyl_mul_conjTranspose_weyl, smul_mulVec]
  rw [e2] at e
  have hc := star_chi_mul_chi (-((w.2 - v.2) ⬝ᵥ v.1))
  calc weyl (w - v) *ᵥ ψ
      = (star (chi (-((w.2 - v.2) ⬝ᵥ v.1))) * chi (-((w.2 - v.2) ⬝ᵥ v.1))) •
          (weyl (w - v) *ᵥ ψ) := by rw [hc, one_smul]
    _ = _ := by rw [mul_smul, e, smul_smul, mul_comm]

/-- **Pure states in `B_n` are Weyl eigenvectors** (arXiv:2611.41046, Lemma 2, the step
"the pure states of `B_n` are stabilizer states", in the form used for the converse of
Veitch–Ferrie–Gross–Emerson): if `|ψ⟩⟨ψ| ∈ B_n`, then `ψ` is an eigenvector of some Weyl
operator `W_u` with `u ≠ 0`. The hypothesis `s₀ ≠ t₀` says that the register has two different
computational basis states (`n ≥ 1` and `d ≥ 2`). -/
theorem exists_weyl_eigen_of_mem_boundSet {s₀ t₀ : ι → ZMod d} (hst : s₀ ≠ t₀)
    {ψ : (ι → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (h : proj ψ ∈ boundSet d ι) :
    ∃ u : Lab d ι, u ≠ 0 ∧ ∃ c : ℂ, weyl u *ᵥ ψ = c • ψ := by
  rw [boundSet, convexHull_eq] at h
  obtain ⟨κ, t, w, z, hw0, hw1, hz, hcm⟩ := h
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
  set F : Op d ι → ℂ := fun ρ => star ψ ⬝ᵥ ρ *ᵥ ψ
  have hF1 : F (proj ψ) = 1 := by
    simp only [F, proj_mulVec, hψ, one_smul]
  have hlin : F (∑ i ∈ t, w i • z i) = ∑ i ∈ t, (w i : ℂ) * F (z i) := by
    simp only [F, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.coe_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hle : ∀ i ∈ t, F (z i) ≤ 1 := by
    intro i hi
    obtain ⟨p, ω, hp, hω, he⟩ := hz i hi
    have hs := IsState.weylChannel hp hω
    rw [← he] at hs
    exact fidelity_le_one hs.1 hs.2 hψ
  have hsum : ∑ i ∈ t, (w i : ℂ) * (1 - F (z i)) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [← hlin, hcm, hF1, ← Complex.ofReal_sum, hw1]
    simp
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i hi =>
    mul_nonneg (Complex.zero_le_real.2 (hw0 i hi)) (sub_nonneg.2 (hle i hi))).1 hsum
  obtain ⟨i, hi, hwi⟩ : ∃ i ∈ t, w i ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [Finset.sum_eq_zero hc] at hw1
    norm_num at hw1
  obtain ⟨p, ω, hp, hω, he⟩ := hz i hi
  have hFi : F (z i) = 1 := by
    rcases mul_eq_zero.1 (hterm i hi) with h | h
    · exact absurd (Complex.ofReal_eq_zero.1 h) hwi
    · exact (sub_eq_zero.1 h).symm
  rw [he] at hFi
  exact exists_weyl_eigen_of_fidelity hp hω hst hψ hFi

end BoundMagicQudit
