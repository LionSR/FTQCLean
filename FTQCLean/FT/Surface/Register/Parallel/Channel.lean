/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Register.Parallel.TP

/-!
# From a branch law to a decoded projective instrument

Trace preservation alone does not fix the probabilities of labels attached
to proportional branches. Here the labels are outcomes of a projective
measurement. Apply completeness to an input projected into one outcome.
This fixes the total squared amplitude in that fiber whenever the outcome
can occur. No conditioning on a nonzero Born probability is needed.

Only the decoded label is visible to the subsequent controller. The
summed-out records may be used internally by the correction circuit.
-/

open Finset Matrix

namespace LatticeSurgery.Seam.Parallel

variable {X I B : Type} [Fintype X] [Fintype I] [Fintype B]

/-- Born mass of an unnormalized vector. -/
noncomputable def mass (ψ : X → ℂ) : ℝ := ∑ x, Complex.normSq (ψ x)

theorem mass_nonneg (ψ : X → ℂ) : 0 ≤ mass ψ :=
  sum_nonneg fun _ _ => Complex.normSq_nonneg _

@[simp] theorem mass_zero : mass (0 : X → ℂ) = 0 := by simp [mass]

theorem mass_eq_zero_iff (ψ : X → ℂ) : mass ψ = 0 ↔ ψ = 0 := by
  refine ⟨fun hz => ?_, by rintro rfl; exact mass_zero⟩
  funext x
  exact Complex.normSq_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).mp hz x (mem_univ x))

theorem mass_smul (a : ℂ) (ψ : X → ℂ) : mass (a • ψ) = Complex.normSq a * mass ψ := by
  simp [mass, Finset.mul_sum]

theorem mass_complex (ψ : X → ℂ) : (mass ψ : ℂ) = star ψ ⬝ᵥ ψ := by
  simp only [mass, Complex.ofReal_sum, dotProduct, Pi.star_apply]
  exact sum_congr rfl fun x _ => by rw [mul_comm, Complex.star_def, Complex.mul_conj]

variable [DecidableEq X] {K : I → Matrix X X ℂ}

theorem mass_tp (tp : Kraus.IsTP K) (ψ : X → ℂ) :
    ∑ i, mass (K i *ᵥ ψ) = mass ψ := by
  apply Complex.ofReal_injective
  unfold Kraus.IsTP at tp
  simp only [Complex.ofReal_sum, mass_complex, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, ← dotProduct_sum, ← Matrix.sum_mulVec, tp, Matrix.one_mulVec]

variable [DecidableEq B] {S : Submodule ℂ (X → ℂ)} {P : B → Matrix X X ℂ} {label : I → B}

/-- A complete implementation with private records and a visible projective outcome. -/
structure Resolves (S : Submodule ℂ (X → ℂ)) (K : I → Matrix X X ℂ)
    (P : B → Matrix X X ℂ) (label : I → B) : Prop where
  actual : Kraus.IsTP K
  ideal : Kraus.IsTP P
  maps : ∀ b, ∀ ψ ∈ S, P b *ᵥ ψ ∈ S
  cut : ∀ b c, P b * P c = if b = c then P c else 0
  branch : ∀ i, ∃ a : ℂ, ∀ ψ ∈ S, K i *ᵥ ψ = a • (P (label i) *ᵥ ψ)

namespace Resolves

theorem weights (h : Resolves S K P label) {a : I → ℂ}
    (ha : ∀ i, ∀ ψ ∈ S, K i *ᵥ ψ = a i • (P (label i) *ᵥ ψ)) (b : B) :
    (∑ i with label i = b, Complex.normSq (a i)) = 1 ∨ ∀ ψ ∈ S, P b *ᵥ ψ = 0 := by
  by_cases live : ∃ ψ ∈ S, P b *ᵥ ψ ≠ 0
  · obtain ⟨ψ, enc, nz⟩ := live
    left
    apply mul_right_cancel₀ (mt (mass_eq_zero_iff _).mp nz)
    rw [one_mul]
    refine Eq.trans ?_ (mass_tp h.actual (P b *ᵥ ψ))
    rw [Finset.sum_mul, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    rw [ha i _ (h.maps b ψ enc), Matrix.mulVec_mulVec, h.cut]
    split_ifs <;> simp [mass_smul]
  · right
    push Not at live
    exact live

/-- Any continuation homogeneous in Born weight sees exactly the ideal
unnormalized outcome. This includes continuations which themselves branch. -/
theorem fiber {W : Type} [AddCommMonoid W] [Module ℝ W] (h : Resolves S K P label)
    (b : B) (C : (X → ℂ) → W)
    (scales : ∀ (a : ℂ) (ψ : X → ℂ), C (a • ψ) = Complex.normSq a • C ψ)
    {ψ : X → ℂ} (enc : ψ ∈ S) :
    ∑ i with label i = b, C (K i *ᵥ ψ) = C (P b *ᵥ ψ) := by
  choose a ha using h.branch
  calc
    _ = (∑ i with label i = b, Complex.normSq (a i)) • C (P b *ᵥ ψ) := by
      rw [Finset.sum_smul]
      refine sum_congr rfl fun i hi => ?_
      rw [ha i ψ enc, (mem_filter.mp hi).2, scales]
    _ = _ := by
      rcases h.weights ha b with norm | zero
      · rw [norm, one_smul]
      · have cz : C 0 = 0 := by simpa using scales 0 0
        rw [zero ψ enc, cz, smul_zero]

theorem continuation {W : Type} [AddCommMonoid W] [Module ℝ W] (h : Resolves S K P label)
    (C : B → (X → ℂ) → W)
    (scales : ∀ b (a : ℂ) (ψ : X → ℂ), C b (a • ψ) = Complex.normSq a • C b ψ)
    {ψ : X → ℂ} (enc : ψ ∈ S) :
    ∑ i, C (label i) (K i *ᵥ ψ) = ∑ b, C b (P b *ᵥ ψ) := by
  rw [← sum_fiberwise univ label]
  refine sum_congr rfl fun b _ => ?_
  refine Eq.trans (sum_congr rfl fun i hi => ?_) (h.fiber b (C b) (scales b) enc)
  rw [(mem_filter.mp hi).2]

open scoped Kronecker in
/-- Equality of the quantum outputs in a fixed visible sector. The input
may be entangled with any finite reference. Its columns are encoded on
the measured system. Hermiticity suffices, with no normalization needed. -/
theorem channel {R : Type} [Fintype R] [DecidableEq R] (h : Resolves S K P label)
    (b : B) (ρ : Matrix (X × R) (X × R) ℂ) (herm : ρ.IsHermitian)
    (enc : ∀ r j, (fun x => ρ (x, r) j) ∈ S) :
    (∑ i with label i = b,
      (K i ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (K i ⊗ₖ (1 : Matrix R R ℂ))ᴴ) =
      (P b ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (P b ⊗ₖ (1 : Matrix R R ℂ))ᴴ := by
  choose a ha using h.branch
  let A := P b ⊗ₖ (1 : Matrix R R ℂ)
  have act (D : Matrix X X ℂ) (x : X) (r : R) (j : X × R) :
      ((D ⊗ₖ (1 : Matrix R R ℂ)) * ρ) (x, r) j = (D *ᵥ fun y => ρ (y, r) j) x := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.mulVec, dotProduct, mul_ite, ite_mul]
  calc
    _ = (∑ i with label i = b, Complex.normSq (a i)) • (A * ρ * Aᴴ) := by
      rw [Finset.sum_smul]
      refine sum_congr rfl fun i hi => ?_
      have left : (K i ⊗ₖ (1 : Matrix R R ℂ)) * ρ = a i • (A * ρ) := by
        ext ⟨x, r⟩ j
        have col := congrFun (ha i _ (enc r j)) x
        rw [(mem_filter.mp hi).2] at col
        rw [act, col, Matrix.smul_apply, act]
        rfl
      have right : ρ * (K i ⊗ₖ (1 : Matrix R R ℂ))ᴴ = star (a i) • (ρ * Aᴴ) := by
        simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, herm.eq] using
          congrArg Matrix.conjTranspose left
      rw [left, Matrix.smul_mul, Matrix.mul_assoc, right, Matrix.mul_smul,
        ← Matrix.mul_assoc, smul_smul, Complex.star_def, Complex.mul_conj,
        Complex.coe_smul]
    _ = _ := by
      rcases h.weights ha b with norm | zero
      · rw [norm, one_smul]
      · have dead : A * ρ = 0 := by
          ext ⟨x, r⟩ j
          rw [act, zero _ (enc r j)]
          rfl
        rw [dead, Matrix.zero_mul, smul_zero]

end Resolves

variable {m T : ℕ}

noncomputable def Record.bit (r : Record m T) := SurfaceComputation.Frontier.label r.o

theorem Faults.resolves (f : Faults m T) (good : ¬ f.Fails) :
    Resolves (incoming m).codeSpace f.corrected (Split.parityProj m) Record.bit where
  actual := f.tp_corrected
  ideal := tp_parity m
  maps b _ h := Split.projected_mem b h
  cut := parity_mul m
  branch := f.stream_law good

end LatticeSurgery.Seam.Parallel
