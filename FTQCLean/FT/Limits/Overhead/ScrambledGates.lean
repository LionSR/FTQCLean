/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Limits.Overhead.ReadLowerBound
import QICLean.Channel.PartialTrace.PartialTraceDomination

/-!
# Gates followed by depolarizing noise are noisy reads

Let `M` be a channel on the sites of `A`. By the pinching bound `ρ ≤ D * (1 ⊗ tr_A ρ)`, where `D` is
the dimension of these sites, `M ≤ D ^ 2 * scramble A` in the order of positive maps
(`ActsOn.le_scramble`). So a gate that replaces its sites by the maximally mixed state with
probability `p` is, for every input, at least `p / D ^ 2` times the same gate with any other input
(`IsScrambledGate.isNoisyRead`). Independent depolarizing noise of rate `q` on each of the sites of
`A` replaces all of them with probability `q ^ #A`.

Only positivity is used, not complete positivity.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder Kronecker

namespace NoisyReads

variable {ι α V X : Type*} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]

/-- The configurations of the sites in `A` and of the others. -/
def cut (A : Finset V) : (V → X) ≃ ({v // v ∈ A} → X) × ({v // v ∉ A} → X) :=
  Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ => X

/-- The reduced state of the sites outside `A`. -/
noncomputable def reduced (A : Finset V) (ρ : Matrix (V → X) (V → X) ℂ) :
    Matrix ({v // v ∉ A} → X) ({v // v ∉ A} → X) ℂ :=
  partialTraceLeft (ρ.submatrix (cut A).symm (cut A).symm)

/-- The completely depolarizing channel on the sites of `A`. -/
noncomputable def scramble (A : Finset V) :
    Matrix (V → X) (V → X) ℂ →ₗ[ℂ] Matrix (V → X) (V → X) ℂ where
  toFun ρ := ((Fintype.card X : ℂ) ^ #A)⁻¹ •
    ((1 : Matrix ({v // v ∈ A} → X) ({v // v ∈ A} → X) ℂ) ⊗ₖ reduced A ρ).submatrix (cut A) (cut A)
  map_add' ρ σ := by
    ext i j
    simp [reduced, kroneckerMap_apply, sum_add_distrib, mul_add]
  map_smul' r ρ := by
    ext i j
    simp [reduced, kroneckerMap_apply, ← mul_sum]
    ring

/-- `M` is a positive map that acts on the sites of `A` only and preserves the trace there. -/
structure ActsOn (A : Finset V) (M : Matrix (V → X) (V → X) ℂ →ₗ[ℂ] Matrix (V → X) (V → X) ℂ) :
    Prop where
  pos : IsPositiveMap M
  reduced_eq : ∀ ρ, reduced A (M ρ) = reduced A ρ

omit [DecidableEq X] in
theorem trace_reduced (A : Finset V) (ρ : Matrix (V → X) (V → X) ℂ) :
    (reduced A ρ).trace = ρ.trace := by
  unfold reduced
  rw [trace_partialTraceLeft]
  simp only [trace, diag_apply, submatrix_apply]
  exact Equiv.sum_comp (cut A).symm fun s => ρ s s

omit [DecidableEq X] in
theorem ActsOn.trace {A : Finset V} {M : Matrix (V → X) (V → X) ℂ →ₗ[ℂ] Matrix (V → X) (V → X) ℂ}
    (h : ActsOn A M) (ρ : Matrix (V → X) (V → X) ℂ) : (M ρ).trace = ρ.trace := by
  rw [← trace_reduced A, h.reduced_eq, trace_reduced]

omit [Fintype V] in
theorem scramble_isPositiveMap [Finite V] (A : Finset V) :
    IsPositiveMap (scramble (X := X) A) := by
  have := Fintype.ofFinite V
  intro ρ hρ
  refine PosSemidef.smul (PosSemidef.submatrix ?_ _) (by positivity)
  exact PosSemidef.one.kronecker (hρ.submatrix _).partialTraceLeft

omit [Fintype V] in
theorem reduced_scramble [Nonempty X] (A : Finset V) (ρ : Matrix (V → X) (V → X) ℂ) :
    reduced A (scramble A ρ) = reduced A ρ := by
  have h0 : ((Fintype.card X : ℂ) ^ #A) ≠ 0 := by simp
  have : (scramble A ρ).submatrix (cut A).symm (cut A).symm = ((Fintype.card X : ℂ) ^ #A)⁻¹ •
      ((1 : Matrix ({v // v ∈ A} → X) ({v // v ∈ A} → X) ℂ) ⊗ₖ reduced A ρ) := by
    ext i j
    simp [scramble]
  conv_lhs => rw [reduced, this]
  rw [show ∀ (c : ℂ) M, partialTraceLeft (c • M : Matrix (({v // v ∈ A} → X) ×
      ({v // v ∉ A} → X)) _ ℂ) = c • partialTraceLeft M from fun c M => by
        ext i j; simp [mul_sum], partialTraceLeft_kronecker, trace_one, smul_smul]
  simp [h0]

omit [Fintype V] in
/-- **Domination.** Any channel on the sites of `A` is at most `D ^ 2` times the completely
depolarizing one, where `D` is the dimension of these sites. -/
theorem ActsOn.le_scramble [Finite V] [Nonempty X] {A : Finset V}
    {M : Matrix (V → X) (V → X) ℂ →ₗ[ℂ] Matrix (V → X) (V → X) ℂ} (h : ActsOn A M)
    {ρ : Matrix (V → X) (V → X) ℂ} (hρ : ρ.PosSemidef) :
    ((((Fintype.card X : ℂ) ^ #A) ^ 2) • scramble A ρ - M ρ).PosSemidef := by
  have := Fintype.ofFinite V
  have h0 : ((Fintype.card X : ℂ) ^ #A) ≠ 0 := by simp
  have h1 := Matrix.le_iff.1 (((h.pos ρ hρ).submatrix (cut A).symm)
    |>.le_card_smul_one_kronecker_partialTraceLeft)
  have h2 := h1.submatrix (cut A)
  convert h2 using 1
  ext i j
  have h3 : partialTraceLeft ((M ρ).submatrix (cut A).symm (cut A).symm) = reduced A ρ :=
    h.reduced_eq ρ
  rw [h3]
  simp only [scramble, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sub_apply, Matrix.smul_apply,
    submatrix_apply, Equiv.symm_apply_apply, smul_eq_mul, Fintype.card_fun, Fintype.card_coe]
  push_cast
  field_simp

/-- A gate on the sites of `A`, controlled by the inputs in `I`, after which these sites are
replaced by the maximally mixed state with probability `p`. -/
structure IsScrambledGate (p : ℝ) (A : Finset V) (I : Finset ι)
    (G : (ι → α) → Matrix (V → X) (V → X) ℂ →ₗ[ℂ] Matrix (V → X) (V → X) ℂ) : Prop where
  congr : ∀ x y, (∀ i ∈ I, x i = y i) → G x = G y
  gate : ∀ x, ∃ M, ActsOn A M ∧ G x = ((1 - p : ℝ) : ℂ) • M + (p : ℂ) • scramble A

theorem IsScrambledGate.isNoisyRead [Nonempty X] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {A : Finset V} {I : Finset ι}
    {G : (ι → α) → Matrix (V → X) (V → X) ℂ →ₗ[ℂ] Matrix (V → X) (V → X) ℂ}
    (h : IsScrambledGate p A I G) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : η * ((Fintype.card X : ℝ) ^ #A) ^ 2 ≤ p) : IsNoisyRead η I G where
  congr := h.congr
  pos x ρ hρ := by
    obtain ⟨M, hM, hG⟩ := h.gate x
    have h1 : (0 : ℂ) ≤ ((1 - p : ℝ) : ℂ) := by exact_mod_cast sub_nonneg.2 hp1
    have h2 : (0 : ℂ) ≤ (p : ℂ) := by exact_mod_cast hp0
    rw [hG, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply]
    exact ((hM.pos ρ hρ).smul h1).add ((scramble_isPositiveMap A ρ hρ).smul h2)
  trace x ρ := by
    obtain ⟨M, hM, hG⟩ := h.gate x
    have h1 : (scramble A ρ).trace = ρ.trace := by
      rw [← trace_reduced A, reduced_scramble, trace_reduced]
    rw [hG]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, trace_add, trace_smul, hM.trace, h1,
      smul_eq_mul]
    push_cast
    ring
  dominates x y ρ hρ := by
    obtain ⟨M, hM, hG⟩ := h.gate x
    obtain ⟨M', hM', hG'⟩ := h.gate y
    set D : ℝ := (Fintype.card X : ℝ) ^ #A with hD
    have hD1 : 1 ≤ D := one_le_pow₀ (Nat.one_le_cast.2 Fintype.card_pos)
    have h1 := hM'.le_scramble hρ
    have e : (G x - (η : ℂ) • G y) ρ = ((1 - p : ℝ) : ℂ) • M ρ +
        ((η * (1 - p) : ℝ) : ℂ) • ((((Fintype.card X : ℂ) ^ #A) ^ 2) • scramble A ρ - M' ρ) +
        ((p - η * (1 - p) * D ^ 2 - η * p : ℝ) : ℂ) • scramble A ρ := by
      rw [hG, hG', hD]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply]
      push_cast
      module
    have k1 : (0 : ℂ) ≤ ((1 - p : ℝ) : ℂ) := by exact_mod_cast sub_nonneg.2 hp1
    have k2 : (0 : ℂ) ≤ ((η * (1 - p) : ℝ) : ℂ) := by
      exact_mod_cast mul_nonneg hη0 (sub_nonneg.2 hp1)
    have k3 : (0 : ℂ) ≤ ((p - η * (1 - p) * D ^ 2 - η * p : ℝ) : ℂ) := by
      have h2 : η * 1 ≤ η * D ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hD1) hη0
      have : 0 ≤ p - η * (1 - p) * D ^ 2 - η * p := by nlinarith
      exact_mod_cast this
    rw [e]
    exact (((hM.pos ρ hρ).smul k1).add (h1.smul k2)).add
      ((scramble_isPositiveMap A ρ hρ).smul k3)

end NoisyReads
