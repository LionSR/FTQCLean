/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Control.PauliCorrections
import FTQCLean.Quantum.Channel.PhysicalNoise
import FTQCLean.Quantum.State.PurityFidelity

/-!
# Choosing a correction menu by Clifford averaging

Fix any binary linear space of distinct Pauli labels. A symplectic
relabeling can be chosen so the remaining purity gap is at most
the fraction `(D² - M) / (M (D² - 1))` of the initial gap. Here
`M` is the size of the menu and `D` the Hilbert-space dimension.
The relabeling is a classical design choice. The device never has
to apply the Clifford.

The finite correction comes from sampling nonidentity labels
without replacement. The symplectic type of the label space can
be prescribed in advance, including an isotropic space for
commuting corrections.
-/

open Matrix Finset Pauli
open scoped MatrixOrder ComplexOrder

namespace BellPair

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {ρ σ : Matrix (ι → F2) (ι → F2) ℂ}

private theorem choose_relabel {L : Ω → Symp ι F2} [Zero Ω] (hl : L 0 = 0)
    (hj : Function.Injective L) (f : Symp ι F2 → ℝ) :
    ∃ φ : PauliAut ι, ((∑ i, f (φ.symplecticMatrix *ᵥ L i)) - f 0) *
        ((Fintype.card (Symp ι F2) : ℝ) - 1) ≤
      ((Fintype.card Ω : ℝ) - 1) * ((∑ v, f v) - f 0) := by
  classical
  let _ := Fintype.ofFinite (PauliAut ι)
  let _ := PauliAut.sympAction (ι := ι)
  let S := (univ : Finset Ω).erase 0
  let m := (Fintype.card Ω : ℝ) - 1
  let d := (Fintype.card (Symp ι F2) : ℝ) - 1
  let g (φ : PauliAut ι) := (∑ i ∈ S, f (φ⁻¹ • L i)) * d
  let z := m * ((∑ v, f v) - f 0)
  have hS : (S.card : ℝ) = m := by
    rw [show S = univ.erase 0 from rfl, card_erase_of_mem (mem_univ _), card_univ,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hs (i) (hi : i ∈ S) :
      (∑ φ : PauliAut ι, f (φ⁻¹ • L i)) * d =
        Fintype.card (PauliAut ι) * ((∑ v, f v) - f 0) := by
    rw [← sum_erase_eq_sub (mem_univ _)]
    apply sum_inv_smul_mul_eq (0 : Symp ι F2) (fun _ => mulVec_zero _)
      (fun _ _ hv hw => PauliAut.exists_symplecticMatrix_mulVec_eq hv hw)
    rw [← hl]
    exact hj.ne (mem_erase.mp hi).1
  have hsum : ∑ φ, g φ = ∑ _ : PauliAut ι, z := by
    unfold g
    rw [← sum_mul, sum_comm, sum_mul, sum_congr rfl hs, sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul, card_univ, hS]
    exact mul_left_comm _ _ _
  obtain ⟨φ, _, hφ⟩ := exists_le_of_sum_le univ_nonempty hsum.le
  refine ⟨φ⁻¹, ?_⟩
  unfold g S at hφ
  rw [sum_erase_eq_sub (mem_univ _), hl, show φ⁻¹ • (0 : Symp ι F2) = 0 from mulVec_zero _] at hφ
  exact hφ

/-- The gap multiplier for sampling `M` distinct labels from the
`D²` Pauli labels by a symplectic relabeling. -/
noncomputable def gapFactor (D M : ℕ) : ℝ :=
  ((D : ℝ) ^ 2 - M) / (M * ((D : ℝ) ^ 2 - 1))

private theorem gap_calc {D M : ℕ} (hd : 1 < D) (hm : 0 < M)
    {p q : ℝ} (h : (q * M - p) * ((D : ℝ) ^ 2 - 1) ≤
      ((M : ℝ) - 1) * (D - p)) :
    D * q - 1 ≤ gapFactor D M * (D * p - 1) := by
  have hD : 1 < (D : ℝ) := by exact_mod_cast hd
  have h1 : (0 : ℝ) < D ^ 2 - 1 := by nlinarith
  rw [gapFactor, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg D)]

/-- **One Clifford relabeling of any additive menu.** The same
bound works for every prescribed commutation pattern. -/
theorem exists_pauliMenu_gap [Nonempty ι] [AddCommGroup Ω] {L : Ω → Symp ι F2}
    (hl : ∀ a b, L (a + b) = L a + L b) (hj : Function.Injective L)
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∃ φ : PauliAut ι,
      purityGap (averageUndo (pauliMenu fun i => φ.symplecticMatrix *ᵥ L i) ρ) ≤
        gapFactor (Fintype.card (ι → F2)) (Fintype.card Ω) * purityGap ρ := by
  have hz : L 0 = 0 := by simpa using (hl 0 0).symm
  obtain ⟨φ, hφ⟩ := choose_relabel hz hj (pauliOverlap ρ)
  refine ⟨φ, gap_calc Fintype.one_lt_card Fintype.card_pos ?_⟩
  have hm (a b) : φ.symplecticMatrix *ᵥ L (a + b) =
      φ.symplecticMatrix *ᵥ L a + φ.symplecticMatrix *ᵥ L b := by rw [hl, mulVec_add]
  rw [trace_sq_averageUndo (L := fun i => φ.symplecticMatrix *ᵥ L i) hm hp]
  rwa [(hermBasis ι).card_eq, Nat.cast_pow, sum_pauliOverlap ht, pauliOverlap_zero] at hφ

theorem gapFactor_nonneg {D M : ℕ} (hD : 1 < D) (hM : M ≤ D ^ 2) :
    0 ≤ gapFactor D M := by
  have hd : 1 < (D : ℝ) := by exact_mod_cast hD
  have hm : (M : ℝ) ≤ D ^ 2 := by exact_mod_cast hM
  exact div_nonneg (sub_nonneg.mpr hm) (mul_nonneg (Nat.cast_nonneg _) (by nlinarith))

theorem gapFactor_le_inv {D M : ℕ} (hD : 1 < D) (hM : 0 < M) :
    gapFactor D M ≤ (M : ℝ)⁻¹ := by
  have hd : 1 < (D : ℝ) := by exact_mod_cast hD
  have hm : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hd' : (0 : ℝ) < D ^ 2 - 1 := by nlinarith
  rw [gapFactor, div_le_iff₀ (by positivity), inv_mul_cancel_left₀ (by positivity)]
  exact sub_le_sub_left hm _

section Arbitrary

variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Nonempty Ω]
    {U : Ω → Matrix A A ℂ} {X : Matrix A A ℂ} {g : ℝ}

/-- Any gap bound for the average before correction suffices.
The returned state is normalized and its measurement can be
extracted by `CanPrepare.realize`. -/
theorem prepare_of_gap (hu : ∀ i, U i ∈ unitaryGroup A ℂ)
    (hp : X.PosSemidef) (ht : X.trace = 1) (hg : purityGap (averageUndo U X) ≤ g) :
    ∃ Y, CanPrepare U Y ∧ Y.trace = 1 ∧ (1 + g)⁻¹ ≤ rootFidelity X Y ^ 2 ∧
      traceDistance X Y ≤ Real.sqrt (g / (1 + g)) := by
  have hT := transfer_averageUndo hu hp
  have hpos := hT.posSemidef.1
  have htr := hT.trace_eq.trans ht
  have hx := purityGap_nonneg hpos.isHermitian htr
  have hg' := hx.trans hg
  obtain ⟨Y, hY, hs, hl⟩ := prepare_of_average hu hp
  have hf : (1 + g)⁻¹ ≤ rootFidelity X Y ^ 2 :=
    (inv_anti₀ (by positivity) (add_le_add_right hg (1 : ℝ))).trans
      ((inv_le_rootFidelity_uniform_sq hpos htr).trans
        (pow_le_pow_left₀ (rootFidelity_nonneg _ _) hl 2))
  refine ⟨Y, hY, hs, hf, (traceDistance_le_sqrt_one_sub_rootFidelity_sq hp
    hY.posSemidef ht hs).trans (Real.sqrt_le_sqrt ?_)⟩
  have h : 1 - (1 + g)⁻¹ = g / (1 + g) := by
    field_simp
    ring
  rw [← h]
  exact sub_le_sub_left hf _

end Arbitrary

/-- **Finite Pauli preparation bound.** A fixed linear menu of
`M` distinct Pauli labels, after a state-dependent symplectic
relabeling, suffices at squared root fidelity at least
`1 / (1 + gapFactor D M * purityGap ρ)`. -/
theorem exists_pauliMenu_fidelity [Nonempty ι] [AddCommGroup Ω] {L : Ω → Symp ι F2}
    (hl : ∀ a b, L (a + b) = L a + L b) (hj : Function.Injective L)
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    let g := gapFactor (Fintype.card (ι → F2)) (Fintype.card Ω) * purityGap ρ
    ∃ φ : PauliAut ι, ∃ σ, CanPrepare (pauliMenu fun i => φ.symplecticMatrix *ᵥ L i) σ ∧
      σ.trace = 1 ∧ (1 + g)⁻¹ ≤ rootFidelity ρ σ ^ 2 ∧
      traceDistance ρ σ ≤ Real.sqrt (g / (1 + g)) := by
  obtain ⟨φ, hφ⟩ := exists_pauliMenu_gap hl hj hp ht
  exact ⟨φ, prepare_of_gap (pauliMenu_unitary _) hp ht hφ⟩

end BellPair
