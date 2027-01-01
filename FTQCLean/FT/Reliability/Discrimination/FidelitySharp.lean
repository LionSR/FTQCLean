/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Discrimination.FidelityNorm
import FTQCLean.FT.Reliability.Discrimination.DampingMemory

/-!
# Attainment of the fidelity bound

A channel with a pure output has a product input attaining the upper
bound. This section proves an exact equivalence between the sets of
fidelity lower bounds for amplitude damping tensored with a partner
and for the partner alone.
-/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

namespace Reliability.Bath

noncomputable section

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

theorem root_letter [DecidableEq A] (i : A) {P : Matrix A A ℂ} (hp : P.PosSemidef)
    {p : ℝ} (he : P i i = (p : ℂ)) : rootFidelity (letter i) P ^ 2 = p := by
  have hn : 0 ≤ p := by
    have h := hp.diag_nonneg (i := i)
    rw [he] at h
    exact (Complex.nonneg_iff.mp h).1
  have hs : CFC.sqrt (letter i) = letter i := by
    apply CFC.sqrt_unique
    · simp [letter, single_mul_single_same]
    exact (letter_pos _).nonneg
  have ht : CFC.sqrt (letter i * P * letter i) = (√p : ℂ) • letter i := by
    apply CFC.sqrt_unique
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt hn]
      simp [letter, Matrix.single_mul_single_same, Matrix.single_mul_mul_single, he]
    exact ((letter_pos i).smul (Complex.nonneg_iff.mpr ⟨Real.sqrt_nonneg _, rfl⟩)).nonneg
  have hv := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  rw [rootFidelity, ← rectangularTraceNorm_square, rectangularTraceNorm_reindex, hs,
    ← rectangularTraceNorm_conjTranspose (_ * CFC.sqrt P), conjTranspose_mul, hv.eq,
    (letter_pos _).isHermitian.eq, rectangularTraceNorm_eq_re_trace_sqrt_gram,
    conjTranspose_mul, hv.eq, (letter_pos _).isHermitian.eq, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (CFC.sqrt _) (CFC.sqrt _), CFC.sqrt_mul_sqrt_self _ hp.nonneg,
    ht, trace_smul, letter_trace, smul_eq_mul, mul_one, Complex.ofReal_re, Real.sq_sqrt hn]

theorem root_product [DecidableEq A] [DecidableEq B] {P R : Matrix A A ℂ}
    {X Y : Matrix B B ℂ} (hp : P.PosSemidef) (hr : R.PosSemidef)
    (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    rootFidelity (P ⊗ₖ X) (R ⊗ₖ Y) = rootFidelity P R * rootFidelity X Y := by
  simp only [rootFidelity, ← rectangularTraceNorm_square, rectangularTraceNorm_reindex,
    sqrt_kronecker hp hx, sqrt_kronecker hr hy, ← mul_kronecker_mul,
    rectangularTraceNorm_kronecker]

omit [Fintype A] [Fintype B] in
private theorem dyad_place [DecidableEq A] (i : A) (u : B → ℂ) :
    dyad ((Function.uncurry (Pi.single i u))) ((Function.uncurry (Pi.single i u)))
      = letter i ⊗ₖ dyad u u := by
  ext ⟨j, k⟩ ⟨l, m⟩
  by_cases hj : j = i <;> by_cases hl : l = i <;>
    simp [Function.uncurry, dyad, letter, hj, hl, Ne.symm, vecMulVec_apply]

private theorem mass_place [DecidableEq A] (i : A) (u : B → ℂ) :
    mass ((Function.uncurry (Pi.single i u))) = mass u := by
  rw [mass, mass, dyad_place, trace_kronecker, letter_trace, one_mul]


/-- The upper bound from any two product inputs, stated for arbitrary
physical channels. -/
theorem Fidelity.restrict [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {K : KrausFamily A B} {L : KrausFamily C D} (hk : K.IsTP) (hl : L.IsTP)
    {i j : A} {p a : ℝ} (hp : 0 < p)
    (he : rootFidelity (K.map (letter i)) (K.map (letter j)) ^ 2 = p)
    (h : Fidelity (K.prod L) (p * a)) : Fidelity L a := by
  classical
  apply fidelity_iff.mpr
  refine ⟨nonneg_of_mul_nonneg_right h.1 hp, fun u v ↦ ?_⟩
  have hh := (fidelity_iff.mp h).2 ((Function.uncurry (Pi.single i u)))
      ((Function.uncurry (Pi.single j v)))
  have hc := (KrausFamily.isKrausCPTP_map hk)
  have hd := (KrausFamily.isKrausCPTP_map hl)
  rw [mass_place, mass_place, dyad_place, dyad_place, KrausFamily.map_prod,
    KrausFamily.map_prod, root_product (hc.map_posSemidef (letter_pos _))
      (hc.map_posSemidef (letter_pos _)) (hd.map_posSemidef (dyad_pos _))
      (hd.map_posSemidef (dyad_pos _)), mul_pow, he, mul_assoc] at hh
  exact le_of_mul_le_mul_left hh hp

/-- The two computational basis states give squared fidelity p. -/
theorem damping_pair {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    rootFidelity ((damping p).map (letter 0)) ((damping p).map (letter 1)) ^ 2 = p := by
  have h₀ : (damping p).map (letter 0) = letter 0 := map_amplitudeDampingChannel_ground hp hp'
  rw [h₀]
  apply root_letter _ ((KrausFamily.isKrausCPTP_map (damping_tp hp hp')).map_posSemidef
    (letter_pos _))
  have h : (damping p).map (letter 1) 0 0 =
      letter (1 : Q) 0 0 + (p : ℂ) * letter (1 : Q) 1 1 :=
    (map_amplitudeDampingChannel_apply hp hp' (letter (1 : Q))).1
  simpa [letter] using h

/-- Strong multiplicativity for amplitude damping and an arbitrary
finite channel. By `fidelity_iff` the two conditions refer to QICLean
root fidelity of the physical outputs. -/
theorem damping_product_iff [DecidableEq A] {p a : ℝ} (hp : 0 < p) (hp' : p < 1)
    {K : KrausFamily A B} (hk : K.IsTP) :
    Fidelity ((damping p).prod K) (p * a) ↔ Fidelity K a := by
  classical
  exact ⟨fun h ↦ h.restrict (damping_tp hp.le hp'.le) hk hp (damping_pair hp.le hp'.le),
    damping_prod hp.le hp'⟩

end

end Reliability.Bath
