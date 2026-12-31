/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.KempeRegevUngerDeWolfCircuits
import FTQCLean.FT.Assumptions.NonUnitalQubit

/-!
# Lemma 8 of Kempe–Regev–Unger–de Wolf for every qubit channel

`FTQCLean.FT.KempeRegevUngerDeWolfCircuits` proves the upper bound of Kempe, Regev, Unger and de
Wolf on the noise threshold (Gottesman, Section 16.4, titled only in the 2026 draft) for circuits
whose one-qubit gates are *one-qubit maps* (`KRUW.IsQubitMap`): maps satisfying the inequality of
Lemma 8 of the paper. It shows that the maps `U₁ ∘ J ∘ U₂` of Ruskai, Szarek and Werner and their
convex combinations are one-qubit maps (`KRUW.isQubitMap_rswHull`), and cites the theorem of
Ruskai, Szarek and Werner that every qubit channel has that form. This file removes the citation:
**every qubit channel, indeed every positive trace-preserving qubit map, satisfies Lemma 8**,
with a proof that does not go through the normal form.

## The argument

For a qubit map `Φ` and a `2 × 2` matrix `B`, Lemma 8 asks for `β ∈ [0, 1]` with
`‖Φ B‖² ≤ (1 - β) |tr B|² + β ‖B‖²` (Hilbert-Schmidt norms). For a Hermitian `B`,
`‖B‖² = (tr B)² - 2 det B` (Cayley–Hamilton), and `Φ` keeps the trace, so the inequality reads
`det Φ(B) ≥ β det B`. Both sides are real quadratic forms on the four-dimensional real space of
Hermitian matrices (`KRUW.pauliCoords`), and `det B ≥ 0` exactly when `B` or `-B` is positive
semidefinite (`KRUW.posSemidef_pauliCoords`). Positivity of `Φ` therefore says that
`det Φ(B) ≥ 0` whenever `det B ≥ 0`, and the **S-lemma** (`KRUW.sLemma`) produces the multiplier
`β ≥ 0` with `det Φ(B) ≥ β det B` for every Hermitian `B`. The S-lemma is proved from scratch
(`KRUW.sLemma_cross`): if `f(x) g(y) > f(y) g(x)` for some `g(x) > 0 > g(y)`, a suitable
`f - μ g` is negative at `x` and at `±y`, hence along the segment from `x` to `±y` (choosing the
sign that makes the cross term nonpositive), on which `g` changes sign; at a zero of `g` this
contradicts the hypothesis (intermediate value theorem). Evaluating at `B = I` gives `β ≤ 1`.
A complex `B = H₁ + i H₂` splits into Hermitian parts whose norms and traces add
(`NonUnitalQubit.hsNormSq_add_I_smul`), which extends the inequality to all `B`
(`KRUW.exists_lemma8`).

## Results

* `KRUW.sLemma`: **the S-lemma** for real quadratic functions on a real vector space: if
  `g(x) ≥ 0 → f(x) ≥ 0` and `g` takes a positive value, then `f ≥ μ g` for some `μ ≥ 0`.
* `KRUW.exists_lemma8`: **Lemma 8 for one qubit**: every positive trace-preserving
  qubit map (`NonUnitalQubit.IsPosTP`; every channel, `NonUnitalQubit.isPosTP_map`) has
  `β ∈ [0, 1]` with `‖Φ B‖² ≤ (1 - β) |tr B|² + β ‖B‖²` for all `B`.
* `KRUW.liftAt`: the map `Φ ⊗ id` acting on the qubit `i` of a register, defined block by
  block on the `2 × 2` blocks `KRUW.blockMap` of an operator.
* `KRUW.exists_isQubitMap_liftAt`: **every positive trace-preserving qubit map acting on a
  qubit of the register is a one-qubit map** in the sense of `KRUW.IsQubitMap`; in particular
  every qubit channel is (`KRUW.exists_isQubitMap_krausMap`), which is the statement that
  `KRUW.isQubitMap_rswHull` together with the Ruskai–Szarek–Werner theorem was used for.
* `KRUW.preserves_noisyChannel`: Case 2 of Lemma 7 for every qubit channel.
* `KRUW.valid_qubit_liftAt`, `KRUW.valid_noisyQubit_liftAt`: arbitrary qubit channels, noise-free
  or followed by depolarizing noise, are valid gates of the non-layered circuits of
  `FTQCLean.FT.KempeRegevUngerDeWolfCircuits`, so `KRUW.cnot_threshold` (the `29.3%` bound) and
  `KRUW.noisyGate_threshold` apply to circuits with arbitrary one-qubit channels; the corollary
  is stated for the `29.3%` bound (`KRUW.cnot_threshold_channels`).

## Restrictions

The Ruskai–Szarek–Werner normal form itself (every qubit channel is a convex combination of maps
`U₁ ∘ J ∘ U₂`) is not proved; it is no longer needed for Lemma 8. The parameter `β` is obtained
from the S-lemma as a supremum, not in closed form.

Sources: J. Kempe, O. Regev, F. Unger and R. de Wolf, *Upper bounds on the noise threshold for
fault-tolerant quantum computing*, ICALP 2008, arXiv:0802.1464 (Lemma 8); M. B. Ruskai,
S. Szarek and E. Werner, *An analysis of completely-positive trace-preserving maps on M₂*, Linear
Algebra Appl. 347 (2002) 159–187; V. A. Yakubovich, *S-procedure in nonlinear control theory*
(1971), and I. Pólik and T. Terlaky, *A survey of the S-lemma*, SIAM Review 49 (2007) 371–418;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Section 16.4
(titled only).
-/

open Matrix Finset FreshAncilla UpperBounds NonUnitalQubit NonUnital
open scoped ComplexOrder MatrixOrder

namespace KRUW

/-! ## The S-lemma -/

section SLemma

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `f` is a real quadratic function on `E` with polar form `F`:
`f (a x + b y) = a² f x + b² f y + a b F x y`. -/
def IsQuadraticWith (f : E → ℝ) (F : E → E → ℝ) : Prop :=
  ∀ (x y : E) (a b : ℝ), f (a • x + b • y) = a ^ 2 * f x + b ^ 2 * f y + a * b * F x y

/-- The core of the S-lemma: under `g(z) ≥ 0 → f(z) ≥ 0`, for `g(x) > 0 > g(y)` the ratios
satisfy `f(y) / g(y) ≤ f(x) / g(x)`, written without division. -/
theorem sLemma_cross {f g : E → ℝ} {F G : E → E → ℝ} (hf : IsQuadraticWith f F)
    (hg : IsQuadraticWith g G) (hfg : ∀ z, 0 ≤ g z → 0 ≤ f z) {x y : E} (hx : 0 < g x)
    (hy : g y < 0) : f x * g y ≤ f y * g x := by
  by_contra hlt
  push Not at hlt
  set u := f x / g x with hu
  set v := f y / g y with hv
  have hfx : f x = u * g x := by rw [hu, div_mul_cancel₀ _ hx.ne']
  have hfy : f y = v * g y := by rw [hv, div_mul_cancel₀ _ hy.ne]
  have huv : u < v := by
    rw [hfx, hfy] at hlt
    have hprod : g x * g y < 0 := mul_neg_of_pos_of_neg hx hy
    nlinarith
  set μ := (u + v) / 2
  have h1 : f x - μ * g x < 0 := by
    have : f x - μ * g x = (u - v) / 2 * g x := by rw [hfx]; ring
    rw [this]
    exact mul_neg_of_neg_of_pos (by linarith) hx
  have h2 : f y - μ * g y < 0 := by
    have : f y - μ * g y = (v - u) / 2 * g y := by rw [hfy]; ring
    rw [this]
    exact mul_neg_of_pos_of_neg (by linarith) hy
  set H := F x y - μ * G x y
  obtain ⟨σ, hσ2, hσH⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ σ * H ≤ 0 := by
    rcases le_total H 0 with h | h
    · exact ⟨1, by norm_num, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  set p : ℝ → ℝ := fun s => (1 - s) ^ 2 * g x + (σ * s) ^ 2 * g y + (1 - s) * (σ * s) * G x y
  have hp : ∀ s, g ((1 - s) • x + (σ * s) • y) = p s := fun s => hg x y _ _
  have hcont : ContinuousOn p (Set.Icc 0 1) := by
    apply Continuous.continuousOn
    fun_prop
  have hp0 : p 0 = g x := by simp [p]
  have hp1 : p 1 = g y := by simp [p, mul_pow, hσ2]
  obtain ⟨s, hs, hps⟩ := intermediate_value_Icc' zero_le_one hcont
    (show (0 : ℝ) ∈ Set.Icc (p 1) (p 0) from ⟨by rw [hp1]; exact hy.le, by rw [hp0]; exact hx.le⟩)
  set z := (1 - s) • x + (σ * s) • y
  have hgz : g z = 0 := by rw [hp]; exact hps
  have hfz := hfg z hgz.ge
  have hσs : (σ * s) ^ 2 = s ^ 2 := by rw [mul_pow, hσ2, one_mul]
  have hkey : f z - μ * g z =
      (1 - s) ^ 2 * (f x - μ * g x) + s ^ 2 * (f y - μ * g y) + (1 - s) * s * (σ * H) := by
    rw [hf x y, hg x y, hσs]
    ring
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have hcross : (1 - s) * s * (σ * H) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) hs0) hσH
  have hm : (1 - s) ^ 2 * (f x - μ * g x) + s ^ 2 * (f y - μ * g y) < 0 := by
    set m := max (f x - μ * g x) (f y - μ * g y)
    have hm0 : m < 0 := max_lt h1 h2
    have e1 : (1 - s) ^ 2 * (f x - μ * g x) ≤ (1 - s) ^ 2 * m :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _)
    have e2 : s ^ 2 * (f y - μ * g y) ≤ s ^ 2 * m :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)
    have e3 : 1 / 2 ≤ (1 - s) ^ 2 + s ^ 2 := by nlinarith [sq_nonneg (2 * s - 1)]
    nlinarith
  rw [hgz, mul_zero, sub_zero] at hkey
  linarith

/-- **The S-lemma** (Yakubovich): let `f` and `g` be real quadratic functions on a real vector
space with `g(x) ≥ 0 → f(x) ≥ 0` for every `x`, and `g(x₀) > 0` for some `x₀`. Then
`f ≥ μ g` everywhere for some `μ ≥ 0`. -/
theorem sLemma {f g : E → ℝ} {F G : E → E → ℝ} (hf : IsQuadraticWith f F)
    (hg : IsQuadraticWith g G) (hfg : ∀ z, 0 ≤ g z → 0 ≤ f z) {x₀ : E} (hx₀ : 0 < g x₀) :
    ∃ μ : ℝ, 0 ≤ μ ∧ ∀ x, μ * g x ≤ f x := by
  set S : Set ℝ := {r | ∃ y, g y < 0 ∧ r = f y / g y}
  have hratio : ∀ {x y : E}, 0 < g x → g y < 0 → f y / g y ≤ f x / g x := by
    intro x y hx hy
    have h := sLemma_cross hf hg hfg hx hy
    rw [div_le_iff_of_neg hy, div_mul_eq_mul_div, div_le_iff₀ hx]
    linarith
  have hbdd : BddAbove S := ⟨f x₀ / g x₀, by
    rintro r ⟨y, hy, rfl⟩
    exact hratio hx₀ hy⟩
  refine ⟨max 0 (sSup S), le_max_left _ _, fun x => ?_⟩
  rcases lt_trichotomy (g x) 0 with hgx | hgx | hgx
  · have h1 : f x / g x ≤ max 0 (sSup S) :=
      (le_csSup hbdd ⟨x, hgx, rfl⟩).trans (le_max_right _ _)
    rwa [div_le_iff_of_neg hgx] at h1
  · rw [hgx, mul_zero]
    exact hfg x hgx.ge
  · have hnn : 0 ≤ f x / g x := div_nonneg (hfg x hgx.le) hgx.le
    have h1 : max 0 (sSup S) ≤ f x / g x := by
      refine max_le hnn (Real.sSup_le ?_ hnn)
      rintro r ⟨y, hy, rfl⟩
      exact hratio hgx hy
    rwa [le_div_iff₀ hgx] at h1

end SLemma

/-! ## Hermitian qubit matrices in Pauli coordinates -/

section Pauli

/-- The Hermitian qubit matrix `c₀ I + c₁ X + c₂ Y + c₃ Z`. -/
noncomputable def pauliCoords (c : Fin 4 → ℝ) : QubitMat :=
  Matrix.of fun a b =>
    if a = b then (if a = 0 then ((c 0 + c 3 : ℝ) : ℂ) else ((c 0 - c 3 : ℝ) : ℂ))
    else (if a = 0 then (c 1 : ℂ) - (c 2 : ℂ) * Complex.I else (c 1 : ℂ) + (c 2 : ℂ) * Complex.I)

theorem one_ne_zero_zmod2 : (1 : ZMod 2) ≠ 0 := by decide

@[simp] theorem pauliCoords_00 (c : Fin 4 → ℝ) : pauliCoords c 0 0 = ((c 0 + c 3 : ℝ) : ℂ) := by
  simp [pauliCoords]

@[simp] theorem pauliCoords_01 (c : Fin 4 → ℝ) :
    pauliCoords c 0 1 = (c 1 : ℂ) - (c 2 : ℂ) * Complex.I := by
  simp [pauliCoords]

@[simp] theorem pauliCoords_10 (c : Fin 4 → ℝ) :
    pauliCoords c 1 0 = (c 1 : ℂ) + (c 2 : ℂ) * Complex.I := by
  simp [pauliCoords]

@[simp] theorem pauliCoords_11 (c : Fin 4 → ℝ) : pauliCoords c 1 1 = ((c 0 - c 3 : ℝ) : ℂ) := by
  simp [pauliCoords]

/-- The determinant of a qubit matrix. -/
theorem det_qubit (A : QubitMat) : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 :=
  Matrix.det_fin_two A

/-- Ext over the four entries of a qubit matrix. -/
theorem qubit_ext {A B : QubitMat} (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0)
    (h11 : A 1 1 = B 1 1) : A = B := by
  ext a b
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · exact h00
  · exact h01
  · exact h10
  · exact h11

theorem pauliCoords_add_smul (x y : Fin 4 → ℝ) (a b : ℝ) :
    pauliCoords (a • x + b • y) = (a : ℂ) • pauliCoords x + (b : ℂ) • pauliCoords y := by
  apply qubit_ext <;> simp <;> ring

theorem pauliCoords_neg (c : Fin 4 → ℝ) : pauliCoords (-c) = -pauliCoords c := by
  apply qubit_ext <;> simp <;> ring

theorem pauliCoords_conjTranspose (c : Fin 4 → ℝ) : (pauliCoords c)ᴴ = pauliCoords c := by
  apply qubit_ext <;> simp [conjTranspose_apply, Complex.ext_iff]

theorem det_pauliCoords_re (c : Fin 4 → ℝ) :
    (pauliCoords c).det.re = c 0 ^ 2 - c 1 ^ 2 - c 2 ^ 2 - c 3 ^ 2 := by
  rw [det_qubit]
  simp [Complex.mul_re]
  ring

/-- Every Hermitian qubit matrix has Pauli coordinates. -/
theorem exists_pauliCoords {H : QubitMat} (hH : Hᴴ = H) : ∃ c, pauliCoords c = H := by
  obtain ⟨h10, h00, h11⟩ := herm_entries hH
  have r00 : (H 0 0).im = 0 := Complex.conj_eq_iff_im.mp h00
  have r11 : (H 1 1).im = 0 := Complex.conj_eq_iff_im.mp h11
  refine ⟨![((H 0 0).re + (H 1 1).re) / 2, (H 1 0).re, (H 1 0).im,
    ((H 0 0).re - (H 1 1).re) / 2], ?_⟩
  apply qubit_ext
  · rw [pauliCoords_00]
    apply Complex.ext <;> simp [r00]
    ring
  · rw [pauliCoords_01]
    have : H 0 1 = star (H 1 0) := by rw [h10, star_star]
    rw [this]
    apply Complex.ext <;> simp
  · rw [pauliCoords_10]
    apply Complex.ext <;> simp
  · rw [pauliCoords_11]
    apply Complex.ext <;> simp [r11]
    ring

/-- For `c₀ ≥ |c|`, the matrix `c₀ I + c · σ` is positive semidefinite: it is
`(c₀ - r) I + A` with `r = |c|` and `A = r I + c · σ`, which satisfies `A² = 2 r A`. -/
theorem posSemidef_pauliCoords {c : Fin 4 → ℝ} (h0 : 0 ≤ c 0)
    (h : c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2 ≤ c 0 ^ 2) : (pauliCoords c).PosSemidef := by
  set r := Real.sqrt (c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2 := Real.sq_sqrt (by positivity)
  have hrc : r ≤ c 0 := by
    rw [hr]
    exact Real.sqrt_le_iff.2 ⟨h0, h⟩
  set A := pauliCoords ![r, c 1, c 2, c 3]
  have hsplit : pauliCoords c = ((c 0 - r : ℝ) : ℂ) • (1 : QubitMat) + A := by
    apply qubit_ext
    all_goals simp [A]
    ring
  have hA : A.PosSemidef := by
    rcases hr0.lt_or_eq with hpos | hzero
    · have hAA : Aᴴ * A = ((2 * r : ℝ) : ℂ) • A := by
        rw [pauliCoords_conjTranspose]
        apply qubit_ext <;>
          simp only [Matrix.mul_apply, F2.sum_eq, Matrix.smul_apply, smul_eq_mul, A,
            pauliCoords_00, pauliCoords_01, pauliCoords_10, pauliCoords_11] <;>
          apply Complex.ext <;> simp <;> nlinarith [hr2]
      have : A = (((2 * r)⁻¹ : ℝ) : ℂ) • (Aᴴ * A) := by
        rw [hAA, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity),
          Complex.ofReal_one, one_smul]
      rw [this]
      exact (posSemidef_conjTranspose_mul_self A).smul
        (Complex.zero_le_real.mpr (by positivity))
    · have h1 : c 1 = 0 := by nlinarith [sq_nonneg (c 1), sq_nonneg (c 2), sq_nonneg (c 3)]
      have h2 : c 2 = 0 := by nlinarith [sq_nonneg (c 1), sq_nonneg (c 2), sq_nonneg (c 3)]
      have h3 : c 3 = 0 := by nlinarith [sq_nonneg (c 1), sq_nonneg (c 2), sq_nonneg (c 3)]
      have : A = 0 := by
        apply qubit_ext <;> simp [A, h1, h2, h3, ← hzero]
      rw [this]
      exact PosSemidef.zero
  rw [hsplit]
  exact (PosSemidef.one.smul (Complex.zero_le_real.mpr (by linarith))).add hA

/-- **`Φ` keeps the sign of the determinant**: if `det B ≥ 0` for a Hermitian `B`, then `B` or
`-B` is positive semidefinite, so `det Φ(B) ≥ 0`. -/
theorem det_re_map_nonneg {Φ : QubitMat →ₗ[ℂ] QubitMat} (hΦ : IsPosTP Φ) {c : Fin 4 → ℝ}
    (hc : 0 ≤ (pauliCoords c).det.re) : 0 ≤ (Φ (pauliCoords c)).det.re := by
  rw [det_pauliCoords_re] at hc
  have hsq : c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2 ≤ c 0 ^ 2 := by linarith
  rcases le_total 0 (c 0) with h0 | h0
  · exact (Complex.nonneg_iff.1 (hΦ.posSemidef_map _ (posSemidef_pauliCoords h0 hsq)).det_nonneg).1
  · have hneg : (pauliCoords (-c)).PosSemidef :=
      posSemidef_pauliCoords (by simpa using h0) (by simpa using hsq)
    have h := (Complex.nonneg_iff.1 (hΦ.posSemidef_map _ hneg).det_nonneg).1
    rwa [pauliCoords_neg, map_neg, Matrix.det_neg, ZMod.card, pow_two, neg_one_mul,
      neg_neg, one_mul] at h

end Pauli

/-! ## Lemma 8 for one qubit -/

section Lemma8

variable {Φ : QubitMat →ₗ[ℂ] QubitMat}

/-- The polar form of the determinant of qubit matrices. -/
def detPolar (A B : QubitMat) : ℂ := A 0 0 * B 1 1 + B 0 0 * A 1 1 - A 0 1 * B 1 0 - B 0 1 * A 1 0

theorem det_re_add_smul (A B : QubitMat) (a b : ℝ) :
    (((a : ℂ) • A + (b : ℂ) • B).det).re =
      a ^ 2 * A.det.re + b ^ 2 * B.det.re + a * b * (detPolar A B).re := by
  have h : ((a : ℂ) • A + (b : ℂ) • B).det =
      ((a ^ 2 : ℝ) : ℂ) * A.det + ((b ^ 2 : ℝ) : ℂ) * B.det + ((a * b : ℝ) : ℂ) * detPolar A B := by
    rw [det_qubit, det_qubit, det_qubit, detPolar]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [h]
  simp only [Complex.add_re, Complex.re_ofReal_mul]

/-- The determinant is a real quadratic function of the Pauli coordinates. -/
theorem isQuadraticWith_det :
    IsQuadraticWith (fun c => (pauliCoords c).det.re)
      (fun x y => (detPolar (pauliCoords x) (pauliCoords y)).re) := by
  intro x y a b
  simp only [pauliCoords_add_smul, det_re_add_smul]

/-- So is the determinant of the image under a linear map. -/
theorem isQuadraticWith_det_map (Φ : QubitMat →ₗ[ℂ] QubitMat) :
    IsQuadraticWith (fun c => (Φ (pauliCoords c)).det.re)
      (fun x y => (detPolar (Φ (pauliCoords x)) (Φ (pauliCoords y))).re) := by
  intro x y a b
  simp only [pauliCoords_add_smul, map_add, map_smul, det_re_add_smul]

/-- **Cayley–Hamilton for a Hermitian qubit matrix**: `‖H‖² = (tr H)² - 2 det H`. -/
theorem hsNormSq_eq_of_herm {H : QubitMat} (hH : Hᴴ = H) :
    hsNormSq H = H.trace.re ^ 2 - 2 * H.det.re := by
  obtain ⟨h10, h00, h11⟩ := herm_entries hH
  have i00 : (H 0 0).im = 0 := Complex.conj_eq_iff_im.mp h00
  have i11 : (H 1 1).im = 0 := Complex.conj_eq_iff_im.mp h11
  rw [hsNormSq_qubit, trace_qubit, det_qubit, h10]
  simp [Complex.normSq_apply, Complex.mul_re, i00, i11]
  ring

/-- The trace of a Hermitian qubit matrix is real. -/
theorem trace_im_eq_zero {H : QubitMat} (hH : Hᴴ = H) : H.trace.im = 0 := by
  obtain ⟨-, h00, h11⟩ := herm_entries hH
  rw [trace_qubit, Complex.add_im, Complex.conj_eq_iff_im.mp h00, Complex.conj_eq_iff_im.mp h11,
    add_zero]

/-- **The multiplier of the S-lemma for a positive trace-preserving qubit map**: there is
`β ∈ [0, 1]` with `det Φ(H) ≥ β det H` for every Hermitian `H`. -/
theorem exists_det_ge (hΦ : IsPosTP Φ) :
    ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ ∀ H : QubitMat, Hᴴ = H → β * H.det.re ≤ (Φ H).det.re := by
  obtain ⟨β, hβ0, hβ⟩ := sLemma (isQuadraticWith_det_map Φ) isQuadraticWith_det
    (fun c hc => det_re_map_nonneg hΦ hc) (x₀ := ![1, 0, 0, 0])
    (by simp only [det_pauliCoords_re]; simp)
  refine ⟨β, hβ0, ?_, fun H hH => ?_⟩
  · have h1 := hβ ![1, 0, 0, 0]
    have hI : pauliCoords ![1, 0, 0, 0] = 1 := by
      apply qubit_ext <;> simp [one_ne_zero_zmod2.symm]
    simp only [hI, Matrix.det_one, Complex.one_re] at h1
    set M := Φ 1
    have hMh : Mᴴ = M := by rw [hΦ.conjTranspose_map, Matrix.conjTranspose_one]
    have htr : M.trace.re = 2 := by
      rw [hΦ.trace_map, Matrix.trace_one]
      simp
    have hdet := hsNormSq_eq_of_herm hMh
    obtain ⟨-, h00, h11⟩ := herm_entries hMh
    have i00 : (M 0 0).im = 0 := Complex.conj_eq_iff_im.mp h00
    have i11 : (M 1 1).im = 0 := Complex.conj_eq_iff_im.mp h11
    have hlow : (M 0 0).re ^ 2 + (M 1 1).re ^ 2 ≤ hsNormSq M := by
      have e0 : Complex.normSq (M 0 0) = (M 0 0).re ^ 2 := by
        rw [Complex.normSq_apply, i00]; ring
      have e1 : Complex.normSq (M 1 1) = (M 1 1).re ^ 2 := by
        rw [Complex.normSq_apply, i11]; ring
      rw [hsNormSq_qubit, e0, e1]
      nlinarith [Complex.normSq_nonneg (M 0 1), Complex.normSq_nonneg (M 1 0)]
    have hsum : (M 0 0).re + (M 1 1).re = 2 := by
      rw [← htr, trace_qubit, Complex.add_re]
    nlinarith [sq_nonneg ((M 0 0).re - (M 1 1).re)]
  · obtain ⟨c, rfl⟩ := exists_pauliCoords hH
    exact hβ c

/-- Lemma 8 for a Hermitian input. -/
theorem hsNormSq_map_le_of_herm_of_det (hΦ : IsPosTP Φ) {β : ℝ}
    (hβ : ∀ H : QubitMat, Hᴴ = H → β * H.det.re ≤ (Φ H).det.re) {H : QubitMat} (hH : Hᴴ = H) :
    hsNormSq (Φ H) ≤ (1 - β) * H.trace.re ^ 2 + β * hsNormSq H := by
  have hΦH : (Φ H)ᴴ = Φ H := by rw [hΦ.conjTranspose_map, hH]
  rw [hsNormSq_eq_of_herm hΦH, hsNormSq_eq_of_herm hH, hΦ.trace_map]
  have := hβ H hH
  nlinarith

/-- **Lemma 8 of Kempe, Regev, Unger and de Wolf for every positive trace-preserving qubit
map**: there is `β ∈ [0, 1]` such that `‖Φ B‖² ≤ (1 - β) |tr B|² + β ‖B‖²` for every `2 × 2`
matrix `B` (Hilbert-Schmidt norms). In the Pauli basis, `B = b₀ I + b · σ` and
`Φ B = b₀ I + (b₀ t + T b) · σ`, this is
`|b₀ t + T b|² ≤ (1 - β) |b₀|² + β |b|²`, the inequality of the paper. -/
theorem exists_lemma8 (hΦ : IsPosTP Φ) :
    ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧
      ∀ B : QubitMat, hsNormSq (Φ B) ≤ (1 - β) * Complex.normSq B.trace + β * hsNormSq B := by
  obtain ⟨β, hβ0, hβ1, hβ⟩ := exists_det_ge hΦ
  refine ⟨β, hβ0, hβ1, fun B => ?_⟩
  obtain ⟨H₁, h₁, H₂, h₂, hB⟩ : ∃ H₁ : QubitMat, H₁ᴴ = H₁ ∧ ∃ H₂ : QubitMat, H₂ᴴ = H₂ ∧
      B = H₁ + Complex.I • H₂ := by
    have hs : star (1 / 2 : ℂ) = 1 / 2 := by simp
    have hs' : star (-(Complex.I / 2)) = Complex.I / 2 := by
      simp only [star_neg, star_div₀, Complex.star_def, Complex.conj_I, map_ofNat]
      ring
    refine ⟨(1 / 2 : ℂ) • (B + Bᴴ), ?_, (-(Complex.I / 2)) • (B - Bᴴ), ?_, ?_⟩
    · rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, hs, add_comm Bᴴ B]
    · rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, hs', neg_smul,
        ← smul_neg, neg_sub]
    · rw [smul_smul]
      have : Complex.I * -(Complex.I / 2) = 1 / 2 := by
        rw [mul_neg, ← mul_div_assoc, Complex.I_mul_I]
        ring
      rw [this, ← smul_add]
      rw [show B + Bᴴ + (B - Bᴴ) = (2 : ℂ) • B by rw [two_smul]; abel, smul_smul]
      norm_num
  have hΦB : Φ B = Φ H₁ + Complex.I • Φ H₂ := by rw [hB, map_add, map_smul]
  have hΦ₁ : (Φ H₁)ᴴ = Φ H₁ := by rw [hΦ.conjTranspose_map, h₁]
  have hΦ₂ : (Φ H₂)ᴴ = Φ H₂ := by rw [hΦ.conjTranspose_map, h₂]
  have htr : Complex.normSq B.trace = H₁.trace.re ^ 2 + H₂.trace.re ^ 2 := by
    rw [hB, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, trace_im_eq_zero h₁, trace_im_eq_zero h₂]
    ring
  rw [hΦB, hsNormSq_add_I_smul hΦ₁ hΦ₂, htr, hB, hsNormSq_add_I_smul h₁ h₂]
  have e1 := hsNormSq_map_le_of_herm_of_det hΦ hβ h₁
  have e2 := hsNormSq_map_le_of_herm_of_det hΦ hβ h₂
  nlinarith

end Lemma8

/-! ## A qubit map acting on one qubit of the register -/

section Lift

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The `2 × 2` block of an operator at the qubit `i`, the other bits of the row and column being
those of `x` and `y`. -/
noncomputable def blockMap (i : ι) (x y : ι → ZMod 2) : QubitOp ι →ₗ[ℂ] QubitMat where
  toFun Y := Matrix.of fun a b => Y (Function.update x i a) (Function.update y i b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] in
theorem blockMap_apply (i : ι) (x y : ι → ZMod 2) (Y : QubitOp ι) (a b : ZMod 2) :
    blockMap i x y Y a b = Y (Function.update x i a) (Function.update y i b) := rfl

omit [Fintype ι] in
theorem blockMap_update (i : ι) (x y : ι → ZMod 2) (c c' : ZMod 2) :
    blockMap i (Function.update x i c) (Function.update y i c') = blockMap i x y := by
  refine LinearMap.ext fun Y => ?_
  ext a b
  simp only [blockMap_apply, Function.update_idem]

/-- **The qubit map `Φ` acting on the qubit `i`** (`Φ ⊗ id`): it acts on every `2 × 2` block of
the operator at the qubit `i`. -/
noncomputable def liftAt (i : ι) (Φ : QubitMat →ₗ[ℂ] QubitMat) : QubitOp ι →ₗ[ℂ] QubitOp ι where
  toFun Y := Matrix.of fun x y => Φ (blockMap i x y Y) (x i) (y i)
  map_add' Y Z := by
    ext x y
    simp only [map_add, Matrix.of_apply, Matrix.add_apply]
  map_smul' c Y := by
    ext x y
    simp only [map_smul, Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply]

omit [Fintype ι] in
theorem liftAt_apply (i : ι) (Φ : QubitMat →ₗ[ℂ] QubitMat) (Y : QubitOp ι) (x y : ι → ZMod 2) :
    liftAt i Φ Y x y = Φ (blockMap i x y Y) (x i) (y i) := rfl

omit [Fintype ι] in
/-- The blocks of `Φ ⊗ id (Y)` are the images of the blocks of `Y`. -/
theorem blockMap_liftAt (i : ι) (Φ : QubitMat →ₗ[ℂ] QubitMat) (Y : QubitOp ι) (x y : ι → ZMod 2) :
    blockMap i x y (liftAt i Φ Y) = Φ (blockMap i x y Y) := by
  ext a b
  rw [blockMap_apply, liftAt_apply, blockMap_update, Function.update_self, Function.update_self]

omit [Fintype ι] in
/-- The blocks of the twirl of the qubit `i` are `(tr B / 2) I`. -/
theorem blockMap_twirl_self (i : ι) (Y : QubitOp ι) (x y : ι → ZMod 2) :
    blockMap i x y (twirl i Y) = ((blockMap i x y Y).trace / 2) • (1 : QubitMat) := by
  ext a b
  rw [blockMap_apply, twirl_apply, Function.update_self, Function.update_self]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, avg, Function.update_idem, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Matrix.trace, Matrix.diag_apply, blockMap_apply]
    ring
  · simp [hab]

omit [Fintype ι] in
/-- The blocks of the twirl of another qubit `j` are averages of blocks. -/
theorem blockMap_twirl_of_ne {i j : ι} (hji : j ≠ i) (Y : QubitOp ι) (x y : ι → ZMod 2) :
    blockMap i x y (twirl j Y) = if x j = y j then
      (2⁻¹ : ℂ) • ∑ c, blockMap i (Function.update x j c) (Function.update y j c) Y else 0 := by
  ext a b
  rw [blockMap_apply, twirl_apply, Function.update_of_ne hji, Function.update_of_ne hji]
  split_ifs with h
  · simp only [avg, Matrix.smul_apply, Matrix.sum_apply, blockMap_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Function.update_comm hji, Function.update_comm hji]
  · rfl

/-- Averaging over one bit, for real-valued functions. -/
theorem sum_sum_update_real (i : ι) (G : (ι → ZMod 2) → ℝ) :
    ∑ x, ∑ c, G (Function.update x i c) = 2 * ∑ x, G x := by
  simp_rw [fun x => sum_zmod2_from (x i) fun c => G (Function.update x i c), update_self_eq,
    sum_add_distrib]
  rw [show ∑ x, G (Function.update x i (x i + 1)) = ∑ x, G (flipAt i x) from rfl, sum_flipAt]
  ring

/-- **The Hilbert-Schmidt norm is a quarter of the sum of the norms of the blocks.** -/
theorem hsNormSq_eq_sum_blockMap (i : ι) (Z : QubitOp ι) :
    hsNormSq Z = (1 / 4) * ∑ x, ∑ y, hsNormSq (blockMap i x y Z) := by
  have h : ∑ x, ∑ y, hsNormSq (blockMap i x y Z) = 4 * hsNormSq Z := by
    simp only [hsNormSq, blockMap_apply]
    calc ∑ x, ∑ y, ∑ a, ∑ b, Complex.normSq (Z (Function.update x i a) (Function.update y i b))
        = ∑ x, ∑ a, ∑ y, ∑ b, Complex.normSq (Z (Function.update x i a)
            (Function.update y i b)) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x, ∑ a, 2 * ∑ y, Complex.normSq (Z (Function.update x i a) y) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ =>
            sum_sum_update_real i fun y => Complex.normSq (Z (Function.update x i a) y)
      _ = 2 * ∑ x, ∑ a, ∑ y, Complex.normSq (Z (Function.update x i a) y) := by
          simp only [Finset.mul_sum]
      _ = 2 * (2 * ∑ x, ∑ y, Complex.normSq (Z x y)) := by
          rw [sum_sum_update_real i fun x => ∑ y, Complex.normSq (Z x y)]
      _ = 4 * ∑ x, ∑ y, Complex.normSq (Z x y) := by ring
  rw [h]
  ring

theorem hsNormSq_smul_one_qubit (t : ℂ) : hsNormSq ((t / 2) •
    (1 : QubitMat)) = Complex.normSq t / 2 := by
  rw [hsNormSq_qubit]
  simp [one_ne_zero_zmod2.symm]
  norm_num
  ring

/-- **Every positive trace-preserving qubit map, acting on a qubit of the register, is a
one-qubit map** (`KRUW.IsQubitMap`): Lemma 8 of Kempe, Regev, Unger and de Wolf holds for it,
with the `β` of `KRUW.exists_lemma8`. -/
theorem isQubitMap_liftAt {Φ : QubitMat →ₗ[ℂ] QubitMat} (hΦ : IsPosTP Φ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1)
    (hβ : ∀ B : QubitMat, hsNormSq (Φ B) ≤ (1 - β) * Complex.normSq B.trace + β * hsNormSq B)
    (i : ι) : IsQubitMap i β (liftAt i Φ) where
  map_twirl j hj X := by
    ext x y
    rw [liftAt_apply, blockMap_twirl_of_ne hj, twirl_apply]
    split_ifs with h
    · simp only [map_smul, map_sum, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, avg,
        liftAt_apply, Function.update_of_ne hj.symm]
    · simp
  twirl_map X := by
    ext x y
    rw [twirl_apply, twirl_apply]
    split_ifs with h
    · simp only [avg, liftAt_apply, Function.update_self, blockMap_update]
      congr 1
      have h1 := hΦ.trace_map (blockMap i x y X)
      simp only [Matrix.trace, Matrix.diag_apply, blockMap_apply] at h1
      exact h1
    · rfl
  nonneg := hβ0
  le_one := hβ1
  hsNormSq_le X := by
    rw [hsNormSq_eq_sum_blockMap i (liftAt i Φ X), hsNormSq_eq_sum_blockMap i (twirl i X),
      hsNormSq_eq_sum_blockMap i X]
    simp only [blockMap_liftAt, blockMap_twirl_self, hsNormSq_smul_one_qubit]
    have key : ∀ x y, hsNormSq (Φ (blockMap i x y X)) ≤
        2 * (1 - β) * (Complex.normSq (blockMap i x y X).trace / 2) +
          β * hsNormSq (blockMap i x y X) := fun x y => by
      have := hβ (blockMap i x y X)
      linarith
    calc (1 / 4) * ∑ x, ∑ y, hsNormSq (Φ (blockMap i x y X))
        ≤ (1 / 4) * ∑ x, ∑ y, (2 * (1 - β) * (Complex.normSq (blockMap i x y X).trace / 2) +
          β * hsNormSq (blockMap i x y X)) := by
          gcongr with x _ y _
          exact key x y
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          ring

/-- **Every positive trace-preserving qubit map acting on a qubit is a one-qubit map**, for some
`β ∈ [0, 1]`. -/
theorem exists_isQubitMap_liftAt {Φ : QubitMat →ₗ[ℂ] QubitMat} (hΦ : IsPosTP Φ) (i : ι) :
    ∃ β, IsQubitMap i β (liftAt i Φ) := by
  obtain ⟨β, hβ0, hβ1, hβ⟩ := exists_lemma8 hΦ
  exact ⟨β, isQubitMap_liftAt hΦ hβ0 hβ1 hβ i⟩

/-- **Lemma 8 for every qubit channel** (Kempe, Regev, Unger and de Wolf), without the
Ruskai–Szarek–Werner normal form: a trace-preserving Kraus family acting on the qubit `i` is a
one-qubit map. -/
theorem exists_isQubitMap_krausMap {K : KrausFamily (ZMod 2) (ZMod 2)} (hK : K.IsTP) (i : ι) :
    ∃ β, IsQubitMap i β (liftAt i K.map) :=
  exists_isQubitMap_liftAt (isPosTP_map hK) i

/-- A qubit channel, noise-free, is a valid gate of the non-layered circuits. -/
theorem valid_qubit_liftAt {Φ : QubitMat →ₗ[ℂ] QubitMat} (hΦ : IsPosTP Φ) (i : ι) (k : ℕ) :
    (Gate.qubit i (liftAt i Φ)).Valid k :=
  exists_isQubitMap_liftAt hΦ i

/-- A qubit channel followed by depolarizing noise is a valid gate of the non-layered
circuits. -/
theorem valid_noisyQubit_liftAt {Φ : QubitMat →ₗ[ℂ] QubitMat} (hΦ : IsPosTP Φ) (i : ι) (k : ℕ) :
    (Gate.noisyQubit i (liftAt i Φ)).Valid k :=
  exists_isQubitMap_liftAt hΦ i

/-- **Case 2 of Lemma 7 for every qubit channel**: a positive trace-preserving qubit map on `i`
followed by depolarizing noise of strength `q₁` raises the depth of `i` by one if
`1 + (1 - q₁) ^ 2 ≤ 2 θ`. -/
theorem preserves_noisyChannel {θ : ℝ} (hθ1 : θ ≤ 1) {q₁ : ℝ} (hq0 : 0 ≤ q₁) (hq1 : q₁ ≤ 1)
    (hθ : 1 + (1 - q₁) ^ 2 ≤ 2 * θ) {i : ι} {Φ : QubitMat →ₗ[ℂ] QubitMat} (hΦ : IsPosTP Φ)
    {d d' : ι → ℕ} (hd : ∀ v, v ≠ i → d' v ≤ d v) (hdi : d' i ≤ d i + 1) :
    Preserves θ d d' (depolSite q₁ i ∘ₗ liftAt i Φ) := by
  obtain ⟨β, hβ⟩ := exists_isQubitMap_liftAt hΦ i
  exact preserves_noisyQubitMap hθ1 hq0 hq1 hθ hβ hd hdi

/-- The gates of a `CNOT` circuit with arbitrary qubit channels: noisy `CNOT`s, and positive
trace-preserving qubit maps (in particular all qubit channels), noise-free or followed by
depolarizing noise. -/
def IsChannelGate : Gate ι → Prop
  | Gate.unitary _ _ => False
  | Gate.cnot a b => a ≠ b
  | Gate.qubit i G => ∃ Φ : QubitMat →ₗ[ℂ] QubitMat, IsPosTP Φ ∧ G = liftAt i Φ
  | Gate.noisyQubit i G => ∃ Φ : QubitMat →ₗ[ℂ] QubitMat, IsPosTP Φ ∧ G = liftAt i Φ

theorem IsChannelGate.valid {g : Gate ι} (hg : IsChannelGate g) (k : ℕ) : g.Valid k := by
  match g, hg with
  | Gate.cnot _ _, h => exact h
  | Gate.qubit i _, ⟨Φ, hΦ, rfl⟩ => exact valid_qubit_liftAt hΦ i k
  | Gate.noisyQubit i _, ⟨Φ, hΦ, rfl⟩ => exact valid_noisyQubit_liftAt hΦ i k

/-- **The `29.3%` bound of Kempe, Regev, Unger and de Wolf for circuits with arbitrary qubit
channels**: in circuits of noisy `CNOT`s and arbitrary one-qubit channels (noise-free or followed
by depolarizing noise), with depolarizing noise of strength `q > 1 - 1 / √2 ≈ 29.3%`, there is
`θ < 1` such that every test on output qubits `S` of depth at least `m` has squared bias at most
`2 ^ (|S| + 1) θ ^ m` between any two inputs. No citation of the Ruskai–Szarek–Werner theorem is
needed. -/
theorem cnot_threshold_channels {q : ℝ} (hq : 1 - 1 / √2 < q) (hq1 : q ≤ 1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ (L : List (Gate ι)), (∀ g ∈ L, IsChannelGate g) →
      ∀ {ρ σ : QubitOp ι}, ρ.PosSemidef → σ.PosSemidef → ρ.trace = 1 → σ.trace = 1 →
      ∀ {S : Finset ι} {M : QubitOp ι}, IsLocal S M → IsEffect M →
      ∀ {m : ℕ}, (∀ v ∈ S, m ≤ depthAfter L (fun _ => 0) v) →
        (((M * circuitMap q L ρ).trace).re - ((M * circuitMap q L σ).trace).re) ^ 2 ≤
          2 ^ (S.card + 1) * θ ^ m := by
  obtain ⟨θ, hθ0, hθ1, h⟩ := cnot_threshold (ι := ι) hq hq1
  exact ⟨θ, hθ0, hθ1, fun L hL => h L fun g hg => (hL g hg).valid 1⟩

end Lift

/-! ## Non-vacuity -/

/-- The identity channel is a positive trace-preserving qubit map. -/
theorem isPosTP_id : IsPosTP (LinearMap.id : QubitMat →ₗ[ℂ] QubitMat) where
  trace_map _ := rfl
  posSemidef_map _ h := h
  conjTranspose_map _ := rfl

/-- On a two-qubit register, the identity channel on the first qubit satisfies Lemma 8. -/
example : ∃ β, IsQubitMap (0 : Fin 2) β (liftAt 0 (LinearMap.id : QubitMat →ₗ[ℂ] QubitMat)) :=
  exists_isQubitMap_liftAt isPosTP_id 0

end KRUW
