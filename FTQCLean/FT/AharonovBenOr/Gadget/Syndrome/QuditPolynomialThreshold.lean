/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.QuditSpreadProtocol
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.PolynomialCSS
import Mathlib.Tactic.NormNum.Prime

/-!
# Level reduction for the Aharonov–Ben-Or polynomial codes with a spread budget

This file instantiates the qudit protocol with spread `6`
(`FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.QuditSpreadProtocol`) with the
**polynomial codes** of Aharonov and Ben-Or, and obtains one level of fault tolerance for every
circuit of preparations, transversal
scalar multiplications, transversal `SUM`s and measurements on polynomial-code blocks, in the
Pauli-frame model: an instance of the library's `LevelReduction` whose malignant sets have
`F₀ + 1` locations for any `F₀` with `6 F₀ ≤ t`.

## The code (`Qudit.polyCSS`)

Distinct nonzero evaluation points `α : ι → F` and a degree `d`: the `X` logical frames are the
evaluations of polynomials of degree at most `d` (`reedSolomon α (d + 1)`), the `X` stabilizers
those with constant term zero (`zeroLabelCode`), `Sz = Lx^⊥`, `Lz = Sx^⊥`. If `2 t ≤ d` and
`d + 2 t < |ι|`, the code corrects `t` errors in each frame: a nonzero evaluation has more than
`|ι| - d - 1 ≥ 2 t` nonzero sites (`Qudit.polyCSS`, from
`card_lt_hammingNorm_add_of_mem_reedSolomon`), and a nonzero word orthogonal to the
stabilizers has more than `d` nonzero sites (`Qudit.eq_zero_of_mem_dual_zeroLabelCode`, by the
polynomial `X ∏ (X - α i)` that vanishes on all but one site of its support). For
`|ι| = 2 d + 1` one may take `t = ⌊d / 2⌋`.

## Main statements

* `Qudit.polyCSS`: the polynomial code as a qudit CSS code correcting `t` errors.
* `Qudit.poly_levelReduces`: **level reduction with a spread budget for the polynomial codes**:
  noise of rate `q` on `FT(C)` is simulated by noise of rate `A.choose (F₀ + 1) * q ^ (F₀ + 1)`
  on `C`, for every `F₀` with `6 F₀ ≤ t`.
* `Qudit.poly_statDist_out_le`: one level of fault tolerance for circuits of `|0̄⟩`
  preparations, gates and `Z` measurements (and `Qudit.poly_statDist_out_le_plus` for `|+̄⟩` and
  `X` measurements).
* `Qudit.zmodCSS`, `Qudit.zmod_statDist_out_le`: **every exponent**: for every `F₀` and every
  prime `p > 24 F₀ + 1`, the polynomial code on `24 F₀ + 1` sites of `ZMod p` with `d = 12 F₀`
  supports the protocol, and the logical error rate is `O(q ^ (F₀ + 1))`
  (`Qudit.exists_prime_gt` provides `p`).

## What remains (not proved here)

* **The tower**: `FT(C)` is not again a circuit of preparations, transversal gates and
  measurements (its gadgets contain encoders and classical decoders), so only one level is
  supplied, as for `PauliFrame.MBProtocol`; Aharonov and Ben-Or's recursive simulation needs the
  gadgets themselves to be compiled recursively.
* **Universality**: the Fourier transform (which maps the code to its dual) and the Toffoli
  gadget with degree reduction are not part of the protocol.
* **The model**: Pauli faults (not general noise), encoders as black boxes, waits not located.

Source: D. Aharonov and M. Ben-Or, SIAM J. Comput. 38 (2008), Sections 3.6 (polynomial codes,
Theorem 4), 5–7 and 9 (sparse faults and the threshold); D. Gottesman, *Surviving as a Quantum
Computer in a Classical World* (draft of 31 March 2026), Section 16.2.
-/

open Finset Polynomial FTQCLean.AharonovBenOr

namespace ABOSpread.Qudit

variable {F : Type} [Field F] [DecidableEq F] {ι : Type} [Fintype ι]

/-! ### The polynomial code -/

section Poly

variable {α : ι → F} (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0) {d : ℕ}

omit [DecidableEq F] [Fintype ι] in
theorem one_mem_reedSolomon : (1 : ι → F) ∈ reedSolomon α (d + 1) :=
  mem_reedSolomon.mpr ⟨C 1, lt_of_le_of_lt degree_C_le (by exact_mod_cast Nat.succ_pos d),
    fun _ => by simp⟩

omit [DecidableEq F] in
include hα in
/-- The constant word is not a stabilizer when there are more than `d` sites. -/
theorem one_notMem_zeroLabelCode (hn : d < Fintype.card ι) :
    (1 : ι → F) ∉ zeroLabelCode α h0 d := by
  classical
  intro h
  obtain ⟨f, hf, hf0, he⟩ := (mem_zeroLabelCode α h0).mp h
  by_cases hg : f - C 1 = 0
  · have : f = C 1 := sub_eq_zero.mp hg
    rw [this, eval_C] at hf0
    exact one_ne_zero hf0
  · have h1 := card_filter_eval_eq_zero_le_natDegree hα hg
    have h2 : #(univ.filter fun i => (f - C 1).eval (α i) = 0) = Fintype.card ι := by
      rw [filter_true_of_mem fun i _ => by simp [he i], card_univ]
    rw [natDegree_sub_C] at h1
    omega

omit [DecidableEq F] [Fintype ι] in
/-- Every `X` logical frame is a stabilizer plus a multiple of the constant word. -/
theorem exists_sub_smul_one_mem {v : ι → F} (hv : v ∈ reedSolomon α (d + 1)) :
    ∃ c : F, v - c • (1 : ι → F) ∈ zeroLabelCode α h0 d := by
  obtain ⟨f, hf, he⟩ := mem_reedSolomon.mp hv
  refine ⟨f.eval 0, (mem_zeroLabelCode α h0).mpr ⟨f - C (f.eval 0), ?_, by simp, fun i => ?_⟩⟩
  · rw [natDegree_sub_C]
    by_cases hf0 : f = 0
    · simp [hf0]
    · have := (natDegree_lt_iff_degree_lt hf0).mpr hf
      omega
  · simp [he i]

include hα h0 in
/-- **A nonzero word orthogonal to the stabilizers of the polynomial code has more than `d`
nonzero sites.** -/
theorem eq_zero_of_mem_dual_zeroLabelCode {v : ι → F}
    (hv : v ∈ LinearCode.dual (zeroLabelCode α h0 d)) (hw : hammingNorm v ≤ d) : v = 0 := by
  classical
  by_contra hne
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  set T := univ.filter fun i => v i ≠ 0 with hT
  have hjT : j ∈ T := mem_filter.mpr ⟨mem_univ _, hj⟩
  set S := T.erase j
  set g : F[X] := X * ∏ i ∈ S, (X - C (α i))
  have hdeg : g.natDegree ≤ d := by
    have h1 : g.natDegree ≤ 1 + #S := by
      refine natDegree_mul_le.trans (Nat.add_le_add natDegree_X_le ?_)
      refine (natDegree_prod_le S _).trans ?_
      simp
    have h2 : #S + 1 = #T := card_erase_add_one hjT
    have h3 : #T = hammingNorm v := rfl
    omega
  have hmem : (fun i => g.eval (α i)) ∈ zeroLabelCode α h0 d :=
    (mem_zeroLabelCode α h0).mpr ⟨g, hdeg, by simp [g], fun _ => rfl⟩
  have hdot := LinearCode.mem_dual.mp hv _ hmem
  have hsum : (fun i => g.eval (α i)) ⬝ᵥ v = g.eval (α j) * v j := by
    unfold dotProduct
    refine sum_eq_single j (fun i _ hij => ?_) (fun h => absurd (mem_univ j) h)
    by_cases hvi : v i = 0
    · rw [hvi, mul_zero]
    · have hiS : i ∈ S := mem_erase.mpr ⟨hij, mem_filter.mpr ⟨mem_univ _, hvi⟩⟩
      have : (∏ k ∈ S, (X - C (α k))).eval (α i) = 0 := by
        rw [eval_prod]
        exact prod_eq_zero hiS (by simp)
      simp [g, eval_mul, this]
  have hgj : g.eval (α j) ≠ 0 := by
    simp only [g, eval_mul, eval_X, eval_prod, eval_sub, eval_C]
    refine mul_ne_zero (h0 j) (prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr fun h => ?_)
    exact (mem_erase.mp hi).1 (hα h).symm
  rw [hsum] at hdot
  exact mul_ne_zero hgj hj hdot

/-- The sum of the coordinates, the logical value of a `Z` frame of the polynomial code. -/
def sumForm : (ι → F) →ₗ[F] F where
  toFun v := ∑ i, v i
  map_add' u v := by simp [sum_add_distrib]
  map_smul' c v := by simp [mul_sum]

omit [DecidableEq F] in
theorem sumForm_eq (v : ι → F) : sumForm v = (1 : ι → F) ⬝ᵥ v := by
  simp [sumForm, dotProduct]

/-- **The polynomial code of Aharonov and Ben-Or as a qudit CSS code** correcting `t` errors in
each frame, when `2 t ≤ d` and `d + 2 t < |ι|`. The logical value of an `X` frame is any linear
form vanishing on the stabilizers and not on the constant word. -/
noncomputable def polyCSS (d t : ℕ) (h2t : 2 * t ≤ d) (hn : d + 2 * t < Fintype.card ι) :
    CSS F ι :=
  have hex := Submodule.exists_dual_map_eq_bot_of_notMem
    (one_notMem_zeroLabelCode hα h0 (d := d) (by omega)) inferInstance
  { Sx := zeroLabelCode α h0 d
    Lx := reedSolomon α (d + 1)
    Sz := LinearCode.dual (reedSolomon α (d + 1))
    Lz := LinearCode.dual (zeroLabelCode α h0 d)
    Sx_le := zeroLabelCode_le α h0 d
    Sz_eq := rfl
    Lz_eq := rfl
    t := t
    distX := fun v hv hw => by
      by_contra hv0
      have := card_lt_hammingNorm_add_of_mem_reedSolomon hα hv hv0
      omega
    distZ := fun v hv hw => eq_zero_of_mem_dual_zeroLabelCode hα h0 hv (by omega)
    lx := hex.choose
    lx_Sx := fun v hv => by
      have h := hex.choose_spec.2
      have : hex.choose v ∈ (zeroLabelCode α h0 d).map hex.choose := Submodule.mem_map_of_mem hv
      rw [h] at this
      exact this
    lx_logical := fun v hv hl => by
      obtain ⟨c, hc⟩ := exists_sub_smul_one_mem h0 hv
      have h1 : hex.choose (v - c • (1 : ι → F)) = 0 := by
        have : hex.choose (v - c • 1) ∈ (zeroLabelCode α h0 d).map hex.choose :=
          Submodule.mem_map_of_mem hc
        rw [hex.choose_spec.2] at this
        exact this
      rw [map_sub, map_smul, hl, zero_sub, neg_eq_zero, smul_eq_mul] at h1
      have hc0 : c = 0 := (mul_eq_zero.mp h1).resolve_right hex.choose_spec.1
      rw [hc0, zero_smul, sub_zero] at hc
      exact hc
    lz := sumForm
    lz_Sz := fun v hv => by
      rw [sumForm_eq]
      exact LinearCode.mem_dual.mp hv _ one_mem_reedSolomon
    lz_logical := fun v hv hl => by
      refine LinearCode.mem_dual.mpr fun x hx => ?_
      obtain ⟨c, hc⟩ := exists_sub_smul_one_mem h0 hx
      rw [show x = (x - c • (1 : ι → F)) + c • 1 by abel, add_dotProduct, smul_dotProduct,
        ← sumForm_eq, hl, smul_zero, add_zero]
      exact LinearCode.mem_dual.mp hv _ hc }

end Poly

/-! ### One level of fault tolerance for the polynomial codes -/

section Level

variable [DecidableEq ι] {α : ι → F} (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0) {d t : ℕ}
  (h2t : 2 * t ≤ d) (hn : d + 2 * t < Fintype.card ι) (K F₀ : ℕ)
  (hb : 6 * F₀ ≤ (polyCSS hα h0 d t h2t hn).t)
  {m n : ℕ} (pk : Fin m → Bool) (op : Fin n → PauliFrame.MBGate m Fˣ Unit) (mk : Fin m → Bool)

/-- The size bound of the exRecs used below. -/
abbrev exRecBound (K F₀ : ℕ) (ι : Type) [Fintype ι] : ℕ :=
  4 * Fintype.card (ECL K (3 * F₀) ι) + Fintype.card (FacL K (3 * F₀) ι) + Fintype.card ι

variable [Fintype F]

/-- **Level reduction with a spread budget for the Aharonov–Ben-Or polynomial codes**: for every
circuit `C` of preparations, transversal gates and measurements on polynomial-code blocks with
deterministic ideal outcomes, noise of rate at most `q` on `FT(C)` (gadgets with spread `6`,
encoders of `K` locations, `3 F₀ + 1` verification copies) is simulated by noise of rate at most
`A.choose (F₀ + 1) * q ^ (F₀ + 1)` on `C`, whenever `6 F₀ ≤ t`. -/
theorem poly_levelReduces
    (hdet : (protocol (polyCSS hα h0 d t h2t hn) K F₀ hb).IsDeterministic pk op mk)
    (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I ((protocol (polyCSS hα h0 d t h2t hn) K F₀ hb).ftCircuit pk op mk hdet)
      ((protocol (polyCSS hα h0 d t h2t hn) K F₀ hb).logCircuit op mk) q
      ((exRecBound K F₀ ι).choose (F₀ + 1) * q ^ (F₀ + 1)) :=
  (protocol (polyCSS hα h0 d t h2t hn) K F₀ hb).levelReduces pk op mk hdet I
    (exRecSizeLE K (3 * F₀)) hq

/-- **One level of Aharonov–Ben-Or fault tolerance** for circuits of `|0̄⟩` preparations,
transversal gates and `Z` measurements on polynomial-code blocks: under adversarial local
stochastic noise of rate at most `q`, the outcome flips are `0` except with probability at most
`(2 m + n) * A.choose (F₀ + 1) * q ^ (F₀ + 1)`. -/
theorem poly_statDist_out_le {I : Type*} [Fintype I] {q : ℝ} (hq : 0 ≤ q)
    (ν : AdvNoise ((protocol (polyCSS hα h0 d t h2t hn) K F₀ hb).ftCircuit (fun _ => false) op
      (fun _ => false) (isDeterministic_zero _ K F₀ hb op)) I) (hν : ∀ l, ν.rate l ≤ q) :
    statDist ν.out (PauliFrame.pointDistOn 0) ≤
      (2 * m + n) * ((exRecBound K F₀ ι).choose (F₀ + 1) * q ^ (F₀ + 1)) :=
  (protocol (polyCSS hα h0 d t h2t hn) K F₀ hb).statDist_out_le _ op _ _
    (exRecSizeLE K (3 * F₀)) hq ν hν

/-- **One level of Aharonov–Ben-Or fault tolerance** for circuits of `|+̄⟩` preparations,
transversal gates and `X` measurements, where phase errors are the relevant ones. -/
theorem poly_statDist_out_le_plus {I : Type*} [Fintype I] {q : ℝ} (hq : 0 ≤ q)
    (ν : AdvNoise ((protocol (polyCSS hα h0 d t h2t hn) K F₀ hb).ftCircuit (fun _ => true) op
      (fun _ => true) (isDeterministic_plus _ K F₀ hb op)) I) (hν : ∀ l, ν.rate l ≤ q) :
    statDist ν.out (PauliFrame.pointDistOn 0) ≤
      (2 * m + n) * ((exRecBound K F₀ ι).choose (F₀ + 1) * q ^ (F₀ + 1)) :=
  (protocol (polyCSS hα h0 d t h2t hn) K F₀ hb).statDist_out_le _ op _ _
    (exRecSizeLE K (3 * F₀)) hq ν hν

end Level

/-! ### Every exponent: the polynomial codes over `ZMod p` -/

section ZMod

variable (p : ℕ) [Fact p.Prime] (F₀ : ℕ) (hp : 24 * F₀ + 1 < p)

/-- The evaluation points `1, 2, …, N` in `ZMod p`. -/
def zmodPoints (N : ℕ) : Fin N → ZMod p := fun i => ((i : ℕ) + 1 : ℕ)

include hp in
theorem zmodPoints_injective : Function.Injective (zmodPoints p (24 * F₀ + 1)) := by
  intro i j h
  have h' := congrArg ZMod.val h
  simp only [zmodPoints, ZMod.val_natCast] at h'
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
  exact Fin.ext (by omega)

include hp in
theorem zmodPoints_ne_zero (i : Fin (24 * F₀ + 1)) : zmodPoints p (24 * F₀ + 1) i ≠ 0 := by
  intro h
  have h' := congrArg ZMod.val h
  simp only [zmodPoints, ZMod.val_natCast, ZMod.val_zero] at h'
  rw [Nat.mod_eq_of_lt (by omega)] at h'
  omega

/-- **The polynomial code of degree `d = 12 F₀` on `24 F₀ + 1` sites of `ZMod p`**, correcting
`t = 6 F₀` errors in each frame. -/
noncomputable def zmodCSS : CSS (ZMod p) (Fin (24 * F₀ + 1)) :=
  polyCSS (zmodPoints_injective p F₀ hp) (zmodPoints_ne_zero p F₀ hp) (12 * F₀) (6 * F₀)
    (by omega) (by simp only [Fintype.card_fin]; omega)

theorem zmodCSS_t : (zmodCSS p F₀ hp).t = 6 * F₀ := rfl

/-- There are primes above every bound (to choose `p > 24 F₀ + 1`). -/
theorem exists_prime_gt (F₀ : ℕ) : ∃ p, p.Prime ∧ 24 * F₀ + 1 < p := by
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (24 * F₀ + 2)
  exact ⟨p, hp, by omega⟩

/-- **Aharonov–Ben-Or level reduction with any exponent**: with the polynomial code of degree
`12 F₀` on `24 F₀ + 1` sites of `ZMod p`, every circuit of `|0̄⟩` preparations, transversal
gates and `Z` measurements has, under adversarial local stochastic noise of rate at most `q` on
`FT(C)`, a wrong outcome with probability at most `(2 m + n) * A.choose (F₀ + 1) * q ^ (F₀ + 1)`
(one level). -/
theorem zmod_statDist_out_le (K : ℕ) {m n : ℕ} (op : Fin n → PauliFrame.MBGate m (ZMod p)ˣ Unit)
    {I : Type*} [Fintype I] {q : ℝ} (hq : 0 ≤ q)
    (ν : AdvNoise ((protocol (zmodCSS p F₀ hp) K F₀ (zmodCSS_t p F₀ hp).ge).ftCircuit
      (fun _ => false) op (fun _ => false)
      (isDeterministic_zero _ K F₀ (zmodCSS_t p F₀ hp).ge op)) I) (hν : ∀ l, ν.rate l ≤ q) :
    statDist ν.out (PauliFrame.pointDistOn 0) ≤
      (2 * m + n) * ((exRecBound K F₀ (Fin (24 * F₀ + 1))).choose (F₀ + 1) * q ^ (F₀ + 1)) :=
  (protocol (zmodCSS p F₀ hp) K F₀ (zmodCSS_t p F₀ hp).ge).statDist_out_le _ op _ _
    (exRecSizeLE K (3 * F₀)) hq ν hν

end ZMod

/-! ### A concrete instance -/

instance fact_prime_29 : Fact (Nat.Prime 29) := ⟨by norm_num⟩

/-- **Non-vacuity**: the polynomial code of degree `12` on `25` sites of `ZMod 29` corrects `6`
errors per frame and supports the protocol with `F₀ = 1`, so that the logical error rate after
one level is quadratic in the physical rate. -/
example : (protocol (zmodCSS 29 1 (by norm_num)) 1 1 (by rfl)).F = 1 := rfl

end ABOSpread.Qudit
