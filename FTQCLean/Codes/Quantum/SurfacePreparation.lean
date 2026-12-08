/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ToricDefects
import FTQCLean.Stabilizer.Hilbert.Sectors

/-!
# Preparing logical `|0̄⟩` and `|+̄⟩` by measuring the stabilizers (§17.3.2)

§17.3.2 prepares a surface-code block in `|0̄ … 0̄⟩` by starting from `|0 … 0⟩`, measuring only
the vertex operators `X_v` (the face operators and the logical `Z̄` already have eigenvalue
`+1`), and removing the defects by any pairing. Dually, measuring the face operators `Z_f` on
`|+ … +⟩` prepares `|+̄ … +̄⟩`. `Toric.prepare_zero_any_pairing` proves that any pairing of the
defects restores `|0̄ 0̄⟩` *once the post-measurement state is known to be* `Z^c |0̄ 0̄⟩`. This file
proves the measurement step itself, for every CSS code, and specializes it to the toric code.

A measurement of commuting Pauli operators `M_r` with outcomes `(-1)^{s_r}` projects onto the
syndrome space `Pauli.syndromeSpace M s`. The post-measurement (unnormalized) state of `ψ` is the
orthogonal projection of `ψ` onto that space, characterized by lying in the space with `ψ` minus
it orthogonal to the space. All statements below are of this form.

## Main results

* `CSSPrep.translate_of_mem`: a state with `X`-check syndrome `s` picks up the sign
  `(-1)^{a · s}` under translation by the check combination `a ᵥ* H`.
* `CSSPrep.measure_xChecks_zero`: **measuring the `X` checks on `|0 … 0⟩` with outcome
  `s = H z`** leaves `|C_X|⁻¹ Z^z |C_X⟩`, the Pauli `Z^z` applied to the logical
  `|0̄ … 0̄⟩ = |C_X⟩`. The outcome has probability `1 / |C_X|`
  (`CSSPrep.normSq_zeroOutcome`), and an outcome `s` with `a ᵥ* H = 0` and `a · s = 1` has
  probability `0` (`CSSPrep.zero_of_dependent`).
* `CSSPrep.correct_zeroOutcome`: applying `Z^{c'}` for **any** `c'` with the same syndrome
  restores `|C_X|⁻¹ |0̄ … 0̄⟩`.
* `CSSPrep.measure_zChecks_plus`, `CSSPrep.plusOutcome_eq`, `CSSPrep.correct_plusOutcome`,
  `CSSPrep.kerState_fixed_X`, `CSSPrep.kerState_fixed_Z`: **the dual statement**: measuring the
  `Z` checks on `|+ … +⟩` with outcome `s = H x` leaves `X^x` applied to the uniform superposition
  of `ker H`, which is fixed by every `X`-type logical operator and every `Z` stabilizer, i.e.
  it is `|+̄ … +̄⟩`; any `X^{x'}` with the same syndrome restores it.
* `Toric.measure_stars_zero`, `Toric.odd_star_outcome`, `Toric.measure_plaquettes_plus`: the
  toric-code instances. Measuring the stars on `|0 … 0⟩` gives a syndrome `s = ∂c` with the
  state `Z^c |0̄ 0̄⟩`; an odd syndrome never occurs; any pairing `c'` with `∂c' = s` restores
  `|0̄ 0̄⟩`; dually for the plaquettes on `|+ … +⟩`.

## Left out

The claim that the residual defects after a noisy preparation are sparse (a noisy-circuit
statement), and the Shor-style fault-tolerant measurement of the checks.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.3.2 ("Creating and Measuring Logical Qubits").
-/

open Matrix Finset

namespace CSSPrep

variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ]

theorem toMatrix_ofZ_mulVec' (b : ι → F2) (ψ : (ι → F2) → ℂ) :
    Pauli.toMatrix (Pauli.ofZ b) *ᵥ ψ = fun v ↦ (-1 : ℂ) ^ (b ⬝ᵥ v).val * ψ v := by
  ext t
  simp only [mulVec, dotProduct, Pauli.toMatrix_apply, GenPauli.ofZ_x, GenPauli.ofZ_z,
    GenPauli.ofZ_phase, add_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, show (0 : ZMod 4).val = 0 from rfl, pow_zero, one_mul]

theorem toMatrix_ofX_mulVec' (a : ι → F2) (ψ : (ι → F2) → ℂ) :
    Pauli.toMatrix (Pauli.ofX a) *ᵥ ψ = fun v ↦ ψ (v + a) := by
  ext t
  simp only [mulVec, dotProduct]
  rw [Finset.sum_eq_single (t + a)]
  · rw [Pauli.toMatrix_apply, GenPauli.ofX_x, GenPauli.ofX_z, GenPauli.ofX_phase, add_assoc,
      F2.vec_add_self, add_zero, ite_eq_left rfl, zero_dotProduct]
    simp [show (0 : ZMod 4).val = 0 from rfl, show (0 : F2).val = 0 from rfl]
  · intro s _ hs
    rw [Pauli.toMatrix_apply, GenPauli.ofX_x, ite_eq_right, zero_mul]
    intro hts
    exact hs (by rw [hts, add_assoc, F2.vec_add_self, add_zero])
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

theorem neg_one_pow_add (a b : F2) :
    (-1 : ℂ) ^ (a + b).val = (-1) ^ a.val * (-1) ^ b.val := by
  have h11 : (1 + 1 : F2) = 0 := by decide
  have h1 : (1 : F2).val = 1 := rfl
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [h11, h1]

theorem neg_one_pow_mul_self (a : F2) : (-1 : ℂ) ^ a.val * (-1) ^ a.val = 1 := by
  rw [← neg_one_pow_add, F2.add_self]
  rfl

theorem star_neg_one_pow (a : F2) : star ((-1 : ℂ) ^ a.val) = (-1) ^ a.val := by
  simp

/-! ### Measuring the `X` checks on `|0 … 0⟩` -/

/-- The `X` checks with rows `H r`. -/
def xChecks (H : Matrix ρ ι F2) : ρ → Pauli ι := fun r => Pauli.ofX (H r)

/-- The `Z` checks with rows `H r`. -/
def zChecks (H : Matrix ρ ι F2) : ρ → Pauli ι := fun r => Pauli.ofZ (H r)

/-- The computational basis state `|0 … 0⟩`. -/
def zeroKet : (ι → F2) → ℂ := fun y => if y = 0 then 1 else 0

/-- **Translation by `X`-check combinations.** If every `X^{H r}` acts on `w` as the sign
`(-1)^{s r}`, then translating by `a ᵥ* H` multiplies the amplitudes by `(-1)^{a · s}`. -/
theorem translate_of_mem {H : Matrix ρ ι F2} {s : ρ → F2} {w : (ι → F2) → ℂ}
    (hw : w ∈ Pauli.syndromeSpace (xChecks H) s) (a : ρ → F2) (y : ι → F2) :
    w (y + a ᵥ* H) = (-1 : ℂ) ^ (a ⬝ᵥ s).val * w y := by
  classical
  have hrow : ∀ r y, w (y + H r) = (-1 : ℂ) ^ (s r).val * w y := by
    intro r y
    have := congrFun (hw r) y
    rw [xChecks, toMatrix_ofX_mulVec'] at this
    simpa using this
  have key : ∀ S : Finset ρ, ∀ y, w (y + ∑ r ∈ S, a r • H r) =
      (-1 : ℂ) ^ (∑ r ∈ S, a r * s r).val * w y := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro y; simp
    | insert r S hr ih =>
      intro y
      rw [sum_insert hr, sum_insert hr, neg_one_pow_add,
        show y + (a r • H r + ∑ x ∈ S, a x • H x) = (y + a r • H r) + ∑ x ∈ S, a x • H x by
          abel, ih]
      rcases F2.eq_zero_or_eq_one (a r) with h | h
      · simp [h]
      · rw [h, one_smul, hrow, one_mul]
        ring
  have hv : a ᵥ* H = ∑ r, a r • H r := by
    funext i
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
  rw [hv]
  exact key univ y

variable {H : Matrix ρ ι F2}

/-- The post-measurement state of `|0 … 0⟩` for the outcome `H z`: `|C_X|⁻¹ Z^z |C_X⟩`. -/
noncomputable def zeroOutcome (C : CSSCode ι) (z : ι → F2) : (ι → F2) → ℂ :=
  (Nat.card C.C_X : ℂ)⁻¹ • (Pauli.toMatrix (Pauli.ofZ z) *ᵥ C.cosetState 0)

open Classical in
theorem zeroOutcome_apply (C : CSSCode ι) (z y : ι → F2) :
    zeroOutcome C z y =
      (Nat.card C.C_X : ℂ)⁻¹ * ((-1 : ℂ) ^ (z ⬝ᵥ y).val * (if y ∈ C.C_X then 1 else 0)) := by
  classical
  simp only [zeroOutcome, toMatrix_ofZ_mulVec', Pi.smul_apply, smul_eq_mul, CSSCode.cosetState,
    sub_zero]

omit [DecidableEq ι] in
theorem card_C_X_ne_zero (C : CSSCode ι) : (Nat.card C.C_X : ℂ) ≠ 0 := by
  have : 0 < Nat.card C.C_X := Nat.card_pos
  exact_mod_cast this.ne'

omit [Fintype ρ] in
/-- **Measuring the `X` checks on `|0 … 0⟩` (§17.3.2).** For the outcome `s = H z`, the
post-measurement state is `|C_X|⁻¹ Z^z |0̄ … 0̄⟩`: it lies in the outcome space, and `|0 … 0⟩`
minus it is orthogonal to the outcome space. -/
theorem measure_xChecks_zero [Finite ρ] {C : CSSCode ι} (hH : C.C_X = LinearCode.ofGenerator H)
    (z : ι → F2) :
    zeroOutcome C z ∈ Pauli.syndromeSpace (xChecks H) (H *ᵥ z) ∧
      ∀ w ∈ Pauli.syndromeSpace (xChecks H) (H *ᵥ z),
        star w ⬝ᵥ (zeroKet - zeroOutcome C z) = 0 := by
  classical
  have := Fintype.ofFinite ρ
  constructor
  · intro r
    funext y
    rw [xChecks, toMatrix_ofX_mulVec']
    have hr : H r ∈ C.C_X := hH ▸ LinearCode.row_mem_ofGenerator H r
    have hiff : y + H r ∈ C.C_X ↔ y ∈ C.C_X := by
      constructor
      · intro h
        have := C.C_X.sub_mem h hr
        rwa [add_sub_cancel_right] at this
      · intro h
        exact C.C_X.add_mem h hr
    simp only [zeroOutcome_apply, Pi.smul_apply, smul_eq_mul, hiff, dotProduct_add,
      neg_one_pow_add, Matrix.mulVec, dotProduct_comm z (H r)]
    ring
  · intro w hw
    have hcoset : ∀ y ∈ C.C_X, w y = (-1 : ℂ) ^ (z ⬝ᵥ y).val * w 0 := by
      intro y hy
      rw [hH, LinearCode.mem_ofGenerator] at hy
      obtain ⟨a, rfl⟩ := hy
      have := translate_of_mem hw a 0
      rw [zero_add] at this
      rw [this, dotProduct_mulVec, dotProduct_comm]
    have h0 : star w ⬝ᵥ zeroKet = star (w 0) := by
      simp [dotProduct, zeroKet]
    have h1 : star w ⬝ᵥ zeroOutcome C z = star (w 0) := by
      have hterm : ∀ y, star (w y) * zeroOutcome C z y =
          (Nat.card C.C_X : ℂ)⁻¹ * (if y ∈ C.C_X then star (w 0) else 0) := by
        intro y
        rw [zeroOutcome_apply]
        split_ifs with hy
        · rw [hcoset y hy, star_mul', star_neg_one_pow]
          have := neg_one_pow_mul_self (z ⬝ᵥ y)
          linear_combination (Nat.card C.C_X : ℂ)⁻¹ * star (w 0) * this
        · simp
      simp only [dotProduct, Pi.star_apply, hterm, ← mul_sum]
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
      have hcard : ((univ.filter fun y => y ∈ C.C_X).card : ℂ) = Nat.card C.C_X := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [hcard, ← mul_assoc, inv_mul_cancel₀ (card_C_X_ne_zero C), one_mul]
    rw [dotProduct_sub, h0, h1, sub_self]

/-- **The outcome probability.** Each outcome `H z` has squared norm `|C_X|⁻¹` (the input
`|0 … 0⟩` has norm one). -/
theorem normSq_zeroOutcome (C : CSSCode ι) (z : ι → F2) :
    star (zeroOutcome C z) ⬝ᵥ zeroOutcome C z = (Nat.card C.C_X : ℂ)⁻¹ := by
  classical
  have hterm : ∀ y, star (zeroOutcome C z y) * zeroOutcome C z y =
      (Nat.card C.C_X : ℂ)⁻¹ * (Nat.card C.C_X : ℂ)⁻¹ * (if y ∈ C.C_X then 1 else 0) := by
    intro y
    rw [zeroOutcome_apply, star_mul', star_mul', star_neg_one_pow, star_inv₀, star_natCast]
    split_ifs
    · have := neg_one_pow_mul_self (z ⬝ᵥ y)
      simp only [star_one, mul_one]
      linear_combination (Nat.card C.C_X : ℂ)⁻¹ * (Nat.card C.C_X : ℂ)⁻¹ * this
    · simp
  simp only [dotProduct, Pi.star_apply, hterm, ← mul_sum]
  rw [sum_boole]
  have hcard : ((univ.filter fun y => y ∈ C.C_X).card : ℂ) = Nat.card C.C_X := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard, mul_assoc, inv_mul_cancel₀ (card_C_X_ne_zero C), mul_one]

/-- **Forbidden outcomes.** If a combination `a` of the checks is the identity (`a ᵥ* H = 0`)
but the outcome `s` has `a · s = 1`, then every state with that outcome has zero amplitude on
`|0 … 0⟩`: the outcome never occurs. -/
theorem zero_of_dependent {s : ρ → F2} {a : ρ → F2} (ha : a ᵥ* H = 0) (has : a ⬝ᵥ s = 1)
    {w : (ι → F2) → ℂ} (hw : w ∈ Pauli.syndromeSpace (xChecks H) s) :
    star w ⬝ᵥ zeroKet = 0 := by
  have := translate_of_mem hw a 0
  rw [ha, add_zero, has] at this
  have hw0 : w 0 = 0 := by
    have h1 : (1 : F2).val = 1 := rfl
    rw [h1, pow_one] at this
    linear_combination this / 2
  simp [dotProduct, zeroKet, hw0]

omit [Fintype ρ] in
/-- **Any pairing works.** Applying `Z^{c'}` for any `c'` with the measured syndrome turns the
post-measurement state into `|C_X|⁻¹ |0̄ … 0̄⟩`. -/
theorem correct_zeroOutcome {C : CSSCode ι} (hH : C.C_X = LinearCode.ofGenerator H)
    {z c' : ι → F2} (hc : H *ᵥ c' = H *ᵥ z) :
    Pauli.toMatrix (Pauli.ofZ c') *ᵥ zeroOutcome C z =
      (Nat.card C.C_X : ℂ)⁻¹ • C.cosetState 0 := by
  have hdual : c' + z ∈ C.C_X.dual := by
    rw [hH, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck, mulVec_add, hc,
      F2.vec_add_self]
  rw [zeroOutcome, mulVec_smul, mulVec_mulVec, ← map_mul, ← GenPauli.ofZ_add,
    CSSCode.toMatrix_ofZ_mulVec_cosetState hdual, dotProduct_zero]
  simp

/-! ### Measuring the `Z` checks on `|+ … +⟩` -/

/-- The unnormalized state `|+ … +⟩ = ∑_y |y⟩`. -/
def plusKet : (ι → F2) → ℂ := fun _ => 1

/-- The post-measurement state of `|+ … +⟩` for the outcome `s`: the uniform superposition of
the words with syndrome `s`. -/
def plusOutcome (H : Matrix ρ ι F2) (s : ρ → F2) : (ι → F2) → ℂ :=
  fun y => if H *ᵥ y = s then 1 else 0

/-- The uniform superposition of `ker H`. -/
def kerState (H : Matrix ρ ι F2) : (ι → F2) → ℂ := plusOutcome H 0

theorem vec_add_eq_zero_iff {κ : Type*} {a b : κ → F2} : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    funext i
    exact CharTwo.add_eq_zero.mp (congrFun h i)
  · rintro rfl
    exact F2.vec_add_self _

theorem neg_one_pow_ne {a b : F2} (h : a ≠ b) : (-1 : ℂ) ^ a.val ≠ (-1) ^ b.val := by
  have h1 : (1 : F2).val = 1 := rfl
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · exact absurd rfl h
  · rw [h1]; norm_num
  · rw [h1]; norm_num
  · exact absurd rfl h

/-- **Measuring the `Z` checks on `|+ … +⟩` (§17.3.2).** The post-measurement state for the
outcome `s` is the uniform superposition of the words with syndrome `s`. -/
theorem measure_zChecks_plus (s : ρ → F2) :
    plusOutcome H s ∈ Pauli.syndromeSpace (zChecks H) s ∧
      ∀ w ∈ Pauli.syndromeSpace (zChecks H) s, star w ⬝ᵥ (plusKet - plusOutcome H s) = 0 := by
  classical
  constructor
  · intro r
    funext y
    rw [zChecks, toMatrix_ofZ_mulVec']
    simp only [plusOutcome, Pi.smul_apply, smul_eq_mul]
    split_ifs with hy
    · have : H r ⬝ᵥ y = s r := by rw [← hy]; rfl
      rw [this]
    · simp
  · intro w hw
    have hsupp : ∀ y, H *ᵥ y ≠ s → w y = 0 := by
      intro y hy
      obtain ⟨r, hr⟩ : ∃ r, (H *ᵥ y) r ≠ s r := by
        by_contra h
        push Not at h
        exact hy (funext h)
      have := congrFun (hw r) y
      rw [zChecks, toMatrix_ofZ_mulVec'] at this
      simp only [Pi.smul_apply, smul_eq_mul] at this
      have hne := neg_one_pow_ne hr
      have : ((-1 : ℂ) ^ (H r ⬝ᵥ y).val - (-1) ^ (s r).val) * w y = 0 := by
        rw [sub_mul, this, sub_self]
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
    refine sum_eq_zero fun y _ => ?_
    simp only [Pi.star_apply, Pi.sub_apply, plusKet, plusOutcome]
    split_ifs with hy
    · simp
    · rw [hsupp y hy]
      simp

/-- The post-measurement state for the outcome `H x` is `X^x` applied to the uniform
superposition of `ker H`. -/
theorem plusOutcome_eq (x : ι → F2) :
    plusOutcome H (H *ᵥ x) = Pauli.toMatrix (Pauli.ofX x) *ᵥ kerState H := by
  funext y
  rw [toMatrix_ofX_mulVec']
  simp only [kerState, plusOutcome, mulVec_add]
  congr 1
  apply propext
  exact vec_add_eq_zero_iff.symm

/-- The uniform superposition of `ker H` is fixed by every `X^u` with `u ∈ ker H`: every logical
`X̄` and every `X` stabilizer. -/
theorem kerState_fixed_X {u : ι → F2} (hu : H *ᵥ u = 0) :
    Pauli.toMatrix (Pauli.ofX u) *ᵥ kerState H = kerState H := by
  funext y
  rw [toMatrix_ofX_mulVec']
  simp only [kerState, plusOutcome, mulVec_add, hu, add_zero]

/-- The uniform superposition of `ker H` is fixed by every `Z^g` with `g` in the row space of
`H`: every `Z` stabilizer. -/
theorem kerState_fixed_Z {g : ι → F2} (hg : g ∈ LinearCode.ofGenerator H) :
    Pauli.toMatrix (Pauli.ofZ g) *ᵥ kerState H = kerState H := by
  classical
  funext y
  rw [toMatrix_ofZ_mulVec']
  simp only [kerState, plusOutcome]
  split_ifs with hy
  · rw [LinearCode.mem_ofGenerator] at hg
    obtain ⟨a, rfl⟩ := hg
    rw [← dotProduct_mulVec, hy, dotProduct_zero]
    simp
  · simp

/-- **Any pairing works for `|+̄⟩`.** Applying `X^{x'}` for any `x'` with the measured syndrome
restores the uniform superposition of `ker H`. -/
theorem correct_plusOutcome {x x' : ι → F2} (hx : H *ᵥ x' = H *ᵥ x) :
    Pauli.toMatrix (Pauli.ofX x') *ᵥ plusOutcome H (H *ᵥ x) = kerState H := by
  funext y
  rw [toMatrix_ofX_mulVec']
  simp only [kerState, plusOutcome, mulVec_add, hx]
  congr 1
  apply propext
  constructor
  · intro h
    have := congrArg (· + H *ᵥ x) h
    simpa only [add_assoc, F2.vec_add_self, add_zero] using this
  · intro h
    rw [h, zero_add]

end CSSPrep

namespace Toric

open CSSPrep

variable {L : ℕ}

/-- **Preparing `|0̄ 0̄⟩` on the torus (§17.3.2).** Measuring the stars on `|0 … 0⟩` with outcome
`s = ∂c` leaves `|C_X|⁻¹ Z^c |0̄ 0̄⟩`, and applying the chain `c'` of any pairing of the defects
(`∂c' = s`) restores `|C_X|⁻¹ |0̄ 0̄⟩`. -/
theorem measure_stars_zero (hL : 2 ≤ L) (c : Edge L → F2) :
    zeroOutcome (toricCode L hL) c ∈
        Pauli.syndromeSpace (xChecks (hgpHX (ringRepCheck L hL) (ringRepCheck L hL)))
          (boundary c) ∧
      (∀ w ∈ Pauli.syndromeSpace (xChecks (hgpHX (ringRepCheck L hL) (ringRepCheck L hL)))
          (boundary c), star w ⬝ᵥ (zeroKet - zeroOutcome (toricCode L hL) c) = 0) ∧
      ∀ c' : Edge L → F2, boundary c' = boundary c →
        Pauli.toMatrix (Pauli.ofZ c') *ᵥ zeroOutcome (toricCode L hL) c =
          (Nat.card (toricCode L hL).C_X : ℂ)⁻¹ • (toricCode L hL).cosetState 0 := by
  have hH : (toricCode L hL).C_X =
      LinearCode.ofGenerator (hgpHX (ringRepCheck L hL) (ringRepCheck L hL)) := rfl
  have hb := checks_mulVec_eq_boundary hL c
  obtain ⟨h1, h2⟩ := measure_xChecks_zero hH c
  rw [hb] at h1 h2
  refine ⟨h1, h2, fun c' hc' => correct_zeroOutcome hH ?_⟩
  rw [checks_mulVec_eq_boundary, checks_mulVec_eq_boundary, hc']

/-- **Odd star syndromes never occur.** The product of all stars is the identity, so an outcome
with an odd number of defects has zero overlap with `|0 … 0⟩`. -/
theorem odd_star_outcome (hL : 2 ≤ L) {s : Site L → F2} (hs : ∑ v, s v = 1)
    {w : (Edge L → F2) → ℂ}
    (hw : w ∈ Pauli.syndromeSpace (xChecks (hgpHX (ringRepCheck L hL) (ringRepCheck L hL))) s) :
    star w ⬝ᵥ zeroKet = 0 := by
  refine zero_of_dependent (a := fun _ => 1) ?_ ?_ hw
  · rw [vecMul_xChecks_eq_dualFaceBoundary]
    have : faceBoundary ((fun _ : Site L => (1 : F2)) ∘ Prod.swap) = 0 := by
      funext e
      rcases e with ⟨i, j⟩ | ⟨i, j⟩ <;> exact F2.add_self 1
    rw [this]
    rfl
  · simpa [dotProduct] using hs

/-- **Preparing `|+̄ +̄⟩` on the torus (§17.3.2).** Measuring the plaquettes on `|+ … +⟩` with
outcome `s` (the plaquette syndrome of an `X` chain `x`) leaves `X^x` applied to the uniform
superposition of the closed dual chains, which is `|+̄ +̄⟩`; any `x'` with the same syndrome
restores it. -/
theorem measure_plaquettes_plus (hL : 2 ≤ L) (x : Edge L → F2) :
    plusOutcome (hgpHZ (ringRepCheck L hL) (ringRepCheck L hL)) (plaquetteBoundary x) =
        Pauli.toMatrix (Pauli.ofX x) *ᵥ kerState (hgpHZ (ringRepCheck L hL) (ringRepCheck L hL))
      ∧ ∀ x' : Edge L → F2, plaquetteBoundary x' = plaquetteBoundary x →
        Pauli.toMatrix (Pauli.ofX x') *ᵥ
            plusOutcome (hgpHZ (ringRepCheck L hL) (ringRepCheck L hL)) (plaquetteBoundary x) =
          kerState (hgpHZ (ringRepCheck L hL) (ringRepCheck L hL)) := by
  rw [← zChecks_mulVec_eq_plaquetteBoundary hL]
  refine ⟨plusOutcome_eq x, fun x' hx' => correct_plusOutcome ?_⟩
  rw [zChecks_mulVec_eq_plaquetteBoundary hL x']
  exact hx'

end Toric
