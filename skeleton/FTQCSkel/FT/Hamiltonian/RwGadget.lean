/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.DistillFactory

/-!
# The 15-to-1 gadget with two bad inputs, on a branch that one bad input can produce

The gadget of one round of distillation outputs `|T⟩` on every branch when all its magic inputs
but one are in `|T⟩` (`DistillTower.gadget_facT`). This file adds the two facts about the
syndrome that the record-conditional correctness of a factory needs.

* With all inputs but `j` in `|T⟩`, a branch of nonzero amplitude has syndrome `0` or the
  label of `j`: a deviation of the input `j` is a phase error on the code qubit `j`.
* With all inputs but `j₁` and `j₂` in `|T⟩`, a branch of syndrome `0` or the label of `j₁`
  still outputs `|T⟩`: of the four components of the input (no error, an error at `j₁`, at
  `j₂`, at both), only one has that syndrome, and the gadget corrects it.

## Main statements

* `DistillTower.gadget_synR_of_ne_zero`: the syndromes of the branches of one bad input.
* `DistillTower.gadget_facT_two`: the output on such a branch with two bad inputs.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 13.4 (the 15-qubit code, distillation of `|T⟩`), Section 13.5 (malignant sets).
-/

open Matrix Finset

namespace DistillTower

open CSSTower HTower STower ATower MTower MagicTwirl GateTeleportation DistillCircuit DistillCorrect

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

variable {R : Type} [Fintype R] [DecidableEq R]

/-! ### Inputs in `|T⟩` on a set of magic qubits -/

omit [Fintype R] in
/-- **Inputs in `|T⟩` on the magic qubits of `S`**: the amplitude is `∏_p T(τ_p) · χ(τ)` with
`χ` invariant under the shifts of the magic register that vanish outside `S`. -/
theorem exists_input_decomp (v : (DQ R → F2) → ℂ) (S : Finset Q15)
    (h : ∀ p ∈ S, FacT v (.mag p)) :
    ∃ χ : (DQ R → F2) → ℂ, (∀ τ, v τ = (∏ p, gT (τ (.mag p))) * χ τ) ∧
      ∀ τ (y : Q15 → F2), (∀ p ∉ S, y p = 0) → χ (τ + magShift y) = χ τ := by
  have hN : ∀ (τ : DQ R → F2) (s : Finset Q15), (∏ p ∈ s, gT (τ (.mag p))) ≠ 0 := fun τ s =>
    Finset.prod_ne_zero_iff.mpr fun p _ => gT_ne_zero _
  refine ⟨fun τ => v τ / ∏ p, gT (τ (.mag p)), fun τ => (mul_div_cancel₀ _ (hN τ _)).symm,
    fun τ y hy => ?_⟩
  set c0 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  set M : Finset (DQ R) := S.image DQ.mag with hM
  have hK : (∏ _q ∈ M, magicStateT 0) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => magicStateT_ne_zero 0
  have key : ∀ τ : DQ R → F2, v τ / (∏ p, gT (τ (.mag p))) =
      c0 ^ S.card * v (reset M τ) /
        ((∏ _q ∈ M, magicStateT 0) * ∏ p ∈ Sᶜ, gT (τ (.mag p))) := by
    intro τ
    have hp := facT_prod M (fun q hq => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact h p hp) τ
    have e1 : ∏ q ∈ M, magicStateT (τ q) = (∏ p ∈ S, gT (τ (.mag p))) * c0 ^ S.card := by
      rw [hM, Finset.prod_image fun a _ b _ e => mag_injective e, ← Finset.prod_const,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun p _ => DistillCircuit.magicStateT_apply _
    rw [e1] at hp
    rw [← Finset.prod_mul_prod_compl S, div_eq_div_iff (mul_ne_zero (hN τ S) (hN τ Sᶜ))
      (mul_ne_zero hK (hN τ Sᶜ))]
    linear_combination (∏ p ∈ Sᶜ, gT (τ (.mag p))) * hp
  have hreset : reset M (τ + magShift y) = reset M τ := by
    funext q
    cases q with
    | mag p =>
      by_cases hp : p ∈ S
      · simp [reset, hM, hp]
      · simp [reset, hM, hp, magShift, hy p hp, mag_injective.eq_iff]
    | _ => simp [reset, hM, magShift]
  have hcomp : ∏ p ∈ Sᶜ, gT ((τ + magShift y : DQ R → F2) (.mag p)) =
      ∏ p ∈ Sᶜ, gT (τ (.mag p)) :=
    Finset.prod_congr rfl fun p hp => by
      rw [Pi.add_apply]
      change gT (τ (.mag p) + y p) = _
      rw [hy p (Finset.mem_compl.mp hp), add_zero]
  change v (τ + magShift y) / _ = v τ / _
  rw [key, key τ, hreset, hcomp]

/-! ### The syndrome sums -/

omit [Fintype R] [DecidableEq R] in
/-- The basis state fed to the input amplitude for the magic-state shift `x` is the one for
`x'` shifted by `x - x'` on the magic register. -/
theorem tauOf_add (m : DL → Bool) (σ : DQ R → F2) (x x' : Q15 → F2) :
    tauOf m σ x = tauOf m σ x' + magShift (x - x') := by
  funext q
  cases q <;> simp [tauOf]

omit [Fintype R] [DecidableEq R] in
/-- **Every teleportation correction on its true record**: the phases of the corrections, of
the transversal `S†` and of the inputs `T^{⊗ 15} χ` on the codeword `c(w)` are the logical
phase `T(w_0)`, whatever the magic inputs carry beyond `T^{⊗ 15}`. -/
theorem summand_eq_all (r m : DL → Bool) (ψ χ : (DQ R → F2) → ℂ)
    (hψ : ∀ τ, ψ τ = (∏ p, gT (τ (.mag p))) * χ τ) (hr : ∀ p, r (.mz p) = m (.mz p))
    (σ : DQ R → F2) (hb : ∀ p, σ (.mag p) = bf (m (.mz p))) (w : Fin 5 → F2) :
    cph r (cw w) * ψ (tauOf m σ (cw w)) = gT (w 0) * χ (tauOf m σ (cw w)) := by
  rw [hψ, ← mul_assoc]
  refine congrArg (· * χ _) ?_
  rw [← prod_gS_cw w, cph, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  have hmag : tauOf m σ (cw w) (.mag p) = bf (m (.mz p)) + cw w p := by simp [tauOf, hb]
  rw [hmag, hr, corr_phase]

/-- A sign `(-1)^{a + j · y}` moves the syndrome of the Hadamard kernel by `j`. -/
theorem hadamard_mul_sign (s j y : Fin 4 → F2) (a : F2) :
    (∏ k, Qubit.hadamard (s k) (y k)) * (-1 : ℂ) ^ (a + j ⬝ᵥ y).val =
      (-1 : ℂ) ^ a.val * ∏ k, Qubit.hadamard ((s + j) k) (y k) := by
  rw [prod_hadamard, prod_hadamard, add_dotProduct, HierarchyTeleportation.neg_one_pow_val_add,
    HierarchyTeleportation.neg_one_pow_val_add]
  ring

/-- **The syndrome sum with two bad inputs**: for a function `g` of the codeword bits at `j₁`
and `j₂`, the part even in the bit at `j₂` gives the one-input sum with syndrome `s`, the odd
part the one-input sum with syndrome `s + j₂`. -/
theorem sum_syndrome_pair (s : Fin 4 → F2) (j₁ j₂ : Q15) (a : F2) (g : F2 → F2 → ℂ) :
    ∑ y : Fin 4 → F2, (∏ k, Qubit.hadamard (s k) (y k)) *
        g (a + j₁.val ⬝ᵥ y) (a + j₂.val ⬝ᵥ y) =
      (4 : ℂ)⁻¹ * ∑ t, ncnt s j₁ t * ((g (a + t) 0 + g (a + t) 1) / 2) +
        (-1 : ℂ) ^ a.val *
          ((4 : ℂ)⁻¹ * ∑ t, ncnt (s + j₂.val) j₁ t * ((g (a + t) 0 - g (a + t) 1) / 2)) := by
  have hg : ∀ u₁ u₂ : F2,
      g u₁ u₂ = (g u₁ 0 + g u₁ 1) / 2 + (-1 : ℂ) ^ u₂.val * ((g u₁ 0 - g u₁ 1) / 2) := by
    intro u₁ u₂
    rcases DistillCircuit.F2_cases u₂ with rfl | rfl
    · simp only [ZMod.val_zero, pow_zero]; ring
    · simp only [val_one2, pow_one]; ring
  have h1 := sum_syndrome s j₁ a fun u => (g u 0 + g u 1) / 2
  have h2 := sum_syndrome (s + j₂.val) j₁ a fun u => (g u 0 - g u 1) / 2
  rw [← h1, ← h2, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hg (a + j₁.val ⬝ᵥ y) (a + j₂.val ⬝ᵥ y)]
  linear_combination ((g (a + j₁.val ⬝ᵥ y) 0 - g (a + j₁.val ⬝ᵥ y) 1) / 2) *
    hadamard_mul_sign s j₂.val y a

/-- Two distinct words of `𝔽₂⁴` have a nonzero sum. -/
theorem add_ne_zero_of_ne_F2 {x y : Fin 4 → F2} (h : x ≠ y) : x + y ≠ 0 := by
  have hb : ∀ a b : F2, a + b = 0 → a = b := by decide
  exact fun h0 => h (funext fun k => hb _ _ (congrFun h0 k))

/-- The syndromes `j₂` and `j₁ + j₂` are neither `0` nor `j₁`: the signed counts of `j₁` vanish
there. -/
theorem ncnt_add_eq_zero (s : Fin 4 → F2) (j₁ j₂ : Q15) (hj : j₁ ≠ j₂)
    (hs : s = 0 ∨ s = j₁.val) (t : F2) : ncnt (s + j₂.val) j₁ t = 0 := by
  have hv : j₁.val ≠ j₂.val := fun e => hj (Subtype.ext e)
  have h1 : s + j₂.val ≠ 0 := by
    rcases hs with rfl | rfl
    · simpa using j₂.property
    · exact add_ne_zero_of_ne_F2 hv
  have h2 : s + j₂.val ≠ j₁.val := by
    rcases hs with rfl | rfl
    · simpa using hv.symm
    · simpa using j₂.property
  simp [ncnt, h1, h2]

/-- The one-input syndrome sum with the logical phase `T(a)` factored out. -/
theorem sum_syndrome_gT (m : DL → Bool) (j : Q15) (a : F2) (f : F2 → ℂ) :
    ∑ y : Fin 4 → F2, (∏ k, Qubit.hadamard (bf (m (.ms k))) (y k)) *
      (gT a * f (a + j.val ⬝ᵥ y)) =
        gT a * ((4 : ℂ)⁻¹ * ∑ t, ncnt (synR m) j t * f (a + t)) := by
  rw [← sum_syndrome (synR m) j a f, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [synR]
  ring

/-- **The output ratio of the gadget**: amplitudes of the form
`ζ(a) 2^{-5/2} T(a) ¼ ∑_t N(s, j, t) f(a + t)` on the output bit `a`, with the `Z`-correction
triggered on the right event, are in the ratio of `|T⟩`. -/
theorem zeta_ratio (r m : DL → Bool) (hs : synR r = 0 ↔ synR m = 0) (j : Q15) (f : F2 → ℂ) :
    zeta r 1 * c5 * (gT 1 * ((4 : ℂ)⁻¹ * ∑ t, ncnt (synR m) j t * f (1 + t))) *
        magicStateT 0 =
      zeta r 0 * c5 * (gT 0 * ((4 : ℂ)⁻¹ * ∑ t, ncnt (synR m) j t * f (0 + t))) *
        magicStateT 1 := by
  rw [DistillCircuit.magicStateT_apply, DistillCircuit.magicStateT_apply]
  have hz : zeta r 1 * ∑ t, ncnt (synR m) j t * f (1 + t) =
      zeta r 0 * ∑ t, ncnt (synR m) j t * f (0 + t) := by
    rw [sum_F2, sum_F2, one_add_one_F2, add_zero, zero_add, zero_add]
    by_cases h0 : synR m = 0
    · have hr0 : synR r = 0 := hs.2 h0
      simp only [zeta, hr0, ne_eq, not_true_eq_false, ↓reduceIte, ncnt, h0]
      ring
    · have hr0 : synR r ≠ 0 := fun h' => h0 (hs.1 h')
      simp only [zeta, hr0, ne_eq, not_false_eq_true, ↓reduceIte, ncnt, h0, sphF_eq, ex_zero,
        ex_one]
      by_cases hj : synR m = j.val
      · simp only [hj, ↓reduceIte, one_ne_zero]
        rw [← pow_add, ← pow_add, show 14 + 14 = 8 + 8 + 8 + 4 by rfl]
        simp only [pow_add, w8_pow_8]
        ring
      · simp only [hj, ↓reduceIte]
        ring
  linear_combination (c5 * (4 : ℂ)⁻¹ * gT 0 * gT 1 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * hz

/-! ### The two statements -/

/-- **The syndromes that one bad input can produce**: if all magic inputs of the gadget but `j`
are in `|T⟩` and the teleportation corrections are those of the branch `m`, then the branch has
amplitude `0` unless its syndrome is `0` or the label of `j`. -/
theorem gadget_synR_of_ne_zero (v : (DQ R → F2) → ℂ) (j : Q15)
    (h : ∀ p, p ≠ j → FacT v (.mag p)) (r m : DL → Bool) (hr : ∀ p, r (.mz p) = m (.mz p))
    (hk : kr 0 r m DistillCircuit.prog *ᵥ v ≠ 0) : synR m = 0 ∨ synR m = j.val := by
  by_contra hne
  rw [not_or] at hne
  by_cases hm : Valid m
  · obtain ⟨hψ, hχ⟩ := gadget_input v j h
    have hn : ∀ t, ncnt (synR m) j t = 0 := fun t => by simp [ncnt, hne.1, hne.2]
    refine hk (funext fun σ => ?_)
    rw [Pi.zero_apply, ← Function.update_eq_self (DQ.info 0) σ,
      gadget_apply 0 r m v (fun _ => noPauli_zero) hm]
    simp only [update_out_mag, update_out_code, update_out_syn, Function.update_self]
    split_ifs with hc
    · simp only [Ψ_update, summand_eq r m v j _ hψ hχ (fun p _ => hr p) σ hc.1, Fin.cons_zero,
        cw_cons, sum_syndrome_gT, hn, zero_mul, Finset.sum_const_zero, mul_zero]
    · rfl
  · exact hk (by rw [kr_eq_zero_of_not_valid r m hm, zero_mulVec])

/-- **The gadget with two bad inputs, on a branch of one of them**: if all magic inputs but
`j₁` and `j₂` are in `|T⟩`, the corrections are those of the branch `m`, and the syndrome of
`m` is `0` or the label of `j₁`, then the output qubit is in `|T⟩`. -/
theorem gadget_facT_two (v : (DQ R → F2) → ℂ) (j₁ j₂ : Q15)
    (h : ∀ p, p ≠ j₁ → p ≠ j₂ → FacT v (.mag p)) (r m : DL → Bool)
    (hr : ∀ p, r (.mz p) = m (.mz p)) (hs : synR r = synR m)
    (h0 : synR m = 0 ∨ synR m = j₁.val) :
    FacT (kr 0 r m DistillCircuit.prog *ᵥ v) (.info 0) := by
  by_cases hj : j₁ = j₂
  · subst hj
    exact gadget_facT v j₁ (fun p hp => h p hp hp) r m hr hs
  by_cases hm : Valid m
  swap
  · rw [kr_eq_zero_of_not_valid r m hm, zero_mulVec]
    exact facT_zero _
  obtain ⟨χ, hψ, hχ⟩ := exists_input_decomp v (Finset.univ.filter fun p => p ≠ j₁ ∧ p ≠ j₂)
    fun p hp => (Finset.mem_filter.mp hp).2.elim (h p)
  intro σ
  obtain ⟨g, hg⟩ : ∃ g : F2 → F2 → ℂ, ∀ x, χ (tauOf m σ x) = g (x j₁) (x j₂) := by
    refine ⟨fun u₁ u₂ => χ (tauOf m σ (Pi.single j₁ u₁ + Pi.single j₂ u₂)), fun x => ?_⟩
    rw [tauOf_add m σ x (Pi.single j₁ (x j₁) + Pi.single j₂ (x j₂))]
    refine hχ _ _ fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hp
    rcases hp with rfl | rfl
    · simp [hj]
    · simp [Ne.symm hj]
  rw [gadget_apply 0 r m v (fun _ => noPauli_zero) hm,
    gadget_apply 0 r m v (fun _ => noPauli_zero) hm]
  simp only [update_out_mag, update_out_code, update_out_syn, Function.update_self]
  by_cases hc : (∀ p, σ (.mag p) = bf (m (.mz p))) ∧ (∀ p, σ (.code p) = 0) ∧
      ∀ k, σ (.info k.succ) = bf (m (.ms k))
  · simp only [hc, implies_true, and_self, ↓reduceIte, Ψ_update,
      summand_eq_all r m v χ hψ hr σ hc.1, Fin.cons_zero, hg, cw_cons]
    have key : ∀ a : F2, ∑ y : Fin 4 → F2, (∏ k, Qubit.hadamard (bf (m (.ms k))) (y k)) *
        (gT a * g (a + j₁.val ⬝ᵥ y) (a + j₂.val ⬝ᵥ y)) =
          gT a * ((4 : ℂ)⁻¹ * ∑ t, ncnt (synR m) j₁ t * ((g (a + t) 0 + g (a + t) 1) / 2)) := by
      intro a
      have hp := sum_syndrome_pair (synR m) j₁ j₂ a g
      simp only [ncnt_add_eq_zero (synR m) j₁ j₂ hj h0, zero_mul, Finset.sum_const_zero,
        mul_zero, add_zero] at hp
      rw [← hp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [synR]
      ring
    rw [key 1, key 0]
    exact zeta_ratio r m (by rw [hs]) j₁ fun u => (g u 0 + g u 1) / 2
  · simp only [hc, ↓reduceIte, zero_mul]

end DistillTower
