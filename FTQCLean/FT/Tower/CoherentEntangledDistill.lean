/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentEntangledInput

/-!
# Distillation inside the coherent tower from raw magic states entangled with the bath

`QDistill.exists_distill_ff_le` (`FTQCLean.FT.Tower.CoherentDistillTower`) runs factories of `r`
rounds of 15-to-1 distillation and a Clifford + `T` consumer in the coherent feed-forward Steane
tower; its raw magic states carry coherent, correlated errors but form a **pure state in a product
with the bath**. A raw state produced by a noisy process (an over-rotation whose angle depends on
the environment, or a faulty injection encoder) is entangled with the environment, and under
non-Markovian noise that environment is the bath that drives the rest of the computation. Here
the raw register is any state `∑ₖ ψₖ ⊗ eₖ` of the leaves and the bath (`eₖ` orthonormal), and its
leaf errors are locally stochastic in the reduced state (`QEnt.LeafStochMix`). The good part of the
distillation, `QDistill.GoodIn`, is a subspace, so every component `ψₖ` splits into a good part
and a malignant part, and the amplitudes of the malignant parts add up in quadrature over `k`.

## Main statements

* `QEnt.comp_statDist_le_mix` (**distillation of bath-entangled raw states**, ideal Clifford
  part): on the reduced state `∑ₖ |ψₖ⟩⟨ψₖ|` the composite is within `√X + X / 2` of the consumer
  on perfect magic states, `X = |R| 105 ^ (2 ^ r - 1) p ^ (2 ^ r)`. Ingredients:
  `QEnt.sum_abs_adaptLaw_sub_le'` (continuity in an unnormalized input),
  `QEnt.comp_adaptLaw_goodIn'` (good inputs, unnormalized), `QEnt.sum_wgt_badSet_le_mix`.
* `QEnt.statDist_distill_ff_ent` (**Theorem 15.5 under coherent noise, magic states distilled in
  the tower from bath-entangled raw states**): the composite on `∑ₖ Enc_L ψₖ ⊗ eₖ` is within
  `2 ε (1 + ε) + √X + X / 2` of `A` on perfect magic states; `QEnt.statDist_distill_ff_ent_of_near`
  adds `η (2 + η) / 2` for any initial state within `η` of such a register.
* `QEnt.exists_distill_ff_ent` (**any accuracy**): for `q₀ < 1 / 10484640`, `105 p < 1` and every
  `δ > 0` there are `r` and `L₀` such that every level `L ≥ L₀` is within `δ`, uniformly over all
  bath-entangled raw registers, all orthonormal bath families and all admissible noises.
* `QEnt.exists_tInj_distill_ent` (**concrete instance**): the `T` gate by injection with raw
  register `(Enc (e^{-iφZ}|T⟩)^{⊗} ⊗ e₀ + Enc (e^{iφZ}|T⟩)^{⊗} ⊗ e₁) / √2` (the sign of the
  over-rotation of all raw states set by a bath qubit), `105 sin² φ < 1`, under over-rotations
  `exp(-i θ Z)` after every location, `|θ| < 1 / 10484640`, reproduces
  `((2 + √2) / 4, (2 - √2) / 4)` to any accuracy. `QEnt.orthonormal_qubitBath`: such bath vectors
  exist (a qubit bath).

## What remains (audit WP-v8-2)

The raw states still enter **encoded noiselessly** `L` times; what changes is that they may be
entangled with the bath. The non-fault-tolerant injection encoders at every level
(`MInj.jlevel`, done for Pauli noise in `FTQCLean.FT.Tower.MagicInjectTower`) are not modelled
under coherent noise: that needs Lemma 15.7 in operator form for fault paths whose level-`0` image
is a nonempty set of register first waits (see `FTQCLean.FT.Tower.CoherentEntangledInput`, which
also lists the four missing steps). The bound is in amplitude (`√X`), as in
`QDistill.comp_statDist_le_coh`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Sections 13.2, 13.4 and 13.5 (magic states, injection, Protocol 13.4, iterated distillation,
L12001), Section 15.8.3 (Theorem 15.5, Lemma 15.7), Section 15.1.1 (coherent over-rotations).
-/

open Matrix Finset

namespace QEnt

open CSSTower HTower STower QCoh CoherentTower MTower QRead ATower QIn QFF MagicTwirl
  GateTeleportation DistillTower QDistill

/-! ### The adaptive Born law of mixtures and unnormalized inputs -/

section Mix

variable {Out : Type} [DecidableEq Out] (A : FCircuit Out)

/-- **The adaptive Born law is linear in the input.** -/
theorem adaptLaw_sum {ι : Type*} (s : Finset ι) (ρ : ι → Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ)
    (x : Out) : A.adaptLaw (∑ k ∈ s, ρ k) x = ∑ k ∈ s, A.adaptLaw (ρ k) x := by
  unfold FCircuit.adaptLaw
  simp only [recDistI_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  split_ifs <;> simp

/-- The vector norm `√(∑ |v τ|²)`. -/
noncomputable def vn {n : Type} [Fintype n] (v : n → ℂ) : ℝ := Real.sqrt (∑ τ, ‖v τ‖ ^ 2)

theorem vn_sq {n : Type} [Fintype n] (v : n → ℂ) : vn v ^ 2 = ∑ τ, ‖v τ‖ ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => by positivity)

theorem vn_nonneg {n : Type} [Fintype n] (v : n → ℂ) : 0 ≤ vn v := Real.sqrt_nonneg _

/-- **Continuity of the adaptive Born law in an unnormalized pure input**: the `ℓ¹` distance of
the outcome weights of `ψ` and `φ` is at most `‖ψ - φ‖ (‖ψ‖ + ‖φ‖)`. -/
theorem sum_abs_adaptLaw_sub_le' [Fintype Out] (ψ φ : (A.C.Q → F2) → ℂ) :
    ∑ x, |A.adaptLaw (vecMulVec ψ (star ψ)) x - A.adaptLaw (vecMulVec φ (star φ)) x| ≤
      vn (ψ - φ) * (vn ψ + vn φ) := by
  set a : (A.C.L → Bool) → ℝ := fun m =>
    ‖(WithLp.toLp 2 (brK A m *ᵥ ψ) : EuclideanSpace ℂ (A.C.Q → F2))‖ with ha
  set b : (A.C.L → Bool) → ℝ := fun m =>
    ‖(WithLp.toLp 2 (brK A m *ᵥ φ) : EuclideanSpace ℂ (A.C.Q → F2))‖ with hb
  set d : (A.C.L → Bool) → ℝ := fun m =>
    ‖(WithLp.toLp 2 (brK A m *ᵥ (ψ - φ)) : EuclideanSpace ℂ (A.C.Q → F2))‖ with hd
  have ha2 : ∀ m, a m ^ 2 = ∑ τ, ‖(brK A m *ᵥ ψ) τ‖ ^ 2 := fun m => norm_toLp_sq _
  have hb2 : ∀ m, b m ^ 2 = ∑ τ, ‖(brK A m *ᵥ φ) τ‖ ^ 2 := fun m => norm_toLp_sq _
  have hd2 : ∀ m, d m ^ 2 = ∑ τ, ‖(brK A m *ᵥ (ψ - φ)) τ‖ ^ 2 := fun m => norm_toLp_sq _
  have hab : ∀ m, |a m ^ 2 - b m ^ 2| ≤ d m * a m + d m * b m := by
    intro m
    have h1 : d m = ‖(WithLp.toLp 2 (brK A m *ᵥ ψ) : EuclideanSpace ℂ (A.C.Q → F2)) -
        WithLp.toLp 2 (brK A m *ᵥ φ)‖ := by
      simp only [hd, mulVec_sub, WithLp.toLp_sub]
    have h2 := abs_norm_sub_norm_le (WithLp.toLp 2 (brK A m *ᵥ ψ) :
      EuclideanSpace ℂ (A.C.Q → F2)) (WithLp.toLp 2 (brK A m *ᵥ φ))
    rw [← h1] at h2
    have ha0 : 0 ≤ a m := norm_nonneg _
    have hb0 : 0 ≤ b m := norm_nonneg _
    have e : a m ^ 2 - b m ^ 2 = (a m - b m) * (a m + b m) := by ring
    rw [e, abs_mul, abs_of_nonneg (add_nonneg ha0 hb0)]
    have := mul_le_mul_of_nonneg_right h2 (add_nonneg ha0 hb0)
    linarith
  have hsa : ∑ m, a m ^ 2 = vn ψ ^ 2 := by simp only [ha2, vn_sq]; exact sum_brK A ψ
  have hsb : ∑ m, b m ^ 2 = vn φ ^ 2 := by simp only [hb2, vn_sq]; exact sum_brK A φ
  have hsd : ∑ m, d m ^ 2 = vn (ψ - φ) ^ 2 := by simp only [hd2, vn_sq]; exact sum_brK A _
  calc ∑ x, |A.adaptLaw (vecMulVec ψ (star ψ)) x - A.adaptLaw (vecMulVec φ (star φ)) x|
      ≤ ∑ x, ∑ m, (if A.C.readout (qrec A.C.basis 0 A.C.prog m) = x then
          |a m ^ 2 - b m ^ 2| else 0) := by
        refine sum_le_sum fun x _ => ?_
        rw [adaptLaw_brK, adaptLaw_brK, ← sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_)
        split_ifs
        · rw [ha2, hb2]
        · simp
    _ = ∑ m, |a m ^ 2 - b m ^ 2| := by
        rw [sum_comm]
        simp only [sum_ite_eq, mem_univ, ite_true]
    _ ≤ ∑ m, (d m * a m + d m * b m) := sum_le_sum fun m _ => hab m
    _ = ∑ m, d m * a m + ∑ m, d m * b m := sum_add_distrib
    _ ≤ Real.sqrt (∑ m, d m ^ 2) * Real.sqrt (∑ m, a m ^ 2) +
          Real.sqrt (∑ m, d m ^ 2) * Real.sqrt (∑ m, b m ^ 2) :=
        add_le_add (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)
    _ = vn (ψ - φ) * (vn ψ + vn φ) := by
        rw [hsa, hsb, hsd, Real.sqrt_sq (vn_nonneg _), Real.sqrt_sq (vn_nonneg _),
          Real.sqrt_sq (vn_nonneg _)]
        ring

/-- The adaptive Born law of a pure input scales with its squared norm. -/
theorem adaptLaw_smul_pure (c : ℂ) (ψ : (A.C.Q → F2) → ℂ) (x : Out) :
    A.adaptLaw (vecMulVec (c • ψ) (star (c • ψ))) x =
      ‖c‖ ^ 2 * A.adaptLaw (vecMulVec ψ (star ψ)) x := by
  rw [adaptLaw_brK, adaptLaw_brK, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  split_ifs
  · rw [mul_sum]
    refine sum_congr rfl fun τ _ => ?_
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  · simp

end Mix

/-! ### Distillation of bath-entangled raw states -/

section Distill

variable {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
  (A : FCircuit Out) (M : MInj.MagicIn A Rm) (F : Fac)

/-- **Bath-entangled coherent leaf errors of infidelity at most `p`, locally stochastic**: for the
raw register `∑ₖ ψₖ ⊗ eₖ` entangled with the bath (`eₖ` orthonormal bath vectors), measuring
every leaf in the basis `|T⟩, Z|T⟩` finds the leaves of every set `S` all out of `|T⟩` with
probability at most `p ^ |S|`. The probability of a pattern `β` is `∑ₖ wgt ψₖ β`, the weights of
the reduced state `∑ₖ |ψₖ⟩⟨ψₖ|`. For `n = 1` this is `QDistill.LeafStoch`. -/
def LeafStochMix {Q Y : Type} [Fintype Q] [DecidableEq Q] [Fintype Y] [DecidableEq Y]
    (ℓ : Y → Q) {n : ℕ} (ψ : Fin n → (Q → F2) → ℂ) (p : ℝ) : Prop :=
  ∀ S : Finset Y, ∑ β with ∀ y ∈ S, β y = true, ∑ k, wgt ℓ (ψ k) β ≤ p ^ S.card

omit [Fintype Out] [DecidableEq Out] in
/-- **The weight of the malignant components of a bath-entangled raw register** is at most
`|R| 105 ^ (2 ^ r - 1) p ^ (2 ^ r)`. -/
theorem sum_wgt_badSet_le_mix {n : ℕ} {ψ : Fin n → (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ} {p : ℝ}
    (hp : 0 ≤ p) (hL : LeafStochMix (leafQ A M F) ψ p) :
    ∑ β ∈ badSet F, ∑ k, wgt (leafQ A M F) (ψ k) β ≤
      Fintype.card Rm * (105 ^ (2 ^ F.dep - 1) * p ^ (2 ^ F.dep)) := by
  refine (sum_biUnion_le_of_nonneg (fun β => sum_nonneg fun k _ => wgt_nonneg (ψ k) β) _
    _).trans ?_
  have h1 : ∀ rS ∈ (Finset.univ : Finset Rm) ×ˢ F.mal,
      ∑ β ∈ Finset.univ.filter (fun β : Rm × F.Lv → Bool => ∀ x ∈ rS.2, β (rS.1, x) = true),
        ∑ k, wgt (leafQ A M F) (ψ k) β ≤ p ^ (2 ^ F.dep) := by
    rintro ⟨r, S⟩ hrS
    have hS : S ∈ F.mal := (Finset.mem_product.mp hrS).2
    have e : Finset.univ.filter (fun β : Rm × F.Lv → Bool => ∀ x ∈ S, β (r, x) = true) =
        Finset.univ.filter (fun β : Rm × F.Lv → Bool =>
          ∀ y ∈ S.map ⟨fun x => (r, x), fun _ _ h => (Prod.mk.inj h).2⟩, β y = true) := by
      refine Finset.filter_congr fun β _ => ?_
      simp only [Finset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      rfl
    have h := hL (S.map ⟨fun x => (r, x), fun _ _ h => (Prod.mk.inj h).2⟩)
    rw [Finset.card_map, F.card_S S hS] at h
    change ∑ β ∈ Finset.univ.filter (fun β : Rm × F.Lv → Bool => ∀ x ∈ S, β (r, x) = true),
      ∑ k, wgt (leafQ A M F) (ψ k) β ≤ _
    rw [e]
    exact h
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, Finset.card_product, Finset.card_univ, nsmul_eq_mul]
  push_cast
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity))
    (Nat.cast_nonneg _)
  exact_mod_cast F.card_mal

omit [Fintype Out] in
/-- **The good inputs give the consumer's law on perfect magic states, scaled by their squared
norm** (`QDistill.comp_adaptLaw_goodIn` without normalization). -/
theorem comp_adaptLaw_goodIn' [Finite Out] (g : (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ) (hg : GoodIn A M F g)
    (x : Out) :
    (comp A M F).adaptLaw (vecMulVec g (star g)) x =
      vn g ^ 2 * A.adaptLaw (MInj.embed M.ι sigmaT) x := by
  by_cases h0 : vn g = 0
  · have hg0 : g = (0 : ℂ) • g := by
      funext τ
      have hs : ∑ τ, ‖g τ‖ ^ 2 = 0 := by rw [← vn_sq, h0]; ring
      have := (sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp hs τ (mem_univ _)
      simp only [Pi.smul_apply, zero_smul]
      exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
    conv_lhs => rw [hg0]
    rw [adaptLaw_smul_pure, h0]
    simp
  · have hpos : 0 < vn g := lt_of_le_of_ne (vn_nonneg g) (Ne.symm h0)
    set u : (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ := (((vn g)⁻¹ : ℝ) : ℂ) • g with hu
    have hun : ∑ τ, ‖u τ‖ ^ 2 = 1 := by
      simp only [hu, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← mul_sum, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, ← vn_sq]
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 h0)]
    have hgu : g = ((vn g : ℝ) : ℂ) • u := by
      rw [hu, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h0, Complex.ofReal_one, one_smul]
    conv_lhs => rw [hgu]
    rw [adaptLaw_smul_pure, comp_adaptLaw_goodIn A M F u hun (hg.smul _), Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hpos]

/-- **One component of the reduced state**: the composite on `ψ` is within
`2 ‖b‖ ‖ψ‖ + ‖b‖²` (in `ℓ¹`) of `‖ψ‖²` times the consumer on perfect magic states, `b` the
malignant part of `ψ`. -/
theorem sum_abs_comp_sub_le (ψ : (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ)
    (hz : ∀ q, (∀ r, M.ι r ≠ q) → ZeroAt ψ (.inl q)) :
    ∑ x, |(comp A M F).adaptLaw (vecMulVec ψ (star ψ)) x -
        vn ψ ^ 2 * A.adaptLaw (MInj.embed M.ι sigmaT) x| ≤
      2 * vn (∑ β ∈ badSet F, piB (leafQ A M F) ψ β) * vn ψ +
        vn (∑ β ∈ badSet F, piB (leafQ A M F) ψ β) ^ 2 := by
  classical
  set ℓ := leafQ A M F with hℓdef
  have hℓ : Function.Injective ℓ := leafQ_injective A M F
  set g := ∑ β ∈ Finset.univ \ badSet F, piB ℓ ψ β with hg
  set b := ∑ β ∈ badSet F, piB ℓ ψ β with hb
  have hψgb : ψ = g + b := by
    rw [hg, hb, Finset.sum_sdiff (Finset.subset_univ _), sum_piB hℓ]
  have hgood : GoodIn A M F g := GoodIn.sum _ fun β hβ =>
    goodIn_piB A M F hz (Finset.mem_sdiff.mp hβ).2
  have hgb : vn g ^ 2 + vn b ^ 2 = vn ψ ^ 2 := by
    rw [vn_sq, vn_sq, vn_sq, hg, hb, sum_norm_sq_sum_piB hℓ, sum_norm_sq_sum_piB hℓ,
      Finset.sum_sdiff (Finset.subset_univ _), ← sum_norm_sq_eq_sum_wgt hℓ]
  have hgψ : vn g ≤ vn ψ := by
    nlinarith [vn_nonneg g, vn_nonneg ψ, vn_nonneg b]
  have hPA : ∑ x, A.adaptLaw (MInj.embed M.ι sigmaT) x = 1 :=
    sum_adaptLaw A (MInj.isDensity_embed M.inj isDensity_sigmaT)
  have hPA0 : ∀ x, 0 ≤ A.adaptLaw (MInj.embed M.ι sigmaT) x :=
    (isProbDist_adaptLaw A (MInj.isDensity_embed M.inj isDensity_sigmaT)).nonneg
  have h1 := sum_abs_adaptLaw_sub_le' (comp A M F) ψ g
  have e1 : ψ - g = b := by rw [hψgb]; abel
  rw [e1] at h1
  have h2 : ∑ x, |vn g ^ 2 * A.adaptLaw (MInj.embed M.ι sigmaT) x -
      vn ψ ^ 2 * A.adaptLaw (MInj.embed M.ι sigmaT) x| = vn b ^ 2 := by
    have e : ∀ x, |vn g ^ 2 * A.adaptLaw (MInj.embed M.ι sigmaT) x -
        vn ψ ^ 2 * A.adaptLaw (MInj.embed M.ι sigmaT) x| =
        vn b ^ 2 * A.adaptLaw (MInj.embed M.ι sigmaT) x := fun x => by
      rw [← sub_mul, abs_mul, abs_of_nonneg (hPA0 x), ← hgb]
      rw [show vn g ^ 2 - (vn g ^ 2 + vn b ^ 2) = -(vn b ^ 2) by ring, abs_neg,
        abs_of_nonneg (sq_nonneg _)]
    rw [sum_congr rfl fun x _ => e x, ← mul_sum, hPA, mul_one]
  calc ∑ x, |(comp A M F).adaptLaw (vecMulVec ψ (star ψ)) x -
        vn ψ ^ 2 * A.adaptLaw (MInj.embed M.ι sigmaT) x|
      ≤ ∑ x, (|(comp A M F).adaptLaw (vecMulVec ψ (star ψ)) x -
          (comp A M F).adaptLaw (vecMulVec g (star g)) x| +
          |vn g ^ 2 * A.adaptLaw (MInj.embed M.ι sigmaT) x -
            vn ψ ^ 2 * A.adaptLaw (MInj.embed M.ι sigmaT) x|) := by
        refine sum_le_sum fun x _ => ?_
        rw [← comp_adaptLaw_goodIn' A M F g hgood x]
        exact abs_sub_le _ _ _
    _ ≤ vn b * (vn ψ + vn g) + vn b ^ 2 := by
        rw [sum_add_distrib, h2]
        linarith
    _ ≤ 2 * vn b * vn ψ + vn b ^ 2 := by
        nlinarith [vn_nonneg b]

/-- **Distillation of bath-entangled raw magic states with coherent, correlated errors**: let
the raw register of the factories be `∑ₖ ψₖ ⊗ eₖ`, entangled with the bath through orthonormal
bath vectors `eₖ`, with `|0⟩` on the qubits of the consumer that are not magic and
bath-entangled locally stochastic leaf errors of infidelity `p`. Then the composite on the
reduced state `∑ₖ |ψₖ⟩⟨ψₖ|` is within statistical distance `√X + X / 2` of the consumer on
perfect magic states, `X = |R| 105 ^ (2 ^ r - 1) p ^ (2 ^ r)`. -/
theorem comp_statDist_le_mix {n : ℕ} (ψ : Fin n → (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ)
    (hn : ∑ k, ∑ τ, ‖ψ k τ‖ ^ 2 = 1)
    (hz : ∀ k q, (∀ r, M.ι r ≠ q) → ZeroAt (ψ k) (.inl q)) {p : ℝ} (hp : 0 ≤ p)
    (hL : LeafStochMix (leafQ A M F) ψ p) :
    totalVariationDistance ((comp A M F).adaptLaw (∑ k, vecMulVec (ψ k) (star (ψ k))))
        (A.adaptLaw (MInj.embed M.ι sigmaT)) ≤
      Real.sqrt (Fintype.card Rm * (105 ^ (2 ^ F.dep - 1) * p ^ (2 ^ F.dep))) +
        Fintype.card Rm * (105 ^ (2 ^ F.dep - 1) * p ^ (2 ^ F.dep)) / 2 := by
  classical
  set X := (Fintype.card Rm : ℝ) * (105 ^ (2 ^ F.dep - 1) * p ^ (2 ^ F.dep)) with hX
  set bk : Fin n → ℝ := fun k => vn (∑ β ∈ badSet F, piB (leafQ A M F) (ψ k) β) with hbk
  have hbk2 : ∀ k, bk k ^ 2 = ∑ β ∈ badSet F, wgt (leafQ A M F) (ψ k) β := fun k => by
    rw [hbk, vn_sq, sum_norm_sq_sum_piB (leafQ_injective A M F)]
  have hB : ∑ k, bk k ^ 2 ≤ X := by
    simp only [hbk2]
    rw [sum_comm]
    exact sum_wgt_badSet_le_mix A M F hp hL
  have hw : ∑ k, vn (ψ k) ^ 2 = 1 := by simp only [vn_sq]; exact hn
  have hPA : ∀ x, A.adaptLaw (MInj.embed M.ι sigmaT) x =
      ∑ k, vn (ψ k) ^ 2 * A.adaptLaw (MInj.embed M.ι sigmaT) x := fun x => by
    rw [← sum_mul, hw, one_mul]
  have hsum : ∑ x, |(comp A M F).adaptLaw (∑ k, vecMulVec (ψ k) (star (ψ k))) x -
      A.adaptLaw (MInj.embed M.ι sigmaT) x| ≤ 2 * Real.sqrt X + X := by
    calc ∑ x, |(comp A M F).adaptLaw (∑ k, vecMulVec (ψ k) (star (ψ k))) x -
          A.adaptLaw (MInj.embed M.ι sigmaT) x|
        ≤ ∑ x, ∑ k, |(comp A M F).adaptLaw (vecMulVec (ψ k) (star (ψ k))) x -
            vn (ψ k) ^ 2 * A.adaptLaw (MInj.embed M.ι sigmaT) x| := by
          refine sum_le_sum fun x _ => ?_
          conv_lhs => rw [adaptLaw_sum, hPA x, ← sum_sub_distrib]
          exact abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, (2 * bk k * vn (ψ k) + bk k ^ 2) := by
          rw [sum_comm]
          exact sum_le_sum fun k _ => sum_abs_comp_sub_le A M F (ψ k) (hz k)
      _ = 2 * ∑ k, bk k * vn (ψ k) + ∑ k, bk k ^ 2 := by
          rw [sum_add_distrib, mul_sum]
          congr 1
          exact sum_congr rfl fun k _ => by ring
      _ ≤ 2 * (Real.sqrt (∑ k, bk k ^ 2) * Real.sqrt (∑ k, vn (ψ k) ^ 2)) + X := by
          gcongr
          exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ 2 * Real.sqrt X + X := by
          rw [hw, Real.sqrt_one, mul_one]
          gcongr
  simp only [totalVariationDistance_eq_half_mul]
  linarith

end Distill

/-! ### Theorem 15.5 with distillation from bath-entangled raw states -/

section Tower

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
variable {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
  (A : FCircuit Out) (M : MInj.MagicIn A Rm) (F : Fac)

/-- **Theorem 15.5 under coherent noise with magic states distilled inside the tower from
bath-entangled raw states**: the composite of `r`-round factories and the consumer `A` runs on
the level `L` of the coherent feed-forward Steane tower (isometric causal coherent noise of
amplitude `q₀` below the threshold, outcome-independent ideal bath dynamics), started in
`∑ₖ Enc_L ψₖ ⊗ eₖ`: a raw register entangled with the bath through orthonormal bath vectors
`eₖ`, with bath-entangled locally stochastic leaf errors of infidelity `p`. Its outcome
distribution is within `2 ε (1 + ε) + √X + X / 2` of that of `A` on perfect magic states,
`ε = (1 + p_L) ^ T - 1`, `X = |R| 105 ^ (2 ^ r - 1) p ^ (2 ^ r)`. -/
theorem statDist_distill_ff_ent {n : ℕ} (ψ : Fin n → (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ)
    (hn : ∑ k, ∑ τ, ‖ψ k τ‖ ^ 2 = 1)
    (hz : ∀ k q, (∀ r, M.ι r ≠ q) → ZeroAt (ψ k) (.inl q)) {p : ℝ} (hp : 0 ≤ p)
    (hL : LeafStochMix (leafQ A M F) ψ p) {e : Fin n → H} (he : Orthonormal ℂ e) (L : ℕ)
    {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hsmall : (1 + 4 * q₀) ^ 810 ≤ 2)
    (hth : q₀ ≤ thresholdRate cohS 1)
    (N : FFNoise (ilevel (comp A M F) (∑ k, vecMulVec (ψ k) (star (ψ k))) L) H q₀)
    (hN : ∀ κ, (N.N κ).IsIsometric) (hB : ∀ κ, (N.N κ).BathIndep) :
    totalVariationDistance (outDistQ (fun x => (comp A M F).C.readout
        ((ilevel (comp A M F) (∑ k, vecMulVec (ψ k) (star (ψ k))) L).dec
          (regRec (ilevel (comp A M F) (∑ k, vecMulVec (ψ k) (star (ψ k))) L).B.prog x.1)))
        (N.evolution (∑ k, vec 0
          (encN (comp A M F) (∑ k, vecMulVec (ψ k) (star (ψ k))) L (ψ k)) (e k))))
      (A.adaptLaw (MInj.embed M.ι sigmaT)) ≤
      2 * ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card (comp A M F).C.L - 1) *
        (1 + ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card (comp A M F).C.L -
          1)) +
        (Real.sqrt (Fintype.card Rm * (105 ^ (2 ^ F.dep - 1) * p ^ (2 ^ F.dep))) +
          Fintype.card Rm * (105 ^ (2 ^ F.dep - 1) * p ^ (2 ^ F.dep)) / 2) :=
  (totalVariationDistance_triangle _ _ _).trans (add_le_add
    (statDist_ff_ent_aux (comp A M F) ψ hn he rfl L hq₀ hsmall hth N hN hB)
    (comp_statDist_le_mix A M F ψ hn hz hp hL))

/-- **The same from any initial state near a bath-entangled encoded raw register**: if computer
and bath start within `η` of `∑ₖ Enc_L ψₖ ⊗ eₖ`, the outcome distribution of the composite is
within `2 ε (1 + ε) + η (2 + η) / 2 + √X + X / 2` of that of `A` on perfect magic states. -/
theorem statDist_distill_ff_ent_of_near {n : ℕ} (ψ : Fin n → (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ)
    (hn : ∑ k, ∑ τ, ‖ψ k τ‖ ^ 2 = 1)
    (hz : ∀ k q, (∀ r, M.ι r ≠ q) → ZeroAt (ψ k) (.inl q)) {p : ℝ} (hp : 0 ≤ p)
    (hL : LeafStochMix (leafQ A M F) ψ p) {e : Fin n → H} (he : Orthonormal ℂ e) (L : ℕ)
    {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hsmall : (1 + 4 * q₀) ^ 810 ≤ 2)
    (hth : q₀ ≤ thresholdRate cohS 1)
    (N : FFNoise (ilevel (comp A M F) (∑ k, vecMulVec (ψ k) (star (ψ k))) L) H q₀)
    (hN : ∀ κ, (N.N κ).IsIsometric) (hB : ∀ κ, (N.N κ).BathIndep) {η : ℝ}
    (Ψ₀ : StateSp (Cfg (ilevel (comp A M F) (∑ k, vecMulVec (ψ k) (star (ψ k))) L).B.L
      (ilevel (comp A M F) (∑ k, vecMulVec (ψ k) (star (ψ k))) L).B.Q) H)
    (hΨ₀ : ‖Ψ₀ - ∑ k, vec 0
      (encN (comp A M F) (∑ k, vecMulVec (ψ k) (star (ψ k))) L (ψ k)) (e k)‖ ≤ η) :
    totalVariationDistance (outDistQ (fun x => (comp A M F).C.readout
        ((ilevel (comp A M F) (∑ k, vecMulVec (ψ k) (star (ψ k))) L).dec
          (regRec (ilevel (comp A M F) (∑ k, vecMulVec (ψ k) (star (ψ k))) L).B.prog x.1)))
        (N.evolution Ψ₀))
      (A.adaptLaw (MInj.embed M.ι sigmaT)) ≤
      2 * ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card (comp A M F).C.L - 1) *
        (1 + ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card (comp A M F).C.L -
          1)) + η * (2 + η) / 2 +
        (Real.sqrt (Fintype.card Rm * (105 ^ (2 ^ F.dep - 1) * p ^ (2 ^ F.dep))) +
          Fintype.card Rm * (105 ^ (2 ^ F.dep - 1) * p ^ (2 ^ F.dep)) / 2) :=
  (totalVariationDistance_triangle _ _ _).trans (add_le_add
    (statDist_ff_ent_of_near (comp A M F) ψ hn he rfl L hq₀ hsmall hth N hN hB Ψ₀ hΨ₀)
    (comp_statDist_le_mix A M F ψ hn hz hp hL))

omit [Nontrivial H] [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm] in
/-- The tower part of the bound is below any `δ > 0` from some level on. -/
theorem exists_level_eps_le (T : ℕ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hlt : q₀ < 1 / 10484640) {δ : ℝ}
    (hδ : 0 < δ) : ∃ L₀, ∀ L ≥ L₀,
      2 * ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ T - 1) *
        (1 + ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ T - 1)) ≤ δ := by
  have hth : q₀ < thresholdRate cohS 1 := by rw [thresholdRate_cohS]; exact hlt
  set η := min 1 (δ / 4) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  obtain ⟨L₀, hL₀⟩ := NonMarkovianLevel.exists_level_tower_lt cohS_pos one_ne_zero hq₀ hth T hη0
  refine ⟨L₀, fun L hL => ?_⟩
  set e := (1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ T - 1
  have he : e < η := hL₀ L hL
  have he0 : 0 ≤ e := by
    have := NonMarkovianLevel.towerRate_nonneg (t := 1) cohS_pos hq₀ L
    have : (1 : ℝ) ≤ (1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ T :=
      one_le_pow₀ (by linarith)
    simp only [e]
    linarith
  have h1 : η ≤ 1 := min_le_left _ _
  have h2 : η ≤ δ / 4 := min_le_right _ _
  nlinarith

omit [Nontrivial H] [Fintype Out] [DecidableEq Out] [DecidableEq Rm] in
/-- The distillation part of the bound is below `δ / 2` after enough rounds. -/
theorem distill_mix_le {p : ℝ} (hp0 : 0 ≤ p) {r : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hr : (Fintype.card Rm : ℝ) * (105 * p) ^ (2 ^ r) < (δ / 4) ^ 2) :
    Real.sqrt (Fintype.card Rm * (105 ^ (2 ^ r - 1) * p ^ (2 ^ r))) +
      Fintype.card Rm * (105 ^ (2 ^ r - 1) * p ^ (2 ^ r)) / 2 ≤ δ / 2 := by
  set X := (Fintype.card Rm : ℝ) * (105 ^ (2 ^ r - 1) * p ^ (2 ^ r))
  have hX0 : 0 ≤ X := by positivity
  have hle : X ≤ (δ / 4) ^ 2 := by
    refine le_trans ?_ hr.le
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [mul_pow (105 : ℝ) p]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
      (by positivity)
  have h1 : Real.sqrt X ≤ δ / 4 := by
    have h := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_sq (by positivity)] at h
  nlinarith

/-- **Theorem 15.5 under coherent noise for Clifford + `T` circuits, magic states distilled from
bath-entangled raw states, any accuracy**: for every coherent amplitude `q₀ < 1 / 10484640`, raw
infidelity `p < 1 / 105` and `δ > 0`, there are a number of rounds `r` and a level `L₀` such that
at every level `L ≥ L₀`, for every raw register `∑ₖ ψₖ ⊗ eₖ` entangled with the bath
(orthonormal `eₖ`) with bath-entangled locally stochastic leaf errors of infidelity `p`, encoded,
and every isometric causal coherent noise with feed-forward of amplitude `q₀` with
outcome-independent ideal bath dynamics, the outcome distribution of the composite is within
statistical distance `δ` of that of `A` on perfect magic states. -/
theorem exists_distill_ff_ent {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hlt : q₀ < 1 / 10484640) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : 105 * p < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r L₀, ∀ L ≥ L₀, ∀ (n : ℕ) (ψ : Fin n → (A.C.Q ⊕ (Rm × (Fac.depth r).Q) → F2) → ℂ),
      ∑ k, ∑ τ, ‖ψ k τ‖ ^ 2 = 1 → (∀ k q, (∀ r', M.ι r' ≠ q) → ZeroAt (ψ k) (.inl q)) →
      LeafStochMix (leafQ A M (Fac.depth r)) ψ p → ∀ e : Fin n → H, Orthonormal ℂ e →
      ∀ N : FFNoise (ilevel (comp A M (Fac.depth r)) (∑ k, vecMulVec (ψ k) (star (ψ k))) L) H q₀,
        (∀ κ, (N.N κ).IsIsometric) → (∀ κ, (N.N κ).BathIndep) →
        totalVariationDistance (outDistQ (fun x => (comp A M (Fac.depth r)).C.readout
            ((ilevel (comp A M (Fac.depth r)) (∑ k, vecMulVec (ψ k) (star (ψ k))) L).dec
              (regRec (ilevel (comp A M (Fac.depth r))
                (∑ k, vecMulVec (ψ k) (star (ψ k))) L).B.prog x.1)))
            (N.evolution (∑ k, vec 0 (encN (comp A M (Fac.depth r))
              (∑ k, vecMulVec (ψ k) (star (ψ k))) L (ψ k)) (e k))))
          (A.adaptLaw (MInj.embed M.ι sigmaT)) ≤ δ := by
  set δ' := min δ 1 with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ one_pos
  obtain ⟨r, hr⟩ := exists_mul_pow_two_pow_lt (Nat.cast_nonneg (Fintype.card Rm) : (0 : ℝ) ≤ _)
    (by positivity : (0 : ℝ) ≤ 105 * p) hp (by positivity : (0 : ℝ) < (δ' / 4) ^ 2)
  obtain ⟨L₀, hL₀⟩ := exists_level_eps_le (Fintype.card (comp A M (Fac.depth r)).C.L) hq₀ hlt
    (half_pos hδ)
  refine ⟨r, L₀, fun L hL n ψ hn hz hLs e he N hN hB => ?_⟩
  have hth : q₀ < thresholdRate cohS 1 := by rw [thresholdRate_cohS]; exact hlt
  have h1 := statDist_distill_ff_ent A M (Fac.depth r) ψ hn hz hp0 hLs he L hq₀
    (small_cohS hq₀ hlt.le) hth.le N hN hB
  rw [Fac.dep_depth] at h1
  have h2 := distill_mix_le (Rm := Rm) hp0 hδ'0 (min_le_right _ _) hr
  have h3 := hL₀ L hL
  have h4 : δ' ≤ δ := min_le_left _ _
  linarith

end Tower

/-! ### The `T` gate with bath-entangled raw states -/

section TInj

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]

theorem coef_smul {Q Y : Type} [Fintype Y] [DecidableEq Y]
    (ℓ : Y → Q) (c : ℂ) (v : (Q → F2) → ℂ) (β : Y → Bool) (τ : Q → F2) :
    QDistill.coef ℓ (c • v) β τ = c * QDistill.coef ℓ v β τ := by
  unfold QDistill.coef
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  ring

theorem wgt_smul {Q Y : Type} [Fintype Q] [DecidableEq Q] [Fintype Y] [DecidableEq Y]
    (ℓ : Y → Q) (c : ℂ) (v : (Q → F2) → ℂ) (β : Y → Bool) :
    wgt ℓ (c • v) β = ‖c‖ ^ 2 * wgt ℓ v β := by
  unfold wgt
  rw [mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [coef_smul, norm_mul, mul_pow]

/-- **A raw register entangled with the bath**: every leaf of an `r`-round factory of the `T`
injection is over-rotated by `+φ` or by `-φ` according to a bath qubit,
`(Enc (e^{-iφZ}|T⟩)^{⊗} ⊗ e₀ + Enc (e^{iφZ}|T⟩)^{⊗} ⊗ e₁) / √2`; the two components. -/
noncomputable def tEnt (r : ℕ) (φ : ℝ) :
    Fin 2 → ((MInj.withWaits MTower.tInj tMag).C.Q ⊕ (Unit × (Fac.depth r).Q) → F2) → ℂ :=
  ![(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • tRaw r φ, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • tRaw r (-φ)]

theorem norm_sq_inv_sqrt_two : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem sum_norm_tEnt (r : ℕ) (φ : ℝ) : ∑ k, ∑ τ, ‖tEnt r φ k τ‖ ^ 2 = 1 := by
  rw [Fin.sum_univ_two]
  simp only [tEnt, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
    smul_eq_mul, norm_mul, mul_pow, ← mul_sum, sum_norm_tRaw, norm_sq_inv_sqrt_two]
  norm_num

theorem leafStochMix_tEnt (r : ℕ) (φ : ℝ) :
    LeafStochMix (leafQ (MInj.withWaits MTower.tInj tMag) tMagicD (Fac.depth r)) (tEnt r φ)
      (Real.sin φ ^ 2) := by
  have hs : ∀ φ' : ℝ, LeafStoch (leafQ (MInj.withWaits MTower.tInj tMag) tMagicD (Fac.depth r))
      (tRaw r φ') (Real.sin φ' ^ 2) := fun φ' =>
    leafStoch_prod (leafQ_injective _ _ _) (fun _ => sum_norm_aRot φ')
      fun _ => (infid_aRot φ').le
  intro S
  have h1 := hs φ S
  have h2 := hs (-φ) S
  rw [Real.sin_neg, neg_sq] at h2
  simp only [Fin.sum_univ_two, tEnt, Matrix.cons_val_zero, Matrix.cons_val_one, wgt_smul,
    norm_sq_inv_sqrt_two, sum_add_distrib, ← mul_sum]
  linarith

/-- **The `T` gate under coherent noise, its magic state distilled from raw states entangled with
the bath** (concrete instance): the `T` injection `MTower.tInj` fed by an `r`-round factory whose
raw register is `(Enc (e^{-iφZ}|T⟩)^{⊗} ⊗ e₀ + Enc (e^{iφZ}|T⟩)^{⊗} ⊗ e₁) / √2` (the sign of the
over-rotation of all `15 ^ r` raw states set by a bath qubit, `e₀ ⊥ e₁`), with `105 sin² φ < 1`,
run on the level `L` of the coherent feed-forward Steane tower with every physical location
followed by the over-rotation `exp(-i θ Z)`, `|θ| < 1 / 10484640`. For every `δ > 0` there are `r`
and `L₀` such that at every level `L ≥ L₀` the outcome distribution is within `δ` of
`((2 + √2) / 4, (2 - √2) / 4)`. -/
theorem exists_tInj_distill_ent {θ : ℝ} (hθ : |θ| < 1 / 10484640) {φ : ℝ}
    (hφ : 105 * Real.sin φ ^ 2 < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r L₀, ∀ L ≥ L₀, ∀ e : Fin 2 → H, Orthonormal ℂ e →
      totalVariationDistance (outDistQ (fun x => (comp (MInj.withWaits MTower.tInj tMag) tMagicD
          (Fac.depth r)).C.readout
          ((ilevel (comp (MInj.withWaits MTower.tInj tMag) tMagicD (Fac.depth r))
            (∑ k, vecMulVec (tEnt r φ k) (star (tEnt r φ k))) L).dec
            (regRec (ilevel (comp (MInj.withWaits MTower.tInj tMag) tMagicD (Fac.depth r))
              (∑ k, vecMulVec (tEnt r φ k) (star (tEnt r φ k))) L).B.prog x.1)))
          ((rotFF (ilevel (comp (MInj.withWaits MTower.tInj tMag) tMagicD (Fac.depth r))
              (∑ k, vecMulVec (tEnt r φ k) (star (tEnt r φ k))) L)
            (igood_level (isDensity_mix
              (comp (MInj.withWaits MTower.tInj tMag) tMagicD (Fac.depth r))
              (tEnt r φ) (sum_norm_tEnt r φ)) L) H θ).evolution
            (∑ k, vec 0 (encN (comp (MInj.withWaits MTower.tInj tMag) tMagicD (Fac.depth r))
              (∑ k, vecMulVec (tEnt r φ k) (star (tEnt r φ k))) L (tEnt r φ k)) (e k))))
        (fun x => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4) ≤ δ := by
  obtain ⟨r, L₀, h⟩ := exists_distill_ff_ent (H := H) (MInj.withWaits MTower.tInj tMag) tMagicD
    (Real.sqrt_nonneg (2 - 2 * Real.cos θ)) ((sqrt_two_sub_two_cos_le θ).trans_lt hθ)
    (sq_nonneg (Real.sin φ)) hφ hδ
  refine ⟨r, L₀, fun L hL e he => ?_⟩
  have hz : ∀ k q, (∀ r', tMagicD.ι r' ≠ q) → ZeroAt (tEnt r φ k) (.inl q) := by
    intro k q hq
    have h0 : ∀ φ', ZeroAt (tRaw r φ') (.inl q) := fun φ' =>
      zeroAt_prodIn _ fun y e => gr_ne_inl _ tMagicD (Fac.depth r) hq e
    fin_cases k
    · exact zeroAt_smul (h0 φ) _
    · exact zeroAt_smul (h0 (-φ)) _
  have h1 := h L hL 2 (tEnt r φ) (sum_norm_tEnt r φ) hz (leafStochMix_tEnt r φ) e he
    (rotFF _ (igood_level (isDensity_mix
              (comp (MInj.withWaits MTower.tInj tMag) tMagicD (Fac.depth r))
              (tEnt r φ) (sum_norm_tEnt r φ)) L) H θ)
    (fun _ => rotNoise_isIsometric _ θ) (fun _ => rotNoise_bathIndep _ θ)
  rwa [tInj_law] at h1

/-- **The hypotheses of `QEnt.exists_tInj_distill_ent` are satisfiable**: a qubit bath has two
orthonormal vectors. -/
theorem orthonormal_qubitBath :
    Orthonormal ℂ fun k : Fin 2 =>
      (EuclideanSpace.basisFun (Fin 2) ℂ k : EuclideanSpace ℂ (Fin 2)) :=
  (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal

end TInj

end QEnt
