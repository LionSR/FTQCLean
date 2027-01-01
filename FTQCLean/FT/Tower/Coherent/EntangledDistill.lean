/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Coherent.DistillTower

/-!
# Distillation inside the coherent tower from raw magic states entangled with the bath

`QDistill.exists_distill_ff_le` (`FTQCLean.FT.Tower.Coherent.DistillTower`) runs factories of `r`
rounds of 15-to-1 distillation and a Clifford + `T` consumer in the coherent feed-forward Steane
tower; its raw magic states carry coherent, correlated errors but form a **pure state in a product
with the bath**. A raw state produced by a noisy process (an over-rotation whose angle depends on
the environment, or a faulty injection encoder) is entangled with the environment, and under
non-Markovian noise that environment is the bath that drives the rest of the computation. Here
the raw register is any state `∑ₖ ψₖ ⊗ eₖ` of the leaves and the bath (`eₖ` orthonormal), and its
leaf errors are locally stochastic in the reduced state (`QDistill.LeafStochMix`). The good part of
the distillation, `QDistill.GoodIn`, is a subspace, so every component `ψₖ` splits into a good part
and a malignant part, and the amplitudes of the malignant parts add up in quadrature over `k`.

## Main statements

* `QDistill.comp_statDist_le_mix` (`FTQCLean.FT.Tower.Coherent.Distill`, **distillation of
  bath-entangled raw states**, ideal Clifford part): on the reduced state `∑ₖ |ψₖ⟩⟨ψₖ|` the
  composite is within `√X + X / 2` of the consumer on perfect magic states,
  `X = |R| 105 ^ (2 ^ r - 1) p ^ (2 ^ r)`.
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
(`MInj.jlevel`, done for Pauli noise in `FTQCLean.FT.Tower.Magic.InjectTower`) are not modelled
under coherent noise: that needs Lemma 15.7 in operator form for fault paths whose level-`0` image
is a nonempty set of register first waits (see `FTQCLean.FT.Tower.Coherent.EntangledInput`, which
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
    statDist (outDistQ (fun x => (comp A M F).C.readout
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
  (statDist_triangle _ _ _).trans (add_le_add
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
    statDist (outDistQ (fun x => (comp A M F).C.readout
        ((ilevel (comp A M F) (∑ k, vecMulVec (ψ k) (star (ψ k))) L).dec
          (regRec (ilevel (comp A M F) (∑ k, vecMulVec (ψ k) (star (ψ k))) L).B.prog x.1)))
        (N.evolution Ψ₀))
      (A.adaptLaw (MInj.embed M.ι sigmaT)) ≤
      2 * ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card (comp A M F).C.L - 1) *
        (1 + ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card (comp A M F).C.L -
          1)) + η * (2 + η) / 2 +
        (Real.sqrt (Fintype.card Rm * (105 ^ (2 ^ F.dep - 1) * p ^ (2 ^ F.dep))) +
          Fintype.card Rm * (105 ^ (2 ^ F.dep - 1) * p ^ (2 ^ F.dep)) / 2) :=
  (statDist_triangle _ _ _).trans (add_le_add
    (statDist_ff_ent_of_near (comp A M F) ψ hn he rfl L hq₀ hsmall hth N hN hB Ψ₀ hΨ₀)
    (comp_statDist_le_mix A M F ψ hn hz hp hL))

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
        statDist (outDistQ (fun x => (comp A M (Fac.depth r)).C.readout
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
      statDist (outDistQ (fun x => (comp (MInj.withWaits MTower.tInj tMag) tMagicD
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
  rwa [DistillTower.tInj_waits_adaptLaw] at h1

/-- **The hypotheses of `QEnt.exists_tInj_distill_ent` are satisfiable**: a qubit bath has two
orthonormal vectors. -/
theorem orthonormal_qubitBath :
    Orthonormal ℂ fun k : Fin 2 =>
      (EuclideanSpace.basisFun (Fin 2) ℂ k : EuclideanSpace ℂ (Fin 2)) :=
  (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal

end TInj

end QEnt
