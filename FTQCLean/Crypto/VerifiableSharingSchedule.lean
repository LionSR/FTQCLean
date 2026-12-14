/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Crypto.VerifiableSharingCSS
import FTQCLean.Crypto.VerifiableSharingRounds

/-!
# Verifiable quantum secret sharing: the verification schedule implies binding

Gottesman's book, Chapter 21 (verifiable quantum secret sharing; the chapter text lists section
titles only), after Crépeau, Gottesman and Smith (STOC 2002). This file links the round
structure of the verification (`VQSS.afterRounds`: `m` bit checks by random linear combinations
of the data and all phase-check ancillas, then `k` phase checks in the Fourier basis) to the
consistency projectors and to the binding of the decoded secret.

## Main results

* `VQSS.dataPart`, `VQSS.trace_bad_dataPart`, `VQSS.trace_fourierBad_dataPart`: the reduced
  state of the data shares after the verification carries the same failure weights as the full
  state of data, ancillas and environment.
* `VQSS.re_trace_afterRounds_le`: the verification is trace non-increasing.
* `VQSS.average_afterRounds_consistent` (**acceptance implies consistency**): for a CSS code with
  an isometry onto its code space and any joint state `ρ` of a cheating dealer, the ancillas and
  the cheaters' environment, averaged over the coefficients, the weight with which all checks
  pass but the accepted data then fails the projective consistency measurement `Π_X^H Π_Z^H` is
  at most `|F|^{-m} + |F|^{-k}`.
* `VQSS.mul_traceDistance_normState_le`: gentle binding weighted by the acceptance probability.
* `VQSS.average_afterRounds_traceDistance_le` (**binding on average**): if the decoder and the
  cheaters' channel satisfy the binding bound of a consistent sharing for all states, then
  `E_{r,s} [p_{r,s} δ(D (M σ_{r,s}), D σ_{r,s})] ≤ 2 √(|F|^{-m} + |F|^{-k})`, with `p_{r,s}` the
  acceptance probability and `σ_{r,s}` the normalized accepted data state (Cauchy-Schwarz over
  the coefficients).
* `FieldStabCode.vqss_doubled_schedule` (**VQSS end to end**): for the doubly encoded polynomial
  sharing with `n ≥ 4 t + 1`, with the checks run on the `n²` sites against the explicit doubled
  CSS code of `FTQCLean.Crypto.VerifiableSharingCSS` (each check transversal: player `j` acts on
  its column), there is one decoder recovering honest secrets after `t` cheaters' operations, and
  for every set of at most `t` cheaters, every channel they apply afterwards and every dishonest
  dealer state, the average weighted change of the decoded secret is at most
  `2 √(|F|^{-m} + |F|^{-k})`.

## Restrictions

* The set of cheaters is fixed in advance; the CGS rule that disqualifies a player whose block
  fails its check (the dynamic set `B` of the "2-good trees") is not modelled: the check passes
  when the broadcast word agrees with a codeword on the honest sites (`VQSS.AgreesOn`), as in the
  previous files.
* The check schedule is the amplified one of `FTQCLean.Crypto.VerifiableSharingRounds` (all bit
  checks, then all phase checks), applied to the whole doubled sharing; the CGS interleaving of
  per-player sub-sharings is not formalized separately.
* The cheaters' channel after the verification acts on the data shares only, not jointly with
  their environment. Simulation-based security of VQSS is not formalized.

## References

* C. Crépeau, D. Gottesman, A. Smith, *Secure multi-party quantum computation*, STOC 2002,
  arXiv:quant-ph/0206138, Section 3.
* Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Section 21.3
  (title only).
-/

open Matrix Finset
open scoped ComplexOrder Kronecker

namespace VQSS

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι E : Type} [Fintype ι]
  [DecidableEq ι] [Fintype E] [DecidableEq E] {m k : ℕ}

/-! ### The data shares of the verification registers -/

section DataPart

/-- **The reduced state of the data shares** after the verification: the partial trace over the
phase-check ancillas, the bit-check ancillas and the environment of the dealer and the
cheaters. -/
noncomputable def dataPart (X : Matrix (RegistersK F ι E m k) (RegistersK F ι E m k) ℂ) :
    Matrix (ι → F) (ι → F) ℂ :=
  partialTraceRight (partialTraceRight X)

omit [Field F] [DecidableEq F] [DecidableEq E] in
theorem posSemidef_dataPart {X : Matrix (RegistersK F ι E m k) (RegistersK F ι E m k) ℂ}
    (hX : X.PosSemidef) : (dataPart X).PosSemidef :=
  hX.partialTraceRight.partialTraceRight

omit [Field F] [DecidableEq F] [DecidableEq E] in
theorem trace_dataPart (X : Matrix (RegistersK F ι E m k) (RegistersK F ι E m k) ℂ) :
    (dataPart X).trace = X.trace := by
  rw [dataPart, trace_partialTraceRight, trace_partialTraceRight]

omit [Field F] in
/-- The weight of a data observable on the reduced state is its weight, tensored with the
identity, on the full state. -/
theorem trace_mul_dataPart (A : Matrix (ι → F) (ι → F) ℂ)
    (X : Matrix (RegistersK F ι E m k) (RegistersK F ι E m k) ℂ) :
    (A * dataPart X).trace =
      (((A ⊗ₖ (1 : Matrix (Fin k × ι → F) (Fin k × ι → F) ℂ)) ⊗ₖ
        (1 : Matrix ((Fin m → ι → F) × E) ((Fin m → ι → F) × E) ℂ)) * X).trace := by
  rw [trace_mul_comm, dataPart, trace_partialTraceRight_mul, trace_partialTraceRight_mul,
    trace_mul_comm]

omit [Field F] [Fintype F] [DecidableEq ι] [Fintype E] in
theorem diagProj_data_eq_kronecker (Q : (ι → F) → Prop) [DecidablePred Q]
    [DecidablePred fun ω : RegistersK F ι E m k => Q ω.1.1] :
    diagProj (fun ω : RegistersK F ι E m k => Q ω.1.1) =
      (diagProj Q ⊗ₖ (1 : Matrix (Fin k × ι → F) (Fin k × ι → F) ℂ)) ⊗ₖ
        (1 : Matrix ((Fin m → ι → F) × E) ((Fin m → ι → F) × E) ℂ) := by
  ext ⟨⟨x, b⟩, q⟩ ⟨⟨x', b'⟩, q'⟩
  simp only [diagProj, diagonal_apply, kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hx : x = x' <;> by_cases hb : b = b' <;> by_cases hq : q = q' <;> simp [hx, hb, hq]

open Classical in
theorem fourierBadDataK_eq_kronecker {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (C : Submodule F (ι → F))
    (H : Finset ι) :
    fourierBadDataK (E := E) (m := m) (k := k) ψ C H =
      (((fourierMat ψ)ᴴ * diagProj (fun y => ¬ AgreesOn C H y) * fourierMat ψ) ⊗ₖ
        (1 : Matrix (Fin k × ι → F) (Fin k × ι → F) ℂ)) ⊗ₖ
        (1 : Matrix ((Fin m → ι → F) × E) ((Fin m → ι → F) × E) ℂ) := by
  rw [fourierBadDataK, diagProj_data_eq_kronecker (Q := fun y => ¬ AgreesOn C H y), fourierFrameK]
  simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one,
    conjTranspose_fourierMat_mul hψ]

open Classical in
/-- The bit-frame failure weight of the reduced data state is that of the full state. -/
theorem trace_bad_dataPart (C : Submodule F (ι → F)) (H : Finset ι)
    (X : Matrix (RegistersK F ι E m k) (RegistersK F ι E m k) ℂ) :
    (diagProj (fun x => ¬ AgreesOn C H x) * dataPart X).trace =
      (diagProj (fun ω : RegistersK F ι E m k => ¬ AgreesOn C H ω.1.1) * X).trace := by
  rw [trace_mul_dataPart, diagProj_data_eq_kronecker (Q := fun y => ¬ AgreesOn C H y)]

open Classical in
/-- The phase-frame failure weight of the reduced data state is that of the full state. -/
theorem trace_fourierBad_dataPart {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (C : Submodule F (ι → F))
    (H : Finset ι) (X : Matrix (RegistersK F ι E m k) (RegistersK F ι E m k) ℂ) :
    ((fourierMat ψ)ᴴ * diagProj (fun y => ¬ AgreesOn C H y) * fourierMat ψ *
        dataPart X).trace = (fourierBadDataK ψ C H * X).trace := by
  rw [trace_mul_dataPart, fourierBadDataK_eq_kronecker hψ]

end DataPart

/-! ### The verification does not increase the trace -/

section TraceBound

open Classical in
theorem posSemidef_afterRounds (C : Submodule F (ι → F)) (H : Finset ι)
    {P : Matrix (Fin k × ι → F) (Fin k × ι → F) ℂ} (hP : Pᴴ = P) (r : Fin m → F × (Fin k → F))
    (s : Fin k → F) {ρ : Matrix (RegistersK F ι E m k) (RegistersK F ι E m k) ℂ}
    (hρ : ρ.PosSemidef) : (afterRounds C H P r s ρ).PosSemidef := by
  have h := ((posSemidef_diagProj_mul_mul (MultiBitPasses C H r) hρ).submatrix
    (multiPhaseShift s).symm).mul_mul_conjTranspose_same (onPhaseAncillas (E := E) (m := m) P)
  rwa [conjTranspose_onPhaseAncillas hP] at h

open Classical in
/-- **The verification is trace non-increasing**: the probability that all checks pass is at
most one. -/
theorem re_trace_afterRounds_le (C : Submodule F (ι → F)) (H : Finset ι)
    {P : Matrix (Fin k × ι → F) (Fin k × ι → F) ℂ} (hP : Pᴴ = P) (hPP : P * P = P)
    (r : Fin m → F × (Fin k → F)) (s : Fin k → F)
    {ρ : Matrix (RegistersK F ι E m k) (RegistersK F ι E m k) ℂ} (hρ : ρ.PosSemidef) :
    (afterRounds C H P r s ρ).trace.re ≤ ρ.trace.re := by
  have hY := (posSemidef_diagProj_mul_mul (MultiBitPasses C H r) hρ).submatrix
    (multiPhaseShift (E := E) (m := m) s).symm
  have h := re_trace_mul_conj_proj_le (D := 1) conjTranspose_one (Matrix.mul_one 1)
    (conjTranspose_onPhaseAncillas (E := E) (m := m) hP) (onPhaseAncillas_mul_self hPP)
    (by rw [Matrix.one_mul, Matrix.mul_one]) hY
  rw [Matrix.one_mul, Matrix.one_mul, Matrix.trace_submatrix_equiv] at h
  exact h.trans (re_trace_diagProj_mul_mul_le _ hρ)

end TraceBound

/-! ### Acceptance implies consistency, and binding, on average -/

section Average

variable {ψ : AddChar F ℂ}

theorem posSemidef_diagProj {Ω : Type} [Finite Ω] [DecidableEq Ω] (Q : Ω → Prop)
    [DecidablePred Q] : (diagProj Q).PosSemidef := by
  cases nonempty_fintype Ω
  have h := posSemidef_conjTranspose_mul_self (diagProj Q)
  rwa [conjTranspose_diagProj, diagProj_mul_self] at h

theorem posSemidef_conj_diagProj {Ω : Type} [Fintype Ω] [DecidableEq Ω] (Q : Ω → Prop)
    [DecidablePred Q] (W : Matrix Ω Ω ℂ) : (Wᴴ * diagProj Q * W).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (diagProj Q * W)
  rwa [conjTranspose_mul, conjTranspose_diagProj, Matrix.mul_assoc, ← Matrix.mul_assoc
    (diagProj Q), diagProj_mul_self, ← Matrix.mul_assoc] at h

/-- The state `σ / tr σ` (zero if `tr σ = 0`). -/
noncomputable def normState {n : Type} (σ : Matrix n n ℂ) [Fintype n] : Matrix n n ℂ :=
  ((((σ.trace.re)⁻¹ : ℝ)) : ℂ) • σ

theorem trace_eq_re_of_posSemidef {n : Type} [Fintype n] {σ : Matrix n n ℂ}
    (hσ : σ.PosSemidef) : σ.trace = ((σ.trace.re : ℝ) : ℂ) := by
  have h := Complex.nonneg_iff.1 hσ.trace_nonneg
  exact Complex.ext rfl (by simpa using h.2.symm)

/-- **Weighted gentle binding**: if every state `σ` of the shares satisfies
`δ(D (M σ), D σ) ≤ 2 √(ε_X(σ) + ε_Z(σ))`, then for an unnormalized `τ ≥ 0` of trace `p`,
`p δ(D (M τ̂), D τ̂) ≤ 2 √(p (ε_X(τ) + ε_Z(τ)))` with `τ̂ = τ / p`. -/
theorem mul_traceDistance_normState_le {n K : Type} [Fintype n] [Fintype K]
    [DecidableEq K] (D : KrausFamily n K) (M : KrausFamily n n) (εX εZ : Matrix n n ℂ)
    (hbind : ∀ σ : Matrix n n ℂ, σ.PosSemidef → σ.trace = 1 →
      traceDistance (D.map (M.map σ)) (D.map σ) ≤
        2 * √((εX * σ).trace.re + (εZ * σ).trace.re))
    {τ : Matrix n n ℂ} (hτ : τ.PosSemidef) :
    τ.trace.re * traceDistance (D.map (M.map (normState τ))) (D.map (normState τ)) ≤
      2 * √(τ.trace.re * ((εX * τ).trace.re + (εZ * τ).trace.re)) := by
  set p := τ.trace.re with hp
  have hp0 : 0 ≤ p := (Complex.nonneg_iff.1 hτ.trace_nonneg).1
  rcases hp0.lt_or_eq with hpos | hzero
  · have hσ : (normState τ).PosSemidef :=
      hτ.smul (Complex.zero_le_real.2 (inv_nonneg.2 hpos.le))
    have hσ1 : (normState τ).trace = 1 := by
      have ht : τ.trace = (p : ℂ) := trace_eq_re_of_posSemidef hτ
      rw [normState, trace_smul, smul_eq_mul, ← hp, ht, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
    have hw : ∀ A : Matrix n n ℂ, (A * normState τ).trace.re = p⁻¹ * (A * τ).trace.re :=
      fun A => by rw [normState, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have h := hbind _ hσ hσ1
    rw [hw, hw, ← mul_add] at h
    have hsq : √(p * ((εX * τ).trace.re + (εZ * τ).trace.re)) =
        p * √(p⁻¹ * ((εX * τ).trace.re + (εZ * τ).trace.re)) := by
      calc √(p * ((εX * τ).trace.re + (εZ * τ).trace.re))
          = √(p * p * (p⁻¹ * ((εX * τ).trace.re + (εZ * τ).trace.re))) := by
            congr 1
            field_simp
        _ = √(p * p) * √(p⁻¹ * ((εX * τ).trace.re + (εZ * τ).trace.re)) :=
            Real.sqrt_mul (mul_self_nonneg p) _
        _ = _ := by rw [Real.sqrt_mul_self hpos.le]
    rw [hsq]
    nlinarith [traceDistance_nonneg (D.map (M.map (normState τ))) (D.map (normState τ))]
  · rw [← hzero, zero_mul, zero_mul, Real.sqrt_zero, mul_zero]

omit [Field F] [DecidableEq F] [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E] in
/-- The number of coefficient choices of the verification. -/
theorem card_coefficients :
    (Fintype.card ((Fin m → F × (Fin k → F)) × (Fin k → F)) : ℝ) =
      ((Fintype.card F : ℝ) ^ (k + 1)) ^ m * (Fintype.card F : ℝ) ^ k := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  push_cast
  ring

open Classical in
/-- **Acceptance implies consistency** (Crépeau-Gottesman-Smith 2002, Section 3). For a CSS
code `(C_X, C_Z)` with an isometry onto its code space and **any** joint state `ρ` (trace one)
of the data shares, the ancillas and the environment of a cheating dealer and the cheaters,
run the verification of `VQSS.afterRounds` (`m` bit checks against `C_X` on the data and all
phase-check ancillas, then `k` phase checks against `C_Z`). Averaged over the coefficients,
the weight with which all checks pass **but the reduced state of the data then fails the
projective consistency measurement** `Π_X^H Π_Z^H` is at most `|F|^{-m} + |F|^{-k}`. -/
theorem average_afterRounds_consistent (hψ : ψ ≠ 1) (CX CZ : Submodule F (ι → F))
    (H : Finset ι) {K : Type} [Fintype K] {V : Matrix (ι → F) K ℂ}
    (hV : V * Vᴴ = diagProj (fun x => x ∈ CX) * fourierDiag ψ (fun y => y ∈ CZ))
    {ρ : Matrix (RegistersK F ι E m k) (RegistersK F ι E m k) ℂ} (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) :
    (((Fintype.card F : ℝ) ^ (k + 1)) ^ m * (Fintype.card F : ℝ) ^ k)⁻¹ *
        ∑ r : Fin m → F × (Fin k → F), ∑ s : Fin k → F,
          ((dataPart (afterRounds CX H (fourierPassProjK ψ CZ H) r s ρ)).trace.re -
            (diagProj (AgreesOn CX H) * fourierPassProj ψ CZ H *
              dataPart (afterRounds CX H (fourierPassProjK ψ CZ H) r s ρ)).trace.re) ≤
      ((Fintype.card F : ℝ) ^ m)⁻¹ + ((Fintype.card F : ℝ) ^ k)⁻¹ := by
  refine le_trans ?_ (average_afterRounds_bad_or_fourierBad_le hψ CX CZ H hρ htr)
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => sum_le_sum fun s _ => ?_)
    (by positivity)
  have hτ := posSemidef_dataPart
    (posSemidef_afterRounds CX H (conjTranspose_fourierPassProjK ψ CZ H) r s hρ)
  have h := re_trace_consistentProj_ge hψ CX CZ H hV hτ
  rw [trace_bad_dataPart, trace_fourierBad_dataPart hψ] at h
  linarith

open Classical in
/-- **The verification binds the secret, on average** (Crépeau-Gottesman-Smith 2002, with the
gentle measurement lemma). Let `D` (the decoder) and `M` (the cheaters' operation on the shares
after the verification) satisfy the binding bound of a consistent sharing for every state of the
shares, `δ(D (M σ), D σ) ≤ 2 √(ε_X(σ) + ε_Z(σ))` (as given by
`VQSS.traceDistance_map_map_le_of_consistent` and `FieldStabCode.exists_vqss_doubled_css`). For
**any** joint state `ρ` of a cheating dealer, the ancillas and the cheaters' environment, run
the verification with coefficients `(r, s)`; let `p_{r,s}` be the probability that all checks
pass and `σ_{r,s}` the normalized reduced state of the data shares on acceptance. Then, averaged
over the coefficients,
`E_{r,s} [p_{r,s} · δ(D (M σ_{r,s}), D σ_{r,s})] ≤ 2 √(|F|^{-m} + |F|^{-k})`:
either the dealer is caught, or the cheaters cannot change the secret afterwards. -/
theorem average_afterRounds_traceDistance_le (hψ : ψ ≠ 1) (CX CZ : Submodule F (ι → F))
    (H : Finset ι) {K : Type} [Fintype K] [DecidableEq K] (D : KrausFamily (ι → F) K)
    (M : KrausFamily (ι → F) (ι → F))
    (hbind : ∀ σ : Matrix (ι → F) (ι → F) ℂ, σ.PosSemidef → σ.trace = 1 →
      traceDistance (D.map (M.map σ)) (D.map σ) ≤
        2 * √((diagProj (fun x => ¬ AgreesOn CX H x) * σ).trace.re +
          ((fourierMat ψ)ᴴ * diagProj (fun y => ¬ AgreesOn CZ H y) * fourierMat ψ *
            σ).trace.re))
    {ρ : Matrix (RegistersK F ι E m k) (RegistersK F ι E m k) ℂ} (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) :
    (((Fintype.card F : ℝ) ^ (k + 1)) ^ m * (Fintype.card F : ℝ) ^ k)⁻¹ *
        ∑ r : Fin m → F × (Fin k → F), ∑ s : Fin k → F,
          (dataPart (afterRounds CX H (fourierPassProjK ψ CZ H) r s ρ)).trace.re *
            traceDistance
              (D.map (M.map (normState (dataPart (afterRounds CX H (fourierPassProjK ψ CZ H) r s
                ρ)))))
              (D.map (normState (dataPart (afterRounds CX H (fourierPassProjK ψ CZ H) r s ρ)))) ≤
      2 * √(((Fintype.card F : ℝ) ^ m)⁻¹ + ((Fintype.card F : ℝ) ^ k)⁻¹) := by
  set N : ℝ := ((Fintype.card F : ℝ) ^ (k + 1)) ^ m * (Fintype.card F : ℝ) ^ k with hN
  set ε : ℝ := ((Fintype.card F : ℝ) ^ m)⁻¹ + ((Fintype.card F : ℝ) ^ k)⁻¹
  set τ : (Fin m → F × (Fin k → F)) × (Fin k → F) → Matrix (ι → F) (ι → F) ℂ :=
    fun i => dataPart (afterRounds CX H (fourierPassProjK ψ CZ H) i.1 i.2 ρ) with hτdef
  set p : (Fin m → F × (Fin k → F)) × (Fin k → F) → ℝ := fun i => (τ i).trace.re
  set b : (Fin m → F × (Fin k → F)) × (Fin k → F) → ℝ := fun i =>
    (diagProj (fun ω : RegistersK F ι E m k => ¬ AgreesOn CX H ω.1.1) *
        afterRounds CX H (fourierPassProjK ψ CZ H) i.1 i.2 ρ).trace.re +
      (fourierBadDataK ψ CZ H * afterRounds CX H (fourierPassProjK ψ CZ H) i.1 i.2 ρ).trace.re
  have hτ : ∀ i, (τ i).PosSemidef := fun i =>
    posSemidef_dataPart (posSemidef_afterRounds CX H (conjTranspose_fourierPassProjK ψ CZ H)
      i.1 i.2 hρ)
  have hp0 : ∀ i, 0 ≤ p i := fun i => (Complex.nonneg_iff.1 (hτ i).trace_nonneg).1
  have hp1 : ∀ i, p i ≤ 1 := fun i => by
    have h := re_trace_afterRounds_le CX H (conjTranspose_fourierPassProjK ψ CZ H)
      (fourierPassProjK_mul_self hψ CZ H) i.1 i.2 hρ
    rw [htr, Complex.one_re] at h
    simpa only [p, τ, trace_dataPart] using h
  have hb : ∀ i, b i = (diagProj (fun x => ¬ AgreesOn CX H x) * τ i).trace.re +
      ((fourierMat ψ)ᴴ * diagProj (fun y => ¬ AgreesOn CZ H y) * fourierMat ψ * τ i).trace.re :=
    fun i => by rw [trace_bad_dataPart, trace_fourierBad_dataPart hψ]
  have hb0 : ∀ i, 0 ≤ b i := fun i => by
    rw [hb]
    exact add_nonneg ((posSemidef_diagProj _).re_trace_mul_nonneg (hτ i))
      ((posSemidef_conj_diagProj _ _).re_trace_mul_nonneg (hτ i))
  have hterm : ∀ i, p i * traceDistance (D.map (M.map (normState (τ i))))
      (D.map (normState (τ i))) ≤ 2 * (√(p i) * √(b i)) := fun i => by
    rw [← Real.sqrt_mul (hp0 i), hb]
    exact mul_traceDistance_normState_le D M _ _ hbind (hτ i)
  have hsumb : N⁻¹ * ∑ i, b i ≤ ε := by
    have h := average_afterRounds_bad_or_fourierBad_le hψ CX CZ H hρ htr
    rwa [← Fintype.sum_prod_type'] at h
  have hsump : ∑ i, p i ≤ N := by
    calc ∑ i, p i ≤ ∑ _i : (Fin m → F × (Fin k → F)) × (Fin k → F), (1 : ℝ) :=
          sum_le_sum fun i _ => hp1 i
      _ = N := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one, card_coefficients]
  have hNpos : 0 < N := by positivity
  have hCS := Real.sum_sqrt_mul_sqrt_le (Finset.univ) hp0 hb0
  rw [← Fintype.sum_prod_type' (f := fun r s => p (r, s) * traceDistance
    (D.map (M.map (normState (τ (r, s))))) (D.map (normState (τ (r, s)))))]
  calc N⁻¹ * ∑ i, p i * traceDistance (D.map (M.map (normState (τ i))))
        (D.map (normState (τ i)))
      ≤ N⁻¹ * (2 * (√(∑ i, p i) * √(∑ i, b i))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc _ ≤ ∑ i, 2 * (√(p i) * √(b i)) := sum_le_sum fun i _ => hterm i
          _ = 2 * ∑ i, √(p i) * √(b i) := by rw [Finset.mul_sum]
          _ ≤ _ := by gcongr
    _ ≤ N⁻¹ * (2 * (√N * √(N * ε))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul (Real.sqrt_le_sqrt hsump) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)) (by norm_num)) (by positivity)
        rw [← inv_mul_le_iff₀ hNpos]
        exact hsumb
    _ = 2 * √ε := by
        rw [Real.sqrt_mul hNpos.le, ← mul_assoc (√N) (√N), Real.mul_self_sqrt hNpos.le]
        field_simp

end Average

end VQSS

/-! ### The doubled polynomial sharing -/

namespace FieldStabCode

open VQSS QCode PolynomialSharing

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι E : Type} [Fintype ι]
  [DecidableEq ι] [Fintype E] [DecidableEq E] {α : ι → F}

open Classical in
/-- **Verifiable quantum secret sharing with the doubled polynomial code, end to end**
(Crépeau-Gottesman-Smith 2002). Take `n ≥ 4 t + 1` players, the polynomial code
`(n, 2 t + 1, 1)` at both levels with its normalized share encoder, and the verification of
`VQSS.afterRounds` on the `n²` sites of the doubled sharing: `m` bit checks against the doubled
`X` code `doubledCX` (blocks and block secrets in the Reed-Solomon code) and `k` phase checks
against the doubled `Z` code `doubledCZ`, each check transversal (player `j` acts on its column
`j` of every sharing). There is one decoding channel `D` that recovers every honest secret after
any operation of `t` cheaters, and such that for **every** set `B` of at most `t` cheaters,
**every** channel `M` that they apply to their blocks and columns after the verification, and
**every** joint state `ρ` of a cheating dealer, the ancillas and the cheaters' environment,
`E_{r,s} [p_{r,s} δ(D (M σ_{r,s}), D σ_{r,s})] ≤ 2 √(|F|^{-m} + |F|^{-k})`,
with `p_{r,s}` the acceptance probability and `σ_{r,s}` the accepted reduced state of the data
shares. -/
theorem vqss_doubled_schedule (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0) {t : ℕ}
    (hn : 4 * t + 1 ≤ Fintype.card ι) {r : ι → F} (hr : IsRecombination α (2 * t + 1) r)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (m k : ℕ) :
    ∃ D : KrausFamily ((Σ _ : ι, ι) → F) F, D.IsTP ∧
      (∀ N : KrausFamily ((Σ _ : ι, ι) → F) ((Σ _ : ι, ι) → F), N.IsTP →
        (∀ i, N.op i ∈ Submodule.span ℂ (cheaterErrors ι F t)) →
        ∀ ρ : Matrix F F ℂ,
          D.map (N.map (doubledShareMat α (2 * t + 1) r * ρ *
            (doubledShareMat α (2 * t + 1) r)ᴴ)) = ρ) ∧
      ∀ B : Finset ι, B.card ≤ t →
        ∀ M : KrausFamily ((Σ _ : ι, ι) → F) ((Σ _ : ι, ι) → F), M.IsTP →
          (∀ i, ManyBody.IsSupportedOn (M.op i) (rowsCols B B)) →
          ∀ ρ : Matrix (RegistersK F (Σ _ : ι, ι) E m k) (RegistersK F (Σ _ : ι, ι) E m k) ℂ,
            ρ.PosSemidef → ρ.trace = 1 →
            (((Fintype.card F : ℝ) ^ (k + 1)) ^ m * (Fintype.card F : ℝ) ^ k)⁻¹ *
                ∑ r' : Fin m → F × (Fin k → F), ∑ s : Fin k → F,
                  (dataPart (afterRounds (doubledCX α (2 * t + 1) r) (rowsCols B B)ᶜ
                    (fourierPassProjK ψ (doubledCZ α (2 * t + 1) r) (rowsCols B B)ᶜ) r' s
                      ρ)).trace.re *
                  traceDistance
                    (D.map (M.map (normState (dataPart (afterRounds (doubledCX α (2 * t + 1) r)
                      (rowsCols B B)ᶜ (fourierPassProjK ψ (doubledCZ α (2 * t + 1) r)
                        (rowsCols B B)ᶜ) r' s ρ)))))
                    (D.map (normState (dataPart (afterRounds (doubledCX α (2 * t + 1) r)
                      (rowsCols B B)ᶜ (fourierPassProjK ψ (doubledCZ α (2 * t + 1) r)
                        (rowsCols B B)ᶜ) r' s ρ)))) ≤
              2 * √(((Fintype.card F : ℝ) ^ m)⁻¹ + ((Fintype.card F : ℝ) ^ k)⁻¹) := by
  obtain ⟨D, hD, hrec, hbind⟩ := exists_vqss_doubled_css hα h0 hn hr hψ
  exact ⟨D, hD, hrec, fun B hB M hM hMs ρ hρ htr =>
    average_afterRounds_traceDistance_le hψ _ _ _ D M
      (fun σ hσ hσ1 => hbind B hB M hM hMs σ hσ hσ1) hρ htr⟩

end FieldStabCode
