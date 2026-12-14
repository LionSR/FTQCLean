/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Crypto.VerifiableSharingDecoding
import FTQCLean.Crypto.BB84Security
import FTQCLean.Crypto.AuthenticationKeyLength
import FTQCLean.Quantum.Code.CoherentInfo

/-!
# Verifiable quantum secret sharing: a concrete decoder and the unconditioned state

Gottesman's book, Chapter 21 (verifiable quantum secret sharing; the chapter text lists section
titles only), after Crépeau, Gottesman and Smith (STOC 2002).
`FTQCLean.Crypto.VerifiableSharingDecoding` proves that a sharing consistent in both frames is
**binding** (`VQSS.map_map_eq_map_of_consistent`), for an abstract decoder `D` assumed to act by
scalars on the cheaters' errors, and bounds the weight passing the projective consistency
measurement (`VQSS.re_trace_consistentProj_ge`). This file removes the two restrictions stated
there.

## Main results

**A concrete decoder.**

* `VQSS.map_map_eq_map_of_mem_errorSpace` (**binding for any code**): let `V` be any encoder,
  `𝓔` a set of errors closed under the cheaters' Kraus operators and `D` a channel acting by
  scalars on `𝓔 V`. If `Y = Π Y Π` for a Hermitian `Π` whose range lies in the
  **error-encoded space** `span {E V ψ : E ∈ 𝓔}` (`VQSS.errorSpace`), then `D (M Y) = D Y` for
  every channel `M` of the cheaters. No CSS structure is needed.
* `VQSS.exists_decoder_of_corrects`: if the code corrects every error supported on the cheaters'
  sites (Knill-Laflamme, `QCode.Corrects`), the decoder of Theorem 2.7 has the scalar property,
  so it can be used in every binding statement (`IsQECCWith.exists_scalar`).
* `VQSS.consistentProj_mulVec_mem_errorSpace`: for a CSS code the consistency projector
  `Π_X^H Π_Z^H` of the two VQSS checks is Hermitian with range in the error-encoded space (by
  the twirl identity), so `VQSS.map_map_eq_map_of_consistent_of_corrects` is the binding
  theorem of `VerifiableSharingDecoding` with a concrete decoder.
* `QCode.exists_decoder_doubled_binding` (**the doubled code**): the decoder of
  `QCode.exists_decoder_doubled` for the doubly encoded sharing (both levels correcting `t`
  errors) is also binding for every set `B` of at most `t` cheaters, whose errors are supported
  on their blocks and columns (`QCode.rowsCols B B`); `FieldStabCode.exists_vqss_binding` is the
  statement for the doubled polynomial code with `n ≥ 4 t + 1`.

**Gentle measurement and the unconditioned state.**

* `VQSS.traceDistance_conj_proj_le` (**gentle measurement**): for a state `σ` and a projector
  `Π` passing with probability `p > 0`, `δ(σ, Π σ Π / p) ≤ √(1 - p)` (purify `σ`, compute the
  overlap of the purification with its projection, contract by the partial trace).
* `VQSS.traceDistance_map_map_le` (**binding of the unconditioned state**): if the normalized
  post-selected state is binding for `D` and `M`, then `δ(D (M σ), D σ) ≤ 2 √(1 - p)`.
* `VQSS.traceDistance_map_map_le_of_consistent` (**the two checks**): for a CSS code correcting
  the errors on the cheaters' sites there is a decoder `D` recovering every encoded state such
  that for **every** state `σ` of the shares and every channel `M` of the cheaters,
  `δ(D (M σ), D σ) ≤ 2 √(ε_X + ε_Z)`, where `ε_X` and `ε_Z` are the weights of `σ` failing the
  bit-frame and the Fourier-frame consistency, the quantities bounded by the VQSS checks
  (`VQSS.average_afterRounds_bad_or_fourierBad_le`). No post-selection remains.

## Restrictions

* The decoder is the Knill-Laflamme decoder of the code for the fixed set of cheaters (given by
  Theorem 2.7). For the doubled code the CSS presentation of the consistency projector is not
  derived: the doubled-code binding (`QCode.exists_decoder_doubled_binding`) takes any Hermitian
  `Π` with range in the error-encoded space, of which the projector onto that space is the
  canonical example.
* The cheaters' channel acts on the shares (the binding statements of
  `VerifiableSharingDecoding` also allow blocks with an environment, but the trace-distance
  statement here is for states of the shares).
* The full Crépeau-Gottesman-Smith round schedule and simulation-based security are not
  formalized.

## References

* C. Crépeau, D. Gottesman, A. Smith, *Secure multi-party quantum computation*, STOC 2002,
  arXiv:quant-ph/0206138.
* A. Winter, *Coding theorem and strong converse for quantum channels*, IEEE Trans. Inf. Theory
  45 (1999) (the gentle measurement lemma).
* Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Section 21.3
  (title only); Theorem 2.7 (the error-correction conditions).
-/

open Matrix Finset
open scoped ComplexOrder Kronecker

namespace VQSS

/-! ### Binding for any code -/

section ErrorSpace

variable {n K : Type} [Fintype n] [DecidableEq n] [Fintype K] [DecidableEq K]

/-- The **error-encoded space** `span {E V ψ : E ∈ 𝓔, ψ}`: the code space of the encoder `V`
with the errors `𝓔` of the cheaters applied. A sharing supported on it is "a codeword up to
errors of the cheaters". -/
def errorSpace (V : Matrix n K ℂ) (𝓔 : Set (Matrix n n ℂ)) : Submodule ℂ (n → ℂ) :=
  Submodule.span ℂ {v | ∃ E ∈ 𝓔, ∃ ψ : K → ℂ, v = E *ᵥ (V *ᵥ ψ)}

omit [DecidableEq n] [DecidableEq K] in
/-- **An operator with range in the error-encoded space factors through the errors**:
`Π = ∑_j E_j V G_j` with `E_j ∈ 𝓔`. -/
theorem exists_sum_eq_of_mulVec_mem {V : Matrix n K ℂ} {𝓔 : Set (Matrix n n ℂ)}
    {P : Matrix n n ℂ} (hP : ∀ x, P *ᵥ x ∈ errorSpace V 𝓔) :
    ∃ (c : n → ℕ) (E : (Σ x : n, Fin (c x)) → Matrix n n ℂ)
      (G : (Σ x : n, Fin (c x)) → Matrix K n ℂ),
      (∀ j, E j ∈ 𝓔) ∧ P = ∑ j, E j * V * G j := by
  classical
  have h := fun x : n => Submodule.mem_span_set'.1 (hP (Pi.single x 1))
  choose c f g hfg using h
  have hg : ∀ x (i : Fin (c x)), ∃ E ∈ 𝓔, ∃ ψ : K → ℂ, (g x i : n → ℂ) = E *ᵥ (V *ᵥ ψ) :=
    fun x i => (g x i).property
  choose E hE ψ hψ using hg
  refine ⟨c, fun j => E j.1 j.2, fun j => f j.1 j.2 • vecMulVec (ψ j.1 j.2) (Pi.single j.1 1),
    fun j => hE _ _, ?_⟩
  ext y x
  have hcol : P y x = ∑ i, f x i * (E x i *ᵥ (V *ᵥ ψ x i)) y := by
    have h1 := congrFun (hfg x) y
    have h2 : (P *ᵥ Pi.single x 1) y = P y x := by simp [mulVec, dotProduct, Pi.single_apply]
    rw [Finset.sum_apply, h2] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, hψ, smul_eq_mul]
  rw [hcol, Matrix.sum_apply, Fintype.sum_sigma, Finset.sum_eq_single x]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, mul_vecMulVec, vecMulVec_apply,
      ← mulVec_mulVec, Pi.single_eq_same, mul_one]
  · intro x' _ hx'
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_apply, mul_vecMulVec, vecMulVec_apply,
      Pi.single_eq_of_ne (Ne.symm hx'), mul_zero, smul_zero]
  · simp

/-- **One block of a sharing in the error-encoded space is not changed by the cheaters**: for
`W = E V` and `W' = E' V` with `E, E' ∈ 𝓔`, `D (M (W X W'†)) = D (W X W'†)` when `D` acts by
scalars on `𝓔 V` and `M` maps `𝓔` into itself. -/
theorem map_map_mul_mul_conjTranspose_eq {V : Matrix n K ℂ} {𝓔 : Set (Matrix n n ℂ)}
    {D : KrausFamily n K} (hD : D.IsTP) (hdec : ∀ E ∈ 𝓔, ∀ l, ∃ a : ℂ, D.op l * E * V = a • 1)
    {M : KrausFamily n n} (hM : M.IsTP) (hM𝓔 : ∀ i, ∀ E ∈ 𝓔, M.op i * E ∈ 𝓔)
    {E E' : Matrix n n ℂ} (hE : E ∈ 𝓔) (hE' : E' ∈ 𝓔) (X : Matrix K K ℂ) :
    D.map (M.map (E * V * X * (E' * V)ᴴ)) = D.map (E * V * X * (E' * V)ᴴ) := by
  have hsc : ∀ F ∈ 𝓔, ∀ l, ∃ a : ℂ, D.op l * (F * V) = a • 1 := fun F hF l => by
    obtain ⟨a, ha⟩ := hdec F hF l
    exact ⟨a, by rw [← ha, Matrix.mul_assoc]⟩
  have hrhs : D.map (E * V * X * (E' * V)ᴴ) = ((E' * V)ᴴ * (E * V)) * X := by
    choose a ha using hsc E hE
    choose a' ha' using hsc E' hE'
    exact map_mul_mul_conjTranspose_of_scalar hD ha ha' X
  rw [hrhs, KrausFamily.map_apply M, map_sum]
  have hterm : ∀ i, D.map (M.op i * (E * V * X * (E' * V)ᴴ) * (M.op i)ᴴ) =
      ((M.op i * E' * V)ᴴ * (M.op i * E * V)) * X := fun i => by
    choose a ha using hsc _ (hM𝓔 i E hE)
    choose a' ha' using hsc _ (hM𝓔 i E' hE')
    rw [← map_mul_mul_conjTranspose_of_scalar hD ha ha' X]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  simp only [hterm, ← Finset.sum_mul]
  have hsum := hM.conjTranspose_mul_mul_eq_sum E' E V V
  rw [← hsum]
  simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- **Binding of a sharing in the error-encoded space, for any code** (the decodability of
verifiable quantum secret sharing, Crépeau-Gottesman-Smith 2002). Let `V` be an encoder, `𝓔`
the errors of the cheaters, closed under the Kraus operators of their channel `M`, and `D` a
channel acting by scalars on `𝓔 V` (any decoder of `V` for `𝓔`, by `IsQECCWith.exists_scalar`).
If `Y = Π Y Π` for a Hermitian `Π` (for instance a projector) whose range lies in the
error-encoded space `span {E V ψ}` (`VQSS.errorSpace`), then `D (M Y) = D Y`: what the cheaters
do afterwards does not change the decoded secret. -/
theorem map_map_eq_map_of_mem_errorSpace {V : Matrix n K ℂ} {𝓔 : Set (Matrix n n ℂ)}
    {D : KrausFamily n K} (hD : D.IsTP) (hdec : ∀ E ∈ 𝓔, ∀ l, ∃ a : ℂ, D.op l * E * V = a • 1)
    {M : KrausFamily n n} (hM : M.IsTP) (hM𝓔 : ∀ i, ∀ E ∈ 𝓔, M.op i * E ∈ 𝓔)
    {P : Matrix n n ℂ} (hPH : Pᴴ = P) (hP : ∀ x, P *ᵥ x ∈ errorSpace V 𝓔)
    {Y : Matrix n n ℂ} (hY : P * Y * P = Y) : D.map (M.map Y) = D.map Y := by
  obtain ⟨c, E, G, hE, hPE⟩ := exists_sum_eq_of_mulVec_mem hP
  have hexp : Y = ∑ j, ∑ j', E j * V * (G j * Y * (G j')ᴴ) * (E j' * V)ᴴ := by
    calc Y = P * Y * Pᴴ := by rw [hPH, hY]
      _ = _ := by
        rw [hPE, conjTranspose_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ => ?_
        simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [hexp]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  exact map_map_mul_mul_conjTranspose_eq hD hdec hM hM𝓔 (hE j) (hE j') _

end ErrorSpace

/-! ### The decoder of Theorem 2.7 -/

section Decoder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Type} [Fintype A] [DecidableEq A]
  {K : Type} [Fintype K] [DecidableEq K]

/-- The errors supported on a set `T` of sites. -/
def supportedSet (T : Finset ι) : Set (Matrix (ι → A) (ι → A) ℂ) :=
  {E | ManyBody.IsSupportedOn E T}

omit [DecidableEq A] in
theorem mul_mem_supportedSet {T : Finset ι} {E E' : Matrix (ι → A) (ι → A) ℂ}
    (hE : E ∈ supportedSet T) (hE' : E' ∈ supportedSet T) : E * E' ∈ supportedSet T :=
  ManyBody.IsSupportedOn.mul hE hE'

/-- **A concrete decoder for the cheaters' errors.** If the code of the isometry `V` corrects
every error supported on the cheaters' sites `T` (the Knill-Laflamme conditions,
`QCode.Corrects`), there is a channel `D` that recovers every encoded state and acts on every
error supported on `T` by scalar Kraus operators: the decoding hypothesis of the binding
theorems (`VQSS.map_map_eq_map_of_consistent`, `VQSS.map_map_eq_map_of_mem_errorSpace`). -/
theorem exists_decoder_of_corrects [Nonempty K] {V : Matrix (ι → A) K ℂ} (hV : Vᴴ * V = 1)
    {T : Finset ι}
    (hC : QCode.Corrects (LinearMap.range V.mulVecLin) (supportedSet (A := A) T)) :
    ∃ D : KrausFamily (ι → A) K, D.IsTP ∧
      (∀ E : Matrix (ι → A) (ι → A) ℂ, ManyBody.IsSupportedOn E T → ∀ l, ∃ a : ℂ,
        D.op l * E * V = a • 1) ∧
      ∀ ρ : Matrix K K ℂ, D.map (V * ρ * Vᴴ) = ρ := by
  obtain ⟨D, hD⟩ := (isQECC_iff_corrects hV).2 hC
  refine ⟨D, hD.isTP, fun E hE l => hD.exists_scalar hE l, fun ρ => ?_⟩
  have h1 : (1 : Matrix (ι → A) (ι → A) ℂ) ∈ supportedSet (A := A) T :=
    ManyBody.isSupportedOn_one T
  have hs : ∀ l, ∃ a : ℂ, D.op l * V = a • 1 := fun l => by
    obtain ⟨a, ha⟩ := hD.exists_scalar h1 l
    exact ⟨a, by rw [← ha, Matrix.mul_one]⟩
  choose a ha using hs
  rw [map_mul_mul_conjTranspose_of_scalar hD.isTP ha ha ρ, hV, Matrix.one_mul]

end Decoder

/-! ### The CSS case: the consistency projector -/

section CSS

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι]
  [DecidableEq ι] {ψ : AddChar F ℂ}

open Classical in
/-- **The consistency projector is Hermitian with range in the error-encoded space**: by the
twirl identity `Π_X^H Π_Z^H = c⁻¹ ∑ (X^a Z^b V)(X^a Z^b V)†` over the cheaters' Pauli
operators (`VQSS.consistentProj_eq_sum`). -/
theorem consistentProj_mulVec_mem_errorSpace (hψ : ψ ≠ 1) (CX CZ : Submodule F (ι → F))
    (H : Finset ι) {K : Type} [Fintype K] {V : Matrix (ι → F) K ℂ}
    (hV : V * Vᴴ = diagProj (fun x => x ∈ CX) * fourierDiag ψ (fun y => y ∈ CZ))
    (x : (ι → F) → ℂ) :
    (diagProj (AgreesOn CX H) * fourierPassProj ψ CZ H) *ᵥ x ∈
      errorSpace V (supportedSet (A := F) Hᶜ) := by
  rw [consistentProj_eq_sum hψ CX CZ H hV, smul_mulVec, sum_mulVec]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun p hp => Submodule.subset_span ?_)
  refine ⟨pauliOp ψ p.1 p.2, isSupportedOn_pauliOp hp, (pauliOp ψ p.1 p.2 * V)ᴴ *ᵥ x, ?_⟩
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]

open Classical in
theorem conjTranspose_consistentProj (hψ : ψ ≠ 1) (CX CZ : Submodule F (ι → F)) (H : Finset ι)
    {K : Type} [Fintype K] {V : Matrix (ι → F) K ℂ}
    (hV : V * Vᴴ = diagProj (fun x => x ∈ CX) * fourierDiag ψ (fun y => y ∈ CZ)) :
    (diagProj (AgreesOn CX H) * fourierPassProj ψ CZ H)ᴴ =
      diagProj (AgreesOn CX H) * fourierPassProj ψ CZ H := by
  rw [conjTranspose_mul, conjTranspose_diagProj, conjTranspose_fourierPassProj,
    consistentProj_comm hψ CX CZ H hV]

open Classical in
/-- **Binding of a consistent CSS sharing with a concrete decoder.** For a CSS code with an
isometry `V` onto its code space that corrects every error on the cheaters' sites `Hᶜ`, there
is a decoder `D` recovering every encoded state such that every operator `Y` fixed by the
consistency projector `Π_X^H Π_Z^H` on both sides is unchanged by any channel of the cheaters:
`D (M Y) = D Y`. This is `VQSS.map_map_eq_map_of_consistent` without the decoding
hypothesis. -/
theorem map_map_eq_map_of_consistent_of_corrects (hψ : ψ ≠ 1) (CX CZ : Submodule F (ι → F))
    (H : Finset ι) {K : Type} [Fintype K] [DecidableEq K] [Nonempty K]
    {V : Matrix (ι → F) K ℂ} (hVV : Vᴴ * V = 1)
    (hV : V * Vᴴ = diagProj (fun x => x ∈ CX) * fourierDiag ψ (fun y => y ∈ CZ))
    (hC : QCode.Corrects (LinearMap.range V.mulVecLin) (supportedSet (A := F) Hᶜ)) :
    ∃ D : KrausFamily (ι → F) K, D.IsTP ∧ (∀ ρ : Matrix K K ℂ, D.map (V * ρ * Vᴴ) = ρ) ∧
      ∀ (M : KrausFamily (ι → F) (ι → F)), M.IsTP → (∀ i, ManyBody.IsSupportedOn (M.op i) Hᶜ) →
        ∀ Y : Matrix (ι → F) (ι → F) ℂ,
          diagProj (AgreesOn CX H) * fourierPassProj ψ CZ H * Y *
            (diagProj (AgreesOn CX H) * fourierPassProj ψ CZ H) = Y →
          D.map (M.map Y) = D.map Y := by
  obtain ⟨D, hD, hdec, hrec⟩ := exists_decoder_of_corrects hVV hC
  exact ⟨D, hD, hrec, fun M hM hMs Y hY =>
    map_map_eq_map_of_consistent hψ CX CZ H hV hD hdec hM hMs hY⟩

end CSS

/-! ### Gentle measurement -/

section Gentle

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The vector `(P ⊗ 1) ψ` of a system and a reference. -/
def projVec (P : Matrix n n ℂ) (ψ : n × n → ℂ) : n × n → ℂ :=
  fun q => ∑ x, P q.1 x * ψ (x, q.2)

omit [DecidableEq n] in
theorem partialTraceRight_projVec (P : Matrix n n ℂ) (ψ : n × n → ℂ) :
    partialTraceRight (vecMulVec (projVec P ψ) (star (projVec P ψ))) =
      P * partialTraceRight (vecMulVec ψ (star ψ)) * Pᴴ := by
  ext a a'
  simp only [partialTraceRight_apply, vecMulVec_apply, projVec, Pi.star_apply, star_sum,
    star_mul', Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

omit [DecidableEq n] in
theorem star_dotProduct_projVec (P : Matrix n n ℂ) (ψ : n × n → ℂ) :
    star ψ ⬝ᵥ projVec P ψ = (P * partialTraceRight (vecMulVec ψ (star ψ))).trace := by
  simp only [dotProduct, projVec, Pi.star_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    partialTraceRight_apply, vecMulVec_apply, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ => ?_
  ring

omit [DecidableEq n] in
theorem trace_partialTraceRight_vecMulVec (φ : n × n → ℂ) :
    (partialTraceRight (vecMulVec φ (star φ))).trace = star φ ⬝ᵥ φ := by
  rw [trace_partialTraceRight, trace_vecMulVec, dotProduct_comm]

omit [DecidableEq n] in
theorem partialTraceRight_smul' (c : ℂ) (X : Matrix (n × n) (n × n) ℂ) :
    partialTraceRight (c • X) = c • partialTraceRight X := by
  ext a a'
  simp [partialTraceRight_apply, Finset.mul_sum]

omit [DecidableEq n] in
/-- The trace of `P σ` for a Hermitian idempotent `P` and `σ ≥ 0` is real. -/
theorem trace_proj_mul_eq_re {σ P : Matrix n n ℂ} (hσ : σ.PosSemidef) (hPH : Pᴴ = P)
    (hPP : P * P = P) : (P * σ).trace = ((P * σ).trace.re : ℂ) := by
  have h1 : (P * σ).trace = (P * σ * Pᴴ).trace := by
    rw [hPH]
    exact (by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPP] :
      (P * σ * P).trace = (P * σ).trace).symm
  have h2 := (Complex.nonneg_iff.1 (hσ.mul_mul_conjTranspose_same P).trace_nonneg).2
  rw [h1]
  exact Complex.ext rfl (by simp [← h2])

/-- **The gentle measurement lemma** (Winter 1999). Let `σ` be a state and `P` a projector that
passes with probability `p = tr (P σ) > 0`. Then the post-selected state `P σ P / p` is within
trace distance `√(1 - p)` of `σ`. The proof purifies `σ` by `ψ`, so that `P σ P / p` is purified
by the normalized `(P ⊗ 1) ψ`, whose overlap with `ψ` is `√p`; the pure-state formula gives
`√(1 - p)`, and the partial trace contracts the trace distance. -/
theorem traceDistance_conj_proj_le {σ P : Matrix n n ℂ} (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1)
    (hPH : Pᴴ = P) (hPP : P * P = P) (hp : 0 < (P * σ).trace.re) :
    traceDistance σ ((((P * σ).trace.re)⁻¹ : ℝ) • (P * σ * P)) ≤
      √(1 - (P * σ).trace.re) := by
  obtain ⟨ψ, hψ⟩ := exists_purification hσ
  set p := (P * σ).trace.re with hpdef
  have hpσ : (P * σ).trace = (p : ℂ) := trace_proj_mul_eq_re hσ hPH hPP
  set c : ℂ := (((√p)⁻¹ : ℝ) : ℂ)
  set φ : n × n → ℂ := c • projVec P ψ
  have hsq : √p * √p = p := Real.mul_self_sqrt hp.le
  have hsqpos : 0 < √p := Real.sqrt_pos.2 hp
  have hcc : c * star c = ((p⁻¹ : ℝ) : ℂ) := by
    simp only [c, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv, hsq]
  have hψψ : star ψ ⬝ᵥ ψ = 1 := by
    rw [← trace_partialTraceRight_vecMulVec, hψ, hσ1]
  have hPσP : P * σ * Pᴴ = P * σ * P := by rw [hPH]
  have hproj : star (projVec P ψ) ⬝ᵥ projVec P ψ = (p : ℂ) := by
    rw [← trace_partialTraceRight_vecMulVec, partialTraceRight_projVec, hψ, hPσP,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPP, hpσ]
  have hφφ : star φ ⬝ᵥ φ = 1 := by
    simp only [φ, star_smul, smul_dotProduct, dotProduct_smul, hproj, smul_eq_mul]
    rw [← mul_assoc, hcc, ← Complex.ofReal_mul, inv_mul_cancel₀ hp.ne', Complex.ofReal_one]
  have hψφ : star ψ ⬝ᵥ φ = ((√p : ℝ) : ℂ) := by
    simp only [φ, dotProduct_smul, star_dotProduct_projVec, hψ, hpσ, smul_eq_mul, c]
    rw [← Complex.ofReal_mul]
    congr 1
    rw [inv_mul_eq_iff_eq_mul₀ hsqpos.ne', hsq]
  have hred : partialTraceRight (vecMulVec φ (star φ)) =
      (((p⁻¹ : ℝ) : ℂ)) • (P * σ * P) := by
    have : vecMulVec φ (star φ) = (c * star c) • vecMulVec (projVec P ψ) (star (projVec P ψ)) := by
      ext a b
      simp only [φ, vecMulVec_apply, Pi.smul_apply, star_smul, smul_eq_mul, Matrix.smul_apply]
      ring
    rw [this, partialTraceRight_smul', partialTraceRight_projVec, hψ, hPσP, hcc]
  have hnorm : ∀ v : n × n → ℂ, star v ⬝ᵥ v = 1 → ‖(WithLp.toLp 2 v : EuclideanSpace ℂ _)‖ = 1 :=
    fun v hv => by
      have h := @norm_sq_eq_re_inner ℂ _ _ _ _ (WithLp.toLp 2 v : EuclideanSpace ℂ _)
      rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, hv, RCLike.one_re] at h
      have h0 := norm_nonneg (WithLp.toLp 2 v : EuclideanSpace ℂ _)
      nlinarith
  have hpure := traceDistance_vecMulVec_eq (hnorm ψ hψψ) (hnorm φ hφφ)
  simp only [EuclideanSpace.inner_toLp_toLp, dotProduct_comm φ, hψφ,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hp.le] at hpure
  have hH : ∀ v : n × n → ℂ, (vecMulVec v (star v)).IsHermitian := fun v =>
    (posSemidef_vecMulVec_self_star v).isHermitian
  have htr : (vecMulVec ψ (star ψ)).trace = (vecMulVec φ (star φ)).trace := by
    rw [trace_vecMulVec, trace_vecMulVec, dotProduct_comm, hψψ, dotProduct_comm, hφφ]
  have hle := traceDistance_partialTraceRight_le (hH ψ) (hH φ) htr
  rw [hψ, hred, hpure] at hle
  exact hle

/-- **Binding of the unconditioned state.** Let `D` and `M` be channels (the decoder and the
cheaters' operation) and `σ` a state. If the post-selected state `P σ P` (for a projector `P`
passing with probability `p`) is binding, `D (M (P σ P)) = D (P σ P)`, then the decoded state of
`σ` itself moves by at most `2 √(1 - p)` in trace distance under `M`. -/
theorem traceDistance_map_map_le {K : Type} [Fintype K] [DecidableEq K]
    {D : KrausFamily n K} (hD : D.IsTP) {M : KrausFamily n n} (hM : M.IsTP)
    {σ P : Matrix n n ℂ} (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1) (hPH : Pᴴ = P)
    (hPP : P * P = P) (hbind : D.map (M.map (P * σ * P)) = D.map (P * σ * P)) :
    traceDistance (D.map (M.map σ)) (D.map σ) ≤ 2 * √(1 - (P * σ).trace.re) := by
  set p := (P * σ).trace.re with hpdef
  have hp0 : 0 ≤ p := by
    have h1 : (P * σ).trace = (P * σ * Pᴴ).trace := by
      rw [hPH]
      exact (by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPP] :
        (P * σ * P).trace = (P * σ).trace).symm
    have h2 := (Complex.nonneg_iff.1 (hσ.mul_mul_conjTranspose_same P).trace_nonneg).1
    rw [hpdef, h1]
    simpa using h2
  have hDMσ : (D.map (M.map σ)).PosSemidef := D.map_posSemidef (M.map_posSemidef hσ)
  have hDσ : (D.map σ).PosSemidef := D.map_posSemidef hσ
  have htDMσ : (D.map (M.map σ)).trace = 1 := by
    rw [KrausFamily.trace_map hD, KrausFamily.trace_map hM, hσ1]
  have htDσ : (D.map σ).trace = 1 := by rw [KrausFamily.trace_map hD, hσ1]
  rcases hp0.lt_or_eq with hp | hp
  · set σ' : Matrix n n ℂ := (((p⁻¹ : ℝ) : ℂ)) • (P * σ * P)
    have hgentle : traceDistance σ σ' ≤ √(1 - p) := traceDistance_conj_proj_le hσ hσ1 hPH hPP hp
    have hpσ : (P * σ).trace = (p : ℂ) := trace_proj_mul_eq_re hσ hPH hPP
    have hσ'H : σ'.IsHermitian := by
      have h := (hσ.mul_mul_conjTranspose_same P).smul
        (Complex.zero_le_real.2 (inv_nonneg.2 hp.le))
      rw [hPH] at h
      exact h.isHermitian
    have hσ't : σ'.trace = 1 := by
      rw [trace_smul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPP, hpσ, smul_eq_mul,
        ← Complex.ofReal_mul, inv_mul_cancel₀ hp.ne', Complex.ofReal_one]
    have hbind' : D.map (M.map σ') = D.map σ' := by
      simp only [σ', map_smul, hbind]
    have hσH := hσ.isHermitian
    have hc1 : traceDistance (D.map (M.map σ)) (D.map (M.map σ')) ≤ √(1 - p) := by
      refine (D.traceDistance_map_le hD (M.isHermitian_map hσH) (M.isHermitian_map hσ'H) ?_).trans
        ((M.traceDistance_map_le hM hσH hσ'H (by rw [hσ1, hσ't])).trans hgentle)
      rw [KrausFamily.trace_map hM, KrausFamily.trace_map hM, hσ1, hσ't]
    have hc2 : traceDistance (D.map σ') (D.map σ) ≤ √(1 - p) := by
      rw [traceDistance_comm]
      exact (D.traceDistance_map_le hD hσH hσ'H (by rw [hσ1, hσ't])).trans hgentle
    have htri := QAuth.traceDistance_le_add hDMσ.isHermitian hDσ.isHermitian
      (D.isHermitian_map (M.isHermitian_map hσ'H)) (htDMσ.trans htDσ.symm)
      (by rw [KrausFamily.trace_map hD, KrausFamily.trace_map hM, hσ't, htDσ])
    rw [hbind'] at htri hc1
    linarith
  · rw [← hp, sub_zero, Real.sqrt_one, mul_one]
    exact (traceDistance_le_one hDMσ hDσ htDMσ htDσ).trans (by norm_num)

end Gentle

/-! ### The two checks bound the change of the unconditioned decoded state -/

section Unconditioned

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι]
  [DecidableEq ι] {ψ : AddChar F ℂ}

open Classical in
/-- **Verifiable quantum secret sharing binds the unconditioned state** (Crépeau-Gottesman-Smith
2002, with the gentle measurement lemma). For a CSS code over `F` with an isometry `V` onto its
code space that corrects every error on the cheaters' sites `Hᶜ`, there is a decoder `D`
recovering every encoded state such that for **every state `σ` of the shares** and **every
channel `M` of the cheaters**,
`δ(D (M σ), D σ) ≤ 2 √(ε_X + ε_Z)`,
where `ε_X` is the weight of `σ` on the words that do not agree with `C_X` on the honest sites
and `ε_Z` the same in the Fourier frame for `C_Z`: the failure weights of the two VQSS checks
(`VQSS.average_afterRounds_bad_or_fourierBad_le`). If both checks pass with high probability, the
cheaters cannot change the secret. -/
theorem traceDistance_map_map_le_of_consistent (hψ : ψ ≠ 1) (CX CZ : Submodule F (ι → F))
    (H : Finset ι) {K : Type} [Fintype K] [DecidableEq K] [Nonempty K]
    {V : Matrix (ι → F) K ℂ} (hVV : Vᴴ * V = 1)
    (hV : V * Vᴴ = diagProj (fun x => x ∈ CX) * fourierDiag ψ (fun y => y ∈ CZ))
    (hC : QCode.Corrects (LinearMap.range V.mulVecLin) (supportedSet (A := F) Hᶜ)) :
    ∃ D : KrausFamily (ι → F) K, D.IsTP ∧ (∀ ρ : Matrix K K ℂ, D.map (V * ρ * Vᴴ) = ρ) ∧
      ∀ (M : KrausFamily (ι → F) (ι → F)), M.IsTP → (∀ i, ManyBody.IsSupportedOn (M.op i) Hᶜ) →
        ∀ σ : Matrix (ι → F) (ι → F) ℂ, σ.PosSemidef → σ.trace = 1 →
          traceDistance (D.map (M.map σ)) (D.map σ) ≤
            2 * √((diagProj (fun x => ¬ AgreesOn CX H x) * σ).trace.re +
              ((fourierMat ψ)ᴴ * diagProj (fun y => ¬ AgreesOn CZ H y) * fourierMat ψ *
                σ).trace.re) := by
  obtain ⟨D, hD, hdec, hrec⟩ := exists_decoder_of_corrects hVV hC
  refine ⟨D, hD, hrec, fun M hM hMs σ hσ hσ1 => ?_⟩
  set P := diagProj (AgreesOn CX H) * fourierPassProj ψ CZ H
  have hPH : Pᴴ = P := conjTranspose_consistentProj hψ CX CZ H hV
  have hPP : P * P = P := consistentProj_mul_self hψ CX CZ H hV
  have hbind : D.map (M.map (P * σ * P)) = D.map (P * σ * P) :=
    map_map_conj_eq_map_conj hψ CX CZ H hV hD hdec hM hMs σ
  have hge := re_trace_consistentProj_ge hψ CX CZ H hV hσ
  rw [hσ1, Complex.one_re] at hge
  refine (traceDistance_map_map_le hD hM hσ hσ1 hPH hPP hbind).trans ?_
  gcongr
  linarith

end Unconditioned

end VQSS

/-! ### The doubled code -/

namespace QCode

open AccessStructure VQSS

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Type} [Fintype A] [DecidableEq A]
  {Q R : QCode (ι → A)} {k : Type} [Fintype k] [DecidableEq k]

/-- **The decoder of the doubly encoded sharing is binding** (Crépeau-Gottesman-Smith 2002).
If both levels correct `t` errors, there is one channel `D` that

* recovers every secret from its doubly encoded sharing after any operation of `t` cheaters
  (the honest-dealer correctness of `QCode.exists_decoder_doubled`), and
* for every set `B` of at most `t` cheaters, whose errors are supported on their blocks and
  their columns (`QCode.rowsCols B B`), fixes the decoded state of every sharing `Y = Π Y Π` with
  `Π` Hermitian with range in the error-encoded space of these errors: `D (M Y) = D Y` for every
  channel `M` of the cheaters. -/
theorem exists_decoder_doubled_binding [Nonempty k] (U : Encoder Q k) (V : Encoder R A)
    {t : ℕ} (hQ : DistGE (X := fun _ : ι ↦ A) Q (2 * t + 1))
    (hR : DistGE (X := fun _ : ι ↦ A) R (2 * t + 1)) :
    ∃ D : KrausFamily ((Σ _ : ι, ι) → A) k, D.IsTP ∧
      (∀ N : KrausFamily ((Σ _ : ι, ι) → A) ((Σ _ : ι, ι) → A), N.IsTP →
        (∀ i, N.op i ∈ Submodule.span ℂ (cheaterErrors ι A t)) →
        ∀ ρ : Matrix k k ℂ,
          D.map (N.map ((U.doubled V).toMatrix * ρ * (U.doubled V).toMatrixᴴ)) = ρ) ∧
      ∀ B : Finset ι, B.card ≤ t →
        ∀ M : KrausFamily ((Σ _ : ι, ι) → A) ((Σ _ : ι, ι) → A), M.IsTP →
          (∀ i, ManyBody.IsSupportedOn (M.op i) (rowsCols B B)) →
          ∀ P : Matrix ((Σ _ : ι, ι) → A) ((Σ _ : ι, ι) → A) ℂ, Pᴴ = P →
            (∀ x, P *ᵥ x ∈ errorSpace (U.doubled V).toMatrix (supportedSet (rowsCols B B))) →
            ∀ Y, P * Y * P = Y → D.map (M.map Y) = D.map Y := by
  obtain ⟨D, hD⟩ := ((U.doubled V).isQECC_iff (𝓔 := cheaterErrors ι A t)).mpr
    (corrects_doubled hQ V hR)
  refine ⟨D, hD.isTP, fun N hN hmem ρ => hD.map_map_eq (U.doubled V).isometry hN hmem ρ,
    fun B hB M hM hMs P hPH hP Y hY => ?_⟩
  refine map_map_eq_map_of_mem_errorSpace hD.isTP (fun E hE l => ?_) hM
    (fun i E hE => mul_mem_supportedSet (hMs i) hE) hPH hP hY
  exact hD.exists_scalar ⟨B, B, hB, hB, hE⟩ l

end QCode

namespace FieldStabCode

open QCode VQSS

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod p) F] {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → F}

/-- **Verifiable quantum secret sharing with polynomial codes: a binding decoder.** For
`n ≥ 4 t + 1` players and the polynomial code with parameters `(n, 2 t + 1, 1)` at both levels,
there are encoders and one decoding channel `D` that recovers the secret after any operation of
`t` cheaters on an honest sharing, and that is binding for every set of at most `t` cheaters on
every sharing supported on the code space with their errors applied. -/
theorem exists_vqss_binding (hinj : Function.Injective α) (h0 : ∀ i, α i ≠ 0) {t : ℕ}
    (hn : 4 * t + 1 ≤ Fintype.card ι) :
    ∃ (U V : Encoder (polynomialCode (p := p) α h0 (2 * t + 1) 1 (by omega)).codeSpace F)
      (D : KrausFamily ((Σ _ : ι, ι) → F) F), D.IsTP ∧
      (∀ N : KrausFamily ((Σ _ : ι, ι) → F) ((Σ _ : ι, ι) → F), N.IsTP →
        (∀ i, N.op i ∈ Submodule.span ℂ (cheaterErrors ι F t)) →
        ∀ ρ : Matrix F F ℂ,
          D.map (N.map ((U.doubled V).toMatrix * ρ * (U.doubled V).toMatrixᴴ)) = ρ) ∧
      ∀ B : Finset ι, B.card ≤ t →
        ∀ M : KrausFamily ((Σ _ : ι, ι) → F) ((Σ _ : ι, ι) → F), M.IsTP →
          (∀ i, ManyBody.IsSupportedOn (M.op i) (rowsCols B B)) →
          ∀ P : Matrix ((Σ _ : ι, ι) → F) ((Σ _ : ι, ι) → F) ℂ, Pᴴ = P →
            (∀ x, P *ᵥ x ∈ errorSpace (U.doubled V).toMatrix (supportedSet (rowsCols B B))) →
            ∀ Y, P * Y * P = Y → D.map (M.map Y) = D.map Y := by
  obtain ⟨M, hM, hQM⟩ := QCode.exists_isometry_range_eq_of_card (k := F)
    (polynomialCode (p := p) α h0 (2 * t + 1) 1 (by omega)).codeSpace
    (finrank_polynomialCode_threshold hinj h0 (by omega) (by omega))
  let U : Encoder (polynomialCode (p := p) α h0 (2 * t + 1) 1 (by omega)).codeSpace F :=
    ⟨M, hM, hQM⟩
  have hd := distGE_polynomialCode_vqss (p := p) hinj h0 hn
  obtain ⟨D, hD, hrec, hbind⟩ := exists_decoder_doubled_binding U U hd hd
  exact ⟨U, U, D, hD, hrec, hbind⟩

end FieldStabCode
