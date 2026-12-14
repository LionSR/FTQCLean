/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Recovery
import QICLean.Channel.KrausMap.KrausFamilyComp
import QICLean.Channel.KrausMap.KrausFamilyMixture
import QICLean.ManyBody.Sites.Product.ProductFamily
import FTQCLean.Quantum.Code.Singleton
import QICLean.Algebra.PartialTrace

/-!
# Error correction through the environment: complementary channels and decoupling

The information-theoretic view of quantum error correction (Gottesman, Section 9.3) replaces
the list of errors of Theorem 2.7 by a channel `F`, purified into an isometry `V` from the
logical system `L` into the output `Q` and an environment `E`. Discarding `Q` instead of `E`
gives the *complementary channel* `F̂ : L → E` (Definition 9.6). The algebraic content of the
section is that error correction is possible exactly when the environment learns nothing:
`F̂` sends every state to one fixed state. Equivalently, when `L` starts maximally entangled
with a reference system `R`, the final joint state of `R` and `E` is a product state. These
are the two steps of the proof of Theorem 9.5; the entropic statement itself, with the
coherent information, is in `FTQCLean.Quantum.Code.CoherentInfo`.

The book's proof ends with the remark that discarding `E` is an erasure, and invokes the
erasure form of the error-correction conditions (Proposition 2.12). Conversely, the erasure of
a set `S` of sites is the channel that traces out `S`; its complementary channel is the reduced
state on `S`. So Proposition 2.12 is the special case of the main theorem here in which the
environment is a set of sites: the sites outside `S` can restore the encoded state exactly
when the reduced state on `S` carries no logical information. Two sets of sites cannot both
carry the whole of the logical information: a code from which both `S` and its complement can
be restored has dimension at most one (no-cloning).

The channels are finite Kraus families `KrausFamily α β`; the environment of a family is its
index type `K.Index`, and the Stinespring isometry `V (y, a) x = K_a y x` lands in
`β × K.Index`.

Source: Gottesman, Section 9.3: Definition 9.6 (p. 153), Theorem 9.5 and its proof
(pp. 154-155, equations (9.40), (9.41)); Section 2.5: Theorem 2.7 (p. 36),
Proposition 2.12 (p. 40).

## Main definitions

* `KrausFamily.complementary K`: the complementary channel `ρ ↦ (tr (K_a ρ K_bᴴ))_{a b}`.
* `KrausFamily.complementaryFamily K`: Kraus operators for the complementary channel.
* `KrausFamily.stinespring K`: the Stinespring isometry `L → Q ⊗ E` of a Kraus family.
* `KrausFamily.precomp N U`: the channel `N` applied after the encoder `U`.
* `KrausFamily.outputPurification F ψ`: the pure state `(1_R ⊗ V) ψ` of `R ⊗ E ⊗ Q`.
* `KrausFamily.refEnvState F ψ`: its reduced state on the reference and the environment.
* `maxEntangled e`: the maximally entangled state of `L` with a reference containing it.
* `KrausFamily.traceOut S`: the erasure of the sites of `S`, as a channel tracing them out.

## Main statements

* `KrausFamily.partialTraceRight_stinespring_conj`, `partialTraceLeft_stinespring_conj`:
  discarding the environment gives the channel, discarding the output the complementary
  channel (Definition 9.6).
* `KrausFamily.complementary_eq_trace_smul_iff`: the environment receives a fixed state
  exactly when all `K_bᴴ K_a` are scalar.
* `KrausFamily.isQECCWith_of_map_map_eq`: a channel that inverts `N` on encoded states is a
  decoder in the sense of Definition 2.1.
* `KrausFamily.exists_recovery_iff_complementary`: **a channel can be inverted exactly when
  its complementary channel is constant** (Theorem 9.5, algebraic form).
* `KrausFamily.exists_recovery_precomp_iff_complementary`, `QCode.corrects_iff_complementary`:
  the same for a code: the Knill–Laflamme conditions hold exactly when the environment learns
  nothing about the codeword.
* `QCode.corrects_iff_complementary_eq`: the environment receives the same state from every
  normalized codeword.
* `KrausFamily.exists_recovery_iff_refEnvState_maxEntangled`,
  `KrausFamily.exists_recovery_iff_forall_refEnvState`: **decoupling**: the reference and the
  environment end in a product state, for the maximally entangled input or for every input,
  exactly when the channel can be inverted (proof of Theorem 9.5, equation (9.41)).
* `KrausFamily.complementary_traceOut`: the complementary channel of the erasure of `S` is the
  reduced state on `S`.
* `QCode.corrects_traceOut_iff_detects`: Proposition 2.12 as a consequence of the
  complementary-channel criterion.
* `QCode.exists_recovery_traceOut_iff`: the sites outside `S` can restore the code exactly when
  the reduced state on `S` is the same for all codewords.
* `QCode.finrank_le_one_of_detects_compl`: `S` and its complement cannot both be erased and
  restored unless the code has dimension at most one; `QCode.card_lt_of_threshold`: in a
  threshold scheme in which any `t` sites restore the code, there are fewer than `2 t` sites.
-/

open Matrix
open scoped ComplexOrder Kronecker

namespace KrausFamily

section Complementary

variable {α β : Type}

/-- The **complementary channel** of a Kraus family (Gottesman, Definition 9.6, p. 153): with
the environment labelled by the index type of the family, it sends `ρ` to the matrix with
entries `tr (K_a ρ K_bᴴ)`. It is the result of applying the Stinespring isometry and discarding
the output system, `KrausFamily.partialTraceLeft_stinespring_conj`. -/
noncomputable def complementary [Fintype α] [Fintype β] (K : KrausFamily α β) :
    Matrix α α ℂ →ₗ[ℂ] Matrix K.Index K.Index ℂ where
  toFun ρ := of fun a b ↦ (K.op a * ρ * (K.op b)ᴴ).trace
  map_add' ρ σ := by
    ext a b
    simp [Matrix.mul_add, Matrix.add_mul, trace_add]
  map_smul' c ρ := by
    ext a b
    simp [trace_smul]

theorem complementary_apply [Fintype α] [Fintype β] (K : KrausFamily α β) (ρ : Matrix α α ℂ)
    (a b : K.Index) :
    K.complementary ρ a b = (K.op a * ρ * (K.op b)ᴴ).trace :=
  rfl

/-- The entry `(a, b)` of the complementary channel is the trace pairing of `ρ` with the
product `K_bᴴ K_a` of two Kraus operators. -/
theorem complementary_apply_eq_trace_mul [Fintype α] [Fintype β] (K : KrausFamily α β)
    (ρ : Matrix α α ℂ) (a b : K.Index) :
    K.complementary ρ a b = ((K.op b)ᴴ * K.op a * ρ).trace := by
  rw [complementary_apply, trace_mul_comm, ← Matrix.mul_assoc]

/-- Kraus operators for the complementary channel: one for each basis state `y` of the output,
`C_y = ∑_a |a⟩⟨y| K_a`. -/
def complementaryFamily [Fintype β] (K : KrausFamily α β) : KrausFamily α K.Index :=
  ⟨β, fun y ↦ of fun a x ↦ K.op a y x⟩

@[simp]
theorem complementaryFamily_op_apply [Fintype β] (K : KrausFamily α β) (y : β) (a : K.Index)
    (x : α) :
    K.complementaryFamily.op y a x = K.op a y x :=
  rfl

/-- The complementary channel is the map of the family `complementaryFamily`; in particular it
is completely positive. -/
theorem map_complementaryFamily [Fintype α] [Fintype β] (K : KrausFamily α β)
    (ρ : Matrix α α ℂ) : K.complementaryFamily.map ρ = K.complementary ρ := by
  ext a b
  rw [map_apply, complementary_apply, Matrix.sum_apply, trace]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [Matrix.mul_apply, conjTranspose_apply]
  rfl

/-- The complementary channel of a quantum channel is a quantum channel. -/
theorem IsTP.complementaryFamily [Fintype β] [DecidableEq α] {K : KrausFamily α β} (h : K.IsTP) :
    K.complementaryFamily.IsTP := by
  rw [isTP_iff_effect_eq_one] at h ⊢
  rw [← h]
  ext x x'
  simp only [effect, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply]
  exact Finset.sum_comm

/-- The complementary channel of a quantum channel preserves the trace. -/
theorem trace_complementary [Fintype α] [Fintype β] [DecidableEq α] {K : KrausFamily α β}
    (h : K.IsTP)
    (ρ : Matrix α α ℂ) : (K.complementary ρ).trace = ρ.trace := by
  rw [← map_complementaryFamily, trace_map h.complementaryFamily]

/-- The Stinespring isometry of a Kraus family, from `α` into the output `β` together with the
environment `K.Index`: `V (y, a) x = K_a y x`, that is, `V ψ = ∑_a K_a ψ ⊗ |a⟩`
(Gottesman, Definition 9.6, p. 153: the purification `U` of the channel). -/
def stinespring (K : KrausFamily α β) : Matrix (β × K.Index) α ℂ :=
  of fun p x ↦ K.op p.2 p.1 x

@[simp]
theorem stinespring_apply (K : KrausFamily α β) (y : β) (a : K.Index) (x : α) :
    K.stinespring (y, a) x = K.op a y x :=
  rfl

/-- `Vᴴ V` is the effect `∑ K_aᴴ K_a` of the family. -/
theorem conjTranspose_stinespring_mul [Fintype β] (K : KrausFamily α β) :
    K.stinespringᴴ * K.stinespring = K.effect := by
  ext x x'
  simp only [effect, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, stinespring_apply,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- The Stinespring operator of a quantum channel is an isometry. -/
theorem IsTP.stinespring_isometry [Fintype β] [DecidableEq α] {K : KrausFamily α β} (h : K.IsTP) :
    K.stinespringᴴ * K.stinespring = 1 := by
  rw [conjTranspose_stinespring_mul]
  exact h

/-- Entries of `V ρ Vᴴ` for the Stinespring operator `V`. -/
theorem stinespring_conj_apply [Fintype α] (K : KrausFamily α β) (ρ : Matrix α α ℂ) (y y' : β)
    (a b : K.Index) :
    (K.stinespring * ρ * K.stinespringᴴ) (y, a) (y', b) =
      (K.op a * ρ * (K.op b)ᴴ) y y' := by
  simp only [Matrix.mul_apply, conjTranspose_apply, stinespring_apply]

/-- **Discarding the environment** of the Stinespring dilation gives back the channel:
`tr_E (V ρ Vᴴ) = ∑_a K_a ρ K_aᴴ`. -/
theorem partialTraceRight_stinespring_conj [Fintype α] (K : KrausFamily α β) (ρ : Matrix α α ℂ) :
    partialTraceRight (K.stinespring * ρ * K.stinespringᴴ) = K.map ρ := by
  ext y y'
  simp only [partialTraceRight_apply, stinespring_conj_apply, map_apply, Matrix.sum_apply]

/-- **Discarding the output** of the Stinespring dilation gives the complementary channel
(Gottesman, Definition 9.6, p. 153): `tr_Q (V ρ Vᴴ) = F̂ (ρ)`. -/
theorem partialTraceLeft_stinespring_conj [Fintype α] [Fintype β] (K : KrausFamily α β)
    (ρ : Matrix α α ℂ) :
    partialTraceLeft (K.stinespring * ρ * K.stinespringᴴ) = K.complementary ρ := by
  ext a b
  simp only [partialTraceLeft_apply, stinespring_conj_apply, complementary_apply, trace,
    diag_apply]

end Complementary

section Constant

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]

/-- A matrix `M` whose trace pairing with every `ρ` is `c tr ρ` is `c • 1`. -/
theorem eq_smul_one_of_forall_trace_mul (M : Matrix α α ℂ) (c : ℂ)
    (h : ∀ ρ : Matrix α α ℂ, (M * ρ).trace = c * ρ.trace) : M = c • 1 := by
  ext i j
  have hij := h (Matrix.single j i 1)
  simp only [trace_mul_single, MulOpposite.op_one, one_smul] at hij
  rw [hij, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hji : i = j
  · subst hji
    rw [trace_single_eq_same, ite_eq_left rfl]
  · rw [trace_single_eq_of_ne (h := Ne.symm hji), ite_eq_right hji]

/-- **The environment receives a fixed state** exactly when the products of Kraus operators are
scalar: `F̂ (ρ) = (tr ρ) ω` for every `ρ` if and only if `K_bᴴ K_a = ω_{a b} 1` for all `a`,
`b` (Gottesman, proof of Theorem 9.5, p. 155, in the language of Theorem 2.7). -/
theorem complementary_eq_trace_smul_iff (K : KrausFamily α β)
    (ω : Matrix K.Index K.Index ℂ) :
    (∀ ρ, K.complementary ρ = ρ.trace • ω) ↔ ∀ a b, (K.op b)ᴴ * K.op a = ω a b • 1 := by
  constructor
  · intro h a b
    refine eq_smul_one_of_forall_trace_mul _ _ fun ρ ↦ ?_
    have := congrFun (congrFun (h ρ) a) b
    rw [complementary_apply_eq_trace_mul, Matrix.smul_apply, smul_eq_mul] at this
    rw [this, mul_comm]
  · intro h ρ
    ext a b
    rw [complementary_apply_eq_trace_mul, h, Matrix.smul_mul, Matrix.one_mul, trace_smul,
      Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

/-- The complementary channel is constant on states exactly when every product `K_aᴴ K_b` of
two Kraus operators is a scalar matrix. -/
theorem exists_complementary_eq_iff (K : KrausFamily α β) :
    (∃ ω : Matrix K.Index K.Index ℂ, ∀ ρ, K.complementary ρ = ρ.trace • ω) ↔
      ∀ a b, ∃ c : ℂ, (K.op a)ᴴ * K.op b = c • 1 := by
  constructor
  · rintro ⟨ω, hω⟩ a b
    exact ⟨ω b a, (complementary_eq_trace_smul_iff K ω).mp hω b a⟩
  · intro h
    choose c hc using h
    exact ⟨of fun a b ↦ c b a, (complementary_eq_trace_smul_iff K _).mpr fun a b ↦ hc b a⟩

end Constant

section Recovery

variable {n m k : Type}

/-- The channel `N` applied after the encoder `U`: the Kraus family `N_a U`. This is the
channel `F = E ∘ U` of Gottesman, p. 155, the remark after Theorem 9.5. -/
def precomp [Fintype n] (N : KrausFamily n m) (U : Matrix n k ℂ) : KrausFamily k m :=
  ⟨N.Index, fun a ↦ N.op a * U⟩

@[simp]
theorem precomp_op [Fintype n] (N : KrausFamily n m) (U : Matrix n k ℂ) (a : (N.precomp U).Index) :
    (N.precomp U).op a = N.op a * U :=
  rfl

instance [Fintype n] {N : KrausFamily n m} {U : Matrix n k ℂ} [h : DecidableEq N.Index] :
    DecidableEq (N.precomp U).Index :=
  h

theorem map_precomp [Fintype n] [Fintype k] (N : KrausFamily n m) (U : Matrix n k ℂ)
    (ρ : Matrix k k ℂ) : (N.precomp U).map ρ = N.map (U * ρ * Uᴴ) := by
  change ∑ a : N.Index, (N.op a * U) * ρ * (N.op a * U)ᴴ = ∑ a, N.op a * (U * ρ * Uᴴ) * (N.op a)ᴴ
  simp only [conjTranspose_mul, Matrix.mul_assoc]

theorem complementary_precomp [Fintype n] [Fintype m] [Fintype k] (N : KrausFamily n m)
    (U : Matrix n k ℂ) (ρ : Matrix k k ℂ) :
    (N.precomp U).complementary ρ = N.complementary (U * ρ * Uᴴ) := by
  ext a b
  change ((N.op a * U) * ρ * (N.op b * U)ᴴ).trace = (N.op a * (U * ρ * Uᴴ) * (N.op b)ᴴ).trace
  simp only [conjTranspose_mul, Matrix.mul_assoc]

variable [Fintype n] [Fintype m] [Fintype k]

omit [Fintype k] in
/-- A quantum channel after an isometric encoder is a quantum channel. -/
theorem IsTP.precomp [DecidableEq n] [DecidableEq k] {N : KrausFamily n m} (hN : N.IsTP)
    {U : Matrix n k ℂ} (hU : Uᴴ * U = 1) : (N.precomp U).IsTP := by
  have hN' : ∑ a, (N.op a)ᴴ * N.op a = 1 := hN
  change ∑ a, (N.op a * U)ᴴ * (N.op a * U) = 1
  simp only [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_sum]
  simp only [← Matrix.mul_assoc, ← Matrix.sum_mul, hN', Matrix.mul_one, hU]

omit [Fintype n] [Fintype m] [Fintype k] in
/-- The projector onto `c ψ` is `|c|²` times the projector onto `ψ`. -/
theorem vecMulVec_smul_star_smul (c : ℂ) (ψ : k → ℂ) :
    vecMulVec (c • ψ) (star (c • ψ)) = (c * star c) • vecMulVec ψ (star ψ) := by
  ext i j
  simp only [vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_smul,
    Matrix.smul_apply]
  ring

variable [DecidableEq m]

/-- **A left inverse on encoded states is a decoder** (Gottesman, Definition 2.1, p. 31): if
the quantum channel `D` undoes the channel `N` on every encoded matrix, `D (N (U ρ Uᴴ)) = ρ`,
then `D` decodes `U` against the Kraus operators of `N`. Each corrupted encoded projector
`N_a U |ψ⟩⟨ψ| Uᴴ N_aᴴ` is a summand of `D⁻¹`'s preimage of `|ψ⟩⟨ψ|`, so `D` sends it to a
multiple of `|ψ⟩⟨ψ|`. -/
theorem isQECCWith_of_map_map_eq {U : Matrix n k ℂ} {N : KrausFamily n m}
    {D : KrausFamily m k} (hD : D.IsTP) (h : ∀ ρ, D.map (N.map (U * ρ * Uᴴ)) = ρ) :
    IsQECCWith U D (Set.range N.op) := by
  refine ⟨hD, ?_⟩
  rintro _ ⟨a, rfl⟩ ψ
  let v : N.Index × D.Index → k → ℂ := fun p ↦ (D.op p.2 * N.op p.1 * U) *ᵥ ψ
  have key : ∑ p, vecMulVec (v p) (star (v p)) = (1 : ℂ) • vecMulVec ψ (star ψ) := by
    rw [one_smul]
    conv_rhs => rw [← h (vecMulVec ψ (star ψ))]
    rw [map_apply N, map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [v, vecMulVec_mulVec_star, conjTranspose_mul, Matrix.mul_assoc]
  choose s hs using exists_smul_of_sum_vecMulVec_eq key
  refine ⟨∑ j, s (a, j) * star (s (a, j)), ?_⟩
  rw [map_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← vecMulVec_mulVec_star, mulVec_mulVec, mulVec_mulVec]
  exact (congrArg (fun w ↦ vecMulVec w (star w)) (hs (a, j))).trans
    (vecMulVec_smul_star_smul _ _)

variable [DecidableEq n] [DecidableEq k]

/-- **Recovery and the error-correction conditions**: for an isometric encoder `U` and a
quantum channel `N`, a quantum channel `D` with `D (N (U ρ Uᴴ)) = ρ` for every `ρ` exists
exactly when the code `range U` satisfies the error-correction conditions for the Kraus
operators of `N` (Gottesman, Theorem 2.7, p. 36, and the remark after Theorem 9.5, p. 155:
"the condition that there exists `G` such that `G ∘ F = I` is immediately equivalent to the
definition of a QECC for the case where the set of possible errors is just the set of Kraus
operators of the channel"). -/
theorem exists_recovery_iff_corrects [Nonempty k] {U : Matrix n k ℂ} (hU : Uᴴ * U = 1)
    {N : KrausFamily n m} (hN : N.IsTP) :
    (∃ D : KrausFamily m k, D.IsTP ∧ ∀ ρ, D.map (N.map (U * ρ * Uᴴ)) = ρ) ↔
      QCode.Corrects (LinearMap.range U.mulVecLin) (Set.range N.op) := by
  constructor
  · rintro ⟨D, hD, h⟩
    exact IsQECC.corrects hU ⟨D, isQECCWith_of_map_map_eq hD h⟩
  · intro h
    obtain ⟨D, hD⟩ := h.isQECC hU
    exact ⟨D, hD.isTP, hD.map_map_eq hU hN fun i ↦ Submodule.subset_span ⟨i, rfl⟩⟩

omit [DecidableEq m] [DecidableEq n] in
/-- **The error-correction conditions say that the environment learns nothing**
(Gottesman, Section 9.3, proof of Theorem 9.5, p. 155): the range of the isometry `U`
satisfies the conditions for the Kraus operators of `N` exactly when the complementary channel
of `N` sends every encoded matrix `U ρ Uᴴ` to `(tr ρ) ω` for one fixed `ω`. -/
theorem corrects_range_iff_complementary {U : Matrix n k ℂ} (hU : Uᴴ * U = 1)
    (N : KrausFamily n m) :
    QCode.Corrects (LinearMap.range U.mulVecLin) (Set.range N.op) ↔
      ∃ ω : Matrix N.Index N.Index ℂ, ∀ ρ, N.complementary (U * ρ * Uᴴ) = ρ.trace • ω := by
  rw [QCode.corrects_range_iff hU]
  simp only [Set.forall_mem_range]
  have hprod : ∀ a b, ((N.precomp U).op a)ᴴ * (N.precomp U).op b =
      Uᴴ * ((N.op a)ᴴ * N.op b) * U := fun a b ↦
    show (N.op a * U)ᴴ * (N.op b * U) = _ by simp only [conjTranspose_mul, Matrix.mul_assoc]
  constructor
  · intro h
    obtain ⟨ω, hω⟩ := (exists_complementary_eq_iff (N.precomp U)).mpr fun a b ↦ by
      rw [hprod]
      exact h a b
    exact ⟨ω, fun ρ ↦ by rw [← complementary_precomp]; exact hω ρ⟩
  · rintro ⟨ω, hω⟩ a b
    have h := (exists_complementary_eq_iff (N.precomp U)).mp
      ⟨ω, fun ρ ↦ by rw [complementary_precomp]; exact hω ρ⟩ a b
    obtain ⟨c, hc⟩ := h
    exact ⟨c, (hprod a b).symm.trans hc⟩

/-- **Theorem 9.5, algebraic form, for a code** (Gottesman, Section 9.3, p. 155): for an
isometric encoder `U` and a quantum channel `N`, the encoded states can be restored after `N`
exactly when the environment of `N` ends in a state that does not depend on the encoded
state. -/
theorem exists_recovery_precomp_iff_complementary [Nonempty k] {U : Matrix n k ℂ}
    (hU : Uᴴ * U = 1) {N : KrausFamily n m} (hN : N.IsTP) :
    (∃ D : KrausFamily m k, D.IsTP ∧ ∀ ρ, D.map (N.map (U * ρ * Uᴴ)) = ρ) ↔
      ∃ ω : Matrix N.Index N.Index ℂ, ∀ ρ, N.complementary (U * ρ * Uᴴ) = ρ.trace • ω := by
  rw [exists_recovery_iff_corrects hU hN, corrects_range_iff_complementary hU]

omit [DecidableEq n] in
/-- **Theorem 9.5, algebraic form** (Gottesman, Section 9.3, p. 155, equation (9.41) and the
paragraph after it): a quantum channel `F : L → Q` on a nonempty logical system has a left
inverse `G` with `G ∘ F = I` if and only if its complementary channel `F̂` is constant on
states, `F̂ (ρ) = (tr ρ) ω`: the environment receives no information about the input. -/
theorem exists_recovery_iff_complementary [Nonempty k] {F : KrausFamily k m} (hF : F.IsTP) :
    (∃ G : KrausFamily m k, G.IsTP ∧ ∀ ρ, G.map (F.map ρ) = ρ) ↔
      ∃ ω : Matrix F.Index F.Index ℂ, ∀ ρ, F.complementary ρ = ρ.trace • ω := by
  have h := exists_recovery_precomp_iff_complementary (U := (1 : Matrix k k ℂ))
    (by rw [conjTranspose_one, Matrix.one_mul]) hF
  simpa only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using h

end Recovery

section Decoupling

/-! ### The reference system and decoupling

Following the proof of Theorem 9.5, the logical system `L` starts in a pure state `ψ` jointly
with a reference system `R`; the channel `F` is applied through its Stinespring isometry,
which produces a pure state of `R`, the environment `E` and the output `Q`. -/

variable {R k m : Type} [Fintype k] [Fintype m]

/-- The output purification `(1_R ⊗ V) ψ` of a pure input `ψ` of the reference `R` and the
logical system, where `V` is the Stinespring isometry of `F`: a pure state of `R`, the
environment `E = F.Index` and the output `Q`, arranged as `(R × E) × Q`
(Gottesman, proof of Theorem 9.5, p. 155: the state `σ = (I ⊗ V)(ρ)`). -/
def outputPurification (F : KrausFamily k m) (ψ : R × k → ℂ) : (R × F.Index) × m → ℂ :=
  fun p ↦ ∑ x, F.op p.1.2 p.2 x * ψ (p.1.1, x)

/-- The reduced state `σ_{RE}` of the reference and the environment after the channel
(Gottesman, proof of Theorem 9.5, p. 155, equation (9.41)). -/
noncomputable def refEnvState (F : KrausFamily k m) (ψ : R × k → ℂ) :
    Matrix (R × F.Index) (R × F.Index) ℂ :=
  partialTraceRight (vecMulVec (F.outputPurification ψ) (star (F.outputPurification ψ)))

/-- Entries of `σ_{RE}`: `σ_{RE} ((r, a), (r', b)) = ∑ ψ(r, x) ψ(r', x')* (K_bᴴ K_a)_{x' x}`. -/
theorem refEnvState_apply (F : KrausFamily k m) (ψ : R × k → ℂ) (r r' : R)
    (a b : F.Index) :
    F.refEnvState ψ (r, a) (r', b) =
      ∑ x, ∑ x', ψ (r, x) * star (ψ (r', x')) * ((F.op b)ᴴ * F.op a) x' x := by
  simp only [refEnvState, partialTraceRight_apply, vecMulVec_apply, Pi.star_apply,
    outputPurification, star_sum, star_mul']
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.mul_apply, conjTranspose_apply]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  ring

omit [Fintype m] in
/-- **The output system receives the channel**: tracing the reference and the environment out
of the output purification gives `F (ψ_L)`, where `ψ_L` is the reduced input on `L`. -/
theorem partialTraceLeft_outputPurification [Fintype R] (F : KrausFamily k m)
    (ψ : R × k → ℂ) :
    partialTraceLeft (vecMulVec (F.outputPurification ψ) (star (F.outputPurification ψ))) =
      F.map (partialTraceLeft (vecMulVec ψ (star ψ))) := by
  ext y y'
  simp only [partialTraceLeft_apply, vecMulVec_apply, Pi.star_apply, outputPurification,
    star_sum, star_mul', map_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.mul_apply, conjTranspose_apply,
    partialTraceLeft_apply, vecMulVec_apply, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  conv_lhs => enter [2, x]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun x _ ↦
    Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- **The reference is untouched**: for a quantum channel the reduced state of `σ_{RE}` on
`R` is the reduced input state on `R`. -/
theorem partialTraceRight_refEnvState [DecidableEq k] {F : KrausFamily k m} (hF : F.IsTP)
    (ψ : R × k → ℂ) :
    partialTraceRight (F.refEnvState ψ) = partialTraceRight (vecMulVec ψ (star ψ)) := by
  have hF' : ∑ a, (F.op a)ᴴ * F.op a = 1 := hF
  ext r r'
  simp only [partialTraceRight_apply, refEnvState_apply, vecMulVec_apply, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, ← Matrix.sum_apply, hF', Matrix.one_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The environment receives the complementary channel**: the reduced state of `σ_{RE}` on
`E` is `F̂ (ψ_L)`. -/
theorem partialTraceLeft_refEnvState [Fintype R] (F : KrausFamily k m) (ψ : R × k → ℂ) :
    partialTraceLeft (F.refEnvState ψ) =
      F.complementary (partialTraceLeft (vecMulVec ψ (star ψ))) := by
  ext a b
  rw [complementary_apply_eq_trace_mul, trace_mul_comm]
  simp only [partialTraceLeft_apply, refEnvState_apply, trace, diag_apply,
    Matrix.mul_apply (M := partialTraceLeft (vecMulVec ψ (star ψ))), vecMulVec_apply, Pi.star_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]

/-- The trace of `σ_{RE}` is the squared length of the input, for a quantum channel. -/
theorem trace_refEnvState [Fintype R] [DecidableEq k] {F : KrausFamily k m} (hF : F.IsTP)
    (ψ : R × k → ℂ) : (F.refEnvState ψ).trace = star ψ ⬝ᵥ ψ := by
  rw [← trace_partialTraceRight, partialTraceRight_refEnvState hF, trace_partialTraceRight,
    trace_vecMulVec, dotProduct_comm]

/-- If every product `K_bᴴ K_a` is the scalar `ω_{a b}`, then for every input `ψ` the joint
state of the reference and the environment is the product `ψ_R ⊗ ω`. -/
theorem refEnvState_eq_kronecker_of_forall (F : KrausFamily k m) [DecidableEq k]
    {ω : Matrix F.Index F.Index ℂ} (hω : ∀ a b, (F.op b)ᴴ * F.op a = ω a b • 1)
    (ψ : R × k → ℂ) :
    F.refEnvState ψ = partialTraceRight (vecMulVec ψ (star ψ)) ⊗ₖ ω := by
  ext ⟨r, a⟩ ⟨r', b⟩
  rw [refEnvState_apply, kroneckerMap_apply, partialTraceRight_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [hω, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, vecMulVec_apply, Pi.star_apply]

/-- **Decoupling of the reference and the environment** (Gottesman, proof of Theorem 9.5,
p. 155, equation (9.41), the direction from error correction): if the complementary channel of
the quantum channel `F` is constant on states, then for every normalized input `ψ` of the
reference and the logical system, the reference and the environment end in the product of
their reduced states, `σ_{RE} = σ_R ⊗ σ_E`. -/
theorem refEnvState_eq_kronecker_of_complementary [Fintype R] [DecidableEq k] [Nonempty k]
    {F : KrausFamily k m} (hF : F.IsTP) {ω : Matrix F.Index F.Index ℂ}
    (hω : ∀ ρ, F.complementary ρ = ρ.trace • ω) {ψ : R × k → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    F.refEnvState ψ =
      partialTraceRight (F.refEnvState ψ) ⊗ₖ partialTraceLeft (F.refEnvState ψ) := by
  have hω' := (complementary_eq_trace_smul_iff F ω).mp hω
  have hψR : (partialTraceRight (vecMulVec ψ (star ψ))).trace = 1 := by
    rw [trace_partialTraceRight, trace_vecMulVec, dotProduct_comm, hψ]
  have htrω : ω.trace = 1 := by
    have h2 := congrArg trace (hω 1)
    rw [trace_complementary hF, trace_smul, smul_eq_mul] at h2
    have hne : (1 : Matrix k k ℂ).trace ≠ 0 := by
      rw [trace_one]
      exact_mod_cast Fintype.card_ne_zero
    exact (mul_eq_left₀ hne).mp h2.symm
  rw [refEnvState_eq_kronecker_of_forall F hω', partialTraceRight_kronecker,
    partialTraceLeft_kronecker, htrω, hψR, one_smul, one_smul]

/-- The maximally entangled state of the logical system `k` with a reference system `R` that
contains a copy of it through `e`: `(1/√d) ∑_x |e x⟩ ⊗ |x⟩`, with `d` the dimension of `k`
(Gottesman, proof of Theorem 9.5, p. 155). -/
noncomputable def maxEntangled [DecidableEq R] (e : k ↪ R) : R × k → ℂ :=
  fun p ↦ if p.1 = e p.2 then (((Fintype.card k : ℝ).sqrt)⁻¹ : ℝ) else 0

omit [Fintype m] in
theorem maxEntangled_mul_star [DecidableEq R] (e : k ↪ R) (r r' : R) (x x' : k) :
    maxEntangled e (r, x) * star (maxEntangled e (r', x')) =
      if r = e x ∧ r' = e x' then ((Fintype.card k : ℂ))⁻¹ else 0 := by
  have hc : ((((Fintype.card k : ℝ).sqrt)⁻¹ : ℝ) : ℂ) *
      star ((((Fintype.card k : ℝ).sqrt)⁻¹ : ℝ) : ℂ) = ((Fintype.card k : ℂ))⁻¹ := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_inv, Complex.ofReal_natCast]
  simp only [maxEntangled]
  split_ifs <;> simp_all

omit [Fintype m] in
/-- The maximally entangled state is normalized. -/
theorem star_maxEntangled_dotProduct [Fintype R] [DecidableEq R] [Nonempty k] (e : k ↪ R) :
    star (maxEntangled e) ⬝ᵥ maxEntangled e = 1 := by
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Pi.star_apply, mul_comm (star _), maxEntangled_mul_star, and_self,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have : (Fintype.card k : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

omit [Fintype m] in
/-- The reduced state on `L` of the maximally entangled state is maximally mixed. -/
theorem partialTraceLeft_maxEntangled [Fintype R] [DecidableEq R] [DecidableEq k]
    (e : k ↪ R) :
    partialTraceLeft (vecMulVec (maxEntangled e) (star (maxEntangled e))) =
      ((Fintype.card k : ℂ))⁻¹ • 1 := by
  ext x x'
  simp only [partialTraceLeft_apply, vecMulVec_apply, Pi.star_apply, maxEntangled_mul_star,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hxx : x = x'
  · subst hxx
    simp
  · rw [ite_eq_right hxx]
    refine Finset.sum_eq_zero fun r _ ↦ ite_eq_right ?_
    rintro ⟨rfl, h⟩
    exact hxx (e.injective h)

omit [Fintype m] in
/-- The reduced state on `R` of the maximally entangled state, on the copy of `L`. -/
theorem partialTraceRight_maxEntangled_apply [DecidableEq R] [DecidableEq k] (e : k ↪ R)
    (x x' : k) :
    partialTraceRight (vecMulVec (maxEntangled e) (star (maxEntangled e))) (e x) (e x') =
      if x = x' then ((Fintype.card k : ℂ))⁻¹ else 0 := by
  rw [partialTraceRight_apply, Finset.sum_eq_single x]
  · simp only [vecMulVec_apply, Pi.star_apply, maxEntangled_mul_star]
    simp [e.injective.eq_iff, eq_comm]
  · intro y _ hy
    simp only [vecMulVec_apply, Pi.star_apply, maxEntangled_mul_star]
    simp [e.injective.eq_iff, Ne.symm hy]
  · simp

/-- Entries of `σ_{RE}` for the maximally entangled input: `(1/d) (K_bᴴ K_a)_{x' x}`. -/
theorem refEnvState_maxEntangled_apply [DecidableEq R] (F : KrausFamily k m) (e : k ↪ R)
    (x x' : k) (a b : F.Index) :
    F.refEnvState (maxEntangled e) (e x, a) (e x', b) =
      ((Fintype.card k : ℂ))⁻¹ * ((F.op b)ᴴ * F.op a) x' x := by
  rw [refEnvState_apply, Finset.sum_eq_single x, Finset.sum_eq_single x']
  · simp only [maxEntangled_mul_star]
    simp
  · intro y _ hy
    simp only [maxEntangled_mul_star]
    simp [e.injective.eq_iff, Ne.symm hy]
  · simp
  · intro y _ hy
    refine Finset.sum_eq_zero fun y' _ ↦ ?_
    simp only [maxEntangled_mul_star]
    simp [e.injective.eq_iff, Ne.symm hy]
  · simp

/-- **Decoupling for the maximally entangled input forces correctability** (Gottesman, proof
of Theorem 9.5, p. 155: "this is true for all `ρ`, and in particular it is true when `ρ` is a
maximally entangled state for `RL`"; with `L` maximally entangled, the products `K_aᴴ K_b`
are read off from `σ_{RE}`): if the reference and the environment end in a product state for
the maximally entangled input, then every `K_aᴴ K_b` is a scalar. -/
theorem forall_exists_smul_one_of_refEnvState_maxEntangled [Fintype R] [DecidableEq R]
    [DecidableEq k] [Nonempty k] {F : KrausFamily k m} (hF : F.IsTP) (e : k ↪ R)
    (h : F.refEnvState (maxEntangled e) =
      partialTraceRight (F.refEnvState (maxEntangled e)) ⊗ₖ
        partialTraceLeft (F.refEnvState (maxEntangled e))) :
    ∀ a b, ∃ c : ℂ, (F.op a)ᴴ * F.op b = c • 1 := by
  rw [partialTraceRight_refEnvState hF, partialTraceLeft_refEnvState,
    partialTraceLeft_maxEntangled] at h
  set d : ℂ := ((Fintype.card k : ℂ))⁻¹ with hd
  have hd0 : d ≠ 0 := inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero)
  intro a b
  refine ⟨d * ((F.op a)ᴴ * F.op b).trace, ?_⟩
  ext x' x
  have hx := congrFun (congrFun h (e x, b)) (e x', a)
  rw [refEnvState_maxEntangled_apply, kroneckerMap_apply, partialTraceRight_maxEntangled_apply,
    complementary_apply_eq_trace_mul, Matrix.mul_smul, Matrix.mul_one, trace_smul,
    smul_eq_mul] at hx
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hxx : x' = x
  · subst hxx
    rw [ite_eq_left rfl] at hx ⊢
    rw [mul_one]
    exact mul_left_cancel₀ hd0 hx
  · rw [ite_eq_right (Ne.symm hxx), zero_mul] at hx
    rw [ite_eq_right hxx, mul_zero]
    exact (mul_eq_zero.mp hx).resolve_left hd0

/-- **Theorem 9.5 in the decoupling form** (Gottesman, proof of Theorem 9.5, p. 155, equation
(9.41)): for a quantum channel `F` on a nonempty logical system `L` and a reference `R` that
contains a copy of `L`, the following are equivalent: `F` has a left inverse `G ∘ F = I`; the
reference and the environment end in the product of their reduced states for every normalized
pure input of `R ⊗ L`; they do so for the maximally entangled input. -/
theorem exists_recovery_iff_refEnvState_maxEntangled [Fintype R] [DecidableEq R]
    [DecidableEq k] [DecidableEq m] [Nonempty k] {F : KrausFamily k m} (hF : F.IsTP)
    (e : k ↪ R) :
    (∃ G : KrausFamily m k, G.IsTP ∧ ∀ ρ, G.map (F.map ρ) = ρ) ↔
      F.refEnvState (maxEntangled e) =
        partialTraceRight (F.refEnvState (maxEntangled e)) ⊗ₖ
          partialTraceLeft (F.refEnvState (maxEntangled e)) := by
  rw [exists_recovery_iff_complementary hF]
  constructor
  · rintro ⟨ω, hω⟩
    exact refEnvState_eq_kronecker_of_complementary hF hω (star_maxEntangled_dotProduct e)
  · intro h
    exact (exists_complementary_eq_iff F).mpr
      (forall_exists_smul_one_of_refEnvState_maxEntangled hF e h)

/-- The second form of `exists_recovery_iff_refEnvState_maxEntangled`: decoupling for every
normalized pure input (Gottesman, p. 155: "this is true for all `ρ`"). -/
theorem exists_recovery_iff_forall_refEnvState [Fintype R] [DecidableEq k] [DecidableEq m]
    [Nonempty k] {F : KrausFamily k m} (hF : F.IsTP)
    (e : k ↪ R) :
    (∃ G : KrausFamily m k, G.IsTP ∧ ∀ ρ, G.map (F.map ρ) = ρ) ↔
      ∀ ψ : R × k → ℂ, star ψ ⬝ᵥ ψ = 1 →
        F.refEnvState ψ =
          partialTraceRight (F.refEnvState ψ) ⊗ₖ partialTraceLeft (F.refEnvState ψ) := by
  constructor
  · intro h ψ hψ
    obtain ⟨ω, hω⟩ := (exists_recovery_iff_complementary hF).mp h
    exact refEnvState_eq_kronecker_of_complementary hF hω hψ
  · intro h
    classical
    exact (exists_recovery_iff_refEnvState_maxEntangled hF e).mpr
      (h _ (star_maxEntangled_dotProduct e))

end Decoupling

end KrausFamily

namespace QCode

open KrausFamily

variable {n m : Type} [Fintype n] [Fintype m]

omit [Fintype m] in
/-- A nonzero vector of a subspace is a scalar multiple `t u` of a unit vector `u` of the
subspace, with `|t|² = ⟨ψ, ψ⟩`. -/
theorem exists_unit_smul_eq {Q : QCode n} {ψ : n → ℂ} (hψ : ψ ∈ Q) (hne : ψ ≠ 0) :
    ∃ u ∈ Q, star u ⬝ᵥ u = 1 ∧ ∃ t : ℂ, ψ = t • u ∧ t * star t = star ψ ⬝ᵥ ψ := by
  set s := star ψ ⬝ᵥ ψ with hsdef
  have hs0 : 0 ≤ s := star_dotProduct_self_nonneg ψ
  have hsne : s ≠ 0 := fun h ↦ hne (star_dotProduct_self_eq_zero.mp h)
  have hsr : s = (s.re : ℂ) := Complex.eq_re_of_ofReal_le (r := 0) (by simpa using hs0)
  have hr0 : 0 < s.re := by
    have h1 : 0 ≤ s.re := (Complex.nonneg_iff.mp hs0).1
    refine lt_of_le_of_ne h1 fun h ↦ hsne ?_
    rw [hsr, ← h, Complex.ofReal_zero]
  set t : ℂ := ((√s.re : ℝ) : ℂ) with htdef
  have htt : t * t = s := by
    rw [htdef, ← Complex.ofReal_mul, Real.mul_self_sqrt hr0.le, ← hsr]
  have hst : star t = t := Complex.conj_ofReal _
  have ht : t ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at htt
    exact hsne htt.symm
  refine ⟨t⁻¹ • ψ, Q.smul_mem _ hψ, ?_, t, ?_, ?_⟩
  · rw [star_smul, smul_dotProduct, dotProduct_smul, ← hsdef, smul_eq_mul, smul_eq_mul,
      star_inv₀, hst, ← htt]
    field_simp
  · rw [smul_smul, mul_inv_cancel₀ ht, one_smul]
  · rw [hst, htt]

/-- The complementary channel on a pure state: `F̂ (|ψ⟩⟨ψ|)_{a b} = ⟨K_b ψ, K_a ψ⟩`. -/
theorem _root_.KrausFamily.complementary_vecMulVec_apply (K : KrausFamily n m) (ψ : n → ℂ)
    (a b : K.Index) :
    K.complementary (vecMulVec ψ (star ψ)) a b = star (K.op b *ᵥ ψ) ⬝ᵥ (K.op a *ᵥ ψ) := by
  rw [complementary_apply_eq_trace_mul, mul_vecMulVec, trace_vecMulVec, dotProduct_comm,
    star_mulVec_dotProduct_mulVec]

/-- **The error-correction conditions as a property of the environment** (Gottesman,
Section 9.3, proof of Theorem 9.5, p. 155, together with Theorem 2.7): a code `Q` satisfies the
error-correction conditions for the Kraus operators of `N` exactly when the complementary
channel of `N` sends every codeword `ψ` to `⟨ψ, ψ⟩ ω` for one fixed `ω`. For the erasure of a
set of sites this is Proposition 2.12, `QCode.corrects_traceOut_iff_detects`. -/
theorem corrects_iff_complementary {Q : QCode n} (N : KrausFamily n m) :
    Corrects Q (Set.range N.op) ↔
      ∃ ω : Matrix N.Index N.Index ℂ, ∀ ψ ∈ Q,
        N.complementary (vecMulVec ψ (star ψ)) = (star ψ ⬝ᵥ ψ) • ω := by
  rw [corrects_iff_diag]
  simp only [Set.forall_mem_range]
  constructor
  · intro h
    choose C hC using h
    refine ⟨of fun a b ↦ C b a, fun ψ hψ ↦ ?_⟩
    ext a b
    rw [complementary_vecMulVec_apply, hC b a ψ hψ, Matrix.smul_apply, of_apply, smul_eq_mul,
      mul_comm]
  · rintro ⟨ω, hω⟩ b a
    refine ⟨ω a b, fun ψ hψ ↦ ?_⟩
    have := congrFun (congrFun (hω ψ hψ) a) b
    rw [complementary_vecMulVec_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [this, mul_comm]

/-- **The environment sees the same state for every codeword** (Gottesman, Section 9.3, proof
of Theorem 9.5, p. 155: "the state of `E` is `ρ_E` regardless of which pure state `|ψ⟩_L` was
initially prepared"): `Q` satisfies the error-correction conditions for the Kraus operators of
`N` exactly when the complementary channel of `N` takes the same value on all normalized
codewords. -/
theorem corrects_iff_complementary_eq {Q : QCode n} (N : KrausFamily n m) :
    Corrects Q (Set.range N.op) ↔
      ∀ ψ ∈ Q, ∀ φ ∈ Q, star ψ ⬝ᵥ ψ = 1 → star φ ⬝ᵥ φ = 1 →
        N.complementary (vecMulVec ψ (star ψ)) = N.complementary (vecMulVec φ (star φ)) := by
  rw [corrects_iff_complementary]
  constructor
  · rintro ⟨ω, hω⟩ ψ hψ φ hφ h1 h2
    rw [hω ψ hψ, hω φ hφ, h1, h2]
  · intro h
    by_cases hQ : ∃ ψ₀ ∈ Q, ψ₀ ≠ 0
    · obtain ⟨ψ₀, hψ₀, hne⟩ := hQ
      obtain ⟨u₀, hu₀, hu₀1, -⟩ := exists_unit_smul_eq hψ₀ hne
      refine ⟨N.complementary (vecMulVec u₀ (star u₀)), fun ψ hψ ↦ ?_⟩
      by_cases hψ0 : ψ = 0
      · simp [hψ0]
      obtain ⟨u, hu, hu1, hψu⟩ := exists_unit_smul_eq hψ hψ0
      obtain ⟨t, rfl, htt⟩ := hψu
      rw [← htt, vecMulVec_smul_star_smul, map_smul, h u hu u₀ hu₀ hu1 hu₀1]
    · push Not at hQ
      exact ⟨0, fun ψ hψ ↦ by simp [hQ ψ hψ]⟩

end QCode

section Erasure

/-! ### Erasures: the environment is a set of sites

The erasure of the sites of `S` is the channel that discards them. Its environment is the set
`S` itself, and its complementary channel is the reduced state on `S`. -/

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

namespace KrausFamily

/-- The **erasure of the sites of `S`** as a channel from the register to the sites outside
`S`: the partial trace over `S`, with the Kraus operators `⟨a| ⊗ 1` for the configurations `a`
of `S` (Gottesman, proof of Theorem 9.5, p. 155: "discarding `E` as an erasure error"). The
environment of this channel is the set `S`. -/
def traceOut (S : Finset ι) : KrausFamily (∀ i, X i) (∀ i : {i // i ∉ S}, X i) :=
  ⟨∀ i : {i // i ∈ S}, X i,
    fun a ↦ of fun y σ ↦ if σ = (ManyBody.cutEquiv X S).symm (a, y) then 1 else 0⟩

instance (S : Finset ι) : DecidableEq (traceOut (X := X) S).Index :=
  inferInstanceAs (DecidableEq (∀ i : {i // i ∈ S}, X i))

omit [Fintype ι] in
/-- The conjugate of a `0`/`1` indicator. -/
theorem star_ite_one_zero (p : Prop) [Decidable p] :
    star (if p then (1 : ℂ) else 0) = if p then 1 else 0 := by
  split_ifs <;> simp

theorem traceOut_op_apply (S : Finset ι) (a : ∀ i : {i // i ∈ S}, X i)
    (y : ∀ i : {i // i ∉ S}, X i) (σ : ∀ i, X i) :
    (traceOut (X := X) S).op a y σ = if σ = (ManyBody.cutEquiv X S).symm (a, y) then 1 else 0 :=
  rfl

/-- The entries of `K_a ρ K_bᴴ` for the erasure of `S`: the entry of `ρ` between the
configurations `(a, y)` and `(b, y')`. -/
theorem traceOut_op_mul_mul_apply (S : Finset ι) (a b : ∀ i : {i // i ∈ S}, X i)
    (ρ : Matrix (∀ i, X i) (∀ i, X i) ℂ) (y y' : ∀ i : {i // i ∉ S}, X i) :
    ((traceOut (X := X) S).op a * ρ * ((traceOut (X := X) S).op b)ᴴ) y y' =
      ρ ((ManyBody.cutEquiv X S).symm (a, y)) ((ManyBody.cutEquiv X S).symm (b, y')) := by
  simp only [Matrix.mul_apply, conjTranspose_apply]
  change ∑ j, (∑ j₁, (if j₁ = (ManyBody.cutEquiv X S).symm (a, y) then (1 : ℂ) else 0) * ρ j₁ j) *
    star (if j = (ManyBody.cutEquiv X S).symm (b, y') then (1 : ℂ) else 0) = _
  simp only [star_ite_one_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, mul_ite, mul_one, mul_zero]

/-- The erasure of `S` is the partial trace over `S`. -/
theorem map_traceOut_apply (S : Finset ι) (ρ : Matrix (∀ i, X i) (∀ i, X i) ℂ)
    (y y' : ∀ i : {i // i ∉ S}, X i) :
    (traceOut (X := X) S).map ρ y y' =
      ∑ a : ∀ i : {i // i ∈ S}, X i,
        ρ ((ManyBody.cutEquiv X S).symm (a, y)) ((ManyBody.cutEquiv X S).symm (a, y')) := by
  rw [map_apply, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun a _ ↦ traceOut_op_mul_mul_apply S a a ρ y y'

/-- The erasure of a set of sites is a quantum channel. -/
theorem isTP_traceOut (S : Finset ι) : (traceOut (X := X) S).IsTP := by
  rw [isTP_iff_effect_eq_one]
  ext σ τ
  obtain ⟨⟨a₁, y₁⟩, rfl⟩ := (ManyBody.cutEquiv X S).symm.surjective σ
  obtain ⟨⟨a₂, y₂⟩, rfl⟩ := (ManyBody.cutEquiv X S).symm.surjective τ
  simp only [effect, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply]
  change ∑ a : (∀ i : {i // i ∈ S}, X i), ∑ y,
    star (if (ManyBody.cutEquiv X S).symm (a₁, y₁) = (ManyBody.cutEquiv X S).symm (a,
        y) then (1 : ℂ)
      else 0) *
    (if (ManyBody.cutEquiv X S).symm (a₂, y₂) = (ManyBody.cutEquiv X S).symm (a,
        y) then 1 else 0) = _
  simp only [star_ite_one_zero, Equiv.apply_eq_iff_eq, Prod.mk.injEq, Matrix.one_apply]
  rw [Finset.sum_eq_single a₁ (fun a _ ha ↦ Finset.sum_eq_zero fun y _ ↦ by simp [Ne.symm ha])
    (by simp), Finset.sum_eq_single y₁ (fun y _ hy ↦ by simp [Ne.symm hy]) (by simp)]
  simp [eq_comm]

/-- **The complementary channel of an erasure is the reduced state on the erased sites**: the
environment of the erasure of `S` receives `tr_{Sᶜ} ρ`. -/
theorem complementary_traceOut (S : Finset ι) (ρ : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    (traceOut (X := X) S).complementary ρ = ManyBody.regionMatrix ρ S := by
  ext a b
  rw [complementary_apply, trace]
  exact Finset.sum_congr rfl fun y _ ↦ traceOut_op_mul_mul_apply S a b ρ y y

end KrausFamily

namespace QCode

open KrausFamily

/-- **Proposition 2.12 from the complementary channel** (Gottesman, Proposition 2.12, p. 40,
and the proof of Theorem 9.5, p. 155): a code corrects the erasure of the sites of `S`,
presented as the channel that discards them, exactly when it detects every operator supported
on `S`. The proof is the general criterion `QCode.corrects_iff_complementary`: the
complementary channel of the erasure is the reduced state on `S`, which must not depend on the
codeword. -/
theorem corrects_traceOut_iff_detects {Q : QCode (∀ i, X i)} (S : Finset ι) :
    Corrects Q (Set.range (traceOut (X := X) S).op) ↔
      Detects Q (ManyBody.supportedOperators X S) := by
  rw [corrects_iff_complementary, detects_supportedOperators_iff_regionMatrix]
  simp only [complementary_traceOut]
  rfl

/-- **The rest of the register restores the code exactly when the erased sites learn
nothing** (Gottesman, proof of Theorem 9.5, p. 155, and Proposition 2.12, p. 40): for an
encoder `U` of `Q`, some quantum channel acting on the sites outside `S` alone restores every
encoded state after the sites of `S` are discarded if and only if the reduced state on `S` is
the same for all normalized codewords. -/
theorem exists_recovery_traceOut_iff {Q : QCode (∀ i, X i)} {k : Type} [Fintype k]
    [DecidableEq k] [Nonempty k] (U : Encoder Q k) (S : Finset ι) :
    (∃ D : KrausFamily (∀ i : {i // i ∉ S}, X i) k, D.IsTP ∧
        ∀ ρ, D.map ((traceOut S).map (U.toMatrix * ρ * U.toMatrixᴴ)) = ρ) ↔
      ∃ ρ₀ : Matrix (∀ i : {i // i ∈ S}, X i) (∀ i : {i // i ∈ S}, X i) ℂ, ∀ ψ ∈ Q,
        ManyBody.regionMatrix (vecMulVec ψ (star ψ)) S = (star ψ ⬝ᵥ ψ) • ρ₀ := by
  rw [exists_recovery_iff_corrects U.isometry (isTP_traceOut S), U.range_eq,
    corrects_traceOut_iff_detects, detects_supportedOperators_iff_regionMatrix]

/-- The same in terms of detection: the sites outside `S` restore the code exactly when the
code detects every operator supported on `S`. -/
theorem exists_recovery_traceOut_iff_detects {Q : QCode (∀ i, X i)} {k : Type} [Fintype k]
    [DecidableEq k] [Nonempty k] (U : Encoder Q k) (S : Finset ι) :
    (∃ D : KrausFamily (∀ i : {i // i ∉ S}, X i) k, D.IsTP ∧
        ∀ ρ, D.map ((traceOut S).map (U.toMatrix * ρ * U.toMatrixᴴ)) = ρ) ↔
      Detects Q (ManyBody.supportedOperators X S) := by
  rw [exists_recovery_traceOut_iff U S, detects_supportedOperators_iff_regionMatrix]

/-- **Complementary sets of sites cannot both be erased** (no-cloning; Gottesman, Section 9.3,
the discussion after Definition 9.5: if the environment knows about the state of a system, the
information cannot be quantum): if a code detects every operator supported on `S` and every
operator supported on its complement, then it has dimension at most one. -/
theorem finrank_le_one_of_detects_compl {Q : QCode (∀ i, X i)} {S : Finset ι}
    (h₁ : Detects Q (ManyBody.supportedOperators X S))
    (h₂ : Detects Q (ManyBody.supportedOperators X Sᶜ)) :
    Module.finrank ℂ Q ≤ 1 := by
  by_contra hK
  push Not at hK
  obtain ⟨ρS, hρS⟩ := exists_regionMatrix_vecMulVec_eq h₁
  obtain ⟨ρT, hρT⟩ := exists_regionMatrix_vecMulVec_eq h₂
  obtain ⟨V, hV, hQV⟩ := Submodule.exists_isometry_range_eq Q
  have hmem : ∀ x, V *ᵥ x ∈ Q := fun x ↦ hQV.le (LinearMap.mem_range_self V.mulVecLin x)
  let j₀ : Fin (Module.finrank ℂ Q) := ⟨0, by omega⟩
  let j₁ : Fin (Module.finrank ℂ Q) := ⟨1, by omega⟩
  have hj : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  have hinner : ∀ j j' : Fin (Module.finrank ℂ Q),
      star (V *ᵥ Pi.single j 1) ⬝ᵥ (V *ᵥ Pi.single j' 1) = if j = j' then 1 else 0 := by
    intro j j'
    rw [star_mulVec_dotProduct_mulVec_of_isometry hV]
    by_cases hjj : j = j'
    · subst hjj
      simp [Pi.single_apply, dotProduct]
    · simp [hjj, Ne.symm hjj, Pi.single_apply, dotProduct]
  have h0 := ManyBody.eq_zero_of_regionMatrix_eq S (φ := V *ᵥ Pi.single j₀ 1)
    (ψ := V *ᵥ Pi.single j₁ 1)
    (by rw [hρS _ (hmem _) _ (hmem _), hinner]; simp [hj.symm])
    (by rw [hρT _ (hmem _) _ (hmem _), hρT _ (hmem _) _ (hmem _), hinner, hinner]; simp)
  have h1 := hinner j₀ j₀
  rw [h0] at h1
  simp at h1

/-- **No-cloning for erasures**: an encoder of at least two logical states cannot be restored
both from the sites outside `S` and from the sites of `S`. -/
theorem not_exists_recovery_traceOut_and_compl {Q : QCode (∀ i, X i)} {k : Type} [Fintype k]
    [DecidableEq k] (U : Encoder Q k) (hk : 2 ≤ Fintype.card k) (S : Finset ι) :
    ¬ ((∃ D : KrausFamily (∀ i : {i // i ∉ S}, X i) k, D.IsTP ∧
        ∀ ρ, D.map ((traceOut S).map (U.toMatrix * ρ * U.toMatrixᴴ)) = ρ) ∧
      ∃ D : KrausFamily (∀ i : {i // i ∉ Sᶜ}, X i) k, D.IsTP ∧
        ∀ ρ, D.map ((traceOut Sᶜ).map (U.toMatrix * ρ * U.toMatrixᴴ)) = ρ) := by
  rintro ⟨h₁, h₂⟩
  have : Nonempty k := Fintype.card_pos_iff.mp (by omega)
  have hle := finrank_le_one_of_detects_compl ((exists_recovery_traceOut_iff_detects U S).mp h₁)
    ((exists_recovery_traceOut_iff_detects U Sᶜ).mp h₂)
  rw [U.finrank_eq] at hle
  omega

/-- **Threshold schemes** (no-cloning bound for quantum secret sharing): if every set of `t`
sites can restore a code of dimension at least two, that is, the code detects every operator
supported on the complement of any `t` sites, then the register has fewer than `2 t` sites.
Otherwise two disjoint sets of `t` sites would each restore the code. -/
theorem card_lt_of_threshold {Q : QCode (∀ i, X i)} (hK : 2 ≤ Module.finrank ℂ Q) {t : ℕ}
    (h : ∀ A : Finset ι, A.card = t → Detects Q (ManyBody.supportedOperators X Aᶜ)) :
    Fintype.card ι < 2 * t := by
  by_contra hlt
  push Not at hlt
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (n := t)
    (by simp; omega)
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq (s := Aᶜ) (n := t)
    (by rw [Finset.card_compl]; omega)
  have hAB : A ⊆ Bᶜ := fun i hi ↦ Finset.mem_compl.mpr fun hiB ↦
    Finset.mem_compl.mp (hBA hiB) hi
  have hdA : Detects Q (ManyBody.supportedOperators X A) :=
    (h B hB).mono (SetLike.coe_subset_coe.mpr (ManyBody.supportedOperators_mono hAB))
  have := finrank_le_one_of_detects_compl hdA (h A hA)
  omega

end QCode

end Erasure
