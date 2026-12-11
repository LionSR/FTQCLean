/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.StabilizerCapacity
import FTQCLean.Quantum.Channel.PauliEACapacity
import FTQCLean.Quantum.Channel.CapacityConverse
import FTQCLean.Stabilizer.EAHashingBound
import FTQCLean.FT.HierarchyTeleportation

/-!
# Entanglement-assisted stabilizer codes as `EACode`s: `Q_E = 1 - H₂(p)/2` for Pauli channels

The entanglement-assisted (EA) hashing bound of `FTQCLean.Stabilizer.EAHashingBound` is a
Pauli-frame statement about Brun–Devetak–Hsieh codes. This file turns it into an achievability
statement for the entanglement-assisted quantum capacity `Capacity.eaCapacity` of
`FTQCLean.Quantum.Channel.RegularizedConverse`, defined by `EACode`s: an encoder of the message
and the sender's half `T_A` of a shared maximally entangled state `Φ_K`, and a decoder of the
channel outputs and the receiver's half `T_B`. With the Bennett–Shor–Smolin–Thapliyal converse
`eaCapacity_pauliChannel_le` this gives the EA capacity of every qubit Pauli channel
(Gottesman, Section 18, entanglement-assisted capacity; Section 9.4, EA stabilizer codes).

**Model.** For an `EACode` `C` and any Kraus family `T` of `N^{⊗n}`, the decoded state is the
effective channel `eaKraus C T` on the message applied to half of `Φ_M` (`decoded_eq_eaKraus`),
so the fidelity of `C` is the entanglement fidelity of `eaKraus C T`
(`fidelity_eq_entFidelity_eaKraus`). For a stabilizer code on the sender's `n` qubits and the
receiver's qubits `κ` such that no nontrivial Pauli operator on `κ` commutes with the stabilizer,
the receiver's half of every code state is maximally mixed (`sum_star_encoderMatrix_mul`), so
`√K · Enc` is an isometry from (message, `T_A`) to the sender's qubits (`eaEncoder_isometry`).
The resulting `eaFrameCode` decodes with the syndrome measurement on the channel outputs and
`T_B` and a correction table of sender-only Pauli operators.

## Main results

* `fidelity_eq_entFidelity_eaKraus`: the EA fidelity in Kraus form.
* `CapacityCode.toEACode`, `CapacityCode.fidelity_toEACode`,
  `IsAchievableQRate.isAchievableEARate`, `quantumCapacity_le_eaCapacity`: codes without
  assistance are EA codes with `K = 1`, so `Q(N) ≤ Q_E(N)`; `eaCapacity_nonneg`.
* `sum_star_encoderMatrix_mul`: the receiver's marginal of a code state is maximally mixed.
* `succProb_le_fidelity_eaFrameCode`: **the EA bridge**: the fidelity of `eaFrameCode` is at
  least the Pauli-frame success probability of its table.
* `EAQECC.eq_zero_of_sumElim_mem_dual_extendedStabCode_hat`: the BDH extended stabilizer
  detects every nontrivial Pauli operator on the ebits.
* `isAchievableEARate_pauliChannel`: every rate `0 ≤ R < 1 - H₂(p)/2` is achievable with
  entanglement assistance.
* `eaCapacity_pauliChannel`: **`Q_E(N_p) = 1 - H₂(p)/2`** for every qubit Pauli channel, and
  `eaCapacity_depolarizingChannel`: `Q_E(D_p) = 1 - (h₂(p) + p log₂ 3)/2`.

## Restrictions

Achievability is for qubit Pauli channels, through the EA hashing bound with maximal
entanglement assistance. The general BSST achievability `Q_E(N) ≥ I_max(N)/2` for every channel
is not formalized.
-/

open Matrix Finset
open scoped Kronecker
open IndependentNoise (blockExt blk)

namespace Capacity

/-! ### The fidelity of an entanglement-assisted code in Kraus form -/

section EAFidelity

variable {α β : Type} [Fintype α] [DecidableEq β] {N : KrausFamily α β} {n M K : ℕ}

/-- The entries of the initial state `Φ_M ⊗ Φ_K` of an entanglement-assisted code. -/
theorem eaInput_apply [NeZero M] [NeZero K] (m r m' r' : Fin M) (a b a' b' : Fin K) :
    eaInput M K ((m, a), (b, r)) ((m', a'), (b', r')) =
      if m = r ∧ a = b ∧ m' = r' ∧ a' = b' then ((M : ℂ) * K)⁻¹ else 0 := by
  rw [show ((m, a), (b, r)) = eaEquiv M K ((m, r), (a, b)) from rfl,
    show ((m', a'), (b', r')) = eaEquiv M K ((m', r'), (a', b')) from rfl, eaInput,
    reindex_apply_apply, kroneckerMap_apply, maxEntState_apply, maxEntState_apply,
    Fintype.card_fin, Fintype.card_fin]
  simp only
  by_cases h1 : m = r <;> by_cases h2 : a = b <;> by_cases h3 : m' = r' <;>
    by_cases h4 : a' = b' <;> simp [h1, h2, h3, h4, mul_comm]

/-- The entries of the initial state, as a point mass at `(r, b), (r', b')`. -/
theorem eaInput_apply' [NeZero M] [NeZero K] (v v' : Fin M × Fin K) (b b' : Fin K)
    (r r' : Fin M) :
    eaInput M K (v, (b, r)) (v', (b', r')) =
      if v = (r, b) ∧ v' = (r', b') then ((M : ℂ) * K)⁻¹ else 0 := by
  obtain ⟨m, a⟩ := v
  obtain ⟨m', a'⟩ := v'
  rw [eaInput_apply]
  simp only [Prod.mk.injEq]
  exact if_congr (by tauto) rfl rfl

/-- **The output of an entanglement-assisted code** in Kraus form: for any Kraus family `T` of
`N^{⊗n}`, the entry of the state of the channel outputs, `T_B` and the reference `R` at
`(y, b, r), (y', b', r')` is `(1 / (M K)) ∑_{j,i} (T_j E_i)_{y,(r,b)} (T_j E_i)^*_{y',(r',b')}`. -/
theorem eaOutput_apply [NeZero M] [NeZero K] (C : EACode N n M K)
    {T : KrausFamily (Fin n → α) (Fin n → β)} (hT : T.map = (N.tensorPow n).map)
    (y y' : Fin n → β) (b b' : Fin K) (r r' : Fin M) :
    C.output (y, (b, r)) (y', (b', r')) =
      ((M : ℂ) * K)⁻¹ * ∑ j, ∑ i, (T.op j * C.enc.op i) y (r, b) *
        star ((T.op j * C.enc.op i) y' (r', b')) := by
  rw [EACode.output, ← hT, blockExt_map_apply]
  simp only [blockExt_map_apply, eaInput_apply', mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_and, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  simp only [Matrix.mul_apply, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_lhs => enter [2, w]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, i]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun w _ ↦
    Finset.sum_congr rfl fun w' _ ↦ ?_
  ring

omit [Fintype α] [DecidableEq β] in
/-- Regrouping `∑_{u,u'} f_u (c ∑_k h_{k u} h'^*_{k u'}) g^*_{u'}` as
`c ∑_k (∑_u f_u h_{k u}) (∑_{u'} g_{u'} h'_{k u'})^*`. -/
theorem sum_sum_mul_sum_mul_star {ι κ : Type} [Fintype ι] [Fintype κ] (c : ℂ) (f g : ι → ℂ)
    (h h' : κ → ι → ℂ) :
    ∑ u, ∑ u', f u * (c * ∑ k, h k u * star (h' k u')) * star (g u') =
      c * ∑ k, (∑ u, f u * h k u) * star (∑ u', g u' * h' k u') := by
  simp only [star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
  conv_lhs => enter [2, u]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, k]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun u _ ↦
    Finset.sum_congr rfl fun u' _ ↦ ?_
  ring

omit [Fintype α] [DecidableEq β] in
/-- The same regrouping with a double index `k = (j, i)`. -/
theorem sum_sum_mul_sum_sum_mul_star {ι J I : Type} [Fintype ι] [Fintype J] [Fintype I]
    (c : ℂ) (f g : ι → ℂ) (h h' : J → I → ι → ℂ) :
    ∑ u, ∑ u', f u * (c * ∑ j, ∑ i, h j i u * star (h' j i u')) * star (g u') =
      c * ∑ j, ∑ i, (∑ u, f u * h j i u) * star (∑ u', g u' * h' j i u') := by
  have := sum_sum_mul_sum_mul_star c f g (fun k : J × I ↦ h k.1 k.2) (fun k ↦ h' k.1 k.2)
  simpa only [Fintype.sum_prod_type] using this

variable [Fintype β]

/-- The **effective channel of an entanglement-assisted code** on the message system, in Kraus
form: for the Kraus operators `D_d` of the decoder, `T_j` of `N^{⊗n}` and `E_i` of the encoder,
`G_{d,j,i} |r⟩ = K^{-1/2} ∑_{b} D_d ((T_j E_i |r, b⟩) ⊗ |b⟩)`, where the sender's half `T_A` of
the shared maximally entangled state `Φ_K` is encoded with the message and the receiver's half
`T_B` is decoded with the channel outputs. -/
noncomputable def eaKraus (C : EACode N n M K) (T : KrausFamily (Fin n → α) (Fin n → β)) :
    KrausFamily (Fin M) (Fin M) :=
  ⟨C.dec.Index × T.Index × C.enc.Index, fun k ↦ (((√(K : ℝ))⁻¹ : ℝ) : ℂ) •
    Matrix.of fun x r ↦ ∑ u : (Fin n → β) × Fin K,
      C.dec.op k.1 x u * (T.op k.2.1 * C.enc.op k.2.2) u.1 (r, u.2)⟩

/-- **The decoded state is the effective channel applied to `Φ_M`**:
`(id_R ⊗ Λ_dec ∘ (N^{⊗n} ⊗ id_{T_B}) ∘ (Λ_enc ⊗ id_{T_B}))(Φ_M ⊗ Φ_K) = (id_R ⊗ G)(Φ_M)`. -/
theorem decoded_eq_eaKraus [NeZero M] [NeZero K] (C : EACode N n M K)
    {T : KrausFamily (Fin n → α) (Fin n → β)} (hT : T.map = (N.tensorPow n).map) :
    C.decoded = blockExt (eaKraus C T).map (Fin M) (maxEntState (Fin M)) := by
  ext ⟨x, r⟩ ⟨x', r'⟩
  rw [EACode.decoded, blockExt_map_apply, IndependentNoise.blockExt_apply, blk_maxEntState,
    map_smul, Matrix.smul_apply, KrausFamily.map_matrixUnit_apply, smul_eq_mul, Fintype.card_fin]
  rw [show ∑ k, (eaKraus C T).op k x r * star ((eaKraus C T).op k x' r') =
    ∑ k : C.dec.Index × (T.Index × C.enc.Index),
      (eaKraus C T).op k x r * star ((eaKraus C T).op k x' r') from rfl,
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [reindex_apply, submatrix_apply, Equiv.symm_symm, Equiv.prodAssoc_apply]
  simp only [eaOutput_apply C hT]
  rw [sum_sum_mul_sum_sum_mul_star]
  simp only [eaKraus, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fintype.sum_prod_type]
  have hK : (0 : ℝ) < K := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne K))
  have hcc : (((√(K : ℝ))⁻¹ : ℝ) : ℂ) * (((√(K : ℝ))⁻¹ : ℝ) : ℂ) = ((K : ℂ))⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hK.le, Complex.ofReal_inv,
      Complex.ofReal_natCast]
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_inv]
  linear_combination (-((M : ℂ))⁻¹ * (∑ y, ∑ b, C.dec.op d x (y, b) *
    (T.op j * C.enc.op i) y (r, b)) * (starRingEnd ℂ) (∑ y, ∑ b, C.dec.op d x' (y, b) *
    (T.op j * C.enc.op i) y (r', b))) * hcc

/-- **The fidelity of an entanglement-assisted code is the entanglement fidelity of its
effective channel** on the message system. -/
theorem fidelity_eq_entFidelity_eaKraus [NeZero M] [NeZero K] (C : EACode N n M K)
    {T : KrausFamily (Fin n → α) (Fin n → β)} (hT : T.map = (N.tensorPow n).map) :
    C.fidelity = entFidelity (eaKraus C T).map := by
  rw [EACode.fidelity, maxEntangledOverlap_def, ← maxEntState_fin_eq_omegaProj,
    Matrix.trace_mul_comm, decoded_eq_eaKraus C hT, trace_blockExt_maxEntState_mul, entFidelity,
    Fintype.card_fin]
  rw [show ((M : ℂ))⁻¹ ^ 2 = (((M : ℝ) ^ 2)⁻¹ : ℝ) by push_cast; ring, Complex.re_ofReal_mul,
    inv_mul_eq_div]

omit [DecidableEq β] [Fintype β] in
/-- Reindexing the input of a Kraus family along an equivalence preserves trace preservation. -/
theorem isTP_submatrix_right {γ δ ε : Type} [DecidableEq γ] [DecidableEq δ] [Fintype ε]
    {E : KrausFamily γ ε} (hE : E.IsTP) (f : δ ≃ γ) :
    (⟨E.Index, fun i ↦ (E.op i).submatrix id f⟩ : KrausFamily δ ε).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
  change ∑ i, ((E.op i).submatrix id f)ᴴ * (E.op i).submatrix id f = 1
  simp only [conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id]
  rw [← Matrix.submatrix_sum, ← KrausFamily.effect, KrausFamily.isTP_iff_effect_eq_one.1 hE,
    Matrix.submatrix_one_equiv]

/-- **A code without assistance is an entanglement-assisted code** with `K = 1`. -/
noncomputable def _root_.Capacity.CapacityCode.toEACode (C : CapacityCode N n M) :
    EACode N n M 1 :=
  ⟨⟨C.enc.Index, fun i ↦ (C.enc.op i).submatrix id (Equiv.prodUnique (Fin M) (Fin 1))⟩,
    ⟨C.dec.Index, fun d ↦ (C.dec.op d).submatrix id (Equiv.prodUnique (Fin n → β) (Fin 1))⟩,
    isTP_submatrix_right C.isTP_enc (Equiv.prodUnique (Fin M) (Fin 1)),
    isTP_submatrix_right C.isTP_dec (Equiv.prodUnique (Fin n → β) (Fin 1))⟩

/-- **Without assistance the fidelity is unchanged.** -/
theorem _root_.Capacity.CapacityCode.fidelity_toEACode (C : CapacityCode N n M) :
    C.toEACode.fidelity = C.fidelity := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [EACode.fidelity, maxEntangledOverlap_def, Matrix.trace, CapacityCode.fidelity,
      entFidelity]
  have : NeZero M := ⟨hM.ne'⟩
  rw [fidelity_eq_entFidelity_eaKraus C.toEACode (T := N.tensorPow n) rfl,
    CapacityCode.fidelity, C.channel_eq,
    entFidelity_map, entFidelity_map]
  congr 1
  change ∑ k : C.dec.Index × ((N.tensorPow n).Index × C.enc.Index), _ =
    ∑ k : (C.dec.Index × (N.tensorPow n).Index) × C.enc.Index, _
  refine Fintype.sum_equiv (Equiv.prodAssoc _ _ _).symm _ _ fun k ↦ ?_
  congr 2
  ext x r
  simp only [eaKraus, CapacityCode.toEACode, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    Nat.cast_one, Real.sqrt_one, inv_one, Complex.ofReal_one, one_mul, Fintype.sum_prod_type,
    Finset.univ_unique, Finset.sum_singleton, Matrix.mul_apply, Matrix.submatrix_apply, id,
    KrausFamily.comp, Equiv.prodAssoc_symm_apply, Finset.sum_mul, Finset.mul_sum]
  simp only [Equiv.prodUnique_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- **A rate achievable without assistance is achievable with assistance.** -/
theorem _root_.Capacity.IsAchievableQRate.isAchievableEARate {R : ℝ}
    (h : IsAchievableQRate N R) : IsAchievableEARate N R := by
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := h ε hε
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨M, hM, C, hC⟩ := hn₀ n hn
  exact ⟨M, 1, hM, C.toEACode, by rwa [C.fidelity_toEACode]⟩

variable [DecidableEq α]

/-- The achievable rates with entanglement assistance are bounded above. -/
theorem bddAbove_eaAchievable [Nonempty α] (hN : N.IsTP) :
    BddAbove {R | IsAchievableEARate N R} :=
  ⟨_, fun _ hR ↦ hR.le_chanMutualInfo hN⟩

/-- **Entanglement assistance does not decrease the quantum capacity**: `Q(N) ≤ Q_E(N)`. -/
theorem quantumCapacity_le_eaCapacity [Nonempty α] (hN : N.IsTP) :
    quantumCapacity N ≤ eaCapacity N :=
  csSup_le ⟨0, isAchievableQRate_zero hN⟩ fun _ hR ↦
    le_csSup (bddAbove_eaAchievable hN) hR.isAchievableEARate

/-- **The entanglement-assisted quantum capacity is nonnegative.** -/
theorem eaCapacity_nonneg [Nonempty α] (hN : N.IsTP) : 0 ≤ eaCapacity N :=
  (quantumCapacity_nonneg hN).trans (quantumCapacity_le_eaCapacity hN)

end EAFidelity

/-! ### Codes with a maximally mixed receiver half: the marginal of the encoder -/

section BobMarginal

open Pauli

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The Pauli operator `1_A ⊗ X^a Z^w` acting on the receiver's qubits `κ` only. -/
noncomputable def bobPauli (a w : κ → F2) : Pauli (ι ⊕ κ) :=
  GenPauli.ofSymp (Symp.sumElim (0 : Symp ι F2) (Symp.mk a w))

theorem toMatrix_bobPauli_apply (a w : κ → F2) (u u' : (ι ⊕ κ) → F2) :
    toMatrix (bobPauli (ι := ι) a w) u u' =
      if u = u' + Sum.elim (0 : ι → F2) a then (-1 : ℂ) ^ (w ⬝ᵥ fun j ↦ u' (Sum.inr j)).val
      else 0 := by
  rw [toMatrix_apply, bobPauli, GenPauli.ofSymp_phase, GenPauli.ofSymp_x, GenPauli.ofSymp_z]
  have hx : Symp.x (Symp.sumElim (0 : Symp ι F2) (Symp.mk a w)) =
      Sum.elim (0 : ι → F2) a := by
    simp [Symp.sumElim]
  have hz : Symp.z (Symp.sumElim (0 : Symp ι F2) (Symp.mk a w)) ⬝ᵥ u' =
      w ⬝ᵥ fun j ↦ u' (Sum.inr j) := by
    simp [Symp.sumElim, dotProduct, Fintype.sum_sum_type]
  rw [hx, hz]
  simp

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem sum_elim_add_sum_elim (y : ι → F2) (v a : κ → F2) :
    Sum.elim y v + Sum.elim (0 : ι → F2) a = Sum.elim y (v + a) := by
  funext j
  cases j <;> simp

/-- A sum over the register `ι ⊕ κ` as a double sum over its two parts. -/
theorem sum_sumArrow {M : Type} [AddCommMonoid M] (f : (ι ⊕ κ → F2) → M) :
    ∑ u, f u = ∑ y : ι → F2, ∑ v : κ → F2, f (Sum.elim y v) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ι κ F2) _ _ fun u ↦ by
    simp [Equiv.sumArrowEquivProdArrow]

/-- **The receiver's marginal as a Pauli sum**: for any matrix `E` with rows on `ι ⊕ κ`,
`∑_y E^*_{(y,b), r} E_{(y,b'), r'} = 2^{-|κ|} ∑_w (-1)^{w · b'} (E† (1 ⊗ X^{b+b'} Z^w) E)_{r r'}`,
the expansion of `1 ⊗ |b⟩⟨b'|` in Pauli operators on the receiver's qubits. -/
theorem sum_star_mul_eq_sum_bobPauli {L : Type} (E : Matrix ((ι ⊕ κ) → F2) L ℂ)
    (b b' : κ → F2) (r r' : L) :
    ∑ y : ι → F2, star (E (Sum.elim y b) r) * E (Sum.elim y b') r' =
      ((2 : ℂ) ^ Fintype.card κ)⁻¹ * ∑ w : κ → F2, (-1 : ℂ) ^ (w ⬝ᵥ b').val *
        (Eᴴ * toMatrix (bobPauli (ι := ι) (b + b') w) * E) r r' := by
  have hentry : ∀ w, (Eᴴ * toMatrix (bobPauli (ι := ι) (b + b') w) * E) r r' =
      ∑ u', star (E (u' + Sum.elim (0 : ι → F2) (b + b')) r) *
        (-1 : ℂ) ^ (w ⬝ᵥ fun j ↦ u' (Sum.inr j)).val * E u' r' := by
    intro w
    simp only [Matrix.mul_apply, conjTranspose_apply, toMatrix_bobPauli_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hentry, Finset.mul_sum]
  rw [Finset.sum_comm, sum_sumArrow]
  have hchar : ∀ (v : κ → F2) (A : ℂ), ∑ w : κ → F2, (-1 : ℂ) ^ (w ⬝ᵥ b').val *
      (A * (-1 : ℂ) ^ (w ⬝ᵥ v).val) = A * if b' = v then (2 : ℂ) ^ Fintype.card κ else 0 := by
    intro v A
    rw [show (if b' = v then (2 : ℂ) ^ Fintype.card κ else 0) =
        if b' + v = 0 then (2 : ℂ) ^ Fintype.card κ else 0 from
        if_congr HierarchyTeleportation.fn_add_eq_zero_iff.symm rfl rfl,
      ← HierarchyTeleportation.sum_neg_one_pow_dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [dotProduct_add, HierarchyTeleportation.neg_one_pow_val_add]
    ring
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [Sum.elim_inr]
  simp_rw [← Finset.mul_sum, mul_right_comm _ _ (E _ r'), hchar, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [sum_elim_add_sum_elim, show b' + (b + b') = b by
    rw [add_comm b b', ← add_assoc, HierarchyTeleportation.fn_add_self, zero_add]]
  field_simp

/-- The encoder sandwiches every Pauli operator of nonzero syndrome to zero:
`Enc† σ Enc = 0` when `σ` anticommutes with a stabilizer generator. -/
theorem encoderMatrix_sandwich_eq_zero {ι' lam K' : Type} [Fintype ι'] [DecidableEq ι']
    [Fintype lam] [DecidableEq lam] [Finite K'] {S : StabCode ι'} (F : S.Frame lam K')
    (z : F.toLogicalFrame.ZeroState) {E : Pauli ι'} (h : F.syndrome E ≠ 0) :
    (F.encoderMatrix z)ᴴ * toMatrix E * F.encoderMatrix z = 0 := by
  have := Fintype.ofFinite K'
  have h' := F.decodeKraus_mul_toMatrix_mul_encoderMatrix z E 0
  rw [StabCode.Frame.decodeKraus, F.dec_zero, inv_one, map_one, Matrix.mul_one] at h'
  rw [h']
  simp [Ne.symm h]

variable {lam K' : Type} [Fintype lam] [DecidableEq lam] [Finite K'] {S : StabCode (ι ⊕ κ)}
  (F : S.Frame lam K') (z : F.toLogicalFrame.ZeroState)

/-- **The receiver's half is maximally mixed**: if no nontrivial Pauli operator on the
receiver's qubits `κ` commutes with the stabilizer, every encoded state has the maximally mixed
marginal on `κ`, `∑_y Enc^*_{(y,b), r} Enc_{(y,b'), r'} = 2^{-|κ|} δ_{b b'} δ_{r r'}`. -/
theorem sum_star_encoderMatrix_mul
    (hB : ∀ w : Symp κ F2, Symp.sumElim (0 : Symp ι F2) w ∈ Symp.dual S.hat → w = 0)
    (b b' : κ → F2) (r r' : lam → F2) :
    ∑ y : ι → F2, star (F.encoderMatrix z (Sum.elim y b) r) * F.encoderMatrix z (Sum.elim y b') r' =
      if b = b' ∧ r = r' then ((2 : ℂ) ^ Fintype.card κ)⁻¹ else 0 := by
  have := Fintype.ofFinite K'
  have hsand : ∀ a w : κ → F2, (F.encoderMatrix z)ᴴ * toMatrix (bobPauli (ι := ι) a w) *
      F.encoderMatrix z = if a = 0 ∧ w = 0 then 1 else 0 := by
    intro a w
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      have : bobPauli (ι := ι) (0 : κ → F2) 0 = 1 := by
        apply GenPauli.ext <;> simp [bobPauli, Symp.sumElim]
      rw [this, map_one, Matrix.mul_one, F.conjTranspose_encoderMatrix_mul_self]
    · refine encoderMatrix_sandwich_eq_zero F z fun h0 ↦ h ?_
      have hmem := (F.isBasis.isGeneratedBy.syndrome_eq_zero_iff).1 h0
      rw [StabCode.mem_normalizer_iff_toSymp, bobPauli, GenPauli.toSymp_ofSymp] at hmem
      have := hB _ hmem
      exact ⟨by simpa using congrArg Symp.x this, by simpa using congrArg Symp.z this⟩
  rw [sum_star_mul_eq_sum_bobPauli]
  simp_rw [hsand]
  rw [Finset.sum_eq_single (0 : κ → F2) (fun w _ hw ↦ by simp [hw]) (by simp)]
  simp only [zero_dotProduct, ZMod.val_zero, pow_zero, one_mul, and_true,
    HierarchyTeleportation.fn_add_eq_zero_iff]
  by_cases hb : b = b' <;> by_cases hr : r = r' <;> simp [hb, hr, Matrix.one_apply]

end BobMarginal

/-! ### The entanglement-assisted code of a stabilizer code on the sender's and receiver's qubits
-/

section EAFrameCode

open Pauli StabCode CosetDecoding

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The matrix of a Pauli operator on the sender's qubits, extended by the identity. -/
theorem toMatrix_embedAlice_apply (P : Pauli ι) (y y' : ι → F2) (b b' : κ → F2) :
    toMatrix (Pauli.embedAlice P : Pauli (ι ⊕ κ)) (Sum.elim y b) (Sum.elim y' b') =
      toMatrix P y y' * (1 : Matrix (κ → F2) (κ → F2) ℂ) b b' := by
  classical
  change GenPauli.toMatrix phaseChar (GenPauli.tensor (P, (1 : Pauli κ))) _ _ = _
  rw [GenPauli.toMatrix_tensor, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, Matrix.kroneckerMap_apply, map_one]
  rfl

variable {n M K : ℕ} {lam K' : Type} [Fintype lam] [DecidableEq lam] {S : StabCode (Fin n ⊕ κ)}
  (F : S.Frame lam K')
  (z : F.toLogicalFrame.ZeroState) (Q : (K' → F2) → Symp (Fin n) F2)
  (e : Fin M ≃ (lam → F2)) (eb : Fin K ≃ (κ → F2))

/-- The channel inputs and the receiver's half `T_B ≃ κ → F2` as the joint register. -/
def jointEquiv (eb : Fin K ≃ (κ → F2)) : (Fin n → F2) × Fin K ≃ (Fin n ⊕ κ → F2) :=
  ((Equiv.refl _).prodCongr eb).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm

omit [Fintype κ] [DecidableEq κ] in
theorem jointEquiv_apply (y : Fin n → F2) (b : Fin K) :
    jointEquiv eb (y, b) = Sum.elim y (eb b) :=
  rfl

/-- The sender's encoder: the encoder of the frame with the receiver's qubits `κ` playing the
role of `T_B`, `V |r, b⟩ = √K ∑_y Enc_{(y,b), r} |y⟩`. -/
noncomputable def eaEncoder : Matrix (Fin n → F2) (Fin M × Fin K) ℂ :=
  Matrix.of fun y rb ↦
    ((√(K : ℝ) : ℝ) : ℂ) * F.encoderMatrix z (Sum.elim y (eb rb.2)) (e rb.1)

omit [DecidableEq κ] in
theorem card_eq_of_equiv_fun (eb : Fin K ≃ (κ → F2)) : (K : ℂ) = 2 ^ Fintype.card κ := by
  classical
  have := Fintype.card_congr eb
  rw [Fintype.card_fin, Fintype.card_fun, ZMod.card] at this
  exact_mod_cast this

theorem eaEncoder_apply (y : Fin n → F2) (r : Fin M) (b : Fin K) :
    eaEncoder F z e eb y (r, b) =
      ((√(K : ℝ) : ℝ) : ℂ) * F.encoderMatrix z (Sum.elim y (eb b)) (e r) :=
  rfl

/-- **The sender's encoder is an isometry** when the receiver's half of every code state is
maximally mixed (`sum_star_encoderMatrix_mul`). -/
theorem eaEncoder_isometry [Finite K']
    (hB : ∀ w : Symp κ F2, Symp.sumElim (0 : Symp (Fin n) F2) w ∈ Symp.dual S.hat → w = 0) :
    (eaEncoder F z e eb)ᴴ * eaEncoder F z e eb = 1 := by
  ext ⟨r, b⟩ ⟨r', b'⟩
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hsq : ((√(K : ℝ) : ℝ) : ℂ) * ((√(K : ℝ) : ℝ) : ℂ) = K := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hK, Complex.ofReal_natCast]
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, eaEncoder_apply]
  have hsum : ∀ y : Fin n → F2, star (((√(K : ℝ) : ℝ) : ℂ) *
      F.encoderMatrix z (Sum.elim y (eb b)) (e r)) *
      (((√(K : ℝ) : ℝ) : ℂ) * F.encoderMatrix z (Sum.elim y (eb b')) (e r')) =
      (K : ℂ) * (star (F.encoderMatrix z (Sum.elim y (eb b)) (e r)) *
        F.encoderMatrix z (Sum.elim y (eb b')) (e r')) := fun y ↦ by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← hsq]
    ring
  simp only [hsum]
  rw [← Finset.mul_sum, sum_star_encoderMatrix_mul F z hB, card_eq_of_equiv_fun eb,
    Matrix.one_apply]
  simp only [eb.injective.eq_iff, e.injective.eq_iff, Prod.mk.injEq]
  split_ifs with h1 h2 h2
  · exact mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero)
  · exact absurd ⟨h1.2, h1.1⟩ h2
  · exact absurd ⟨h2.2, h2.1⟩ h1
  · rw [mul_zero]

/-- The receiver's decoder: the decoder of the frame with the correction table `Q` of
sender-only Pauli operators, on the channel outputs and `T_B`. -/
noncomputable def eaDecoder [Fintype K'] [DecidableEq K'] :
    KrausFamily ((Fin n → F2) × Fin K) (Fin M) :=
  ⟨K' → F2, fun s ↦ (F.tableKraus z (fun s ↦ Symp.embedAlice (Q s)) s).submatrix e
    (jointEquiv eb)⟩

theorem isTP_eaDecoder [Fintype K'] [DecidableEq K'] : (eaDecoder F z Q e eb).IsTP := by
  change ∑ s : K' → F2, ((F.tableKraus z _ s).submatrix e (jointEquiv eb))ᴴ *
    (F.tableKraus z _ s).submatrix e (jointEquiv eb) = 1
  simp only [conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  rw [← Matrix.submatrix_sum, F.sum_conjTranspose_tableKraus_mul_self z,
    Matrix.submatrix_one_equiv]

/-- **The entanglement-assisted code of a stabilizer code** on the sender's `n` qubits and the
receiver's qubits `κ`: encode the message and `T_A` with the encoder of the frame, decode the
channel outputs and `T_B` with its syndrome measurement and the correction table `Q`. -/
noncomputable def eaFrameCode [Fintype K'] [DecidableEq K'] (p : Fin 4 → ℝ)
    (hB : ∀ w : Symp κ F2, Symp.sumElim (0 : Symp (Fin n) F2) w ∈ Symp.dual S.hat → w = 0) :
    EACode (pauliChannel p) n M K :=
  ⟨KrausFamily.single (eaEncoder F z e eb), eaDecoder F z Q e eb, by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single,
      eaEncoder_isometry F z e eb hB], isTP_eaDecoder F z Q e eb⟩

/-- The effective channel of `eaFrameCode` in Kraus form: after the Pauli error `σ_v` on the
sender's qubits, the Kraus operator for the syndrome `s` is the decoder of the frame applied to
`(σ_v ⊗ 1) Enc`. -/
theorem eaKraus_op_eaFrameCode [Fintype K'] [DecidableEq K'] [NeZero K] (p : Fin 4 → ℝ)
    (hB : ∀ w : Symp κ F2, Symp.sumElim (0 : Symp (Fin n) F2) w ∈ Symp.dual S.hat → w = 0)
    (s : K' → F2) (j : Fin n → F2 × F2) :
    (eaKraus (eaFrameCode F z Q e eb p hB) ((qubitMix p).tensorPow n)).op (s, j, ()) =
      ((∏ i, √(pauliDist p (j i)) : ℝ) : ℂ) •
        (F.tableKraus z (fun s ↦ Symp.embedAlice (Q s)) s *
          toMatrix (Pauli.embedAlice (GenPauli.ofSymp (sympEquivPi.symm j)) :
            Pauli (Fin n ⊕ κ)) * F.encoderMatrix z).submatrix e e := by
  ext x r
  simp only [eaKraus, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, qubitMix_tensorPow_op]
  simp only [eaFrameCode, eaDecoder, KrausFamily.single, Matrix.submatrix_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, eaEncoder_apply, jointEquiv_apply,
    Fintype.sum_prod_type]
  rw [sum_sumArrow]
  simp only [Finset.sum_mul, sum_sumArrow (fun u ↦ _ * toMatrix _ u _), toMatrix_embedAlice_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  set tk := F.tableKraus z (fun s ↦ Symp.embedAlice (Q s)) s
  set σ := toMatrix (GenPauli.ofSymp (sympEquivPi.symm j) : Pauli (Fin n))
  set En := F.encoderMatrix z
  set c : ℂ := ((∏ i, √(pauliDist p (j i)) : ℝ) : ℂ)
  have hK : (0 : ℝ) < K := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne K))
  have hk : ((√(K : ℝ) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.2 hK).ne'
  calc _ = (((√(K : ℝ))⁻¹ : ℝ) : ℂ) * ∑ y : Fin n → F2, ∑ b0 : κ → F2, tk (e x) (Sum.elim y b0) *
        ∑ y', c * σ y y' * (((√(K : ℝ) : ℝ) : ℂ) * En (Sum.elim y' b0) (e r)) := by
        congr 1
        exact Finset.sum_congr rfl fun y _ ↦ Fintype.sum_equiv eb _ _ fun _ ↦ rfl
    _ = c * ∑ y : Fin n → F2, ∑ b0 : κ → F2, ∑ y',
        tk (e x) (Sum.elim y b0) * σ y y' * En (Sum.elim y' b0) (e r) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun b0 _ ↦
          Finset.sum_congr rfl fun y' _ ↦ ?_
        rw [Complex.ofReal_inv]
        linear_combination (c * tk (e x) (Sum.elim y b0) * σ y y' * En (Sum.elim y' b0) (e r)) *
          inv_mul_cancel₀ hk
    _ = _ := by
        refine congrArg (c * ·) ?_
        conv_lhs => rw [Finset.sum_comm]
        conv_lhs => enter [2, b0]; rw [Finset.sum_comm]
        conv_lhs => rw [Finset.sum_comm]

/-- **An entanglement-assisted stabilizer code with a correction table is an entanglement-assisted
code at least as good as its decoding**: the fidelity of `eaFrameCode` on the Pauli channel is
at least the probability that the sender's error `v` and the correction `Q` of its syndrome
differ by an element of the stabilizer (restricted to the sender's qubits). -/
theorem succProb_le_fidelity_eaFrameCode [Fintype K'] [DecidableEq K'] [NeZero M] [NeZero K]
    {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hB : ∀ w : Symp κ F2, Symp.sumElim (0 : Symp (Fin n) F2) w ∈ Symp.dual S.hat → w = 0) :
    succProb (S.hat.comap Symp.embedAlice).toAddSubgroup
        (fun v ↦ sympSyndrome F.gen (Symp.embedAlice v)) (iidPauli (pauliDist p)) Q ≤
      (eaFrameCode F z Q e eb p hB).fidelity := by
  have hM : (M : ℝ) = 2 ^ Fintype.card lam := by
    have := Fintype.card_congr e
    rw [Fintype.card_fin, Fintype.card_fun, ZMod.card] at this
    exact_mod_cast this
  have hM2 : (M : ℝ) ^ 2 = 4 ^ Fintype.card lam := by
    rw [hM, ← pow_mul, mul_comm, pow_mul]
    norm_num
  have hMpos : (0 : ℝ) < (M : ℝ) ^ 2 := by rw [hM2]; positivity
  have hT : ((qubitMix p).tensorPow n).map = ((pauliChannel p).tensorPow n).map :=
    KrausFamily.map_tensorPow_congr (map_qubitMix hp) n
  rw [fidelity_eq_entFidelity_eaKraus _ hT, entFidelity_map, Fintype.card_fin,
    le_div_iff₀ hMpos, succProb,
    Finset.sum_mul]
  change _ ≤ ∑ k : (K' → F2) × ((Fin n → F2 × F2) × Unit), Complex.normSq
    ((eaKraus (eaFrameCode F z Q e eb p hB) ((qubitMix p).tensorPow n)).op k).trace
  simp only [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
  rw [Finset.sum_comm, ← Equiv.sum_comp sympEquivPi]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have hw := iidPauli_nonneg (pauliDist_nonneg hp) v
  have hc : (∏ i, √(pauliDist p (sympEquivPi v i))) * (∏ i, √(pauliDist p (sympEquivPi v i))) =
      iidPauli (pauliDist p) v := by
    rw [← Finset.prod_mul_distrib, iidPauli_eq]
    exact Finset.prod_congr rfl fun i _ ↦ Real.mul_self_sqrt (pauliDist_nonneg hp _)
  have key : ∀ s : K' → F2, Complex.normSq ((eaKraus (eaFrameCode F z Q e eb p hB)
      ((qubitMix p).tensorPow n)).op (s, sympEquivPi v, ())).trace =
      iidPauli (pauliDist p) v * Complex.normSq (F.tableKraus z (fun s ↦ Symp.embedAlice (Q s)) s *
        toMatrix (Pauli.embedAlice (GenPauli.ofSymp v) : Pauli (Fin n ⊕ κ)) *
        F.encoderMatrix z).trace := by
    intro s
    rw [eaKraus_op_eaFrameCode, Matrix.trace_smul, smul_eq_mul, Complex.normSq_mul,
      Complex.normSq_ofReal, trace_submatrix_equiv, Equiv.symm_apply_apply, hc]
  refine le_of_le_of_eq ?_ (Finset.sum_congr rfl fun s _ ↦ key s).symm
  rw [← Finset.mul_sum]
  split_ifs with hs
  · rw [hM2]
    refine mul_le_mul_of_nonneg_left ?_ hw
    set E : Pauli (Fin n ⊕ κ) := Pauli.embedAlice (GenPauli.ofSymp v)
    have hE : E.toSymp - Symp.embedAlice (Q (F.syndrome E)) ∈ S.hat := by
      rw [Pauli.toSymp_embedAlice, GenPauli.toSymp_ofSymp, ← map_sub]
      have : F.syndrome E = sympSyndrome F.gen (Symp.embedAlice v) := by
        rw [show F.syndrome E = Pauli.syndrome F.gen E from rfl, ← sympSyndrome_toSymp,
          Pauli.toSymp_embedAlice, GenPauli.toSymp_ofSymp]
      rw [this]
      exact hs
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun s _ ↦ Complex.normSq_nonneg _)
      (Finset.mem_univ (F.syndrome E)))
    rw [F.tableKraus_mul_toMatrix_mul_encoderMatrix z _ E, ite_eq_left rfl,
      normSq_trace_toMatrix_of_toSymp_eq_zero
        (F.toSymp_logicalAction_table_eq_zero (fun s ↦ Symp.embedAlice (Q s)) hE)]
  · rw [zero_mul]
    exact mul_nonneg hw (Finset.sum_nonneg fun s _ ↦ Complex.normSq_nonneg _)

end EAFrameCode

end Capacity

namespace EAQECC

/-- **No nontrivial Pauli operator on the receiver's qubits commutes with the Brun–Devetak–Hsieh
extended stabilizer**: `X_j` and `Z_j` on the `j`-th ebit are detected by the extended
generators `Z̄_j ⊗ Z_j` and `X̄_j ⊗ X_j`. Hence the receiver's half of every code state is
maximally mixed. -/
theorem eq_zero_of_sumElim_mem_dual_extendedStabCode_hat {ι : Type} [Fintype ι] (C : EAQECC ι)
    (w : Symp (Fin C.ebits) F2)
    (h : Symp.sumElim (0 : Symp ι F2) w ∈ Symp.dual C.extendedStabCode.hat) : w = 0 := by
  have hmem : ∀ a, C.extendedSympGens a ∈ C.extendedStabCode.hat := fun a ↦ by
    rw [C.extendedStabCode_hat]
    exact Submodule.subset_span ⟨a, rfl⟩
  rw [Symp.mem_dual] at h
  apply Symp.ext_xz
  · funext j
    have := h _ (hmem (Sum.inr (Sum.inr j)))
    simp only [extendedSympGens, Sum.elim_inr, Symp.form_sumElim] at this
    simpa [Symp.form_apply] using this
  · funext j
    have := h _ (hmem (Sum.inr (Sum.inl j)))
    simp only [extendedSympGens, Sum.elim_inr, Sum.elim_inl, Symp.form_sumElim] at this
    simpa [Symp.form_apply] using this

end EAQECC

namespace Capacity

open Pauli StabCode CosetDecoding

/-! ### The entanglement-assisted hashing bound and the EA capacity of Pauli channels -/

section EAHashing

/-- **The entanglement-assisted hashing bound in the Hilbert-space model**: on the qubit Pauli
channel with error probabilities `p`, every rate `R ≥ 0` with `R < 1 - H₂(p)/2` (in natural
units, `2 R log 2 + H(p) < 2 log 2`) is achievable with entanglement assistance, by random
Brun–Devetak–Hsieh codes with maximal assistance and maximum-likelihood decoding
(`EAQECC.ea_hashing_bound_maximal`) turned into `EACode`s (`succProb_le_fidelity_eaFrameCode`).
-/
theorem isAchievableEARate_pauliChannel {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : 2 * R * Real.log 2 + ∑ i, Real.negMulLog (p i) < 2 * Real.log 2) :
    IsAchievableEARate (pauliChannel p) R := by
  intro ε hε
  obtain ⟨N, hN⟩ := EAQECC.ea_hashing_bound_maximal (pauliDist_nonneg hp)
    (by rw [sum_pauliDist, hp1]) hR0 (by rwa [entropy_pauliDist]) hε
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  obtain ⟨C, hCk, -, hC⟩ := hN n (le_of_max_le_left hn)
  obtain ⟨gen, hgen⟩ := C.extendedStabCode.exists_isBasis
  obtain ⟨L⟩ := C.extendedStabCode.exists_logicalFrame
  obtain ⟨F, -, -, -⟩ := exists_frame hgen L
  obtain ⟨z⟩ := F.toLogicalFrame.nonempty_zeroState
  set σ : Symp (Fin n) F2 → (Fin C.extendedStabCode.rank → F2) :=
    fun v ↦ sympSyndrome F.gen (Symp.embedAlice v) with hσdef
  have hσ : ∀ u v, σ u = σ v ↔ u - v ∈ (Symp.dual C.V).toAddSubgroup := fun u v ↦ by
    rw [hσdef, F.isBasis.isGeneratedBy.sympSyndrome_eq_iff, ← map_sub]
    exact C.embedAlice_sub_mem_dual_hat_iff u v
  obtain ⟨Q, hQ⟩ := exists_isMaxLikelihood C.radical.toAddSubgroup σ (iidPauli (pauliDist p))
  have hsucc := hC σ hσ Q hQ
  let e : Fin (2 ^ C.numLogical) ≃ (Fin C.extendedStabCode.numLogical → F2) :=
    (Fintype.equivFinOfCardEq (by simp [EAQECC.numLogical_extendedStabCode])).symm
  let eb : Fin (2 ^ C.ebits) ≃ (Fin C.ebits → F2) := (Fintype.equivFinOfCardEq (by simp)).symm
  have : NeZero (2 ^ C.numLogical) := ⟨pow_ne_zero _ two_ne_zero⟩
  have : NeZero (2 ^ C.ebits) := ⟨pow_ne_zero _ two_ne_zero⟩
  have hB := C.eq_zero_of_sumElim_mem_dual_extendedStabCode_hat
  have hrad : C.extendedStabCode.hat.comap Symp.embedAlice = C.radical :=
    Submodule.ext fun v ↦ Submodule.mem_comap.trans (C.embedAlice_mem_extendedStabCode_hat v)
  refine ⟨2 ^ C.numLogical, 2 ^ C.ebits, ?_, eaFrameCode F z Q e eb p hB, hsucc.trans ?_⟩
  · have hn0 : (0 : ℝ) < n := by
      have : 1 ≤ n := le_of_max_le_right hn
      exact_mod_cast this
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
      le_div_iff₀ hn0]
    nlinarith
  · have h := succProb_le_fidelity_eaFrameCode F z Q e eb hp hB
    rwa [hrad] at h

/-- **The entanglement-assisted quantum capacity of a qubit Pauli channel**:
`Q_E(N_p) = 1 - H₂(p)/2` qubits per channel use, with `H₂(p)` the Shannon entropy of the error
distribution in bits. The converse is `eaCapacity_pauliChannel_le` (the
Bennett–Shor–Smolin–Thapliyal bound `Q_E ≤ I_max/2`), the achievability is the EA hashing bound
`isAchievableEARate_pauliChannel`. -/
theorem eaCapacity_pauliChannel {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    eaCapacity (pauliChannel p) = 1 - (∑ i, Real.negMulLog (p i)) / (2 * Real.log 2) := by
  have hN := isTP_pauliChannel hp hp1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine le_antisymm (eaCapacity_pauliChannel_le hp hp1)
    (le_of_forall_lt_imp_le_of_dense fun R hR ↦ ?_)
  rcases lt_or_ge R 0 with hR0 | hR0
  · exact hR0.le.trans (eaCapacity_nonneg hN)
  · refine le_csSup (bddAbove_eaAchievable hN) (isAchievableEARate_pauliChannel hp hp1 hR0 ?_)
    have h1 : R * (2 * Real.log 2) <
        (1 - (∑ i, Real.negMulLog (p i)) / (2 * Real.log 2)) * (2 * Real.log 2) :=
      mul_lt_mul_of_pos_right hR (by positivity)
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (by positivity)] at h1
    linarith

/-- **The entanglement-assisted quantum capacity of the depolarizing channel**:
`Q_E(D_p) = 1 - (h₂(p) + p log₂ 3)/2`. -/
theorem eaCapacity_depolarizingChannel {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    eaCapacity (depolarizingChannel p) =
      1 - (Real.binEntropy p + p * Real.log 3) / (2 * Real.log 2) := by
  have hw : ∀ i, 0 ≤ (![1 - p, p / 3, p / 3, p / 3] : Fin 4 → ℝ) i := fun i ↦ by
    fin_cases i <;> simp <;> linarith
  have hs : ∑ i, (![1 - p, p / 3, p / 3, p / 3] : Fin 4 → ℝ) i = 1 := by
    simp only [Fin.sum_univ_four]
    simp
    ring
  rw [depolarizingChannel, eaCapacity_pauliChannel hw hs, sum_negMulLog_depolarizing']

end EAHashing

end Capacity
