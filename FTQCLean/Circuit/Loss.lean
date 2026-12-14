/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Circuit
import FTQCLean.Clifford.Matrix.Group
import FTQCLean.Quantum.Channel.Noise
import FTQCLean.Quantum.Code.Erasure
import FTQCLean.Stabilizer.CSS
import FTQCLean.Stabilizer.Hilbert.Detection

/-!
# Atom loss, superchecks, gate deletion, pair-loss correlations, and Pauli envelopes

This module formalizes the core mathematical machinery for neutral-atom loss in fault-tolerant
quantum circuits and stabilizer codes:

1. **Superchecks and stabilizer erasure tolerance**: given a set `L : Finset ι` of lost qubits,
   the supercheck stabilizer `S.superchecks L` consists of all stabilizer elements supported
   completely outside `L` (Stace–Barrett–Doherty). Removing `|L|` qubits costs at most `2 |L|`
   independent stabilizer generators (`|L|` each for `X`- and `Z`-checks in a CSS code). A
   distance-`d` stabilizer code corrects any heralded erasure pattern of size `|L| < d`, and more
   generally any combination of `|L|` heralded erasures and `t` unknown Pauli errors with
   `|L| + 2 t < d` (Grassl–Beth–Pellizzari; Gottesman Proposition 2.12). By symplectic duality,
   erasure correctability on `L` is equivalent to the **Bravyi–Terhal cleaning lemma**: every
   logical operator can be cleaned off `L` by multiplying by a stabilizer element.
2. **Delayed atom-loss patterns and gate deletion**: `LossPattern Q len` tracks when each atom is
   lost, detected (heralded when `detectedAt = lostFrom`, delayed when `lostFrom < detectedAt`),
   and reloaded. Under the gate-deletion convention of Liu et al., `CliffordCircuit.given c ℓ`
   drops every 1-qubit or 2-qubit gate whose support intersects the absent atoms at that step, so
   an atom absent throughout the circuit is left untouched by `(c.given ℓ).toPauliAut`.
3. **Correlated pair-loss model `(p_l, p_c)`**: on a 2-qubit gate with both atoms initially
   present, the exact joint loss distribution `pairLossProb p_l p_c` of Perrin–Roger–Pupillo has
   single-atom marginal loss rate `(p_l / 2) * (1 + p_c)` and pair-loss covariance
   `p_l * p_c - ((p_l / 2) * (1 + p_c)) ^ 2`.
4. **Pauli depolarization and Pauli-envelope dominance**: complete Pauli depolarization
   `pauliDepolarize L` on a lost subset `L` is a CPTP Kraus channel (`pauliDepolarizeKraus L`),
   equals `(I_L / 2^|L|) ⊗ Tr_L(ρ)` (`pauliDepolarize_eq_partialTrace_tensor_id`), absorbs any
   Pauli error supported on `L`, composes over unions, propagates through Clifford unitaries to
   a Pauli-envelope mixture, and yields Pauli-envelope upper bounds on total logical failure
   probabilities (`pauliEnvelope_logicalErr_le`).

Sources:
* D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May 2024),
  Section 2.5 (Theorem 2.10, Proposition 2.12) and Section 3.3.
* M. Grassl, T. Beth, and T. Pellizzari, *Codes for the quantum erasure channel*, Phys. Rev. A
  56, 33 (1997), `quant-ph/9610042v2`.
* T. M. Stace, S. D. Barrett, and A. C. Doherty, *Thresholds for topological codes in the presence
  of loss*, Phys. Rev. Lett. 102, 200501 (2009), `0904.3556v1`.
* S. Bravyi and B. Terhal, *A no-go theorem for a two-dimensional self-correcting quantum memory
  based on stabilizer codes*, New J. Phys. 11, 043029 (2009) (Cleaning Lemma).
* B. Liu et al., *Fault-tolerant quantum computation under delayed atom loss*, `2603.04156v3`,
  Definitions 1–4 and Theorem 1.
* H. Perrin, A. Roger, and G. Pupillo, `2603.24237v2`, Section II.B (correlated pair loss).

## Main definitions

* `StabCode.superchecks`, `CSSCode.superchecks`: supercheck subcodes supported outside `L`.
* `StabCode.CorrectsErasure`: combinatorial stabilizer erasure correction on `L`.
* `LossPattern`, `LossPattern.IsValid`, `LossPattern.IsHeralded`, `LossPattern.isAbsentAt`:
  heralded and delayed atom-loss schedules with reload.
* `CliffordGate.support`, `CliffordGate.isDropped`, `CliffordCircuit.given`: gate deletion under a
  loss pattern.
* `pairLossProb`: correlated two-atom pair-loss probability distribution `(p_l, p_c)`.
* `pauliDepolarize`, `pauliDepolarizeKraus`: complete Pauli depolarization channel on `L`.

## Main statements

* `StabCode.superchecks_le`, `StabCode.rank_superchecks_ge`,
  `CSSCode.toStabCode_superchecks`, `CSSCode.finrank_C_X_superchecks_ge`.
* `StabCode.correctsErasure_iff`, `StabCode.correctsErasure_of_card_lt`,
  `StabCode.corrects_erasure_and_pauli`.
* `Symp.dual_supported`, `StabCode.exists_logical_disjoint_of_correctsErasure`,
  `StabCode.correctsErasure_iff_exists_logical_disjoint` (Bravyi–Terhal cleaning lemma).
* `CliffordCircuit.given_none`, `CliffordCircuit.given_preserves_absent`.
* `pairLossProb_nonneg`, `sum_pairLossProb_eq_one`, `pairLossProb_marginal_fst`,
  `pairLossProb_marginal_snd`, `pairLossProb_cov`.
* `isTP_pauliDepolarizeKraus`, `pauliDepolarize_eq_partialTrace_tensor_id`,
  `pauliDepolarize_singleton`, `pauliDepolarize_comp`, `conj_pauliDepolarize_by_clifford`,
  `StabCode.CorrectsErasure.corrects_pauliDepolarizeKraus`, `pauliEnvelope_logicalErr_le`,
  `pauliEnvelope_channel_logicalErr_le`.
-/

open Finset Matrix Module

/-! ## Section 1: Superchecks, Erasure Tolerance, and the Cleaning Lemma -/

section SymplecticSupportDual

variable {ι K : Type*} [Fintype ι] [Field K]

/-- The symplectic dual of the subspace of vectors supported on `s` is the subspace of vectors
supported on the complement `sᶜ`. -/
theorem Symp.dual_supported (s : Set ι) :
    Symp.dual (Symp.supported s : Submodule K (Symp ι K)) = Symp.supported sᶜ := by
  classical
  refine le_antisymm (fun w hw i hi => ?_)
    (fun w hw v hv => Symp.form_eq_zero_of_disjoint disjoint_compl_right hv hw)
  have his : i ∈ s := Set.notMem_compl_iff.mp hi
  have h1 : Symp.mk (0 : ι → K) (Pi.single i (1 : K)) ∈ Symp.supported s := fun j hj => by
    have hji : j ≠ i := fun h => hj (h ▸ his)
    simp [hji]
  have h2 : Symp.mk (Pi.single i (1 : K)) (0 : ι → K) ∈ Symp.supported s := fun j hj => by
    have hji : j ≠ i := fun h => hj (h ▸ his)
    simp [hji]
  have hx := hw _ h1
  have hz := hw _ h2
  simp only [Symp.form_apply, Symp.z_mk, Symp.x_mk, zero_dotProduct, single_dotProduct,
    one_mul, sub_zero, zero_sub, neg_eq_zero, Symp.x_apply, Symp.z_apply] at hx hz
  exact ⟨hx, hz⟩

/-- The symplectic dual of an intersection of subspaces is the sum of their duals. -/
theorem Symp.dual_inf (V W : Submodule K (Symp ι K)) :
    Symp.dual (V ⊓ W) = Symp.dual V ⊔ Symp.dual W :=
  LinearMap.BilinForm.orthogonal_inf_of_nondegenerate Symp.form_nondegenerate Symp.form_isRefl

/-- The symplectic dual of a sum of subspaces is the intersection of their duals. -/
theorem Symp.dual_sup (V W : Submodule K (Symp ι K)) :
    Symp.dual (V ⊔ W) = Symp.dual V ⊓ Symp.dual W :=
  LinearMap.BilinForm.orthogonal_sup

end SymplecticSupportDual

namespace StabCode

variable {ι : Type*} [Fintype ι]

/-- The supercheck stabilizer on the surviving qubits off `L`: the subgroup of stabilizer elements
of `S` whose support is disjoint from the lost qubit set `L`
(Stace–Barrett–Doherty `0904.3556v1`). -/
def superchecks (S : StabCode ι) (L : Finset ι) : StabCode ι where
  toSubgroup := S.toSubgroup ⊓ GenPauli.supportedOn (L : Set ι)ᶜ
  neg_one_notMem' h := S.neg_one_notMem h.1

/-- Membership in `S.superchecks L`: stabilizer elements supported completely outside `L`. -/
@[simp] theorem mem_superchecks {S : StabCode ι} {L : Finset ι} {P : Pauli ι} :
    P ∈ S.superchecks L ↔ P ∈ S ∧ Disjoint P.support L := by
  change P ∈ S ∧ P ∈ GenPauli.supportedOn (L : Set ι)ᶜ ↔ P ∈ S ∧ Disjoint P.support L
  rw [GenPauli.mem_supportedOn_iff_support, Set.subset_compl_iff_disjoint_right,
    Finset.disjoint_coe]

/-- Superchecks form a subcode of the original stabilizer. -/
theorem superchecks_le (S : StabCode ι) (L : Finset ι) : S.superchecks L ≤ S :=
  fun _ h => h.1

/-- Losing no qubits leaves the stabilizer unchanged. -/
@[simp] theorem superchecks_empty (S : StabCode ι) : S.superchecks ∅ = S := by
  ext P
  simp

/-- Losing more qubits yields fewer superchecks. -/
theorem superchecks_anti (S : StabCode ι) {L₁ L₂ : Finset ι} (h : L₁ ⊆ L₂) :
    S.superchecks L₂ ≤ S.superchecks L₁ :=
  fun _ hP =>
    mem_superchecks.2 ⟨(mem_superchecks.1 hP).1, (mem_superchecks.1 hP).2.mono_right h⟩

/-- The symplectic classes of `S.superchecks L` are the classes of `S` supported off `L`. -/
theorem hat_superchecks (S : StabCode ι) (L : Finset ι) :
    (S.superchecks L).hat = S.hat ⊓ Symp.supported (L : Set ι)ᶜ := by
  ext v
  simp only [mem_hat, Submodule.mem_inf]
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact ⟨⟨P, hP.1, rfl⟩, hP.2⟩
  · rintro ⟨⟨P, hP, rfl⟩, hv⟩
    exact ⟨P, ⟨hP, hv⟩, rfl⟩

/-- Removing `|L|` qubits imposes at most `2 |L|` linear constraints on the stabilizer, so the
supercheck rank satisfies `S.rank ≤ (S.superchecks L).rank + 2 * L.card`
(Stace–Barrett–Doherty `0904.3556v1`). -/
theorem rank_superchecks_ge (S : StabCode ι) (L : Finset ι) :
    S.rank ≤ (S.superchecks L).rank + 2 * L.card := by
  let res : S.hat →ₗ[F2] ({i // i ∈ L} → F2 × F2) :=
    { toFun := fun v i => (Symp.x v.val i.val, Symp.z v.val i.val)
      map_add' := fun v w => by ext i <;> rfl
      map_smul' := fun c v => by ext i <;> rfl }
  have hker : (LinearMap.ker res).map S.hat.subtype = (S.superchecks L).hat := by
    rw [hat_superchecks]
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Submodule.mem_inf,
      Symp.mem_supported, Set.mem_compl_iff, Finset.mem_coe, not_not]
    constructor
    · rintro ⟨⟨v, hv⟩, hres, rfl⟩
      refine ⟨hv, fun i hi => ?_⟩
      have hi' := congrFun hres ⟨i, hi⟩
      exact ⟨congrArg Prod.fst hi', congrArg Prod.snd hi'⟩
    · rintro ⟨hv, hsupp⟩
      refine ⟨⟨v, hv⟩, ?_, rfl⟩
      funext ⟨i, hi⟩
      exact Prod.ext (hsupp i hi).1 (hsupp i hi).2
  have hker_dim : finrank F2 (LinearMap.ker res) = (S.superchecks L).rank := by
    rw [rank, ← hker, Submodule.finrank_map_subtype_eq]
  have hrange_le : finrank F2 (LinearMap.range res) ≤ 2 * L.card := by
    calc finrank F2 (LinearMap.range res)
        ≤ finrank F2 ({i // i ∈ L} → F2 × F2) := Submodule.finrank_le _
      _ = Fintype.card {i // i ∈ L} * finrank F2 (F2 × F2) := by
          rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = 2 * L.card := by
          rw [Fintype.card_coe, Module.finrank_prod, Module.finrank_self]
          ring
  have hrank_nullity := LinearMap.finrank_range_add_finrank_ker res
  rw [hker_dim] at hrank_nullity
  change finrank F2 S.hat ≤ (S.superchecks L).rank + 2 * L.card
  omega

/-- A stabilizer code `S` corrects heralded erasures on the qubit set `L` when it corrects all
Pauli errors supported on `L` (Grassl–Beth–Pellizzari `quant-ph/9610042v2`; Gottesman
Proposition 2.12). -/
def CorrectsErasure (S : StabCode ι) (L : Finset ι) : Prop :=
  S.CorrectsPaulis {E : Pauli ι | E.support ⊆ L}

/-- A stabilizer code corrects heralded erasures on `L` if and only if no nontrivial logical
operator (element of `N(S) \ ⟨i⟩ S`) is supported inside `L`. -/
theorem correctsErasure_iff {S : StabCode ι} {L : Finset ι} :
    S.CorrectsErasure L ↔ ∀ P ∈ S.normalizer, P.support ⊆ L → P.toSymp ∈ S.hat := by
  constructor
  · intro h P hPN hP
    have h1 : (1 : Pauli ι).support ⊆ L := by
      simp [GenPauli.support_def]
    have hres := h 1 h1 P hP (by simpa using hPN)
    simpa using hres
  · intro h E hE F hF hN
    have hE' : E ∈ GenPauli.supportedOn (L : Set ι) :=
      GenPauli.mem_supportedOn_iff_support.2 (Finset.coe_subset.2 hE)
    have hF' : F ∈ GenPauli.supportedOn (L : Set ι) :=
      GenPauli.mem_supportedOn_iff_support.2 (Finset.coe_subset.2 hF)
    have hEF : (E⁻¹ * F).support ⊆ L :=
      Finset.coe_subset.1 (GenPauli.mem_supportedOn_iff_support.1 (mul_mem (inv_mem hE') hF'))
    exact h (E⁻¹ * F) hN hEF

/-- Symplectic characterization of erasure correction: `S` corrects erasures on `L` if and only if
every symplectic dual vector supported on `L` already belongs to `S.hat`. -/
theorem correctsErasure_iff_symp {S : StabCode ι} {L : Finset ι} :
    S.CorrectsErasure L ↔ Symp.dual S.hat ⊓ Symp.supported (L : Set ι) ≤ S.hat := by
  rw [correctsErasure_iff]
  constructor
  · intro h v ⟨hvD, hvL⟩
    have hPN : (GenPauli.ofSymp v : Pauli ι) ∈ S.normalizer := by
      rwa [mem_normalizer_iff_toSymp, GenPauli.toSymp_ofSymp]
    have hP : (GenPauli.ofSymp v : Pauli ι).support ⊆ L := by
      rw [GenPauli.support_def, GenPauli.toSymp_ofSymp]
      exact Finset.coe_subset.1 (Symp.mem_supported_iff.1 hvL)
    simpa [GenPauli.toSymp_ofSymp] using h (GenPauli.ofSymp v) hPN hP
  · intro h P hPN hP
    exact h ⟨mem_normalizer_iff_toSymp.1 hPN,
      Symp.mem_supported_iff.2 (Finset.coe_subset.2 hP)⟩

/-- A stabilizer code of distance at least `d` corrects any heralded erasure pattern of fewer than
`d` qubits (Grassl–Beth–Pellizzari `quant-ph/9610042v2`; Gottesman Theorem 2.10). -/
theorem correctsErasure_of_card_lt {S : StabCode ι} {d : ℕ} {L : Finset ι}
    (hd : S.DistGE d) (hL : L.card < d) : S.CorrectsErasure L := by
  rw [correctsErasure_iff]
  intro P hPN hP
  exact hd P hPN (lt_of_le_of_lt (Finset.card_le_card hP) hL)

/-- **Combined erasure and Pauli error correction**: a stabilizer code of distance at least `d`
corrects any pattern of `|L|` heralded erasures together with up to `t` unknown Pauli errors
outside `L`, provided `|L| + 2 * t < d`. -/
theorem corrects_erasure_and_pauli [DecidableEq ι] {S : StabCode ι} {d t : ℕ} {L : Finset ι}
    (hd : S.DistGE d) (hdt : L.card + 2 * t < d) :
    S.CorrectsPaulis {E : Pauli ι | (E.support \ L).card ≤ t} := by
  intro E hE F hF hN
  have hsub : (E⁻¹ * F).support ⊆ L ∪ ((E.support \ L) ∪ (F.support \ L)) := by
    intro i hi
    have hmul : (E⁻¹ * F).support ⊆ E.support ∪ F.support := by
      rw [GenPauli.support_def, GenPauli.toSymp_mul]
      refine (Symp.support_add_subset _ _).trans ?_
      rw [GenPauli.toSymp_inv, Symp.support_neg]
      rfl
    rcases Finset.mem_union.1 (hmul hi) with hiE | hiF
    · by_cases hiL : i ∈ L
      · exact Finset.mem_union_left _ hiL
      · exact Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hiE, hiL⟩))
    · by_cases hiL : i ∈ L
      · exact Finset.mem_union_left _ hiL
      · exact Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hiF, hiL⟩))
  have hw : (E⁻¹ * F).weight < d := by
    have hc1 : (E⁻¹ * F).support.card ≤ (L ∪ ((E.support \ L) ∪ (F.support \ L))).card :=
      Finset.card_le_card hsub
    have hc2 : (L ∪ ((E.support \ L) ∪ (F.support \ L))).card ≤
        L.card + ((E.support \ L).card + (F.support \ L).card) :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
    change (E⁻¹ * F).support.card < d
    have hE' : (E.support \ L).card ≤ t := hE
    have hF' : (F.support \ L).card ≤ t := hF
    omega
  exact hd (E⁻¹ * F) hN hw

/-- **Bravyi–Terhal Cleaning Lemma**: if a stabilizer code `S` corrects heralded erasures on `L`,
then every normalizer element `N ∈ N(S)` is equivalent modulo `S` to a normalizer element `N'`
supported completely outside `L`. -/
theorem exists_logical_disjoint_of_correctsErasure {S : StabCode ι} {L : Finset ι}
    (hL : S.CorrectsErasure L) {N : Pauli ι} (hN : N ∈ S.normalizer) :
    ∃ M ∈ S, ∃ N' ∈ S.normalizer, N = M * N' ∧ Disjoint N'.support L := by
  have hle : Symp.dual S.hat ≤ S.hat ⊔ Symp.supported (L : Set ι)ᶜ := by
    have h1 := Symp.dual_le_dual (correctsErasure_iff_symp.1 hL)
    rwa [Symp.dual_inf, Symp.dual_dual, Symp.dual_supported] at h1
  obtain ⟨s, hs, w, hw, hsw⟩ := Submodule.mem_sup.1 (hle (mem_normalizer_iff_toSymp.1 hN))
  obtain ⟨M, hMS, rfl⟩ := mem_hat.1 hs
  refine ⟨M, hMS, M⁻¹ * N, mul_mem (inv_mem (S.mem_normalizer_of_mem hMS)) hN,
    (mul_inv_cancel_left M N).symm, ?_⟩
  have htoSymp : (M⁻¹ * N).toSymp = w := by
    rw [GenPauli.toSymp_mul, GenPauli.toSymp_inv, ← hsw, neg_add_cancel_left]
  have hsupp : ((M⁻¹ * N).support : Set ι) ⊆ (L : Set ι)ᶜ := by
    rw [GenPauli.support_def, htoSymp]
    exact Symp.mem_supported_iff.1 hw
  exact Finset.disjoint_coe.1 (Set.subset_compl_iff_disjoint_right.1 hsupp)

/-- Exact equivalence between erasure correction on `L` and the cleaning property off `L`:
`S` corrects erasures on `L` if and only if every element of `N(S)` can be cleaned off `L` by
multiplying by a stabilizer element. -/
theorem correctsErasure_iff_exists_logical_disjoint {S : StabCode ι} {L : Finset ι} :
    S.CorrectsErasure L ↔
      ∀ N ∈ S.normalizer,
        ∃ M ∈ S, ∃ N' ∈ S.normalizer, N = M * N' ∧ Disjoint N'.support L := by
  refine ⟨fun hL _ hN => exists_logical_disjoint_of_correctsErasure hL hN, fun hclean => ?_⟩
  rw [correctsErasure_iff_symp]
  have hle : Symp.dual S.hat ≤ S.hat ⊔ Symp.supported (L : Set ι)ᶜ := by
    intro v hv
    have hN : (GenPauli.ofSymp v : Pauli ι) ∈ S.normalizer := by
      rwa [mem_normalizer_iff_toSymp, GenPauli.toSymp_ofSymp]
    obtain ⟨M, hMS, N', -, hMN', hdisj⟩ := hclean _ hN
    have hv' : v = M.toSymp + N'.toSymp := by
      rw [← GenPauli.toSymp_ofSymp (φ := F2.toPhase) v, hMN', GenPauli.toSymp_mul]
    rw [hv']
    refine Submodule.add_mem_sup (toSymp_mem_hat hMS) ?_
    exact Symp.mem_supported_iff.2
      (Set.subset_compl_iff_disjoint_right.2 (Finset.disjoint_coe.2 hdisj))
  have hdual := Symp.dual_le_dual hle
  rw [Symp.dual_dual, Symp.dual_sup, Symp.dual_supported, compl_compl] at hdual
  exact hdual

/-- Bridge to the Hilbert-space erasure criterion (Gottesman Proposition 2.12): `S.codeSpace`
corrects the erasure operators `Matrix.erasureOp L` if and only if `S.CorrectsErasure L`. -/
theorem correctsErasure_iff_codeSpace [DecidableEq ι] {S : StabCode ι} {L : Finset ι} :
    QCode.Corrects S.codeSpace (Set.range (Matrix.erasureOp (X := fun _ : ι => F2) L)) ↔
      S.CorrectsErasure L := by
  rw [QCode.corrects_erasureOp_iff, show (ManyBody.supportedOperators (fun _ : ι => F2) L :
      Set (Matrix (ι → F2) (ι → F2) ℂ)) =
      (Subalgebra.toSubmodule (ManyBody.supportedOperators (fun _ : ι => F2) L).toSubalgebra :
        Set (Matrix (ι → F2) (ι → F2) ℂ)) from rfl,
    ← GenPauli.span_toMatrix_support_subset (φ := F2.toPhase) Pauli.phaseChar
      Pauli.isPrimitive_phaseChar_toPhase L,
    QCode.detects_span_iff, detects_codeSpace_iff, correctsErasure_iff]
  exact ⟨fun h P hPN hP => h P hP hPN, fun h P hP hPN => h P hPN hP⟩

end StabCode

namespace CSSCode

/-- The binary linear subcode of vectors vanishing on all qubits in `L`. -/
def vanishingOn {ι : Type*} (L : Finset ι) : LinearCode F2 ι where
  carrier := {x | ∀ i ∈ L, x i = 0}
  add_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  zero_mem' _ _ := rfl
  smul_mem' c _ hx i hi := by simp [hx i hi]

@[simp] theorem mem_vanishingOn {ι : Type*} {L : Finset ι} {x : ι → F2} :
    x ∈ vanishingOn L ↔ ∀ i ∈ L, x i = 0 :=
  Iff.rfl

/-- Restricting a binary linear code `C` to codewords vanishing on `L` lowers its dimension by at
most `|L|`. -/
theorem finrank_le_finrank_inf_vanishingOn_add {ι : Type*} [Finite ι] (C : LinearCode F2 ι)
    (L : Finset ι) :
    finrank F2 C ≤ finrank F2 (C ⊓ vanishingOn L : LinearCode F2 ι) + L.card := by
  let res : C →ₗ[F2] ({i // i ∈ L} → F2) :=
    { toFun := fun x i => x.val i.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker : (LinearMap.ker res).map C.subtype = C ⊓ vanishingOn L := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Submodule.mem_inf,
      mem_vanishingOn]
    constructor
    · rintro ⟨⟨x, hx⟩, hres, rfl⟩
      exact ⟨hx, fun i hi => congrFun hres ⟨i, hi⟩⟩
    · rintro ⟨hx, hv⟩
      exact ⟨⟨x, hx⟩, funext fun ⟨i, hi⟩ => hv i hi, rfl⟩
  have hker_dim : finrank F2 (LinearMap.ker res) =
      finrank F2 (C ⊓ vanishingOn L : LinearCode F2 ι) := by
    rw [← hker, Submodule.finrank_map_subtype_eq]
  have hrange_le : finrank F2 (LinearMap.range res) ≤ L.card := by
    calc finrank F2 (LinearMap.range res)
        ≤ finrank F2 ({i // i ∈ L} → F2) := Submodule.finrank_le _
      _ = L.card := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have hrank_nullity := LinearMap.finrank_range_add_finrank_ker res
  omega

variable {ι : Type*} [Fintype ι]

/-- The CSS supercheck code supported completely off the lost qubit set `L`: both `X`-checks and
`Z`-checks are restricted to vectors vanishing on `L` (Stace–Barrett–Doherty `0904.3556v1`). -/
def superchecks (C : CSSCode ι) (L : Finset ι) : CSSCode ι where
  C_X := C.C_X ⊓ vanishingOn L
  C_Z := C.C_Z ⊓ vanishingOn L
  orth := le_trans inf_le_left (le_trans C.orth (LinearCode.dual_anti inf_le_left))

@[simp] theorem mem_C_X_superchecks {C : CSSCode ι} {L : Finset ι} {x : ι → F2} :
    x ∈ (C.superchecks L).C_X ↔ x ∈ C.C_X ∧ ∀ i ∈ L, x i = 0 :=
  Iff.rfl

@[simp] theorem mem_C_Z_superchecks {C : CSSCode ι} {L : Finset ι} {z : ι → F2} :
    z ∈ (C.superchecks L).C_Z ↔ z ∈ C.C_Z ∧ ∀ i ∈ L, z i = 0 :=
  Iff.rfl

/-- Forming CSS superchecks commutes with conversion to a stabilizer code. -/
theorem toStabCode_superchecks (C : CSSCode ι) (L : Finset ι) :
    (C.superchecks L).toStabCode = C.toStabCode.superchecks L := by
  ext P
  simp only [mem_toStabCode, StabCode.mem_superchecks, mem_C_X_superchecks, mem_C_Z_superchecks,
    Finset.disjoint_right, GenPauli.mem_support, not_or, not_not]
  constructor
  · rintro ⟨⟨hx, hxL⟩, ⟨hz, hzL⟩, hph⟩
    exact ⟨⟨hx, hz, hph⟩, fun i hi => ⟨hxL i hi, hzL i hi⟩⟩
  · rintro ⟨⟨hx, hz, hph⟩, hL⟩
    exact ⟨⟨hx, fun i hi => (hL hi).1⟩, ⟨hz, fun i hi => (hL hi).2⟩, hph⟩

/-- Removing `|L|` qubits costs at most `|L|` independent `X`-type stabilizer generators. -/
theorem finrank_C_X_superchecks_ge (C : CSSCode ι) (L : Finset ι) :
    finrank F2 C.C_X ≤ finrank F2 (C.superchecks L).C_X + L.card :=
  finrank_le_finrank_inf_vanishingOn_add C.C_X L

/-- Removing `|L|` qubits costs at most `|L|` independent `Z`-type stabilizer generators. -/
theorem finrank_C_Z_superchecks_ge (C : CSSCode ι) (L : Finset ι) :
    finrank F2 C.C_Z ≤ finrank F2 (C.superchecks L).C_Z + L.card :=
  finrank_le_finrank_inf_vanishingOn_add C.C_Z L

end CSSCode

/-! ## Section 2: Delayed Atom-Loss Patterns and Gate Deletion on Clifford Circuits -/

/-- An atom-loss pattern on a circuit of length `len`: for each atom `q : Q`, records the step
`lostFrom q` at which `q` is lost (`none` if never lost), the step `detectedAt q` at which the
loss is heralded or detected, and the step `reloadedAt q` at which a fresh atom replaces `q`
(Liu et al. `2603.04156v3`, Sections 2 and 4). -/
structure LossPattern (Q : Type*) (len : ℕ) where
  /-- Step at which atom `q` is lost (`none` if never lost). -/
  lostFrom : Q → Option (Fin (len + 1))
  /-- Step at which loss of `q` is detected (`detectedAt = lostFrom` is heralded loss;
  `lostFrom < detectedAt` is delayed loss). -/
  detectedAt : Q → Option (Fin (len + 1))
  /-- Step at which a fresh atom replaces `q` (`none` if never reloaded). -/
  reloadedAt : Q → Option (Fin (len + 1))

namespace LossPattern

variable {Q : Type*} {len : ℕ}

/-- The trivial loss pattern in which no atom is ever lost, detected, or reloaded. -/
def none : LossPattern Q len where
  lostFrom _ := Option.none
  detectedAt _ := Option.none
  reloadedAt _ := Option.none

/-- Well-formedness of a loss pattern: if an atom is never lost, it is neither detected nor
reloaded; if it is lost at `t₀`, any detection occurs at `t₁ ≥ t₀`, and any reload occurs at
`t₂ ≥ t₀` and (when detected) `t₂ ≥ t₁`. -/
def IsValid (ℓ : LossPattern Q len) : Prop :=
  ∀ q, match ℓ.lostFrom q with
    | Option.none => ℓ.detectedAt q = Option.none ∧ ℓ.reloadedAt q = Option.none
    | some t₀ =>
        (∀ t₁, ℓ.detectedAt q = some t₁ → t₀ ≤ t₁) ∧
        (∀ t₂, ℓ.reloadedAt q = some t₂ →
          t₀ ≤ t₂ ∧ ∀ t₁, ℓ.detectedAt q = some t₁ → t₁ ≤ t₂)

/-- A loss pattern is heralded when every atom loss is detected at the exact step it occurs. -/
def IsHeralded (ℓ : LossPattern Q len) : Prop :=
  ∀ q, ℓ.detectedAt q = ℓ.lostFrom q

/-- Whether atom `q` is absent at circuit step `t`: `true` if and only if `q` was lost at some
step `t₀ ≤ t` and has not yet been reloaded by step `t`. -/
def isAbsentAt (ℓ : LossPattern Q len) (q : Q) (t : Fin (len + 1)) : Bool :=
  match ℓ.lostFrom q with
  | Option.none => false
  | some t₀ =>
      decide (t₀ ≤ t) &&
        match ℓ.reloadedAt q with
        | Option.none => true
        | some t₂ => decide (t < t₂)

/-- Characterization of `LossPattern.isAbsentAt`. -/
theorem isAbsentAt_eq_true (ℓ : LossPattern Q len) (q : Q) (t : Fin (len + 1)) :
    ℓ.isAbsentAt q t = true ↔
      ∃ t₀, ℓ.lostFrom q = some t₀ ∧ t₀ ≤ t ∧
        ∀ t₂, ℓ.reloadedAt q = some t₂ → t < t₂ := by
  unfold isAbsentAt
  cases hloss : ℓ.lostFrom q with
  | none => simp
  | some t₀ =>
    cases hrel : ℓ.reloadedAt q with
    | none => simp
    | some t₂ => simp

/-- If an atom is never lost, it is never absent. -/
@[simp] theorem isAbsentAt_of_lostFrom_none {ℓ : LossPattern Q len} {q : Q}
    (h : ℓ.lostFrom q = Option.none) (t : Fin (len + 1)) :
    ℓ.isAbsentAt q t = false := by
  simp [isAbsentAt, h]

/-- The trivial loss pattern is valid and heralded. -/
theorem isValid_none : (LossPattern.none : LossPattern Q len).IsValid :=
  fun _ => ⟨rfl, rfl⟩

/-- The trivial loss pattern is heralded. -/
theorem isHeralded_none : (LossPattern.none : LossPattern Q len).IsHeralded :=
  fun _ => rfl

/-- An atom lost at step `0` and never reloaded is absent at every step. -/
theorem isAbsentAt_of_lostFrom_zero {ℓ : LossPattern Q len} {q : Q}
    (h0 : ℓ.lostFrom q = some 0) (hrel : ℓ.reloadedAt q = Option.none) (t : Fin (len + 1)) :
    ℓ.isAbsentAt q t = true := by
  rw [isAbsentAt_eq_true]
  exact ⟨0, h0, Fin.zero_le t, fun _ h => by simp [hrel] at h⟩

end LossPattern

namespace CliffordGate

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The finite set of qubits touched by an elementary Clifford gate. -/
def support : CliffordGate Q → Finset Q
  | .H j => {j}
  | .S j => {j}
  | .CNOT c t _ => {c, t}
  | .CZ a b _ => {a, b}
  | .pauli P => P.support

@[simp] theorem support_H (j : Q) : (CliffordGate.H j).support = {j} := rfl
@[simp] theorem support_S (j : Q) : (CliffordGate.S j).support = {j} := rfl
@[simp] theorem support_CNOT (c t : Q) (h : c ≠ t) :
    (CliffordGate.CNOT c t h).support = {c, t} := rfl
@[simp] theorem support_CZ (a b : Q) (h : a ≠ b) :
    (CliffordGate.CZ a b h).support = {a, b} := rfl
@[simp] theorem support_pauli (P : Pauli Q) : (CliffordGate.pauli P).support = P.support := rfl

/-- Under gate deletion (Liu et al. `2603.04156v3`), an elementary gate at step `t` is dropped if
any qubit in its support is absent at step `t`; in particular a 2-qubit gate `CNOT` or `CZ` is
dropped completely if either atom is absent. -/
def isDropped {len : ℕ} (g : CliffordGate Q) (ℓ : LossPattern Q len)
    (t : Fin (len + 1)) : Bool :=
  decide (∃ q ∈ g.support, ℓ.isAbsentAt q t = true)

theorem isDropped_eq_true {len : ℕ} (g : CliffordGate Q) (ℓ : LossPattern Q len)
    (t : Fin (len + 1)) :
    g.isDropped ℓ t = true ↔ ∃ q ∈ g.support, ℓ.isAbsentAt q t = true := by
  simp [isDropped]

@[simp] theorem isDropped_H {len : ℕ} (j : Q) (ℓ : LossPattern Q len) (t : Fin (len + 1)) :
    (CliffordGate.H j).isDropped ℓ t = ℓ.isAbsentAt j t := by
  cases h : ℓ.isAbsentAt j t <;> simp [isDropped, h]

@[simp] theorem isDropped_S {len : ℕ} (j : Q) (ℓ : LossPattern Q len) (t : Fin (len + 1)) :
    (CliffordGate.S j).isDropped ℓ t = ℓ.isAbsentAt j t := by
  cases h : ℓ.isAbsentAt j t <;> simp [isDropped, h]

@[simp] theorem isDropped_CNOT {len : ℕ} (c t' : Q) (h : c ≠ t') (ℓ : LossPattern Q len)
    (t : Fin (len + 1)) :
    (CliffordGate.CNOT c t' h).isDropped ℓ t = (ℓ.isAbsentAt c t || ℓ.isAbsentAt t' t) := by
  cases hc : ℓ.isAbsentAt c t <;> cases ht : ℓ.isAbsentAt t' t <;> simp [isDropped, hc, ht]

@[simp] theorem isDropped_CZ {len : ℕ} (a b : Q) (h : a ≠ b) (ℓ : LossPattern Q len)
    (t : Fin (len + 1)) :
    (CliffordGate.CZ a b h).isDropped ℓ t = (ℓ.isAbsentAt a t || ℓ.isAbsentAt b t) := by
  cases ha : ℓ.isAbsentAt a t <;> cases hb : ℓ.isAbsentAt b t <;> simp [isDropped, ha, hb]

/-- An elementary gate fixes every Pauli operator whose support is disjoint from the gate's
support. -/
theorem toPauliAut_eq_self_of_disjoint (g : CliffordGate Q) {R : Pauli Q}
    (hdisj : Disjoint R.support g.support) : g.toPauliAut R = R := by
  cases g with
  | H j =>
    have hj : j ∉ R.support := Finset.disjoint_right.1 hdisj (Finset.mem_singleton_self j)
    rw [GenPauli.mem_support, not_or, not_not, not_not] at hj
    exact PauliAut.hadamard_apply_of_eq_zero j hj.1 hj.2
  | S j =>
    have hj : j ∉ R.support := Finset.disjoint_right.1 hdisj (Finset.mem_singleton_self j)
    rw [GenPauli.mem_support, not_or, not_not, not_not] at hj
    exact PauliAut.phaseGate_apply_of_eq_zero j hj.1
  | CNOT c t h =>
    have hc : c ∉ R.support := Finset.disjoint_right.1 hdisj (by simp)
    have ht : t ∉ R.support := Finset.disjoint_right.1 hdisj (by simp)
    rw [GenPauli.mem_support, not_or, not_not, not_not] at hc ht
    exact PauliAut.cnot_apply_of_eq_zero c t h hc.1 ht.2
  | CZ a b h =>
    have ha : a ∉ R.support := Finset.disjoint_right.1 hdisj (by simp)
    have hb : b ∉ R.support := Finset.disjoint_right.1 hdisj (by simp)
    rw [GenPauli.mem_support, not_or, not_not, not_not] at ha hb
    exact PauliAut.cz_apply_of_eq_zero a b h ha.1 hb.1
  | pauli P =>
    have hcomm : Commute P R :=
      GenPauli.commute_of_disjoint (Finset.disjoint_coe.2 hdisj.symm)
        (GenPauli.mem_supportedOn_iff_support.2 subset_rfl)
        (GenPauli.mem_supportedOn_iff_support.2 subset_rfl)
    exact PauliAut.inner_apply_of_commute hcomm

end CliffordGate

namespace CliffordCircuit

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- Gate deletion on a Clifford circuit under a loss pattern `ℓ`: gate `i` (executed at step
`i.castSucc`) is dropped whenever any qubit in its support is absent at step `i.castSucc`
(Liu et al. `2603.04156v3`). -/
def given (c : CliffordCircuit Q) (ℓ : LossPattern Q c.length) : CliffordCircuit Q :=
  (List.finRange c.length).filterMap fun i =>
    let g := c[i.val]
    if g.isDropped ℓ i.castSucc then Option.none else some g

/-- A gate appears in `c.given ℓ` if and only if it is some gate `c[i.val]` that is not dropped at
step `i.castSucc`. -/
theorem mem_given {c : CliffordCircuit Q} {ℓ : LossPattern Q c.length} {g : CliffordGate Q} :
    g ∈ c.given ℓ ↔
      ∃ i : Fin c.length, c[i.val] = g ∧ c[i.val].isDropped ℓ i.castSucc = false := by
  simp only [given, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, hi⟩
    cases hd : c[i.val].isDropped ℓ i.castSucc with
    | true => simp [hd] at hi
    | false =>
      simp only [hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hi
      exact ⟨i, hi, hd⟩
  · rintro ⟨i, rfl, hd⟩
    exact ⟨i, by simp [hd]⟩

/-- When no atom is ever lost, gate deletion returns the original circuit unchanged. -/
theorem given_none (c : CliffordCircuit Q) (ℓ : LossPattern Q c.length)
    (hℓ : ∀ q, ℓ.lostFrom q = Option.none) : c.given ℓ = c := by
  have hnodrop : ∀ i : Fin c.length, c[i.val].isDropped ℓ i.castSucc = false := fun i => by
    simp [CliffordGate.isDropped, hℓ]
  have hmap : c.given ℓ = (List.finRange c.length).map (fun i : Fin c.length => c[i.val]) := by
    unfold given
    rw [← List.filterMap_eq_map]
    refine List.filterMap_congr rfl fun i _ => ?_
    simp [hnodrop i]
  rw [hmap]
  refine List.ext_getElem (by simp) fun n hn _ => ?_
  simp

/-- A circuit whose gates are all disjoint from the support of `R` acts trivially on `R`. -/
theorem toPauliAut_eq_self_of_forall_disjoint (d : CliffordCircuit Q) {R : Pauli Q}
    (h : ∀ g ∈ d, Disjoint R.support g.support) : d.toPauliAut R = R := by
  induction d with
  | nil => rfl
  | cons g d ih =>
    rw [toPauliAut_cons, PauliAut.mul_apply,
      g.toPauliAut_eq_self_of_disjoint (h g List.mem_cons_self)]
    exact ih fun g' hg' => h g' (List.mem_cons_of_mem g hg')

/-- If an atom `q` is absent throughout `[0, c.length]`, then `(c.given ℓ).toPauliAut` acts as
the identity on both `Pauli.X q` and `Pauli.Z q`. -/
theorem given_preserves_absent (c : CliffordCircuit Q) (ℓ : LossPattern Q c.length) (q : Q)
    (habs : ∀ t : Fin (c.length + 1), ℓ.isAbsentAt q t = true) :
    (c.given ℓ).toPauliAut (Pauli.X q) = Pauli.X q ∧
      (c.given ℓ).toPauliAut (Pauli.Z q) = Pauli.Z q := by
  have hnotmem : ∀ g ∈ c.given ℓ, q ∉ g.support := by
    intro g hg hq
    obtain ⟨i, rfl, hnd⟩ := mem_given.1 hg
    have hdrop : c[i.val].isDropped ℓ i.castSucc = true :=
      (CliffordGate.isDropped_eq_true _ _ _).2 ⟨q, hq, habs i.castSucc⟩
    exact Bool.false_ne_true (hnd.symm.trans hdrop)
  refine ⟨toPauliAut_eq_self_of_forall_disjoint _ fun g hg => ?_,
    toPauliAut_eq_self_of_forall_disjoint _ fun g hg => ?_⟩
  · rw [GenPauli.support_X, Finset.disjoint_singleton_left]
    exact hnotmem g hg
  · rw [GenPauli.support_Z, Finset.disjoint_singleton_left]
    exact hnotmem g hg

end CliffordCircuit

/-! ## Section 3: Correlated Pair-Loss Model `(p_l, p_c)` -/

section PairLoss

/-- The correlated pair-loss probability distribution `(p_l, p_c)` on a 2-qubit gate `(a, b)`
with both atoms initially present (Perrin–Roger–Pupillo `2603.24237v2`, Section II.B):
* `(false, false)`: neither atom is lost, probability `1 - p_l`;
* `(true, false)` or `(false, true)`: exactly one atom is lost, probability `p_l (1 - p_c) / 2`
  each;
* `(true, true)`: both atoms are lost together, probability `p_l p_c`. -/
noncomputable def pairLossProb (p_l p_c : ℝ) : Bool × Bool → ℝ
  | (false, false) => 1 - p_l
  | (true, false) => p_l * (1 - p_c) / 2
  | (false, true) => p_l * (1 - p_c) / 2
  | (true, true) => p_l * p_c

/-- All entries of `pairLossProb p_l p_c` are nonnegative for `p_l, p_c ∈ [0, 1]`. -/
theorem pairLossProb_nonneg {p_l p_c : ℝ} (hpl0 : 0 ≤ p_l) (hpl1 : p_l ≤ 1)
    (hpc0 : 0 ≤ p_c) (hpc1 : p_c ≤ 1) (x : Bool × Bool) :
    0 ≤ pairLossProb p_l p_c x := by
  rcases x with ⟨a, b⟩
  cases a <;> cases b <;> simp only [pairLossProb] <;> nlinarith

/-- The four pair-loss probabilities sum to `1`. -/
theorem sum_pairLossProb_eq_one (p_l p_c : ℝ) :
    ∑ x : Bool × Bool, pairLossProb p_l p_c x = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, pairLossProb]
  ring

/-- The single-atom marginal loss probability for the first atom of a 2-qubit gate is
`(p_l / 2) * (1 + p_c)` (Perrin–Roger–Pupillo `2603.24237v2`, Section II.B). -/
theorem pairLossProb_marginal_fst (p_l p_c : ℝ) :
    pairLossProb p_l p_c (true, false) + pairLossProb p_l p_c (true, true) =
      (p_l / 2) * (1 + p_c) := by
  simp only [pairLossProb]
  ring

/-- The single-atom marginal loss probability for the second atom of a 2-qubit gate is
`(p_l / 2) * (1 + p_c)` (Perrin–Roger–Pupillo `2603.24237v2`, Section II.B). -/
theorem pairLossProb_marginal_snd (p_l p_c : ℝ) :
    pairLossProb p_l p_c (false, true) + pairLossProb p_l p_c (true, true) =
      (p_l / 2) * (1 + p_c) := by
  simp only [pairLossProb]
  ring

/-- Marginal loss probability for the first atom expressed as a filtered sum over `Bool × Bool`. -/
theorem sum_filter_fst_pairLossProb (p_l p_c : ℝ) :
    ∑ x ∈ Finset.univ.filter (fun x : Bool × Bool => x.1 = true), pairLossProb p_l p_c x =
      (p_l / 2) * (1 + p_c) := by
  have h : Finset.univ.filter (fun x : Bool × Bool => x.1 = true) =
      {(true, false), (true, true)} := by
    decide
  rw [h, Finset.sum_pair (by decide), pairLossProb_marginal_fst]

/-- Marginal loss probability for the second atom as a filtered sum over `Bool × Bool`. -/
theorem sum_filter_snd_pairLossProb (p_l p_c : ℝ) :
    ∑ x ∈ Finset.univ.filter (fun x : Bool × Bool => x.2 = true), pairLossProb p_l p_c x =
      (p_l / 2) * (1 + p_c) := by
  have h : Finset.univ.filter (fun x : Bool × Bool => x.2 = true) =
      {(false, true), (true, true)} := by
    decide
  rw [h, Finset.sum_pair (by decide), pairLossProb_marginal_snd]

/-- Covariance between the two atoms' loss indicators under the correlated pair-loss model
`(p_l, p_c)`: `P(a ∧ b) - P(a) P(b) = p_l * p_c - ((p_l / 2) * (1 + p_c)) ^ 2`. -/
theorem pairLossProb_cov (p_l p_c : ℝ) :
    pairLossProb p_l p_c (true, true) -
      (pairLossProb p_l p_c (true, false) + pairLossProb p_l p_c (true, true)) *
        (pairLossProb p_l p_c (false, true) + pairLossProb p_l p_c (true, true)) =
      p_l * p_c - ((p_l / 2) * (1 + p_c)) ^ 2 := by
  rw [pairLossProb_marginal_fst, pairLossProb_marginal_snd]
  simp only [pairLossProb]
  ring

end PairLoss

/-! ## Section 4: Pauli Depolarization and Pauli-Envelope Dominance -/

section PauliDepolarize

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Equivalence between binary symplectic vectors supported on `L` and pairs of binary functions
`(x_L, z_L)` on `L`. -/
def sympSupportedEquiv (L : Finset ι) :
    {v : Symp ι F2 // Symp.support v ⊆ L} ≃
      ({i // i ∈ L} → F2) × ({i // i ∈ L} → F2) where
  toFun v := (fun i => Symp.x v.val i.val, fun i => Symp.z v.val i.val)
  invFun p :=
    ⟨Symp.mk (fun i => if h : i ∈ L then p.1 ⟨i, h⟩ else 0)
        (fun i => if h : i ∈ L then p.2 ⟨i, h⟩ else 0), by
      intro i hi
      by_contra hiL
      simp [Symp.mem_support, hiL] at hi⟩
  left_inv v := by
    apply Subtype.ext
    apply Symp.ext_xz <;> funext i
    · by_cases hi : i ∈ L
      · simp [hi]
      · have hnot : i ∉ Symp.support v.val := fun h => hi (v.property h)
        simp [hi, (Symp.notMem_support.1 hnot).1]
    · by_cases hi : i ∈ L
      · simp [hi]
      · have hnot : i ∉ Symp.support v.val := fun h => hi (v.property h)
        simp [hi, (Symp.notMem_support.1 hnot).2]
  right_inv p := by
    apply Prod.ext <;> funext ⟨i, hi⟩ <;> simp [hi]

/-- There are `4 ^ L.card` binary symplectic vectors supported on `L`. -/
theorem card_symp_support_subset (L : Finset ι) :
    Fintype.card {v : Symp ι F2 // Symp.support v ⊆ L} = 4 ^ L.card := by
  rw [Fintype.card_congr (sympSupportedEquiv L), Fintype.card_prod, Fintype.card_fun,
    ZMod.card, Fintype.card_coe, ← mul_pow]
  norm_num

/-- Conjugating a matrix by a Pauli operator depends only on its symplectic vector (global phases
cancel in `P * ρ * Pᴴ`). -/
theorem toMatrix_conj_eq_of_toSymp_eq {P Q : Pauli ι} (h : P.toSymp = Q.toSymp)
    (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    Pauli.toMatrix P * ρ * (Pauli.toMatrix P)ᴴ =
      Pauli.toMatrix Q * ρ * (Pauli.toMatrix Q)ᴴ := by
  obtain ⟨a, rfl⟩ := GenPauli.toSymp_eq_iff.1 h
  rw [map_mul, GenPauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, GenPauli.star_addChar,
    ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, one_smul]

/-- Complete Pauli depolarization (Pauli twirl) on a subset `L` of qubits:
`ρ ↦ (4 ^ |L|)⁻¹ ∑_{supp(v) ⊆ L} P_v ρ P_vᴴ` (Liu et al. `2603.04156v3`,
Definitions 1–4). -/
noncomputable def pauliDepolarize (L : Finset ι) (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    Matrix (ι → F2) (ι → F2) ℂ :=
  ((4 : ℂ) ^ L.card)⁻¹ •
    ∑ v : {v : Symp ι F2 // Symp.support v ⊆ L},
      Pauli.toMatrix (Pauli.herm v.val) * ρ * (Pauli.toMatrix (Pauli.herm v.val))ᴴ

/-- Equivalent presentation of `pauliDepolarize` using phaseless operators `Pauli.ofSymp v`. -/
theorem pauliDepolarize_eq_ofSymp (L : Finset ι) (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    pauliDepolarize L ρ =
      ((4 : ℂ) ^ L.card)⁻¹ •
        ∑ v : {v : Symp ι F2 // Symp.support v ⊆ L},
          Pauli.toMatrix (Pauli.ofSymp v.val) * ρ * (Pauli.toMatrix (Pauli.ofSymp v.val))ᴴ := by
  unfold pauliDepolarize
  refine congrArg (((4 : ℂ) ^ L.card)⁻¹ • ·) (Finset.sum_congr rfl fun v _ => ?_)
  exact toMatrix_conj_eq_of_toSymp_eq
    (by rw [Pauli.toSymp_herm, GenPauli.toSymp_ofSymp]) ρ

/-- Complete Pauli depolarization on the empty set is the identity map. -/
@[simp] theorem pauliDepolarize_empty (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    pauliDepolarize (∅ : Finset ι) ρ = ρ := by
  rw [pauliDepolarize_eq_ofSymp]
  have huniq : ∀ v : {v : Symp ι F2 // Symp.support v ⊆ (∅ : Finset ι)},
      v = ⟨0, by simp⟩ := fun v =>
    Subtype.ext (Symp.support_eq_empty.1 (Finset.subset_empty.1 v.property))
  have hsum : (∑ v : {v : Symp ι F2 // Symp.support v ⊆ (∅ : Finset ι)},
      Pauli.toMatrix (Pauli.ofSymp v.val) * ρ * (Pauli.toMatrix (Pauli.ofSymp v.val))ᴴ) = ρ := by
    rw [Finset.sum_eq_single ⟨0, by simp⟩ (fun v _ hv => absurd (huniq v) hv)
      (fun h => absurd (Finset.mem_univ _) h)]
    have h0 : (Pauli.ofSymp (0 : Symp ι F2) : Pauli ι) = 1 := GenPauli.ext rfl rfl rfl
    simp [h0]
  rw [hsum]
  simp

private theorem ofSymp_conj_apply (x z : ι → F2) (ρ : Matrix (ι → F2) (ι → F2) ℂ)
    (t s : ι → F2) :
    (Pauli.toMatrix (Pauli.ofSymp (Symp.mk x z)) * ρ *
      (Pauli.toMatrix (Pauli.ofSymp (Symp.mk x z)))ᴴ) t s =
      Pauli.phaseChar (F2.toPhase (z ⬝ᵥ (t + s))) * ρ (t + x) (s + x) := by
  set M : Matrix (ι → F2) (ι → F2) ℂ := Pauli.toMatrix (Pauli.ofSymp (Symp.mk x z))
  have hM : ∀ a b : ι → F2,
      M a b = if a = b + x then Pauli.phaseChar (F2.toPhase (z ⬝ᵥ b)) else 0 := fun a b => by
    simp [M, GenPauli.toMatrix_apply]
  have hstar : ∀ c : F2, star (Pauli.phaseChar (F2.toPhase c)) = Pauli.phaseChar (F2.toPhase c) :=
    fun c => by
      rw [GenPauli.star_addChar, ← map_neg, CharTwo.neg_eq]
  have hMH : ∀ c d : ι → F2,
      Mᴴ c d = if d = c + x then Pauli.phaseChar (F2.toPhase (z ⬝ᵥ c)) else 0 := fun c d => by
    rw [Matrix.conjTranspose_apply, hM]
    split_ifs <;> simp [hstar]
  have htx : ∀ b : ι → F2, t = b + x ↔ b = t + x := fun b => by
    constructor <;> rintro rfl <;> ext i <;>
      simp [add_assoc, CharTwo.add_self_eq_zero]
  have hsx : ∀ c : ι → F2, s = c + x ↔ c = s + x := fun c => by
    constructor <;> rintro rfl <;> ext i <;>
      simp [add_assoc, CharTwo.add_self_eq_zero]
  rw [Matrix.mul_apply]
  simp only [hMH, hsx, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Matrix.mul_apply, hM, htx, ite_mul, zero_mul]
  rw [mul_right_comm, ← AddChar.map_add_eq_mul, ← map_add, ← dotProduct_add]
  have hadd : (t + x) + (s + x) = t + s := by
    ext i
    simp only [Pi.add_apply]
    generalize t i = a; generalize s i = b; generalize x i = c
    revert a b c; decide
  rw [hadd]

/-- **Pauli twirl / partial-trace identity**: averaging over all `4 ^ |L|` Pauli operators
supported on `L` completely depolarizes the qubits in `L`, replacing them with the maximally
mixed state `I_L / 2^|L|` tensored with the partial trace `Tr_L(ρ)` over `L`:
`pauliDepolarize L ρ = (2 ^ |L|)⁻¹ • ManyBody.place Lᶜ (ManyBody.regionMatrix ρ Lᶜ)`
(Liu et al. `2603.04156v3`, Section 2 & Theorem 1). -/
theorem pauliDepolarize_eq_partialTrace_tensor_id (L : Finset ι)
    (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    pauliDepolarize L ρ =
      ((2 : ℂ) ^ L.card)⁻¹ •
        ManyBody.place (X := fun _ : ι => F2) Lᶜ
          (ManyBody.regionMatrix (β := fun _ : ι => F2) ρ Lᶜ) := by
  let extL : ({i // i ∈ L} → F2) → (ι → F2) :=
    fun f i => if h : i ∈ L then f ⟨i, h⟩ else 0
  ext t s
  rw [pauliDepolarize_eq_ofSymp, Matrix.smul_apply, Matrix.sum_apply, Matrix.smul_apply,
    ManyBody.place_apply]
  have hreidx :
      (∑ v : {v : Symp ι F2 // Symp.support v ⊆ L},
        (Pauli.toMatrix (Pauli.ofSymp v.val) * ρ * (Pauli.toMatrix (Pauli.ofSymp v.val))ᴴ) t s) =
      (∑ z' : {i // i ∈ L} → F2,
        Pauli.phaseChar (F2.toPhase (z' ⬝ᵥ fun i : {i // i ∈ L} => (t + s) i.val))) *
      (∑ x' : {i // i ∈ L} → F2, ρ (t + extL x') (s + extL x')) := by
    rw [← Equiv.sum_comp (sympSupportedEquiv L).symm, Fintype.sum_prod_type]
    have hterm : ∀ x' z' : {i // i ∈ L} → F2,
        (Pauli.toMatrix (Pauli.ofSymp ((sympSupportedEquiv L).symm (x', z')).val) * ρ *
          (Pauli.toMatrix (Pauli.ofSymp ((sympSupportedEquiv L).symm (x', z')).val))ᴴ) t s =
        Pauli.phaseChar (F2.toPhase (z' ⬝ᵥ fun i : {i // i ∈ L} => (t + s) i.val)) *
          ρ (t + extL x') (s + extL x') := fun x' z' => by
      change (Pauli.toMatrix (Pauli.ofSymp (Symp.mk (extL x') (extL z'))) * ρ *
        (Pauli.toMatrix (Pauli.ofSymp (Symp.mk (extL x') (extL z'))))ᴴ) t s = _
      rw [ofSymp_conj_apply]
      congr 3
      unfold dotProduct extL
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ L)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i => i ∉ L),
          (if h : i ∈ L then z' ⟨i, h⟩ else 0) * (t + s) i = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hiL : i ∉ L := (Finset.mem_filter.1 hi).2
          simp [hiL]
      rw [h0, add_zero]
      have hfilt : Finset.univ.filter (· ∈ L) = L := by ext i; simp
      rw [hfilt, ← Finset.sum_attach L]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [i.property]
    simp_rw [hterm]
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z' _ => ?_
    rw [Finset.mul_sum]
  rw [hreidx]
  have hzsum :
      (∑ z' : {i // i ∈ L} → F2,
        Pauli.phaseChar (F2.toPhase (z' ⬝ᵥ fun i : {i // i ∈ L} => (t + s) i.val))) =
      if ∀ i ∈ L, t i = s i then (2 : ℂ) ^ L.card else 0 := by
    have hsum := GenPauli.sum_dotChar Pauli.isPrimitive_phaseChar_toPhase
      (fun i : {i // i ∈ L} => (t + s) i.val)
    simp only [GenPauli.dotChar_apply, AddChar.compAddMonoidHom_apply, ZMod.card,
      Nat.cast_ofNat, Fintype.card_coe] at hsum
    have hcomm : (∑ z' : {i // i ∈ L} → F2,
        Pauli.phaseChar (F2.toPhase (z' ⬝ᵥ fun i : {i // i ∈ L} => (t + s) i.val))) =
      ∑ z' : {i // i ∈ L} → F2,
        Pauli.phaseChar (F2.toPhase ((fun i : {i // i ∈ L} => (t + s) i.val) ⬝ᵥ z')) :=
      Finset.sum_congr rfl fun z' _ => by rw [dotProduct_comm]
    rw [hcomm, hsum]
    have hiff : (fun i : {i // i ∈ L} => (t + s) i.val) = 0 ↔ ∀ i ∈ L, t i = s i := by
      simp only [funext_iff, Pi.add_apply, Pi.zero_apply, Subtype.forall]
      refine forall₂_congr fun i _ => ?_
      generalize t i = a; generalize s i = b
      revert a b; decide
    rw [if_congr hiff rfl rfl]
  rw [hzsum]
  have hcond : (∀ v ∉ Lᶜ, t v = s v) ↔ ∀ i ∈ L, t i = s i := by
    simp
  rw [if_congr hcond rfl rfl]
  by_cases hts : ∀ i ∈ L, t i = s i
  · rw [ite_eq_left hts, ite_eq_left hts]
    simp only [smul_eq_mul, ManyBody.regionMatrix_apply]
    have hxsum : (∑ x' : {i // i ∈ L} → F2, ρ (t + extL x') (s + extL x')) =
        ∑ y : {i // i ∉ Lᶜ} → F2,
          ρ ((ManyBody.cutEquiv (fun _ : ι => F2) Lᶜ).symm (fun v => t v.val, y))
            ((ManyBody.cutEquiv (fun _ : ι => F2) Lᶜ).symm (fun v => s v.val, y)) := by
      let e : ({i // i ∈ L} → F2) ≃ ({i // i ∉ Lᶜ} → F2) :=
        { toFun := fun x' i => t i.val + x' ⟨i.val, Finset.notMem_compl.mp i.property⟩
          invFun := fun y i => t i.val + y ⟨i.val, Finset.notMem_compl.mpr i.property⟩
          left_inv := fun x' => funext fun i => by
            simp [← add_assoc, CharTwo.add_self_eq_zero]
          right_inv := fun y => funext fun i => by
            simp [← add_assoc, CharTwo.add_self_eq_zero] }
      refine Fintype.sum_equiv e _ _ fun x' => ?_
      congr 1
      · funext i
        by_cases hi : i ∈ L
        · have hi' : i ∉ Lᶜ := Finset.notMem_compl.mpr hi
          rw [ManyBody.cutEquiv_symm_apply_not_mem _ _ hi']
          simp [e, extL, hi]
        · have hi' : i ∈ Lᶜ := Finset.mem_compl.mpr hi
          rw [ManyBody.cutEquiv_symm_apply_mem _ _ hi']
          simp [extL, hi]
      · funext i
        by_cases hi : i ∈ L
        · have hi' : i ∉ Lᶜ := Finset.notMem_compl.mpr hi
          rw [ManyBody.cutEquiv_symm_apply_not_mem _ _ hi']
          simp [e, extL, hi, hts i hi]
        · have hi' : i ∈ Lᶜ := Finset.mem_compl.mpr hi
          rw [ManyBody.cutEquiv_symm_apply_mem _ _ hi']
          simp [extL, hi]
    rw [hxsum, ← mul_assoc]
    congr 1
    have h4 : (4 : ℂ) ^ L.card = (2 : ℂ) ^ L.card * (2 : ℂ) ^ L.card := by
      rw [← mul_pow]; norm_num
    have h2ne : (2 : ℂ) ^ L.card ≠ 0 := pow_ne_zero L.card two_ne_zero
    rw [h4, mul_inv, mul_assoc, inv_mul_cancel₀ h2ne, mul_one]
  · rw [ite_eq_right hts, ite_eq_right hts]
    simp

/-- Explicit 4-term single-qubit Pauli twirl formula on qubit `q`:
`pauliDepolarize {q} ρ = (1/4)(ρ + X_q ρ X_qᴴ + Y_q ρ Y_qᴴ + Z_q ρ Z_qᴴ)`. -/
theorem pauliDepolarize_singleton (q : ι) (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    pauliDepolarize {q} ρ =
      (4 : ℂ)⁻¹ •
        (ρ + Pauli.toMatrix (Pauli.X q) * ρ * (Pauli.toMatrix (Pauli.X q))ᴴ +
          Pauli.toMatrix (Pauli.Y q) * ρ * (Pauli.toMatrix (Pauli.Y q))ᴴ +
          Pauli.toMatrix (Pauli.Z q) * ρ * (Pauli.toMatrix (Pauli.Z q))ᴴ) := by
  rw [pauliDepolarize_eq_ofSymp]
  have hcard : ({q} : Finset ι).card = 1 := Finset.card_singleton q
  rw [hcard, pow_one]
  refine congrArg ((4 : ℂ)⁻¹ • ·) ?_
  let e : F2 × F2 ≃
      ({i // i ∈ ({q} : Finset ι)} → F2) × ({i // i ∈ ({q} : Finset ι)} → F2) :=
    { toFun := fun p => (fun _ => p.1, fun _ => p.2)
      invFun := fun p => (p.1 ⟨q, Finset.mem_singleton_self q⟩,
        p.2 ⟨q, Finset.mem_singleton_self q⟩)
      left_inv := fun _ => rfl
      right_inv := fun p => by
        apply Prod.ext <;> funext ⟨i, hi⟩
        · have hiq : i = q := Finset.mem_singleton.1 hi
          subst hiq; rfl
        · have hiq : i = q := Finset.mem_singleton.1 hi
          subst hiq; rfl }
  have hsum2 : ∀ f : F2 → Matrix (ι → F2) (ι → F2) ℂ, ∑ a : F2, f a = f 0 + f 1 :=
    fun f => Fin.sum_univ_two f
  rw [← Equiv.sum_comp (e.trans (sympSupportedEquiv {q}).symm), Fintype.sum_prod_type]
  simp_rw [hsum2]
  have h00 : ((sympSupportedEquiv {q}).symm (e (0, 0))).val = (1 : Pauli ι).toSymp := by
    apply Symp.ext_xz <;> funext i <;> by_cases hi : i = q <;>
      simp [sympSupportedEquiv, e, hi]
  have h10 : ((sympSupportedEquiv {q}).symm (e (1, 0))).val = (Pauli.X q : Pauli ι).toSymp := by
    apply Symp.ext_xz <;> funext i <;> by_cases hi : i = q <;>
      simp [sympSupportedEquiv, e, hi, GenPauli.toSymp]
  have h01 : ((sympSupportedEquiv {q}).symm (e (0, 1))).val = (Pauli.Z q : Pauli ι).toSymp := by
    apply Symp.ext_xz <;> funext i <;> by_cases hi : i = q <;>
      simp [sympSupportedEquiv, e, hi, GenPauli.toSymp]
  have h11 : ((sympSupportedEquiv {q}).symm (e (1, 1))).val = (Pauli.Y q : Pauli ι).toSymp := by
    apply Symp.ext_xz <;> funext i <;> by_cases hi : i = q <;>
      simp [sympSupportedEquiv, e, hi, GenPauli.toSymp, Pauli.Y]
  have hc00 := toMatrix_conj_eq_of_toSymp_eq
    ((GenPauli.toSymp_ofSymp _).trans h00) ρ
  have hc10 := toMatrix_conj_eq_of_toSymp_eq
    ((GenPauli.toSymp_ofSymp _).trans h10) ρ
  have hc01 := toMatrix_conj_eq_of_toSymp_eq
    ((GenPauli.toSymp_ofSymp _).trans h01) ρ
  have hc11 := toMatrix_conj_eq_of_toSymp_eq
    ((GenPauli.toSymp_ofSymp _).trans h11) ρ
  simp only [Equiv.trans_apply, map_one, Matrix.one_mul, Matrix.conjTranspose_one,
    Matrix.mul_one] at hc00 hc10 hc01 hc11 ⊢
  rw [hc00, hc10, hc01, hc11]
  abel

/-- Single-qubit Pauli twirl equals `(1/2) I_q ⊗ Tr_q(ρ)`. -/
theorem pauliDepolarize_singleton_eq_partialTrace_tensor_id (q : ι)
    (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    (4 : ℂ)⁻¹ •
      (ρ + Pauli.toMatrix (Pauli.X q) * ρ * (Pauli.toMatrix (Pauli.X q))ᴴ +
        Pauli.toMatrix (Pauli.Y q) * ρ * (Pauli.toMatrix (Pauli.Y q))ᴴ +
        Pauli.toMatrix (Pauli.Z q) * ρ * (Pauli.toMatrix (Pauli.Z q))ᴴ) =
      (2 : ℂ)⁻¹ •
        ManyBody.place (X := fun _ : ι => F2) ({q}ᶜ)
          (ManyBody.regionMatrix (β := fun _ : ι => F2) ρ ({q}ᶜ)) := by
  rw [← pauliDepolarize_singleton, pauliDepolarize_eq_partialTrace_tensor_id,
    Finset.card_singleton, pow_one]

/-- Complete Pauli depolarization over all qubits replaces `ρ` with `(tr ρ / 2^n) I`. -/
theorem pauliDepolarize_univ (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    pauliDepolarize (Finset.univ : Finset ι) ρ =
      (((2 : ℂ) ^ Fintype.card ι)⁻¹ * ρ.trace) •
        (1 : Matrix (ι → F2) (ι → F2) ℂ) := by
  rw [pauliDepolarize_eq_partialTrace_tensor_id, Finset.compl_univ, Finset.card_univ]
  ext t s
  simp only [Matrix.smul_apply, ManyBody.place_apply, Finset.notMem_empty, not_false_eq_true,
    forall_const, ManyBody.regionMatrix_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
  by_cases hts : t = s
  · subst hts
    rw [ite_eq_left (fun _ => rfl), ite_eq_left rfl]
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [ManyBody.sum_cutEquiv (β := fun _ : ι => F2) (∅ : Finset ι) (fun σ => ρ σ σ)]
    have huniq : ∀ a : {i // i ∈ (∅ : Finset ι)} → F2,
        a = fun v => t v.val := fun a => funext fun v => (Finset.notMem_empty v.val v.property).elim
    rw [Finset.sum_eq_single (fun v : {i // i ∈ (∅ : Finset ι)} => t v.val)
      (fun a _ ha => absurd (huniq a) ha) (fun h => absurd (Finset.mem_univ _) h)]
  · have hne : ¬ ∀ v, t v = s v := fun h => hts (funext h)
    rw [ite_eq_right hne, ite_eq_right hts]

/-- Complete depolarization on `L` absorbs any Pauli error supported on `L`. -/
theorem pauliDepolarize_conj_pauli_of_support_subset {L : Finset ι} {P : Pauli ι}
    (hP : P.support ⊆ L) (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    pauliDepolarize L (Pauli.toMatrix P * ρ * (Pauli.toMatrix P)ᴴ) = pauliDepolarize L ρ := by
  rw [pauliDepolarize_eq_ofSymp, pauliDepolarize_eq_ofSymp]
  refine congrArg (((4 : ℂ) ^ L.card)⁻¹ • ·) ?_
  have hadd : ∀ v : Symp ι F2, Symp.support v ⊆ L → Symp.support (v + P.toSymp) ⊆ L :=
    fun v hv => (Symp.support_add_subset v P.toSymp).trans (Finset.union_subset hv hP)
  let e : {v : Symp ι F2 // Symp.support v ⊆ L} ≃ {v : Symp ι F2 // Symp.support v ⊆ L} :=
    { toFun := fun v => ⟨v.val + P.toSymp, hadd v.val v.property⟩
      invFun := fun v => ⟨v.val + P.toSymp, hadd v.val v.property⟩
      left_inv := fun v => Subtype.ext (by
        ext i; simp [add_assoc, CharTwo.add_self_eq_zero])
      right_inv := fun v => Subtype.ext (by
        ext i; simp [add_assoc, CharTwo.add_self_eq_zero]) }
  refine Fintype.sum_equiv e _ _ fun v => ?_
  have hmul : Pauli.toMatrix (Pauli.ofSymp v.val) * (Pauli.toMatrix P * ρ * (Pauli.toMatrix P)ᴴ) *
      (Pauli.toMatrix (Pauli.ofSymp v.val))ᴴ =
      Pauli.toMatrix (Pauli.ofSymp v.val * P) * ρ * (Pauli.toMatrix (Pauli.ofSymp v.val * P))ᴴ := by
    simp only [map_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hmul]
  exact toMatrix_conj_eq_of_toSymp_eq
    (by simp [e, GenPauli.toSymp_mul, GenPauli.toSymp_ofSymp]) ρ

/-- Composing complete Pauli depolarizations on `L₁` and `L₂` gives complete depolarization on
`L₁ ∪ L₂`. -/
theorem pauliDepolarize_comp (L₁ L₂ : Finset ι) (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    pauliDepolarize L₁ (pauliDepolarize L₂ ρ) = pauliDepolarize (L₁ ∪ L₂) ρ := by
  rw [pauliDepolarize_eq_ofSymp L₁, pauliDepolarize_eq_ofSymp L₂,
    pauliDepolarize_eq_ofSymp (L₁ ∪ L₂)]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, Matrix.mul_sum, Matrix.sum_mul,
    smul_smul]
  simp_rw [← Finset.smul_sum]
  rw [← Fintype.sum_prod_type']
  have hstep : ∀ p : {v : Symp ι F2 // Symp.support v ⊆ L₁} ×
      {v : Symp ι F2 // Symp.support v ⊆ L₂},
      Pauli.toMatrix (Pauli.ofSymp p.1.val) *
        (Pauli.toMatrix (Pauli.ofSymp p.2.val) * ρ * (Pauli.toMatrix (Pauli.ofSymp p.2.val))ᴴ) *
        (Pauli.toMatrix (Pauli.ofSymp p.1.val))ᴴ =
      Pauli.toMatrix (Pauli.ofSymp (p.1.val + p.2.val)) * ρ *
        (Pauli.toMatrix (Pauli.ofSymp (p.1.val + p.2.val)))ᴴ := fun p => by
    have hmul : Pauli.toMatrix (Pauli.ofSymp p.1.val) *
        (Pauli.toMatrix (Pauli.ofSymp p.2.val) * ρ * (Pauli.toMatrix (Pauli.ofSymp p.2.val))ᴴ) *
        (Pauli.toMatrix (Pauli.ofSymp p.1.val))ᴴ =
        Pauli.toMatrix (Pauli.ofSymp p.1.val * Pauli.ofSymp p.2.val) * ρ *
          (Pauli.toMatrix (Pauli.ofSymp p.1.val * Pauli.ofSymp p.2.val))ᴴ := by
      simp only [map_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hmul]
    exact toMatrix_conj_eq_of_toSymp_eq (by simp [GenPauli.toSymp_mul]) ρ
  simp_rw [hstep]
  let mask (S : Finset ι) (v : Symp ι F2) : Symp ι F2 :=
    Symp.mk (fun i => if i ∈ S then v (Sum.inl i) else 0)
      (fun i => if i ∈ S then v (Sum.inr i) else 0)
  have hmask_supp : ∀ (S : Finset ι) (v : Symp ι F2), Symp.support (mask S v) ⊆ S := by
    intro S v i hi
    by_contra hiS
    simp [mask, Symp.mem_support, hiS] at hi
  let e :
      ({v : Symp ι F2 // Symp.support v ⊆ L₁} ×
        {v : Symp ι F2 // Symp.support v ⊆ L₂}) ≃
      ({w : Symp ι F2 // Symp.support w ⊆ L₁ ∪ L₂} ×
        {u : Symp ι F2 // Symp.support u ⊆ L₁ ∩ L₂}) :=
    { toFun := fun p =>
        (⟨p.1.val + p.2.val, (Symp.support_add_subset _ _).trans
            (Finset.union_subset_union p.1.property p.2.property)⟩,
         ⟨mask (L₁ ∩ L₂) p.1.val, hmask_supp (L₁ ∩ L₂) p.1.val⟩)
      invFun := fun q =>
        (⟨mask (L₁ \ L₂) q.1.val + q.2.val, by
            refine (Symp.support_add_subset _ _).trans (Finset.union_subset ?_ ?_)
            · exact (hmask_supp (L₁ \ L₂) q.1.val).trans Finset.sdiff_subset
            · exact q.2.property.trans Finset.inter_subset_left⟩,
         ⟨mask L₂ q.1.val + q.2.val, by
            refine (Symp.support_add_subset _ _).trans (Finset.union_subset ?_ ?_)
            · exact hmask_supp L₂ q.1.val
            · exact q.2.property.trans Finset.inter_subset_right⟩)
      left_inv := fun ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩ => by
        have hzero : ∀ (S : Finset ι) (v : Symp ι F2), Symp.support v ⊆ S →
            ∀ i ∉ S, v (Sum.inl i) = 0 ∧ v (Sum.inr i) = 0 := fun S v hv i hi =>
          Symp.notMem_support.1 fun h => hi (hv h)
        apply Prod.ext <;> apply Subtype.ext <;> funext j <;> rcases j with i | i
        · by_cases h1 : i ∈ L₁ <;> by_cases h2 : i ∈ L₂
          · simp [mask, h1, h2]
          · simp [mask, h1, h2, (hzero L₂ v₂ hv₂ i h2).1]
          · simp [mask, h1, h2, (hzero L₁ v₁ hv₁ i h1).1]
          · simp [mask, h1, h2, (hzero L₁ v₁ hv₁ i h1).1]
        · by_cases h1 : i ∈ L₁ <;> by_cases h2 : i ∈ L₂
          · simp [mask, h1, h2]
          · simp [mask, h1, h2, (hzero L₂ v₂ hv₂ i h2).2]
          · simp [mask, h1, h2, (hzero L₁ v₁ hv₁ i h1).2]
          · simp [mask, h1, h2, (hzero L₁ v₁ hv₁ i h1).2]
        · by_cases h1 : i ∈ L₁ <;> by_cases h2 : i ∈ L₂
          · simp only [Pi.add_apply, mask, Symp.mk_inl, Finset.mem_inter, h1, h2, and_self,
              ↓reduceIte]
            generalize v₁ (Sum.inl i) = a; generalize v₂ (Sum.inl i) = b; revert a b; decide
          · simp [mask, h1, h2, (hzero L₂ v₂ hv₂ i h2).1]
          · simp [mask, h1, h2, (hzero L₁ v₁ hv₁ i h1).1]
          · simp [mask, h1, h2, (hzero L₂ v₂ hv₂ i h2).1]
        · by_cases h1 : i ∈ L₁ <;> by_cases h2 : i ∈ L₂
          · simp only [Pi.add_apply, mask, Symp.mk_inr, Finset.mem_inter, h1, h2, and_self,
              ↓reduceIte]
            generalize v₁ (Sum.inr i) = a; generalize v₂ (Sum.inr i) = b; revert a b; decide
          · simp [mask, h1, h2, (hzero L₂ v₂ hv₂ i h2).2]
          · simp [mask, h1, h2, (hzero L₁ v₁ hv₁ i h1).2]
          · simp [mask, h1, h2, (hzero L₂ v₂ hv₂ i h2).2]
      right_inv := fun ⟨⟨w, hw⟩, ⟨u, hu⟩⟩ => by
        have hzero : ∀ (S : Finset ι) (v : Symp ι F2), Symp.support v ⊆ S →
            ∀ i ∉ S, v (Sum.inl i) = 0 ∧ v (Sum.inr i) = 0 := fun S v hv i hi =>
          Symp.notMem_support.1 fun h => hi (hv h)
        apply Prod.ext <;> apply Subtype.ext <;> funext j <;> rcases j with i | i
        · by_cases h1 : i ∈ L₁ <;> by_cases h2 : i ∈ L₂
          · simp only [Pi.add_apply, mask, Symp.mk_inl, Finset.mem_sdiff, h1, h2,
              not_true_eq_false, and_false, ↓reduceIte, zero_add]
            generalize w (Sum.inl i) = a; generalize u (Sum.inl i) = b; revert a b; decide
          · have hu0 := (hzero (L₁ ∩ L₂) u hu i (by simp [h2])).1
            simp [mask, h1, h2, hu0]
          · have hu0 := (hzero (L₁ ∩ L₂) u hu i (by simp [h1])).1
            simp [mask, h1, h2, hu0]
          · have hu0 := (hzero (L₁ ∩ L₂) u hu i (by simp [h1])).1
            have hw0 := (hzero (L₁ ∪ L₂) w hw i (by simp [h1, h2])).1
            simp [mask, h1, h2, hu0, hw0]
        · by_cases h1 : i ∈ L₁ <;> by_cases h2 : i ∈ L₂
          · simp only [Pi.add_apply, mask, Symp.mk_inr, Finset.mem_sdiff, h1, h2,
              not_true_eq_false, and_false, ↓reduceIte, zero_add]
            generalize w (Sum.inr i) = a; generalize u (Sum.inr i) = b; revert a b; decide
          · have hu0 := (hzero (L₁ ∩ L₂) u hu i (by simp [h2])).2
            simp [mask, h1, h2, hu0]
          · have hu0 := (hzero (L₁ ∩ L₂) u hu i (by simp [h1])).2
            simp [mask, h1, h2, hu0]
          · have hu0 := (hzero (L₁ ∩ L₂) u hu i (by simp [h1])).2
            have hw0 := (hzero (L₁ ∪ L₂) w hw i (by simp [h1, h2])).2
            simp [mask, h1, h2, hu0, hw0]
        · by_cases h1 : i ∈ L₁ <;> by_cases h2 : i ∈ L₂
          · simp [mask, h1, h2]
          · have hu0 := (hzero (L₁ ∩ L₂) u hu i (by simp [h2])).1
            simp [mask, h1, h2, hu0]
          · have hu0 := (hzero (L₁ ∩ L₂) u hu i (by simp [h1])).1
            simp [mask, h1, h2, hu0]
          · have hu0 := (hzero (L₁ ∩ L₂) u hu i (by simp [h1])).1
            simp [mask, h1, h2, hu0]
        · by_cases h1 : i ∈ L₁ <;> by_cases h2 : i ∈ L₂
          · simp [mask, h1, h2]
          · have hu0 := (hzero (L₁ ∩ L₂) u hu i (by simp [h2])).2
            simp [mask, h1, h2, hu0]
          · have hu0 := (hzero (L₁ ∩ L₂) u hu i (by simp [h1])).2
            simp [mask, h1, h2, hu0]
          · have hu0 := (hzero (L₁ ∩ L₂) u hu i (by simp [h1])).2
            simp [mask, h1, h2, hu0] }
  have hsum :
      (∑ p : {v : Symp ι F2 // Symp.support v ⊆ L₁} ×
          {v : Symp ι F2 // Symp.support v ⊆ L₂},
        Pauli.toMatrix (Pauli.ofSymp (p.1.val + p.2.val)) * ρ *
          (Pauli.toMatrix (Pauli.ofSymp (p.1.val + p.2.val)))ᴴ) =
      ((4 : ℂ) ^ (L₁ ∩ L₂).card) •
        ∑ w : {w : Symp ι F2 // Symp.support w ⊆ L₁ ∪ L₂},
          Pauli.toMatrix (Pauli.ofSymp w.val) * ρ * (Pauli.toMatrix (Pauli.ofSymp w.val))ᴴ := by
    calc (∑ p : {v : Symp ι F2 // Symp.support v ⊆ L₁} ×
              {v : Symp ι F2 // Symp.support v ⊆ L₂},
            Pauli.toMatrix (Pauli.ofSymp (p.1.val + p.2.val)) * ρ *
              (Pauli.toMatrix (Pauli.ofSymp (p.1.val + p.2.val)))ᴴ)
        = ∑ q : {w : Symp ι F2 // Symp.support w ⊆ L₁ ∪ L₂} ×
            {u : Symp ι F2 // Symp.support u ⊆ L₁ ∩ L₂},
            Pauli.toMatrix (Pauli.ofSymp q.1.val) * ρ * (Pauli.toMatrix (Pauli.ofSymp q.1.val))ᴴ :=
          Fintype.sum_equiv e _ _ fun _ => rfl
      _ = ∑ w : {w : Symp ι F2 // Symp.support w ⊆ L₁ ∪ L₂},
            ∑ _ : {u : Symp ι F2 // Symp.support u ⊆ L₁ ∩ L₂},
              Pauli.toMatrix (Pauli.ofSymp w.val) * ρ * (Pauli.toMatrix (Pauli.ofSymp w.val))ᴴ :=
          Fintype.sum_prod_type _
      _ = ((4 : ℂ) ^ (L₁ ∩ L₂).card) •
            ∑ w : {w : Symp ι F2 // Symp.support w ⊆ L₁ ∪ L₂},
              Pauli.toMatrix (Pauli.ofSymp w.val) * ρ * (Pauli.toMatrix (Pauli.ofSymp w.val))ᴴ := by
          simp only [Finset.sum_const, Finset.card_univ, card_symp_support_subset,
            ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow, Nat.cast_ofNat, ← Finset.smul_sum]
  rw [hsum, smul_smul]
  refine congrArg (· • _) ?_
  have hcard : L₁.card + L₂.card = (L₁ ∪ L₂).card + (L₁ ∩ L₂).card :=
    (Finset.card_union_add_card_inter L₁ L₂).symm
  have hpow : (4 : ℂ) ^ L₁.card * (4 : ℂ) ^ L₂.card =
      (4 : ℂ) ^ (L₁ ∪ L₂).card * (4 : ℂ) ^ (L₁ ∩ L₂).card := by
    rw [← pow_add, ← pow_add, hcard]
  have hne : (4 : ℂ) ^ (L₁ ∩ L₂).card ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [← mul_inv, hpow, mul_inv, mul_assoc, inv_mul_cancel₀ hne, mul_one]

/-- Complete Pauli depolarization is idempotent. -/
theorem pauliDepolarize_idempotent (L : Finset ι) (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    pauliDepolarize L (pauliDepolarize L ρ) = pauliDepolarize L ρ := by
  rw [pauliDepolarize_comp, Finset.union_self]

/-- **Clifford propagation of Pauli depolarization (Pauli envelope)**: conjugating complete
depolarization on `L` by a Clifford unitary `U : Clifford ι` yields the uniform Pauli mixture
over the Clifford-propagated Pauli operators `{conjAut U (herm v) | supp v ⊆ L}` acting on
`U ρ Uᴴ` (Liu et al. `2603.04156v3`, Definitions 1–4). -/
theorem conj_pauliDepolarize_by_clifford (U : Clifford ι) (L : Finset ι)
    (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) *
        pauliDepolarize L ρ *
        ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ)ᴴ =
      ((4 : ℂ) ^ L.card)⁻¹ •
        ∑ v : {v : Symp ι F2 // Symp.support v ⊆ L},
          Pauli.toMatrix (Clifford.conjAut U (Pauli.herm v.val)) *
            (((U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) * ρ *
              ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ)ᴴ) *
            (Pauli.toMatrix (Clifford.conjAut U (Pauli.herm v.val)))ᴴ := by
  have hconj : ∀ (M A : Matrix (ι → F2) (ι → F2) ℂ), Mᴴ * M = 1 →
      M * (A * ρ * Aᴴ) * Mᴴ = (M * A * Mᴴ) * (M * ρ * Mᴴ) * (M * A * Mᴴ)ᴴ := by
    intro M A hM
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc M * (A * ρ * Aᴴ) * Mᴴ
        = M * A * (1 * ρ * 1) * Aᴴ * Mᴴ := by
            simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = M * A * ((Mᴴ * M) * ρ * (Mᴴ * M)) * Aᴴ * Mᴴ := by rw [hM]
      _ = (M * A * Mᴴ) * (M * ρ * Mᴴ) * (M * (Aᴴ * Mᴴ)) := by simp only [Matrix.mul_assoc]
  have hU : ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ)ᴴ *
      ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) = 1 :=
    Unitary.star_mul_self_of_mem U.val.property
  unfold pauliDepolarize
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  refine congrArg (((4 : ℂ) ^ L.card)⁻¹ • ·) (Finset.sum_congr rfl fun v _ => ?_)
  rw [Clifford.toMatrix_conjAut]
  exact hconj ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ)
    (Pauli.toMatrix (Pauli.herm v.val)) hU

end PauliDepolarize

section KrausChannel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Complete Pauli depolarization on `L` as a finite Kraus family (uniform mixture over the
`4 ^ |L|` Hermitian Pauli operators supported on `L`). -/
noncomputable def pauliDepolarizeKraus (L : Finset ι) : KrausFamily (ι → F2) (ι → F2) :=
  KrausFamily.mixture
    (fun _ : {v : Symp ι F2 // Symp.support v ⊆ L} => ((4 : ℝ) ^ L.card)⁻¹)
    (fun v => Pauli.toMatrix (Pauli.herm v.val))

/-- Complete Pauli depolarization on `L` is a trace-preserving quantum channel (CPTP map). -/
theorem isTP_pauliDepolarizeKraus (L : Finset ι) : (pauliDepolarizeKraus L).IsTP := by
  refine KrausFamily.isTP_mixture (fun _ => by positivity) ?_ fun v => ?_
  · simp only [Finset.sum_const, Finset.card_univ, card_symp_support_subset, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (pow_ne_zero _ (by norm_num))
  · rw [Pauli.conjTranspose_toMatrix, ← map_mul, inv_mul_cancel, map_one]

/-- The linear map of `pauliDepolarizeKraus L` is `pauliDepolarize L`. -/
theorem map_pauliDepolarizeKraus (L : Finset ι) (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    (pauliDepolarizeKraus L).map ρ = pauliDepolarize L ρ := by
  rw [pauliDepolarizeKraus, KrausFamily.map_mixture (fun _ => by positivity), pauliDepolarize,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  push_cast
  rfl

/-- If a stabilizer code `S` corrects heralded erasures on `L`, then its Hilbert-space code space
`S.codeSpace` corrects the complete Pauli depolarization channel `pauliDepolarizeKraus L`. -/
theorem StabCode.CorrectsErasure.corrects_pauliDepolarizeKraus {S : StabCode ι} {L : Finset ι}
    (hL : S.CorrectsErasure L) :
    QCode.Corrects S.codeSpace (Set.range (pauliDepolarizeKraus L).op) := by
  have hcode : QCode.Corrects S.codeSpace
      (Pauli.toMatrix '' {E : Pauli ι | E.support ⊆ L}) :=
    StabCode.corrects_codeSpace_iff.2 hL
  rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
  change ((((Real.sqrt (((4 : ℝ) ^ L.card)⁻¹) : ℝ) : ℂ) •
      Pauli.toMatrix (Pauli.herm v.val))ᴴ *
      (((Real.sqrt (((4 : ℝ) ^ L.card)⁻¹) : ℝ) : ℂ) •
        Pauli.toMatrix (Pauli.herm w.val))) ∈ QCode.detectable S.codeSpace
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  refine Submodule.smul_mem (QCode.detectable S.codeSpace) _ ?_
  have hv : Pauli.toMatrix (Pauli.herm v.val) ∈
      Pauli.toMatrix '' {E : Pauli ι | E.support ⊆ L} :=
    ⟨Pauli.herm v.val, by simpa [GenPauli.support_def] using v.property, rfl⟩
  have hw : Pauli.toMatrix (Pauli.herm w.val) ∈
      Pauli.toMatrix '' {E : Pauli ι | E.support ⊆ L} :=
    ⟨Pauli.herm w.val, by simpa [GenPauli.support_def] using w.property, rfl⟩
  exact hcode _ hv _ hw

end KrausChannel

/-! ### Pauli-Envelope Dominance Bounds -/

section PauliEnvelope

/-- **Pauli-Envelope Convexity / Dominance** (Liu et al. `2603.04156v3`, Theorem 1): for any
nonnegative weights `μ` over finite loss realizations `ω : Ω`, if conditional on each realization
`ω` the logical error probability `p_fail ω` is bounded by the Pauli-envelope failure probability
`P_env ω`, then the total logical error probability is bounded by `∑ ω, μ ω * P_env ω`. -/
theorem pauliEnvelope_logicalErr_le {Ω : Type*} [Fintype Ω] (μ p_fail P_env : Ω → ℝ)
    (hμ : ∀ ω, 0 ≤ μ ω) (hle : ∀ ω, p_fail ω ≤ P_env ω) :
    ∑ ω, μ ω * p_fail ω ≤ ∑ ω, μ ω * P_env ω :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hle ω) (hμ ω)

/-- **Operator-level Pauli-envelope dominance**: for a finite mixture of conditional quantum
channels `K : Ω → KrausFamily α β` with weights `μ : Ω → ℝ`, input state `ρ`, and error
observable `F`, if each conditional failure probability `((F * (K ω).map ρ).trace).re` is bounded
by `P_env ω`, then the mixture's failure probability is bounded by `∑ ω, μ ω * P_env ω`. -/
theorem pauliEnvelope_channel_logicalErr_le {Ω α β : Type} [Fintype Ω] [Fintype α] [Fintype β]
    (μ P_env : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (K : Ω → KrausFamily α β) (ρ : Matrix α α ℂ) (F : Matrix β β ℂ)
    (hle : ∀ ω, ((F * (K ω).map ρ).trace).re ≤ P_env ω) :
    ((F * ∑ ω, (μ ω : ℂ) • (K ω).map ρ).trace).re ≤ ∑ ω, μ ω * P_env ω := by
  have hlin : ((F * ∑ ω, (μ ω : ℂ) • (K ω).map ρ).trace).re =
      ∑ ω, μ ω * ((F * (K ω).map ρ).trace).re := by
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  rw [hlin]
  exact pauliEnvelope_logicalErr_le μ (fun ω => ((F * (K ω).map ρ).trace).re) P_env hμ hle

/-- For a distance-`d` stabilizer code under heralded erasure distribution `μ`, if every
correctable erasure pattern incurs zero logical error (`indicator_fail L = 0`) and every failure
rate is at most `1`, then the total logical error rate is bounded by the probability that at least
`d` qubits are erased. -/
theorem erasure_logicalErr_le_prob_card_ge {ι : Type*} [Fintype ι]
    {S : StabCode ι} {d : ℕ} (hd : S.DistGE d)
    (μ indicator_fail : Finset ι → ℝ)
    (hμ : ∀ L, 0 ≤ μ L)
    (hbound : ∀ L, indicator_fail L ≤ 1)
    (hzero : ∀ L, S.CorrectsErasure L → indicator_fail L = 0) :
    ∑ L : Finset ι, μ L * indicator_fail L ≤
      ∑ L ∈ Finset.univ.filter (fun L : Finset ι => d ≤ L.card), μ L := by
  let P_env : Finset ι → ℝ := fun L => if d ≤ L.card then 1 else 0
  have hle : ∀ L : Finset ι, indicator_fail L ≤ P_env L := fun L => by
    dsimp only [P_env]
    split_ifs with hcard
    · exact hbound L
    · rw [hzero L (StabCode.correctsErasure_of_card_lt hd (Nat.lt_of_not_ge hcard))]
  calc ∑ L : Finset ι, μ L * indicator_fail L
      ≤ ∑ L : Finset ι, μ L * P_env L :=
        pauliEnvelope_logicalErr_le μ indicator_fail P_env hμ hle
    _ = ∑ L ∈ Finset.univ.filter (fun L : Finset ι => d ≤ L.card), μ L := by
        simp [P_env, mul_ite, Finset.sum_filter]

end PauliEnvelope
