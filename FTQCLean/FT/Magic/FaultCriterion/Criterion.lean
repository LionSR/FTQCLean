/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.FaultCriterion.Invariant
import FTQCLean.Stabilizer.Hilbert.CodeSpace

/-!
# One stabilizer code on the inputs decides which faults are harmful

The step *Collapse* of the proof of Theorem 1 of arXiv:2611.24852, for a family of maps with the
invariant `FaultCriterion.Tracks`.

## Main definitions

* `FaultCriterion.inputCode`: the code on the inputs, the Pauli operators `P` with `M P = M`.

## Main statements

* `FaultCriterion.Tracks.projector_mulVec_eq_zero_iff`: the map `M` and the projector onto the
  code of the inputs have the same kernel.
* `FaultCriterion.Tracks.numLogical_inputCode`: this code encodes as many qubits as the output code.
* `FaultCriterion.Tracks.criterion`: the criterion for a family of maps.
-/

open Matrix Pauli
open scoped ComplexOrder

namespace FaultCriterion

variable {β κ : Type*} [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ]

omit [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ] in
theorem eq_zero_of_eq_neg {M : Matrix (β → F2) (κ → F2) ℂ} (h : M = -M) : M = 0 := by
  ext y x
  exact self_eq_neg.1 (congrFun (congrFun h y) x)

omit [Fintype β] [DecidableEq β] in
/-- The stabilizer code on the inputs of a nonzero map: the Pauli operators that the map absorbs. -/
def inputCode (M : Matrix (β → F2) (κ → F2) ℂ) (hM : M ≠ 0) : StabCode κ where
  toSubgroup :=
    { carrier := {P | M * toMatrix P = M}
      one_mem' := by simp
      mul_mem' := fun {P Q} hP hQ => by
        change M * toMatrix (P * Q) = M
        rw [map_mul, ← Matrix.mul_assoc, show M * toMatrix P = M from hP]
        exact hQ
      inv_mem' := fun {P} hP => by
        change M * toMatrix P⁻¹ = M
        conv_lhs => rw [← show M * toMatrix P = M from hP]
        rw [Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one] }
  neg_one_notMem' := fun h => hM <| by
    have h1 : M * toMatrix (-1 : Pauli κ) = M := h
    rw [toMatrix_neg, map_one, Matrix.mul_neg, Matrix.mul_one] at h1
    exact eq_zero_of_eq_neg h1.symm

omit [Fintype β] [DecidableEq β] in
theorem mem_inputCode {M : Matrix (β → F2) (κ → F2) ℂ} {hM : M ≠ 0} {P : Pauli κ} :
    P ∈ inputCode M hM ↔ M * toMatrix P = M := Iff.rfl

omit [DecidableEq β] in
/-- A matrix that absorbs every element of a stabilizer absorbs the projector. -/
theorem mul_projector {n : Type*} {N : Matrix n (κ → F2) ℂ} (S : StabCode κ)
    (h : ∀ P ∈ S, N * toMatrix P = N) : N * S.projector = N := by
  classical
  have hcard_eq : (Finset.univ.filter (· ∈ S)).card = Nat.card S := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcard_ne : (Nat.card S : ℂ) ≠ 0 := by
    rw [S.card_eq]
    exact_mod_cast (pow_pos two_pos S.rank).ne'
  rw [StabCode.projector, Matrix.mul_smul, Matrix.mul_sum,
    Finset.sum_congr rfl fun P hP => h P (Finset.mem_filter.1 hP).2, Finset.sum_const, hcard_eq,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]

/-- Elements of a stabilizer are absorbed by the projector. -/
theorem toMatrix_mul_projector (S : StabCode κ) {P : Pauli κ} (hP : P ∈ S) :
    toMatrix P * S.projector = S.projector := by
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun ψ => ?_
  simp only [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
  have : S.projector *ᵥ ψ ∈ S.codeSpace := by
    rw [S.projector_eq_projMatrix]
    exact S.codeSpace.projMatrix_mulVec_mem ψ
  exact StabCode.mem_codeSpace.1 this P hP

/-- The square of the map is a multiple of the projector onto the code on the inputs. -/
theorem exists_conjTranspose_mul_self {L : Submodule F2 (PairSymp β κ)} (hL : IsLagrangian L)
    {M : Matrix (β → F2) (κ → F2) ℂ} (h0 : M ≠ 0)
    (hs : ∀ g ∈ L, ∃ b : F2, act g M = F2.sign ℂ b • M) :
    ∃ a : ℂ, Mᴴ * M = a • (inputCode M h0).projector := by
  obtain ⟨C, hC⟩ : ∃ C, C = inputCode M h0 := ⟨_, rfl⟩
  have hCmem : ∀ P, M * toMatrix P = M → P ∈ C := fun P hP => hC ▸ mem_inputCode.2 hP
  rw [← hC]
  -- an operator with a nonzero coefficient belongs to the code, up to a sign
  have key : ∀ q : Symp κ F2, (W q * (Mᴴ * M)).trace ≠ 0 →
      ∃ c : ℂ, W q * C.projector = c • C.projector := by
    intro q hq
    have hqL : ((0, q) : PairSymp β κ) ∈ L := by
      refine hL.maximal _ fun g hg => ?_
      by_contra hne
      obtain ⟨b, hb⟩ := hs g hg
      have e1 : W g.2 * (Mᴴ * M) * W g.2 = Mᴴ * M := by
        have e2 : (act g M)ᴴ * act g M = Mᴴ * M := by
          rw [hb, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          have : star (F2.sign ℂ b) * F2.sign ℂ b = 1 := by
            rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> simp
          rw [this, one_smul]
        conv_rhs => rw [← e2, act, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          (isHermitian_toMatrix_herm g.2).eq, (isHermitian_toMatrix_herm g.1).eq]
        have : W g.2 * (Mᴴ * W g.1) * (W g.1 * M * W g.2) =
            W g.2 * (Mᴴ * (W g.1 * W g.1) * M) * W g.2 := by simp only [Matrix.mul_assoc]
        rw [this, W_mul_self, Matrix.mul_one]
      have hf : Symp.form g.2 q = 1 := by
        have : pairForm g ((0, q) : PairSymp β κ) = Symp.form g.2 q := by simp [pairForm]
        rw [← this]
        exact (F2.eq_zero_or_eq_one _).resolve_left hne
      have e3 : (W q * (Mᴴ * M)).trace = -(W q * (Mᴴ * M)).trace := by
        conv_lhs => rw [← e1]
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          W_comm g.2 q, hf, F2.sign_one, neg_one_smul, Matrix.neg_mul, Matrix.neg_mul,
          Matrix.trace_neg, Matrix.mul_assoc (W q), W_mul_self, Matrix.mul_one]
      exact hq (self_eq_neg.1 e3)
    obtain ⟨b, hb⟩ := hs _ hqL
    have hb' : M * W q = F2.sign ℂ b • M := by
      rw [← hb, act]; simp only [W_zero, Matrix.one_mul]
    rcases F2.eq_zero_or_eq_one b with rfl | rfl
    · refine ⟨1, ?_⟩
      rw [one_smul]
      exact toMatrix_mul_projector C (hCmem _ (by rw [hb', F2.sign_zero, one_smul]))
    · refine ⟨-1, ?_⟩
      have h1 : -herm q ∈ C := hCmem _ (by
        rw [toMatrix_neg, Matrix.mul_neg, hb', F2.sign_one, neg_one_smul, neg_neg])
      have h2 := toMatrix_mul_projector C h1
      rw [toMatrix_neg, Matrix.neg_mul] at h2
      rw [neg_one_smul, ← neg_eq_iff_eq_neg]
      exact h2
  choose! c hc using key
  have hMC : M * C.projector = M := mul_projector C fun P hP => by
    rw [hC] at hP; exact hP
  refine ⟨∑ q, (((2 : ℂ) ^ Fintype.card κ)⁻¹ * (W q * (Mᴴ * M)).trace) * c q, ?_⟩
  have hMM : Mᴴ * M = Mᴴ * M * C.projector := by rw [Matrix.mul_assoc, hMC]
  conv_lhs => rw [hMM, eq_sum_trace_smul_toMatrix_herm (Mᴴ * M)]
  rw [Matrix.sum_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.smul_mul]
  by_cases hq : (W q * (Mᴴ * M)).trace = 0
  · rw [show (toMatrix (herm q) * (Mᴴ * M)).trace = 0 from hq]; simp
  · rw [show toMatrix (herm q) * C.projector = c q • C.projector from hc q hq, smul_smul]

omit [Fintype β] [DecidableEq β] in
/-- A Pauli operator that the map absorbs up to a scalar belongs to the code up to a sign. -/
theorem mem_hat_inputCode {M : Matrix (β → F2) (κ → F2) ℂ} (h0 : M ≠ 0) {q : Symp κ F2} {c : ℂ}
    (h : M * W q = c • M) : q ∈ (inputCode M h0).hat := by
  have h2 : (c * c - 1) • M = 0 := by
    have : M * W q * W q = M := by rw [Matrix.mul_assoc, W_mul_self, Matrix.mul_one]
    rw [h, Matrix.smul_mul, h, smul_smul] at this
    rw [sub_smul, this, one_smul, sub_self]
  rcases mul_self_eq_one_iff.1 (sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right h0)) with rfl | rfl
  · exact StabCode.mem_hat.2 ⟨herm q, mem_inputCode.2 (by rw [h, one_smul]), toSymp_herm _⟩
  · refine StabCode.mem_hat.2 ⟨-herm q, mem_inputCode.2 ?_, by simp⟩
    rw [toMatrix_neg, Matrix.mul_neg, h, neg_one_smul, neg_neg]

omit [Fintype κ] [DecidableEq κ] in
/-- An operator that fixes the image of a vector up to a scalar is a stabilizer of `Q` up to a sign,
if every Pauli operator that fixes this image is a stabilizer of `Q`. -/
theorem exists_mul_eq_of_mulVec {Q : StabCode β} {M : Matrix (β → F2) (κ → F2) ℂ}
    (hQ : ∀ P ∈ Q, toMatrix P * M = M) {u : (β → F2) → ℂ} (hu : u ≠ 0)
    (hτ : ∀ P : Pauli β, toMatrix P *ᵥ u = u → P ∈ Q) {p : Symp β F2} {c : ℂ}
    (h : W p *ᵥ u = c • u) : W p * M = c • M := by
  have h2 : (c * c - 1) • u = 0 := by
    have : W p *ᵥ (W p *ᵥ u) = u := by rw [Matrix.mulVec_mulVec, W_mul_self, Matrix.one_mulVec]
    rw [h, Matrix.mulVec_smul, h, smul_smul] at this
    rw [sub_smul, this, one_smul, sub_self]
  rcases mul_self_eq_one_iff.1 (sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hu)) with rfl | rfl
  · rw [one_smul]
    exact hQ _ (hτ _ (by rw [h, one_smul]))
  · have h3 := hQ (-herm p) (hτ _ (by
      rw [toMatrix_neg, Matrix.neg_mulVec, h, neg_one_smul, neg_neg]))
    rw [toMatrix_neg, Matrix.neg_mul] at h3
    rw [neg_one_smul, ← neg_eq_iff_eq_neg]
    exact h3

theorem rank_smul_of_ne_zero {m n : Type*} [Finite m] [Finite n] {c : ℂ} (hc : c ≠ 0)
    (N : Matrix m n ℂ) : (c • N).rank = N.rank := by
  have := Fintype.ofFinite n
  have h : ∀ (c : ℂ) (N : Matrix m n ℂ), (c • N).rank ≤ N.rank := fun c N => by
    classical
    have : c • N = N * (c • (1 : Matrix n n ℂ)) := by rw [Matrix.mul_smul, Matrix.mul_one]
    rw [this]
    exact Matrix.rank_mul_le_left _ _
  refine le_antisymm (h c N) ?_
  conv_lhs => rw [← one_smul ℂ N, ← inv_mul_cancel₀ hc, mul_smul]
  exact h _ _

theorem rank_projector (S : StabCode κ) : S.projector.rank = 2 ^ S.numLogical := by
  rw [← S.finrank_codeSpace, S.projector_eq_projMatrix, ← Matrix.finrank_range_mulVecLin,
    Submodule.range_projMatrix]

variable {V : Type*} [AddCommGroup V] [Module F2 V]
  {v : V → Matrix (β → F2) (κ → F2) ℂ} {L : Submodule F2 (PairSymp β κ)}
  {K : Submodule F2 V} {A : V →ₗ[F2] PairSymp β κ}

namespace Tracks

theorem act_eq (h : Tracks v L K A) (h0 : v 0 ≠ 0) {g : PairSymp β κ} (hg : g ∈ L) :
    ∃ b : F2, act g (v 0) = F2.sign ℂ b • v 0 := by
  obtain ⟨c, hc⟩ := h.symm g hg
  rcases eq_or_eq_neg_of_act h0 hc with rfl | rfl
  · exact ⟨0, by rw [hc, F2.sign_zero]⟩
  · exact ⟨1, by rw [hc, F2.sign_one]⟩

/-- The map and the projector onto the code on the inputs have the same kernel. -/
theorem projector_mulVec_eq_zero_iff (h : Tracks v L K A) (h0 : v 0 ≠ 0) (u : (κ → F2) → ℂ) :
    (inputCode (v 0) h0).projector *ᵥ u = 0 ↔ v 0 *ᵥ u = 0 := by
  obtain ⟨a, ha⟩ := exists_conjTranspose_mul_self h.lagrangian h0 fun g hg => h.act_eq h0 hg
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ha
    exact h0 (Matrix.conjTranspose_mul_self_eq_zero.1 ha)
  constructor
  · intro hu
    rw [← mul_projector (inputCode (v 0) h0) fun P hP => hP, ← Matrix.mulVec_mulVec, hu,
      Matrix.mulVec_zero]
  · intro hu
    have : (a • (inputCode (v 0) h0).projector) *ᵥ u = 0 := by
      rw [← ha, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero]
    rw [Matrix.smul_mulVec] at this
    exact (smul_eq_zero.1 this).resolve_left ha0

/-- The errors on the register at the end are equivalent to errors on the inputs, if no Pauli
operator fixes the output beyond the stabilizer `Q` of the output. -/
theorem exists_input_error (h : Tracks v L K A) (h0 : v 0 ≠ 0) (Q : StabCode β)
    (hQ : ∀ F, ∀ P ∈ Q, toMatrix P * v F = v F) (χ : (κ → F2) → ℂ)
    (hτ : ∀ P : Pauli β, toMatrix P *ᵥ (v 0 *ᵥ χ) = v 0 *ᵥ χ → P ∈ Q) :
    ∃ E : V →ₗ[F2] Symp κ F2, ∀ F ∈ K, ∃ c : ℂ, c ≠ 0 ∧ v F = c • (v 0 * W (E F)) := by
  -- the register part of every accepted configuration belongs to a symmetry
  have hR : ∀ F ∈ K, (A F).1 ∈ L.map (LinearMap.fst F2 (Symp β F2) (Symp κ F2)) := by
    intro F hF
    by_contra hnot
    obtain ⟨f, hf, hfL⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    obtain ⟨p, hp⟩ := (LinearMap.BilinForm.toDual (Symp.form (ι := β) (K := F2))
      Symp.form_nondegenerate).surjective f
    have hpf : ∀ a, f a = Symp.form p a := fun a => by
      rw [← hp, LinearMap.BilinForm.toDual_def]
    have hpL : ((p, 0) : PairSymp β κ) ∈ L := by
      refine h.lagrangian.maximal _ fun g hg => ?_
      have : f g.1 = 0 := by
        have h1 : f g.1 ∈ (L.map (LinearMap.fst F2 (Symp β F2) (Symp κ F2))).map f :=
          ⟨g.1, ⟨g, hg, rfl⟩, rfl⟩
        rw [hfL] at h1
        exact (Submodule.mem_bot F2).1 h1
      rw [pairForm_comm]
      simpa [pairForm, ← hpf] using this
    obtain ⟨b, hb⟩ := h.act_eq h0 hpL
    have hb' : W p * v 0 = F2.sign ℂ b • v 0 := by
      rw [← hb, act]; simp only [W_zero, Matrix.mul_one]
    -- the symmetry is a stabilizer of the output, so it commutes with the error
    obtain ⟨P, hPp, hPQ⟩ : ∃ P : Pauli β, P.toSymp = p ∧ P ∈ Q := by
      rcases F2.eq_zero_or_eq_one b with rfl | rfl
      · refine ⟨herm p, toSymp_herm p, hτ _ ?_⟩
        rw [Matrix.mulVec_mulVec, hb', F2.sign_zero, one_smul]
      · refine ⟨-herm p, by simp, hτ _ ?_⟩
        rw [Matrix.mulVec_mulVec, toMatrix_neg, Matrix.neg_mul, hb', F2.sign_one, neg_one_smul,
          neg_neg]
    obtain ⟨c, hc, e⟩ := h.accepted F hF
    obtain ⟨d, hd, e'⟩ := exists_smul_W P
    rw [hPp] at e'
    have h1 := hQ F P hPQ
    have h2 := hQ 0 P hPQ
    rw [e', Matrix.smul_mul] at h1 h2
    have hvF : v F ≠ 0 := by
      intro hz
      rw [hz] at e
      have := (smul_eq_zero.1 e.symm).resolve_left hc
      apply h0
      rw [← act_act_self (A F) (v 0), this]
      simp [act]
    have hact : ∀ N : Matrix (β → F2) (κ → F2) ℂ, act ((p, 0) : PairSymp β κ) N = W p * N :=
      fun N => by rw [act]; simp only [W_zero, Matrix.mul_one]
    have hpf : pairForm ((p, 0) : PairSymp β κ) (A F) = f (A F).1 := by simp [pairForm, hpf]
    have h3 : v F = F2.sign ℂ (f (A F).1) • v F := by
      conv_lhs => rw [← h1, e, ← hact, act_smul, act_comm, hact, hpf]
      rw [smul_comm c, smul_comm d, smul_comm d c, ← act_smul, h2, ← e]
    have h4 : f (A F).1 = 1 := (F2.eq_zero_or_eq_one _).resolve_left hf
    rw [h4, F2.sign_one, neg_one_smul] at h3
    exact hvF (eq_zero_of_eq_neg h3)
  -- a linear choice of the input part of a symmetry
  obtain ⟨σ, hσ⟩ : ∃ σ : Symp β F2 →ₗ[F2] Symp κ F2,
      ∀ a ∈ L.map (LinearMap.fst F2 (Symp β F2) (Symp κ F2)), ((a, σ a) : PairSymp β κ) ∈ L := by
    let π := (LinearMap.fst F2 (Symp β F2) (Symp κ F2)).submoduleMap L
    obtain ⟨r, hr⟩ := π.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 ((LinearMap.fst F2 _ _).submoduleMap_surjective L))
    obtain ⟨σ, hσ⟩ := LinearMap.exists_extend
      (LinearMap.snd F2 (Symp β F2) (Symp κ F2) ∘ₗ L.subtype ∘ₗ r)
    refine ⟨σ, fun a ha => ?_⟩
    have e1 : (r ⟨a, ha⟩ : PairSymp β κ).1 = a :=
      congrArg Subtype.val (LinearMap.congr_fun hr ⟨a, ha⟩)
    have e2 : σ a = (r ⟨a, ha⟩ : PairSymp β κ).2 := LinearMap.congr_fun hσ ⟨a, ha⟩
    have e3 : ((a, σ a) : PairSymp β κ) = r ⟨a, ha⟩ := Prod.ext e1.symm e2
    rw [e3]
    exact (r ⟨a, ha⟩).property
  refine ⟨LinearMap.snd F2 _ _ ∘ₗ A + σ ∘ₗ LinearMap.fst F2 _ _ ∘ₗ A, fun F hF => ?_⟩
  obtain ⟨c, hc, e⟩ := h.accepted F hF
  obtain ⟨b, hb⟩ := h.act_eq h0 (hσ _ (hR F hF))
  obtain ⟨d, hd, e'⟩ := act_mul (A F) ((A F).1, σ (A F).1)
  refine ⟨c * (F2.sign ℂ b * d), mul_ne_zero hc (mul_ne_zero (F2.sign_ne_zero b) hd), ?_⟩
  have e1 : v 0 = F2.sign ℂ b • act ((A F).1, σ (A F).1) (v 0) := by
    rw [hb, smul_smul, F2.sign_mul_self, one_smul]
  have e2 : A F + ((A F).1, σ (A F).1) = (0, (A F).2 + σ (A F).1) :=
    Prod.ext (Symp.ext_xz (funext fun _ => F2.add_self _) (funext fun _ => F2.add_self _)) rfl
  rw [e]
  conv_lhs => rw [e1, act_smul, e', e2]
  rw [smul_smul, smul_smul, act, mul_assoc]
  simp only [W_zero, Matrix.one_mul]
  rfl

/-- The code on the inputs encodes as many qubits as the code of the output. -/
theorem numLogical_inputCode (h : Tracks v L K A) (h0 : v 0 ≠ 0) (Q : StabCode β)
    (hQ : ∀ P ∈ Q, toMatrix P * v 0 = v 0)
    (hQ' : ∀ P : Pauli β, toMatrix P * v 0 = v 0 → P ∈ Q) :
    (inputCode (v 0) h0).numLogical = Q.numLogical := by
  -- the adjoint of the map, with the pairs exchanged
  let L' : Submodule F2 (PairSymp κ β) :=
    L.map (LinearEquiv.prodComm F2 (Symp β F2) (Symp κ F2)).toLinearMap
  have hmem : ∀ g : PairSymp κ β, g ∈ L' ↔ (g.2, g.1) ∈ L := fun g =>
    ⟨fun ⟨x, hx, hxg⟩ => by rw [← hxg]; exact hx, fun hg => ⟨_, hg, rfl⟩⟩
  have hform : ∀ g k : PairSymp κ β, pairForm g k =
      pairForm ((g.2, g.1) : PairSymp β κ) (k.2, k.1) := fun g k => add_comm _ _
  have hL' : IsLagrangian L' := by
    refine ⟨fun g hg k hk => ?_, fun x hx => ?_⟩
    · rw [hform]
      exact h.lagrangian.isotropic _ ((hmem g).1 hg) _ ((hmem k).1 hk)
    · refine (hmem x).2 (h.lagrangian.maximal _ fun g hg => ?_)
      have := hx (g.2, g.1) ((hmem _).2 hg)
      rwa [hform] at this
  have h0' : (v 0)ᴴ ≠ 0 := fun hz => h0 (Matrix.conjTranspose_eq_zero.1 hz)
  have hs : ∀ g ∈ L', ∃ b : F2, act g (v 0)ᴴ = F2.sign ℂ b • (v 0)ᴴ := by
    intro g hg
    obtain ⟨b, hb⟩ := h.act_eq h0 ((hmem g).1 hg)
    refine ⟨b, ?_⟩
    have e := congrArg Matrix.conjTranspose hb
    rw [act, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      (isHermitian_toMatrix_herm g.1).eq, (isHermitian_toMatrix_herm g.2).eq,
      Matrix.conjTranspose_smul] at e
    rw [act, Matrix.mul_assoc, e]
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> simp
  have hcode : inputCode (v 0)ᴴ h0' = Q := by
    refine StabCode.ext fun P => ?_
    have e : P ∈ inputCode (v 0)ᴴ h0' ↔ toMatrix P⁻¹ * v 0 = v 0 := by
      rw [mem_inputCode, ← conjTranspose_toMatrix, ← Matrix.conjTranspose_inj,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [e]
    exact ⟨fun hP => inv_mem_iff.1 (hQ' _ hP), fun hP => hQ _ (inv_mem hP)⟩
  obtain ⟨a, ha⟩ := exists_conjTranspose_mul_self h.lagrangian h0 fun g hg => h.act_eq h0 hg
  obtain ⟨b, hb⟩ := exists_conjTranspose_mul_self hL' h0' hs
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact h0 (Matrix.conjTranspose_mul_self_eq_zero.1 (by rw [ha, zero_smul]))
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact h0' (Matrix.conjTranspose_mul_self_eq_zero.1 (by rw [hb, zero_smul]))
  have r1 := congrArg Matrix.rank ha
  have r2 := congrArg Matrix.rank hb
  rw [Matrix.rank_conjTranspose_mul_self, rank_smul_of_ne_zero ha0, rank_projector] at r1
  rw [Matrix.rank_conjTranspose_mul_self, Matrix.rank_conjTranspose, rank_smul_of_ne_zero hb0,
    rank_projector, hcode] at r2
  exact Nat.pow_right_injective le_rfl (r1.symm.trans r2)

/-- No logical operator of the code on the inputs fixes the projected input. -/
theorem mem_hat_of_projector_mulVec (h : Tracks v L K A) (h0 : v 0 ≠ 0) (Q : StabCode β)
    (hQ : ∀ P ∈ Q, toMatrix P * v 0 = v 0) (χ : (κ → F2) → ℂ) (hχ : v 0 *ᵥ χ ≠ 0)
    (hτ : ∀ P : Pauli β, toMatrix P *ᵥ (v 0 *ᵥ χ) = v 0 *ᵥ χ → P ∈ Q) {q : Symp κ F2}
    (hq : q ∈ Symp.dual (inputCode (v 0) h0).hat) {c : ℂ}
    (hc : (inputCode (v 0) h0).projector *ᵥ (W q *ᵥ χ) =
      c • ((inputCode (v 0) h0).projector *ᵥ χ)) : q ∈ (inputCode (v 0) h0).hat := by
  have hM : v 0 *ᵥ (W q *ᵥ χ) = c • (v 0 *ᵥ χ) := by
    rw [← sub_eq_zero, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub,
      ← h.projector_mulVec_eq_zero_iff h0, Matrix.mulVec_sub, Matrix.mulVec_smul, hc, sub_self]
  -- the operator is moved to the output
  have hmem : q ∈ L.map (LinearMap.snd F2 (Symp β F2) (Symp κ F2)) := by
    by_contra hnot
    obtain ⟨f, hf, hfL⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    obtain ⟨r, hr⟩ := (LinearMap.BilinForm.toDual (Symp.form (ι := κ) (K := F2))
      Symp.form_nondegenerate).surjective f
    have hrf : ∀ a, f a = Symp.form r a := fun a => by
      rw [← hr, LinearMap.BilinForm.toDual_def]
    have hrL : ((0, r) : PairSymp β κ) ∈ L := by
      refine h.lagrangian.maximal _ fun g hg => ?_
      have : f g.2 = 0 := by
        have h1 : f g.2 ∈ (L.map (LinearMap.snd F2 (Symp β F2) (Symp κ F2))).map f :=
          ⟨g.2, ⟨g, hg, rfl⟩, rfl⟩
        rw [hfL] at h1
        exact (Submodule.mem_bot F2).1 h1
      rw [pairForm_comm]
      simpa [pairForm, ← hrf] using this
    obtain ⟨b, hb⟩ := h.act_eq h0 hrL
    have hb' : v 0 * W r = F2.sign ℂ b • v 0 := by
      rw [← hb, act]; simp only [W_zero, Matrix.one_mul]
    exact hf (by rw [hrf]; exact Symp.mem_dual.1 hq r (mem_hat_inputCode h0 hb'))
  obtain ⟨⟨p, q'⟩, hpq, rfl⟩ := hmem
  obtain ⟨b, hb⟩ := h.act_eq h0 hpq
  have e1 : v 0 * W q' = F2.sign ℂ b • (W p * v 0) := by
    have : W p * act ((p, q') : PairSymp β κ) (v 0) = v 0 * W q' := by
      rw [act, ← Matrix.mul_assoc, ← Matrix.mul_assoc, W_mul_self, Matrix.one_mul]
    rw [← this, hb, Matrix.mul_smul]
  have e2 : W p *ᵥ (v 0 *ᵥ χ) = (F2.sign ℂ b * c) • (v 0 *ᵥ χ) := by
    have e3 : v 0 *ᵥ (W q' *ᵥ χ) = F2.sign ℂ b • (W p *ᵥ (v 0 *ᵥ χ)) := by
      rw [Matrix.mulVec_mulVec, e1, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
    rw [mul_smul, ← hM]
    change _ = F2.sign ℂ b • v 0 *ᵥ (W q' *ᵥ χ)
    rw [e3, smul_smul, F2.sign_mul_self, one_smul]
  have e4 := exists_mul_eq_of_mulVec hQ hχ hτ e2
  exact mem_hat_inputCode h0 (c := F2.sign ℂ b * (F2.sign ℂ b * c)) (by
    change v 0 * W q' = _
    rw [e1, e4, smul_smul])

/-- **The criterion for a family of maps.** The output of a configuration lies on the line of the
fault-free output if and only if the configuration is detected or the code on the inputs projects
the perturbed input onto the line of the projected input. A configuration that acts as a Pauli
operator `q` on the inputs is not detected, and `E` maps it to `q` up to the stabilizer. -/
theorem criterion [Finite V] (h : Tracks v L K A) (Q : StabCode β)
    (hQ : ∀ F, ∀ P ∈ Q, toMatrix P * v F = v F) (χ : (κ → F2) → ℂ) (hχ : v 0 *ᵥ χ ≠ 0)
    (hτ : ∀ P : Pauli β, toMatrix P *ᵥ (v 0 *ᵥ χ) = v 0 *ᵥ χ → P ∈ Q) :
    ∃ (C : StabCode κ) (m : ℕ) (D : V →ₗ[F2] (Fin m → F2)) (E : V →ₗ[F2] Symp κ F2),
      C.projector *ᵥ χ ≠ 0 ∧ (∀ F, D F ≠ 0 → v F *ᵥ χ = 0) ∧
      (∀ F q, v F = v 0 * W q → D F = 0 ∧ E F + q ∈ C.hat) ∧
      C.numLogical = Q.numLogical ∧
      (∀ q ∈ Symp.dual C.hat,
        (∃ c : ℂ, C.projector *ᵥ (W q *ᵥ χ) = c • (C.projector *ᵥ χ)) → q ∈ C.hat) ∧
      ∀ F, (∃ c : ℂ, v F *ᵥ χ = c • (v 0 *ᵥ χ)) ↔
        D F ≠ 0 ∨ ∃ c : ℂ, C.projector *ᵥ (W (E F) *ᵥ χ) = c • (C.projector *ᵥ χ) := by
  have h0 : v 0 ≠ 0 := fun hz => hχ (by rw [hz, Matrix.zero_mulVec])
  obtain ⟨E, hE⟩ := h.exists_input_error h0 Q hQ χ hτ
  have : Finite (V ⧸ K) := Quotient.finite _
  have : Module.Finite F2 (V ⧸ K) := Module.Finite.of_finite
  let D : V →ₗ[F2] (Fin (Module.finrank F2 (V ⧸ K)) → F2) :=
    (Module.finBasis F2 (V ⧸ K)).equivFun.toLinearMap ∘ₗ K.mkQ
  have hD : ∀ F, D F = 0 ↔ F ∈ K := fun F => by
    change (Module.finBasis F2 (V ⧸ K)).equivFun (K.mkQ F) = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hker := h.projector_mulVec_eq_zero_iff h0
  refine ⟨inputCode (v 0) h0, _, D, E, fun hz => hχ ((hker χ).1 hz), fun F hF => ?_,
    fun F q hq => ?_, h.numLogical_inputCode h0 Q (hQ 0) (fun P hP => hτ P (by
      rw [Matrix.mulVec_mulVec, hP])),
    fun q hq ⟨c, hc⟩ => h.mem_hat_of_projector_mulVec h0 Q (hQ 0) χ hχ hτ hq hc, fun F => ?_⟩
  · rw [h.detected F fun hK => hF ((hD F).2 hK), Matrix.zero_mulVec]
  · have hW : v 0 * W q ≠ 0 := fun hz => h0 (by
      rw [← Matrix.mul_one (v 0), ← W_mul_self q, ← Matrix.mul_assoc, hz, Matrix.zero_mul])
    have hF : F ∈ K := by
      by_contra hF
      exact hW (by rw [← hq, h.detected F hF])
    refine ⟨(hD F).2 hF, ?_⟩
    obtain ⟨c, hc, e⟩ := hE F hF
    obtain ⟨d, hd, e'⟩ := W_mul (E F) q
    have e1 : act ((0, E F + q) : PairSymp β κ) (v 0) = (d⁻¹ * c⁻¹) • v 0 := by
      have e2 : v 0 * W (E F) = c⁻¹ • (v 0 * W q) := by
        rw [← hq, e, smul_smul, inv_mul_cancel₀ hc, one_smul]
      have e3 : W (E F + q) = d⁻¹ • (W (E F) * W q) := by
        rw [e', smul_smul, inv_mul_cancel₀ hd, one_smul]
      rw [act]; simp only [W_zero, Matrix.one_mul]
      rw [e3, Matrix.mul_smul, ← Matrix.mul_assoc, e2, Matrix.smul_mul, Matrix.mul_assoc,
        W_mul_self, Matrix.mul_one, smul_smul]
    refine mem_hat_inputCode h0 (c := d⁻¹ * c⁻¹) ?_
    rw [← e1, act]; simp only [W_zero, Matrix.one_mul]
  · by_cases hF : F ∈ K
    · obtain ⟨a, ha, e⟩ := hE F hF
      have hline : ∀ c : ℂ, v 0 *ᵥ (W (E F) *ᵥ χ) = c • (v 0 *ᵥ χ) ↔
          (inputCode (v 0) h0).projector *ᵥ (W (E F) *ᵥ χ) =
            c • ((inputCode (v 0) h0).projector *ᵥ χ) := fun c => by
        rw [← sub_eq_zero, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub, ← hker, Matrix.mulVec_sub,
          Matrix.mulVec_smul, sub_eq_zero]
      have hDF : ¬ D F ≠ 0 := not_not.2 ((hD F).2 hF)
      rw [or_iff_right hDF, e, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
      constructor
      · rintro ⟨c, hc⟩
        refine ⟨a⁻¹ * c, (hline _).1 ?_⟩
        rw [mul_smul, ← hc, smul_smul, inv_mul_cancel₀ ha, one_smul]
      · rintro ⟨c, hc⟩
        exact ⟨a * c, by rw [(hline c).2 hc, smul_smul]⟩
    · refine iff_of_true ⟨0, ?_⟩ (Or.inl fun hz => hF ((hD F).1 hz))
      rw [h.detected F hF, Matrix.zero_mulVec, zero_smul]

end Tracks

end FaultCriterion
