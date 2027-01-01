/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.ProtectedDimension.LoopDimension

/-!
# An exact protected dimension for syndrome bands

The loop centralizer supplies a lower bound. Conversely every operator
commuting with the compressed errors commutes exactly on the initial
sector with every closed walk there. Fix simultaneous eigenvalues of
a largest commuting family of loops. The orbit of a nonzero vector
in that eigenspace fits inside a stabilizer code of known dimension.

The bounds coincide when all checks themselves are implemented by closed
walks. This always holds if the allowed error weight covers check weight.
-/

open Matrix Finset Module Symp

namespace Pauli

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {G : κ → Pauli ι}
    {A : Finset (κ → F2)} {q K : ℕ} {s t : κ → F2} {P : Pauli ι}

theorem syndromeSpace_le_band (G : κ → Pauli ι) (hs : s ∈ A) :
    syndromeSpace G s ≤ syndromeBand G A :=
  le_iSup₂_of_le s hs le_rfl

/-- The local commutant intertwines a whole allowed route on its
starting sector. The orbit may have support on other sectors. -/
theorem SyndromeWalk.commute_on_sector (h : SyndromeWalk G A q s P t)
    {B : Matrix (ι → F2) (ι → F2) ℂ} (hb : B ∈ (syndromeBand G A).localCommutant q)
    {v : (ι → F2) → ℂ} (hv : v ∈ syndromeSpace G s) :
    B *ᵥ (toMatrix P *ᵥ v) = toMatrix P *ᵥ (B *ᵥ v) := by
  induction h with
  | refl => rw [map_one, one_mulVec, one_mulVec]
  | @step F u h hu E hE he ih =>
    have hf : toMatrix F *ᵥ v ∈ syndromeSpace G u :=
      h.endpoint ▸ toMatrix_mulVec_mem_syndromeSpace F hv
    have hc := QCode.commute_on_transition hb ((opWeight_toMatrix E).trans_le hE)
      (syndromeSpace_le_band G hu hf)
      (syndromeSpace_le_band G he (toMatrix_mulVec_mem_syndromeSpace E hf))
    rw [map_mul, ← mulVec_mulVec, ← mulVec_mulVec, hc, ih]

theorem commute_on_loopSpace (hp : P.toSymp ∈ loopSpace G A q s)
    {B : Matrix (ι → F2) (ι → F2) ℂ} (hb : B ∈ (syndromeBand G A).localCommutant q)
    {v : (ι → F2) → ℂ} (hv : v ∈ syndromeSpace G s) :
    B *ᵥ (toMatrix P *ᵥ v) = toMatrix P *ᵥ (B *ᵥ v) := by
  obtain ⟨F, hf, he⟩ := mem_loopSpace.1 hp
  obtain ⟨a, rfl⟩ := GenPauli.toSymp_eq_iff.1 he
  rw [map_mul, toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, smul_mulVec, mulVec_smul,
    smul_mulVec, hf.commute_on_sector hb hv]

omit [DecidableEq ι] in
/-- Choose a maximal commuting family inside a binary Pauli space.
The number of qubits left is half the symplectic rank of its dual. -/
theorem exists_isotropic_stabilizer (L : Submodule F2 (Symp ι F2)) :
    ∃ S : StabCode ι, S.hat ≤ L ∧ S.numLogical = ebitNum (dual L) := by
  obtain ⟨D⟩ := exists_darbouxBasis L
  obtain ⟨S, hS⟩ := StabCode.exists_hat_eq D.isIsotropic_span_iso_hypX
  refine ⟨S, ?_, ?_⟩
  · rw [hS, Submodule.span_le]
    rintro _ ⟨i | i, rfl⟩
    · exact radical_le L (D.iso_mem_radical i)
    · exact D.hypX_mem i
  · let e : Fin (finrank F2 (radical L)) ⊕ Fin (ebitNum L) →
        Fin (finrank F2 (radical L)) ⊕ Fin (ebitNum L) ⊕ Fin (ebitNum L) :=
      Sum.map id Sum.inl
    have he : Function.Injective e :=
      Sum.map_injective.2 ⟨Function.injective_id, Sum.inl_injective⟩
    have hi : LinearIndependent F2 (Sum.elim D.iso D.hypX) := by
      convert D.linearIndependent.comp e he using 1
      funext i
      cases i <;> rfl
    rw [StabCode.numLogical, StabCode.rank, hS, finrank_span_eq_card hi, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]
    have h₁ := finrank_add_finrank_dual L
    have h₂ := finrank_eq_radical_add_two_mul_ebitNum L
    have h₃ := finrank_eq_radical_add_two_mul_ebitNum (dual L)
    rw [radical_dual] at h₃
    omega

/-- A nonempty sector can be refined by any compatible family of checks. -/
theorem exists_joint_sector [Finite κ] {η : Type*} [Finite η] {T : η → Pauli ι}
    (hH : ∀ i, (G i).IsHermitian) (hc : ∀ i j, Commute (G i) (G j))
    (ht : ∀ i, (T i).IsHermitian) (hd : ∀ i j, Commute (T i) (T j))
    (hm : ∀ i j, Commute (G i) (T j)) (hs : syndromeSpace G s ≠ ⊥) :
    ∃ y v, v ∈ syndromeSpace G s ∧ v ∈ syndromeSpace T y ∧ v ≠ 0 := by
  obtain ⟨v, hv, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs
  let M := Sum.elim G T
  have hM : ∀ i, (M i).IsHermitian := by
    rintro (i | i)
    · exact hH i
    · exact ht i
  have hC : ∀ i j, Commute (M i) (M j) := by
    rintro (i | i) (j | j)
    · exact hc i j
    · exact hm i j
    · exact (hm j i).symm
    · exact hd i j
  by_contra! h
  have hu : v ∈ ⨆ s, syndromeSpace M s := by
    rw [iSup_syndromeSpace hM hC]
    exact Submodule.mem_top
  apply hn
  rw [← star_dotProduct_self_eq_zero]
  suffices ∀ w ∈ ⨆ t, syndromeSpace M t, star w ⬝ᵥ v = 0 from this _ hu
  intro w hw
  induction hw using Submodule.iSup_induction' with
  | zero => rw [star_zero, zero_dotProduct]
  | add _ _ _ _ h₁ h₂ => rw [star_add, add_dotProduct, h₁, h₂, add_zero]
  | mem z w hw =>
    have hw' : w ∈ syndromeSpace G (z ∘ Sum.inl) := fun i => hw (.inl i)
    by_cases he : z ∘ Sum.inl = s
    · have ht' : w ∈ syndromeSpace T (z ∘ Sum.inr) := fun i => hw (.inr i)
      rw [he] at hw'
      rw [h _ w hw' ht', star_zero, zero_dotProduct]
    · exact star_dotProduct_eq_zero_of_mem_syndromeSpace hH he hw' hv

variable [Finite κ]

/-- Test protection against any binary space of Paulis whose actions on a
populated sector intertwine the local commutant. Their classes need
only normalize this sector. -/
theorem le_of_protects_on_sector {Q : QCode (ι → F2)} {L : Submodule F2 (Symp ι F2)}
    (hH : ∀ i, (G i).IsHermitian) (hc : ∀ i j, Commute (G i) (G j))
    (h : Q.Protects q K) (hs : syndromeSpace G s ≤ Q) (hn : syndromeSpace G s ≠ ⊥)
    (hl : ∀ P : Pauli ι, P.toSymp ∈ L → syndrome G P = 0)
    (ha : ∀ P : Pauli ι, P.toSymp ∈ L → ∀ B ∈ Q.localCommutant q,
      ∀ v ∈ syndromeSpace G s, B *ᵥ (toMatrix P *ᵥ v) = toMatrix P *ᵥ (B *ᵥ v)) :
    K ≤ 2 ^ ebitNum (dual L) := by
  obtain ⟨S, hS, he⟩ := exists_isotropic_stabilizer L
  obtain ⟨T, hT⟩ := S.exists_isBasis
  have ht := hT.isGeneratedBy
  have hj (j) : (T j).toSymp ∈ L := hS (StabCode.toSymp_mem_hat (ht.mem j))
  have hm : ∀ i j, Commute (G i) (T j) :=
    fun i j => syndrome_eq_zero_iff.1 (hl _ (hj j)) i
  obtain ⟨y, v, hv, hy, hne⟩ := exists_joint_sector hH hc ht.isHermitian ht.commute hm hn
  rw [← he, ← hT.finrank_syndromeSpace y]
  apply QCode.Protects.le_finrank_of_orbit h (hs hv) hne
  intro B hb j
  rw [← ha _ (hj j) B hb v hv, hy j, mulVec_smul]

/-- **Universal converse.** The loop algebra at any populated sector
bounds the protected dimension of the entire accepted band. -/
theorem le_of_protects_band (hH : ∀ i, (G i).IsHermitian)
    (hc : ∀ i j, Commute (G i) (G j)) (h : (syndromeBand G A).Protects q K)
    (hs : s ∈ A) (hn : syndromeSpace G s ≠ ⊥) :
    K ≤ 2 ^ ebitNum (dual (loopSpace G A q s)) := by
  refine le_of_protects_on_sector hH hc h (syndromeSpace_le_band G hs) hn ?_
    (fun _ hp _ hb _ hv => commute_on_loopSpace hp hb hv)
  intro P hp
  obtain ⟨F, hf, he⟩ := mem_loopSpace.1 hp
  exact (syndrome_congr G he.symm).trans hf.syndrome_eq_zero

/-- **Exact protected dimension from loops.** If each check is realizable
up to phase by a loop in every populated sector, the optimal protected
dimension is the minimum of the indicated powers of two. -/
theorem protects_band_iff (hH : ∀ i, (G i).IsHermitian) (hc : ∀ i j, Commute (G i) (G j))
    (hl : ∀ s ∈ A, syndromeSpace G s ≠ ⊥ → ∀ i, (G i).toSymp ∈ loopSpace G A q s) :
    (syndromeBand G A).Protects q K ↔ ∀ s ∈ A, syndromeSpace G s ≠ ⊥ →
      K ≤ 2 ^ ebitNum (dual (loopSpace G A q s)) := by
  refine ⟨fun h _ => le_of_protects_band hH hc h, fun h => protects_of_loopSpace hH hc ?_⟩
  intro s hs hn
  exact ⟨_, fun P hp => syndrome_eq_zero_iff.2 fun i =>
    commute_iff.2 (mem_dual.1 hp _ (hl s hs hn i)), le_rfl, h s hs hn⟩

end Pauli
