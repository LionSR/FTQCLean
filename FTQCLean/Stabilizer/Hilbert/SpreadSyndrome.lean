/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Schedule
import FTQCLean.Quantum.Code.SpreadOverlap
import FTQCLean.Stabilizer.Hilbert.CutSyndrome
import FTQCLean.Stabilizer.Hilbert.Detection

/-!
# Syndrome anti-concentration after a unitary of bounded spread

An independent subfamily of the original checks identifies the joint
sector. Each of its possible sectors has the same sparsity, dimension
and distance parameters, so the commuting-projector bound applies to
every sector. This gives a list bound and in particular a low-energy
tail with ball volume in the stabilizer rank, even for redundant checks.
-/

open Finset Matrix Pauli

namespace StabCode

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {S : StabCode ι} {G : κ → Pauli ι}

/-- The spectral projections of two commuting Pauli checks commute for
every pair of outcomes. -/
theorem _root_.Pauli.commute_measProj {P Q : Pauli ι} (h : Commute P Q) (a b : F2) :
    Commute (measProj P a) (measProj Q b) := by
  have hc : Commute (signed a P) (signed b Q) :=
    (GenPauli.commute_congr (toSymp_signed a P) (toSymp_signed b Q)).2 h
  have hm : Commute (1 + toMatrix (signed a P)) (1 + toMatrix (signed b Q)) :=
    (Commute.one_left _).add_left ((Commute.one_right _).add_right
      (GenPauli.toMatrix_commute phaseChar hc))
  change measProj P a * measProj Q b = measProj Q b * measProj P a
  simp only [measProj, Matrix.mul_smul, Matrix.smul_mul, hm.eq]

/-- Signing each check by its outcome turns the given joint eigenspace
into a common fixed space. This also holds for an impossible syndrome. -/
theorem _root_.Pauli.fixedSpace_signed (G : κ → Pauli ι) (z : κ → F2) :
    fixedSpace (Set.range fun j => signed (z j) (G j)) = syndromeSpace G z := by
  ext v
  rw [mem_fixedSpace, Set.forall_mem_range, mem_syndromeSpace]
  refine forall_congr' fun j => ?_
  rw [toMatrix_signed, Matrix.smul_mulVec]
  constructor
  · intro hv
    nth_rw 2 [← hv]
    rw [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
  · intro hv
    rw [hv, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

/-- A nonempty syndrome sector of a possibly redundant generating family
is itself a stabilizer code with precisely the same symplectic data. -/
theorem IsGeneratedBy.exists_sector_code
    (hG : S.IsGeneratedBy G) (z : κ → F2) (hn : syndromeSpace G z ≠ ⊥) :
    ∃ T : StabCode ι, T.IsGeneratedBy (fun j => signed (z j) (G j)) ∧
      T.codeSpace = syndromeSpace G z ∧ T.hat = S.hat := by
  let B (j : κ) := signed (z j) (G j)
  have he : fixedSpace (Set.range B) = syndromeSpace G z := fixedSpace_signed G z
  have hneg : (-1 : Pauli ι) ∉ Subgroup.closure (Set.range B) := by
    intro h
    apply hn
    rw [← he, ← fixedSpace_closure]
    exact fixedSpace_eq_bot_of_neg_one_mem h
  have ht := StabCode.ofChecks_isGeneratedBy B hneg
  exact ⟨_, ht, ht.codeSpace_eq.trans he, by rw [ht.hat_eq, hG.hat_eq]; rfl⟩

/-- The checks select the joint syndrome sector even when it vanishes. -/
theorem IsGeneratedBy.syndrome_checkedBy (hG : S.IsGeneratedBy G) (z : κ → F2) :
    (syndromeSpace G z).CheckedBy (fun a => measProj (G a) (z a)) where
  hermitian a := measProj_isHermitian (hG.isHermitian a) _
  idem a := measProj_mul_self (hG.isHermitian a) _
  commute a b := commute_measProj (hG.commute a b) _ _
  mem v := by
    rw [← fixedSpace_signed, mem_fixedSpace, Set.forall_mem_range]
    refine forall_congr' fun a => ?_
    constructor
    · intro ha
      rw [measProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, ha,
        ← two_smul ℂ v, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
    · intro ha
      calc
        _ = toMatrix (signed (z a) (G a)) *ᵥ (measProj (G a) (z a) *ᵥ v) := by rw [ha]
        _ = v := by rw [mulVec_mulVec, toMatrix_signed_mul_measProj (hG.isHermitian a), ha]

/-- The simultaneous Pauli check test in commuting-projector form. -/
theorem IsGeneratedBy.checkedBy (hG : S.IsGeneratedBy G) :
    S.codeSpace.CheckedBy (fun a => measProj (G a) 0) := by
  rw [← hG.syndromeSpace_zero]
  exact hG.syndrome_checkedBy 0

variable [Fintype κ] {s t w δ : ℕ} {U : Matrix (ι → F2) (ι → F2) ℂ}

/-- Every assignment to an independent family is a sign change by a Pauli,
so the same degree, weight, distance and dimension bounds apply to it. -/
theorem IsBasis.mul_syndromeMass_pow_le (hG : S.IsBasis G)
    (hw : ∀ a, (G a).weight ≤ w) (hδ : ∀ i, #{a | i ∈ (G a).support} ≤ δ)
    (h : QCode.Spread U s t) (hd : S.DistGE (s + 1)) (x : ι → F2) (z : κ → F2) :
    let D := 1 + s * δ * (t * w - 1)
    2 ^ S.numLogical * syndromeMass G (QCode.prepared U x) z ^ (4 * D * D) ≤ 1 := by
  classical
  obtain ⟨E, rfl⟩ := hG.exists_syndrome_eq z
  let M (a : κ) := if Commute E (G a) then G a else -G a
  have hM : (S.conj E).IsGeneratedBy M := hG.isGeneratedBy.conj E
  have hs (a : κ) : (measProj (M a) 0).IsSupportedOn (G a).support := by
    have he : (M a).support = (G a).support := by
      unfold M
      split <;> simp [GenPauli.support_def]
    exact he ▸ isSupportedOn_measProj (M a) 0
  have hd' : (S.conj E).DistGE (s + 1) := by
    rwa [distGE_iff_symp, hat_conj, ← distGE_iff_symp]
  have hp := hM.checkedBy.finrank_mul_prepared_pow_le (fun a => (G a).support)
    hs hw hδ h (distGE_codeSpace_iff.2 hd') (b := 1) Nat.one_pos le_rfl x
  rw [syndromeMass_eq, hG.isGeneratedBy.syndromeSpace_syndrome]
  simpa only [finrank_codeSpace, numLogical_conj, Nat.cast_pow, Nat.cast_ofNat, Nat.mul_one]
    using hp

/-- A list bound on the original checks. Count only the outcomes on a
single fixed independent subfamily that generates the whole stabilizer. -/
theorem IsGeneratedBy.exists_syndromeList_pow_le (hG : S.IsGeneratedBy G)
    (hw : ∀ a, (G a).weight ≤ w) (hδ : ∀ i, #{a | i ∈ (G a).support} ≤ δ)
    (h : QCode.Spread U s t) (hd : S.DistGE (s + 1)) (x : ι → F2) :
    let D := 1 + s * δ * (t * w - 1)
    ∃ J : Finset κ, J.card = S.rank ∧ ∀ L : Finset (κ → F2),
      2 ^ S.numLogical * (∑ z ∈ L, syndromeMass G (QCode.prepared U x) z) ^ (4 * D * D) ≤
        ((L.image fun z => fun j : ↥J => z j).card : ℝ) ^ (4 * D * D) := by
  classical
  obtain ⟨J, hJ⟩ := hG.exists_basis_subset
  let M (j : ↥J) := G j
  let f := syndromeMass M (QCode.prepared U x)
  obtain ⟨z, _, hz⟩ := exists_max_image univ f univ_nonempty
  have hδ' (i : ι) : #{j | i ∈ (M j).support} ≤ δ := by
    refine le_trans ?_ (hδ i)
    exact card_le_card_of_injOn Subtype.val
      (fun _ hj => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj).2⟩) Subtype.val_injective.injOn
  have hb := hJ.mul_syndromeMass_pow_le (fun j => hw j) hδ' h hd x z
  refine ⟨J, by simpa using hJ.card_eq, fun L => ?_⟩
  let A := L.image fun z => fun j : ↥J => z j
  let n := 4 * (1 + s * δ * (t * w - 1)) * (1 + s * δ * (t * w - 1))
  let p := ∑ z ∈ L, syndromeMass G (QCode.prepared U x) z
  have hp : 0 ≤ p := sum_nonneg fun _ _ => syndromeMass_nonneg _ _ _
  have hle : p ≤ (A.card : ℝ) * f z := by
    refine (sum_syndromeMass_le_restrict hG.isHermitian hG.commute _ L J).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun u _ => hz u (mem_univ _)
  calc
    _ ≤ 2 ^ S.numLogical * ((A.card : ℝ) * f z) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hle n) (by positivity)
    _ = (A.card : ℝ) ^ n * (2 ^ S.numLogical * f z ^ n) := by rw [mul_pow, mul_left_comm]
    _ ≤ (A.card : ℝ) ^ n := mul_le_of_le_one_right (by positivity) hb

/-- Uniform point-mass bound including redundant or impossible syndromes. -/
theorem IsGeneratedBy.mul_syndromeMass_pow_le (hG : S.IsGeneratedBy G)
    (hw : ∀ a, (G a).weight ≤ w) (hδ : ∀ i, #{a | i ∈ (G a).support} ≤ δ)
    (h : QCode.Spread U s t) (hd : S.DistGE (s + 1)) (x : ι → F2) (z : κ → F2) :
    let D := 1 + s * δ * (t * w - 1)
    2 ^ S.numLogical * syndromeMass G (QCode.prepared U x) z ^ (4 * D * D) ≤ 1 := by
  obtain ⟨_, _, hL⟩ := hG.exists_syndromeList_pow_le hw hδ h hd x
  simpa only [sum_singleton, image_singleton, card_singleton, Nat.cast_one, one_pow] using hL {z}

/-- **Strong low-energy converse.** For any center and allowed number of
violations, the volume penalty depends on the rank of the check family.
No independence or irredundancy assumption is made on the given checks. -/
theorem IsGeneratedBy.mul_syndromeBallMass_pow_le [DecidableEq κ] (hG : S.IsGeneratedBy G)
    (hw : ∀ a, (G a).weight ≤ w) (hδ : ∀ i, #{a | i ∈ (G a).support} ≤ δ)
    (h : QCode.Spread U s t) (hd : S.DistGE (s + 1)) (x : ι → F2) (z : κ → F2) (b : ℕ) :
    let D := 1 + s * δ * (t * w - 1)
    2 ^ S.numLogical * syndromeBallMass G (QCode.prepared U x) z b ^ (4 * D * D) ≤
      (hammingBallCard 2 S.rank b : ℝ) ^ (4 * D * D) := by
  obtain ⟨J, hJ, hL⟩ := hG.exists_syndromeList_pow_le hw hδ h hd x
  have hc := card_image_restrict_hammingBall_le J z b
  rw [hJ, ZMod.card] at hc
  exact (hL _).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hc) _)

end StabCode
