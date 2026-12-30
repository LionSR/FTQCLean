/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.EAHamming
import FTQCLean.Symplectic.Puncture

/-!
# A Hamming bound with a local check penalty

If a set of `s` qubits contains `b` independent checks, at most `r − b`
checks can constrain the other qubits. Deleting the set need not leave
a commuting check space. Apply the symplectic packing bound directly
to that space, retaining the full correction radius. The penalty is
exponential in the local rank and depends on the *union* of supports.

This gives a local refinement of the degeneracy bound of Nemec and
Tansuwannont (arXiv:2306.00048, Corollary 1) whenever at least `6t − 1`
qubits remain. It also applies to nonisotropic binary check spaces.
-/

open Finset Module

namespace QCode

/-- Adding sites cannot shrink a Hamming ball. -/
theorem volume_mono (t : ℕ) {m n : ℕ} (h : m ≤ n) : volume t m ≤ volume t n :=
  sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.choose_le_choose _ h)

end QCode

namespace Symp

variable {ι : Type*} [Fintype ι] {t : ℕ} {U : Submodule F2 (Symp ι F2)}

/-- Independent checks entirely supported inside `W`. -/
noncomputable def localRank (U : Submodule F2 (Symp ι F2)) (W : Finset ι) : ℕ :=
  finrank F2 (U ⊓ supported (W : Set ι) : Submodule F2 (Symp ι F2))

omit [Fintype ι] in
theorem localRank_mono [Finite ι] (U : Submodule F2 (Symp ι F2))
    {V W : Finset ι} (h : V ⊆ W) : localRank U V ≤ localRank U W :=
  Submodule.finrank_mono (inf_le_inf_left _ (supported_mono (Finset.coe_subset.mpr h)))

theorem one_le_localRank {v : Symp ι F2} (hv : v ∈ U) (hv0 : v ≠ 0) :
    1 ≤ localRank U (support v) := by
  refine Submodule.one_le_finrank_iff.mpr ?_
  intro he
  have hmem : v ∈ (U ⊓ supported (support v : Set ι) : Submodule F2 (Symp ι F2)) :=
    ⟨hv, mem_supported_iff.mpr (Set.Subset.rfl)⟩
  rw [he] at hmem
  exact hv0 (by simpa using hmem)

/-- **Local Hamming bound for binary check spaces.** The space can
have arbitrary commutation relations and arbitrary degeneracy. -/
theorem local_hamming_bound (hd : ∀ v ∈ dual U, weight v < 2 * t + 1 → v ∈ U)
    (W : Finset ι) (hn : 6 * t ≤ Fintype.card ι - #W + 1) :
    2 ^ localRank U W * QCode.volume t (Fintype.card ι - #W) ≤ 2 ^ finrank F2 U := by
  classical
  have hc : Fintype.card {i // i ∉ W} = Fintype.card ι - #W := by
    rw [Fintype.card_subtype_compl (· ∈ W), Fintype.card_coe]
  have h := hamming_bound_binary (t := t) (by rwa [hc]) (mem_map_puncture_of_weight_lt hd W)
  rw [hc] at h
  exact (Nat.mul_le_mul_left (2 ^ localRank U W) h).trans_eq (by
    rw [← pow_add, add_comm, localRank, finrank_puncture_add])

/-- A convenient version using an upper bound on the support size and
a lower bound on the number of local checks. -/
theorem local_hamming_bound_of_le (hd : ∀ v ∈ dual U, weight v < 2 * t + 1 → v ∈ U)
    {W : Finset ι} {s b : ℕ} (hs : #W ≤ s) (hb : b ≤ localRank U W)
    (hn : 6 * t ≤ Fintype.card ι - s + 1) :
    2 ^ b * QCode.volume t (Fintype.card ι - s) ≤ 2 ^ finrank F2 U :=
  (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
    (QCode.volume_mono t (Nat.sub_le_sub_left hs _))).trans
      (local_hamming_bound hd W (by omega))

/-- Specialization to a single check. Using the actual weight can be
stronger than charging the largest weight allowed by degeneracy. -/
theorem check_hamming_bound (hd : ∀ v ∈ dual U, weight v < 2 * t + 1 → v ∈ U)
    {v : Symp ι F2} (hv : v ∈ U) (hv0 : v ≠ 0)
    (hn : 6 * t ≤ Fintype.card ι - weight v + 1) :
    2 * QCode.volume t (Fintype.card ι - weight v) ≤ 2 ^ finrank F2 U := by
  simpa only [pow_one, weight] using
    local_hamming_bound_of_le hd le_rfl (one_le_localRank hv hv0) hn

end Symp

namespace StabCode

variable {ι : Type*} [Fintype ι] {t : ℕ} {S : StabCode ι}

/-- **Packing with local checks.** In `[[n,k,2t+1]]` notation the
number of syndromes is at least `2^b V_t(n-s)` when a patch of `s`
qubits contains `b` independent checks and `n-s ≥ 6t-1`. -/
theorem local_hamming_bound (hd : S.DistGE (2 * t + 1)) (W : Finset ι)
    (hn : 6 * t ≤ Fintype.card ι - #W + 1) :
    2 ^ Symp.localRank S.hat W * QCode.volume t (Fintype.card ι - #W) ≤ 2 ^ S.rank :=
  Symp.local_hamming_bound (distGE_iff_symp.mp hd) W hn

/-- A binary symplectic witness for degeneracy. -/
theorem exists_small_check (h : S.IsDegenerateFor t) :
    ∃ v ∈ S.hat, v ≠ 0 ∧ Symp.weight v ≤ 2 * t := by
  obtain ⟨j, hj, hjt, hA⟩ := isDegenerateFor_iff_exists_weightCount_pos.mp h
  obtain ⟨v, hv, rfl⟩ := weightCount_pos_iff.mp hA
  exact ⟨v, hv, mt Symp.weight_eq_zero.mpr hj.ne', hjt⟩

/-- Nemec–Tansuwannont (arXiv:2306.00048, Corollary 1, eq. (18))
with the explicit linear cutoff `n ≥ 8t − 1`. -/
theorem degenerate_hamming_of_eight_mul_le (hd : S.DistGE (2 * t + 1))
    (hdeg : S.IsDegenerateFor t) (hn : 8 * t ≤ Fintype.card ι + 1) :
    2 * QCode.volume t (Fintype.card ι - 2 * t) ≤ 2 ^ S.rank := by
  obtain ⟨v, hv, hv0, hw⟩ := exists_small_check hdeg
  simpa only [pow_one, rank] using Symp.local_hamming_bound_of_le (distGE_iff_symp.mp hd)
    hw (Symp.one_le_localRank hv hv0) (by omega)

end StabCode
