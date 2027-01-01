/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.CornerParity.Rigidity

/-!
# Removing fixed qubits while respecting a peak-load cap

Deleting a fixed site saves at least one gate. After restricting
the original checks, a subset is a basis for the new code. No
site load, row count or gate excess can increase. Consequently
the same peak obstruction applies to arbitrary redundant lists.
-/

open Finset Symp Symp.Checks Symp.Checks.Corners

namespace StabCode

variable {n k e T : ℕ} {κ : Type*} [Fintype κ] {S : StabCode (Fin n)}
  {M : κ → Pauli (Fin n)}

namespace Work

/-- Simultaneous incidence and peak bounds on a basis. -/
def Limited (n k e T : ℕ) (S : StabCode (Fin n)) (M : Fin S.rank → Pauli (Fin n)) : Prop :=
  S.IsBasis M ∧ S.DistGE 3 ∧ k ≤ S.numLogical ∧
  (∑ j, (M j).weight) ≤ n + 2 * k + e ∧
  ∀ i, siteLoad (fun j => (M j).toSymp) i ≤ T

theorem Limited.drop {N : Fin S.rank → Pauli (Fin n)} (h : Limited n k e T S N)
    {i : Fin n} {t : Fin 3} (hi : letter (i, t) ∈ S.hat) :
    ∃ (Q : StabCode (Fin (n - 1))) (A : Fin Q.rank → Pauli (Fin (n - 1))),
      Q.rank ≤ S.rank ∧ Limited (n - 1) k e T Q A := by
  obtain ⟨hb, hd, hk, hg, hp⟩ := h
  have hm := hb.isGeneratedBy
  let U : Finset (Fin n) := {i}
  obtain ⟨P, hs, he, hl, hw⟩ := hm.restrict_fixed hd U (by simpa [U] using
    (show ∃ t, letter (i, t) ∈ S.hat from ⟨t, hi⟩))
  have hc : Fintype.card ↥(Uᶜ) = n - 1 := by rw [Fintype.card_coe, card_compl]; simp [U]
  obtain ⟨Q, A, ha, hf, hj, hu, f, a, hv⟩ := numbered_basis hc hs he (hk.trans hl) le_rfl
  refine ⟨Q, A, ?_, ha, hf, hj, ?_, fun x => ?_⟩
  · simpa using Fintype.card_le_of_embedding a
  · have := hm.touched hd i
    rw [show U = {i} from rfl, sum_singleton] at hw
    have hh := (Nat.add_le_add_right hu _).trans_eq hw
    omega
  simp only [hv, siteLoad, mem_support, reindex_apply_inl, reindex_apply_inr,
    comap_apply_inl, comap_apply_inr]
  simpa only [siteLoad, mem_support, Function.comp_apply] using
    (siteLoad_rows (fun j => (N j).toSymp) a (f.symm x).val).trans (hp _)

end Work

/-- The same budgets have a witness without any fixed site.
The new rank is at most the original rank, even if the original
generating list has dependent rows. -/
theorem IsGeneratedBy.fixed_free (hm : S.IsGeneratedBy M) (hd : S.DistGE 3)
    (hk : k ≤ S.numLogical) (hg : ∑ j, (M j).weight ≤ n + 2 * k + e)
    (hp : ∀ i, siteLoad (fun j => (M j).toSymp) i ≤ T) :
    ∃ (m : ℕ) (Q : StabCode (Fin m)) (A : Fin Q.rank → Pauli (Fin m)),
      m ≤ n ∧ Q.rank ≤ S.rank ∧ Work.Limited m k e T Q A ∧
      ∀ i t, letter (i, t) ∉ Q.hat := by
  let L : Set ℕ := {m | ∃ (Q : StabCode (Fin m)) (A : Fin Q.rank → Pauli (Fin m)),
    Q.rank ≤ S.rank ∧ Work.Limited m k e T Q A}
  obtain ⟨a, ha, hw⟩ := hm.exists_basis_embedding
  have h : n ∈ L :=
    ⟨S, M ∘ a, le_rfl, ha, hd, hk, hw.trans hg, fun i =>
      (siteLoad_rows (fun j => (M j).toSymp) a i).trans (hp i)⟩
  obtain ⟨Q, A, hq, ht⟩ := Nat.sInf_mem (s := L) ⟨n, h⟩
  refine ⟨_, Q, A, Nat.sInf_le h, hq, ht, fun i t hi => ?_⟩
  obtain ⟨P, N, hr, hl⟩ := ht.drop hi
  have : sInf L ≤ sInf L - 1 := Nat.sInf_le ⟨P, N, hr.trans hq, hl⟩
  exact (Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) (by decide : 0 < 1)).not_ge this

theorem IsGeneratedBy.limited_profile (hm : S.IsGeneratedBy M) (hd : S.DistGE 3)
    (hk : k ≤ S.numLogical) (hg : ∑ j, (M j).weight ≤ n + 2 * k + e)
    (hp : ∀ i, siteLoad (fun j => (M j).toSymp) i ≤ T) (hk' : 0 < k) :
    ∃ r q L B z, Work.CoreProfile k e r q L B z ∧
      L ≤ T ∧ L ≤ S.rank ∧ r ≤ n - k := by
  obtain ⟨m, Q, A, hn, hr, ⟨ha, hd, hl, hw, ht⟩, hf⟩ := hm.fixed_free hd hk hg hp
  have hx := Q.rank_add_numLogical
  rw [Fintype.card_fin] at hx
  obtain ⟨p, q, L, z, h, hu, -⟩ := Work.core_peak ha.isGeneratedBy hd hl hw
    (fun i t h => (hf i t h).elim) (by omega)
  have hs : siteLoad (fun j => (A j).toSymp) p ≤ Q.rank :=
    (card_le_univ _).trans_eq (Fintype.card_fin _)
  exact ⟨_, _, _, _, _, h, hu.trans (ht p), hu.trans (hs.trans hr), by omega⟩

end StabCode
