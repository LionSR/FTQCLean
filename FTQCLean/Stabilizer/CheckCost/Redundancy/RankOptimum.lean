/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Bounds.PropagationRules

/-!
# Minimum stabilizer rank at fixed length and distance

The optimization includes degenerate binary stabilizers. It is
always attained since one can lengthen the empty stabilizer state.
The two finite propagation rules use the lengthening and subcode
constructions in `PropagationRules`.
-/

namespace StabCode

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {S : StabCode ι} {m n d k : ℕ}

theorem rank_reindex (e : ι ≃ κ) (S : StabCode ι) : (S.reindex e).rank = S.rank :=
  rank_map _ _ _

theorem numLogical_reindex (e : ι ≃ κ) (S : StabCode ι) :
    (S.reindex e).numLogical = S.numLogical := by
  rw [numLogical, numLogical, rank_reindex, Fintype.card_congr e]

theorem mem_hat_reindex {v : Symp ι F2} (e : ι ≃ κ) :
    Symp.reindex e v ∈ (S.reindex e).hat ↔ v ∈ S.hat := by
  constructor
  · rintro ⟨Q, hQ, he⟩
    refine ⟨_, mem_reindex.mp hQ, ?_⟩
    rw [GenPauli.reindex_symm, GenPauli.toSymp_reindex, he, ← Symp.reindex_symm,
      LinearEquiv.symm_apply_apply]
  rintro ⟨P, hP, rfl⟩
  refine ⟨GenPauli.reindex e P, mem_reindex.mpr ?_, GenPauli.toSymp_reindex _ _⟩
  rwa [MulEquiv.symm_apply_apply]

theorem DistGE.reindex (h : S.DistGE d) (e : ι ≃ κ) : (S.reindex e).DistGE d := by
  rw [distGE_iff_symp] at h ⊢
  intro v hv hw
  obtain ⟨u, rfl⟩ := (Symp.reindex (K := F2) e).surjective v
  rw [mem_hat_reindex]
  refine h u (Symp.mem_dual.mpr ?_) (by rwa [Symp.weight_reindex] at hw)
  intro w hw
  have he := Symp.mem_dual.mp hv _ ((mem_hat_reindex e).mpr hw)
  rwa [Symp.form_reindex] at he

/-- Pad an arbitrary stabilizer with independent, fixed qubits
while preserving the logical payload and distance guarantee. -/
theorem DistGE.pad {S : StabCode (Fin m)} (h : S.DistGE d) (hn : m ≤ n) :
    ∃ T : StabCode (Fin n), T.numLogical = S.numLogical ∧ T.DistGE d := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨S, rfl, h⟩
  | succ n _ ih =>
    obtain ⟨T, ht, hd⟩ := ih
    obtain ⟨U, hu, he⟩ := T.exists_lengthen hd
    let e : Fin n ⊕ Unit ≃ Fin (n + 1) := Fintype.equivOfCardEq (by simp)
    exact ⟨U.reindex e, (numLogical_reindex e U).trans (hu.trans ht), he.reindex e⟩

/-- Every smaller payload is attainable on the same number of sites. -/
theorem DistGE.reduce (h : S.DistGE d) (hk : k ≤ S.numLogical) :
    ∃ T : StabCode ι, T.numLogical = k ∧ T.DistGE d := by
  generalize hm : S.numLogical = m at hk
  induction m, hk using Nat.le_induction generalizing S with
  | base => exact ⟨S, hm, h⟩
  | succ m _ ih =>
    obtain ⟨T, ht, hd⟩ := S.exists_subcode (by omega) h
    exact ih hd (by omega)

/-- Least number of independent binary checks at a prescribed
length and distance. A zero payload is allowed. -/
noncomputable def leastRank (n d : ℕ) :=
  sInf {r | ∃ S : StabCode (Fin n), S.rank = r ∧ S.DistGE d}

theorem leastRank_attained (n d : ℕ) :
    ∃ S : StabCode (Fin n), S.rank = leastRank n d ∧ S.DistGE d := by
  have h : (⊥ : StabCode (Fin 0)).DistGE d := by
    rw [← le_distance_iff, distance_eq_top_iff.mpr (by simp [numLogical])]
    exact le_top
  obtain ⟨T, _, ht⟩ := h.pad (Nat.zero_le n)
  exact Nat.sInf_mem (s := {r | ∃ S : StabCode (Fin n), S.rank = r ∧ S.DistGE d})
    ⟨T.rank, T, rfl, ht⟩

theorem leastRank_le {S : StabCode (Fin n)} (h : S.DistGE d) :
    leastRank n d ≤ S.rank :=
  Nat.sInf_le (s := {r | ∃ S : StabCode (Fin n), S.rank = r ∧ S.DistGE d}) ⟨S, rfl, h⟩

theorem leastRank_pad (hm : m ≤ n) : leastRank n d ≤ leastRank m d + (n - m) := by
  obtain ⟨S, hs, hd⟩ := leastRank_attained m d
  obtain ⟨T, ht, he⟩ := hd.pad hm
  have hS := S.rank_add_numLogical
  have hT := T.rank_add_numLogical
  rw [Fintype.card_fin] at hS hT
  exact (leastRank_le he).trans (by omega)

/-- The exact relation to maximum logical capacity. -/
theorem leastRank_iff : leastRank n d + k ≤ n ↔
    ∃ S : StabCode (Fin n), S.numLogical = k ∧ S.DistGE d := by
  constructor
  · intro hk
    obtain ⟨S, hs, hd⟩ := leastRank_attained n d
    have h := S.rank_add_numLogical
    rw [Fintype.card_fin] at h
    exact hd.reduce (by omega)
  rintro ⟨S, hs, hd⟩
  have h := S.rank_add_numLogical
  rw [Fintype.card_fin] at h
  have := leastRank_le hd
  omega

end StabCode
