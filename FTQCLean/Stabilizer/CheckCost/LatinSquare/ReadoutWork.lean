/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Incidence.CheckBudget
import FTQCLean.Stabilizer.CheckCost.Layouts.CheckRealization
import FTQCLean.Stabilizer.Bounds.PropagationRules

/-!
# Additivity of a feasible check budget

The total incidence cost of a basis is subadditive in the block
parameters. This is a work-sensitive form of the direct sum and
lengthening rules in Calderbank, Rains, Shor and Sloane, Theorem 6.
The distance parameter is arbitrary.
-/

open Finset Module Symp

namespace StabCode

/-- A basis measuring at most `G` incidences, encoding at least `k`
logical qubits on exactly `n` sites at distance at least `d`. -/
def Work (n k d G : ℕ) : Prop :=
  ∃ (S : StabCode (Fin n)) (M : Fin S.rank → Pauli (Fin n)),
    S.IsBasis M ∧ S.DistGE d ∧ k ≤ S.numLogical ∧ ∑ j, (M j).weight ≤ G

namespace Work

variable {n m k l d G H : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem mono (h : Work n k d G) (hl : l ≤ k) (hh : G ≤ H) : Work n l d H := by
  obtain ⟨S, M, hm, hd, hk, hg⟩ := h
  exact ⟨S, M, hm, hd, hl.trans hk, hg.trans hh⟩

theorem of_rows {S : StabCode (Fin n)} {M : κ → Pauli (Fin n)}
    (hm : S.IsGeneratedBy M) (hd : S.DistGE d) (hk : k ≤ S.numLogical)
    (hg : ∑ j, (M j).weight ≤ G) : Work n k d G := by
  obtain ⟨e, he, hw⟩ := hm.exists_basis_embedding
  exact ⟨S, M ∘ e, he, hd, hk, hw.trans hg⟩

/-- Reindex arbitrary symplectic generating rows without losing
the distance test, including when there are low-weight checks. -/
theorem numbered_basis {S : StabCode ι} {g : κ → Symp ι F2} (hn : Fintype.card ι = n)
    (hs : S.hat = Submodule.span F2 (Set.range g))
    (hd : S.DistGE d) (hk : k ≤ S.numLogical)
    (hg : ∑ j, weight (g j) ≤ G) :
    ∃ (T : StabCode (Fin n)) (M : Fin T.rank → Pauli (Fin n)),
      T.IsBasis M ∧ T.DistGE d ∧ k ≤ T.numLogical ∧ ∑ j, (M j).weight ≤ G ∧
      ∃ (p : ι ≃ Fin n) (a : Fin T.rank ↪ κ),
        ∀ j, (M j).toSymp = Symp.reindex p (g (a j)) := by
  classical
  let e := Fintype.equivFinOfCardEq hn
  let f := (Symp.reindex e : Symp ι F2 ≃ₗ[F2] Symp (Fin n) F2)
  have hm (j : κ) : g j ∈ S.hat := hs.symm ▸ Submodule.subset_span (Set.mem_range_self _)
  have ho (i j : κ) : form (f (g i)) (f (g j)) = 0 :=
    (form_reindex _ _ _).trans (isIsotropic_iff.mp S.isIsotropic_hat _ (hm i) _ (hm j))
  obtain ⟨T, M, hM, ht⟩ := Checks.exists_generated ho
  have he : T.hat = S.hat.map f.toLinearMap := by
    rw [hM.hat_eq, funext ht, hs, Submodule.map_span, ← Set.range_comp]
    rfl
  obtain ⟨a, ha, hw⟩ := hM.exists_basis_embedding
  refine ⟨T, M ∘ a, ha, ?_, ?_, hw.trans ?_, e, a, fun j => ht _⟩
  · rw [distGE_iff_symp, he]
    intro v hv hw
    refine ⟨f.symm v, distGE_iff_symp.mp hd _ (mem_dual.mpr ?_) ?_, f.apply_symm_apply _⟩
    · intro w h
      rw [← form_reindex e]
      change form (f.toLinearMap w) (f (f.symm v)) = 0
      rw [f.apply_symm_apply]
      exact mem_dual.mp hv _ (Submodule.mem_map_of_mem h)
    simpa only [f, reindex_symm, weight_reindex] using hw
  · have ht := T.rank_add_numLogical
    rw [Fintype.card_fin, rank, he,
      ← (Submodule.equivMapOfInjective _ f.injective _).finrank_eq] at ht
    have hh := S.rank_add_numLogical
    rw [rank] at hh
    omega
  simpa only [GenPauli.weight_def, ht, f, weight_reindex] using hg

/-- Forget the individual row correspondence. -/
theorem of_span {S : StabCode ι} {g : κ → Symp ι F2} (hn : Fintype.card ι = n)
    (hs : S.hat = Submodule.span F2 (Set.range g))
    (hd : S.DistGE d) (hk : k ≤ S.numLogical)
    (hg : ∑ j, weight (g j) ≤ G) : Work n k d G := by
  obtain ⟨S, M, hm, hd, hk, hg, _⟩ := numbered_basis hn hs hd hk hg
  exact ⟨S, M, hm, hd, hk, hg⟩

/-- Two presentations on disjoint sites and disjoint rows. -/
def blockRows {ρ τ : Type*} (a : κ → Symp ι F2) (b : τ → Symp ρ F2) :
    κ ⊕ τ → Symp (ι ⊕ ρ) F2 :=
  Sum.elim (fun i => sumElim (a i) 0) (fun j => sumElim 0 (b j))

theorem block_span {ρ τ : Type*} [Fintype ρ] [Fintype τ]
    {S : StabCode ι} {M : κ → Pauli ι} {T : StabCode ρ} {N : τ → Pauli ρ}
    (hm : S.IsGeneratedBy M) (hw : T.IsGeneratedBy N)
    (hg : ∑ j, (M j).weight ≤ G) (hh : ∑ j, (N j).weight ≤ H) :
    let f := blockRows (fun i => (M i).toSymp) (fun j => (N j).toSymp)
    (S.directSum T).hat = Submodule.span F2 (Set.range f) ∧ (∑ j, weight (f j)) ≤ G + H := by
  dsimp only
  constructor
  · rw [hat_directSum, sumHat, hm.hat_eq, hw.hat_eq,
      ← LinearMap.span_inl_union_inr, Submodule.map_span, Set.image_union, ← Set.range_comp,
      ← Set.range_comp, ← Set.range_comp, ← Set.range_comp]
    congr 1
    ext v
    constructor
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨.inl i, rfl⟩
      exact ⟨.inr j, rfl⟩
    rintro ⟨i | j, rfl⟩
    · exact .inl ⟨i, rfl⟩
    exact .inr ⟨j, rfl⟩
  simp only [Fintype.sum_sum_type, blockRows, Sum.elim_inl, Sum.elim_inr, weight_sumElim,
    weight_zero, zero_add, add_zero]
  exact Nat.add_le_add hg hh

/-- A direct sum with the sum of the two work budgets. -/
theorem add (h : Work n k d G) (h' : Work m l d H) : Work (n + m) (k + l) d (G + H) := by
  obtain ⟨S, M, hm, hd, hk, hg⟩ := h
  obtain ⟨T, N, hw, he, hl, hh⟩ := h'
  obtain ⟨hs, hp⟩ := block_span hm.isGeneratedBy hw.isGeneratedBy hg hh
  exact of_span (by simp) hs (by simpa using distGE_directSum hd he)
    (by rw [numLogical_directSum]; omega) hp

/-- One fixed qubit costs just one incidence. -/
theorem fixed (d : ℕ) : Work 1 0 d 1 := by
  refine of_span (S := zeroCode) (g := fun _ : Unit => Symp.mk 0 1) rfl ?_
    (distGE_zeroCode d) (Nat.zero_le _) ?_
  · rw [zeroCode, hat_ofHat, zLine, Set.range_const]
  rw [Fintype.sum_unique]
  exact (card_le_univ _).trans_eq rfl

/-- Arbitrary padding by fixed qubits. -/
theorem extend (h : Work n k d G) (m : ℕ) : Work (n + m) k d (G + m) := by
  induction m with
  | zero => exact h
  | succ m ih => exact ih.add (fixed d)

end Work

end StabCode
