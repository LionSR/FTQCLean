/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Incidence.CheckBudget
import FTQCLean.Stabilizer.CheckCost.Priority.FreeReadout
import FTQCLean.Classical.PositiveSpectrum

/-!
# Light bases of pure stabilizers

Any pure binary stabilizer of distance at least three has a basis
whose heaviest row has weight at most `⌊(3n+1)/4⌋`. This bound is
attained by every nonidentity check of a perfect one-error code.
The argument changes only the generating set, so the stabilizer,
dimension, distance and code states are unchanged. Allowing
degeneracy increases the numerator by at most the rank.
-/

open Finset

namespace Symp.Checks

variable {ι κ : Type*} [Fintype κ] {g : κ → Symp ι F2}

/-- Combine check rows with a binary mask. -/
def combine (g : κ → Symp ι F2) : (κ → F2) →ₗ[F2] Symp ι F2 where
  toFun a := ∑ j, a j • g j
  map_add' a b := by simp [add_smul, sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum, mul_smul]

theorem combine_apply (g : κ → Symp ι F2) (a : κ → F2) (i : ι ⊕ ι) :
    combine g a i = a ⬝ᵥ (fun j => g j i) := by
  change (∑ j, a j • g j) i = _
  simp only [Symp, Finset.sum_apply]
  rfl

theorem range_combine (g : κ → Symp ι F2) :
    LinearMap.range (combine g) = Submodule.span F2 (Set.range g) := by
  classical
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨a, rfl⟩
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  rintro _ ⟨j, rfl⟩
  refine ⟨Pi.single j 1, ?_⟩
  funext i
  rw [combine_apply, single_dotProduct, one_mul]

variable [Fintype ι]

private theorem signs (a b : F2) :
    (-1 : ℤ) ^ a.val + (-1 : ℤ) ^ b.val + (-1 : ℤ) ^ (a+b).val =
      3 - 4 * (if a ≠ 0 ∨ b ≠ 0 then 1 else 0) := by
  revert a b
  decide

/-- The signed excess of even over odd parity on the syndrome set
is a linear function of check weight. -/
theorem Separate.spectrum (h : Separate g) (a : κ → F2) :
    F2.spectrum (syndromes g) a =
      3 * (Fintype.card ι : ℤ) + 1 - 4 * Symp.weight (combine g a) := by
  rw [F2.spectrum, syndromes, sum_insert h.zero_notMem, sum_image h.2.injOn, Fintype.sum_prod_type]
  have hf : ∀ i, ∑ b : Fin 3, (-1 : ℤ) ^ (a ⬝ᵥ columns g (i,b)).val =
      3 - 4 * (if combine g a (.inl i) ≠ 0 ∨ combine g a (.inr i) ≠ 0 then 1 else 0) := by
    intro i
    simp only [Fin.sum_univ_three, columns, triple, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, dotProduct_add, combine_apply]
    exact signs _ _
  simp only [hf, dotProduct_zero, ZMod.val_zero, pow_zero, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, ← mul_sum, weight_eq_sum]
  push_cast
  ring

omit [Fintype κ] in
/-- The weight guarantee extends to arbitrary larger registers.
Each omitted site may cost one additional incidence per check. -/
theorem span_light_of_restriction [Finite κ] {α : Type*} [Fintype α] (f : α ↪ ι)
    (h : Separate fun j => comap f (g j)) :
    Submodule.span F2 {v ∈ Submodule.span F2 (Set.range g) |
      4 * Symp.weight v ≤ 3 * Fintype.card ι + (Fintype.card ι - Fintype.card α) + 1} =
      Submodule.span F2 (Set.range g) := by
  let := Fintype.ofFinite κ
  let u (j : κ) := comap f (g j)
  refine le_antisymm (Submodule.span_le.mpr fun _ hx => hx.1) ?_
  have he := congrArg (Submodule.map (combine g))
    (F2.span_nonneg_spectrum (zero_mem_syndromes u))
  rw [Submodule.map_span, Submodule.map_top, range_combine] at he
  refine he.ge.trans (Submodule.span_mono ?_)
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [← range_combine]
    exact LinearMap.mem_range_self _ _
  · change 0 ≤ F2.spectrum (syndromes u) a at ha
    change Separate u at h
    have hc : combine u a = comap f (combine g a) := by
      change ∑ j, a j • comap f (g j) = comap f (∑ j, a j • g j)
      rw [map_sum]
      simp only [map_smul]
    rw [h.spectrum, hc] at ha
    have := weight_add_card_le_comap f (combine g a)
    omega

omit [Fintype κ] in
/-- The span of the short combinations is the entire check space. -/
theorem Separate.span_light [Finite κ] (h : Separate g) :
    Submodule.span F2 {v ∈ Submodule.span F2 (Set.range g) |
      4 * Symp.weight v ≤ 3 * Fintype.card ι + 1} = Submodule.span F2 (Set.range g) := by
  let f := Function.Embedding.refl ι
  have he : (fun j => comap f (g j)) = g := by
    funext j i
    cases i <;> rfl
  simpa only [Nat.sub_self, add_zero] using
    span_light_of_restriction (g := g) f (by rwa [he])

/-- Each nonzero check of a perfect syndrome assignment is exactly balanced. -/
theorem Separate.perfect_weight (h : Separate g)
    (he : 3 * Fintype.card ι + 1 = 2 ^ Fintype.card κ)
    {v : Symp ι F2} (hv : v ∈ Submodule.span F2 (Set.range g)) (hv0 : v ≠ 0) :
    4 * Symp.weight v = 3 * Fintype.card ι + 1 := by
  classical
  rw [← range_combine] at hv
  obtain ⟨a, rfl⟩ := hv
  have ha : a ≠ 0 := by rintro rfl; simp at hv0
  have hfull : syndromes g = univ := eq_univ_of_card _ (by rw [h.card, he]; simp [F2, ZMod.card])
  have hz := h.spectrum a
  rw [hfull, F2.spectrum, sum_congr rfl (fun x _ => by rw [dotProduct_comm a x]),
    F2.sum_neg_one_pow_dotProduct, ite_eq_right ha] at hz
  omega

end Symp.Checks

namespace StabCode

variable {ι : Type*} [Fintype ι] {S : StabCode ι}

private theorem exists_basis_of_short_span {N : ℕ}
    (hs : Submodule.span F2 {v ∈ S.hat | 4 * Symp.weight v ≤ N} = S.hat) :
    ∃ M : Fin S.rank → Pauli ι, S.IsBasis M ∧ ∀ j, 4 * (M j).weight ≤ N := by
  classical
  let A := {P : Pauli ι // P ∈ S ∧ 4 * P.weight ≤ N}
  let f : A → Pauli ι := Subtype.val
  have hg : S.IsGeneratedBy f := by
    refine isGeneratedBy_of_span (fun i => i.property.1) ?_
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨i, rfl⟩
      exact toSymp_mem_hat i.property.1
    refine hs.ge.trans (Submodule.span_mono ?_)
    rintro v ⟨hv, hw⟩
    obtain ⟨P, hm, rfl⟩ := mem_hat.mp hv
    exact ⟨⟨P, hm, hw⟩, rfl⟩
  obtain ⟨e, he, -⟩ := hg.exists_basis_embedding
  exact ⟨_, he, fun j => (e j).property.2⟩

/-- **Simultaneous weight cap.** Every stabilizer correcting one
error without degeneracy admits a basis in which *all* checks
touch at most `⌊(3n+1)/4⌋` sites. No change of code is needed. -/
theorem exists_light_basis (hd : S.DistGE 3) (hp : ¬ S.IsDegenerateFor 1) :
    ∃ M : Fin S.rank → Pauli ι, S.IsBasis M ∧ ∀ j, 4 * (M j).weight ≤ 3 * Fintype.card ι + 1 := by
  classical
  obtain ⟨M, hM⟩ := S.exists_isBasis
  have hs := (hM.isGeneratedBy.separate hd hp).span_light
  rw [← hM.isGeneratedBy.hat_eq] at hs
  exact exists_basis_of_short_span hs

/-- **Universal check cap.** Degeneracy is allowed, at a penalty of
at most one fourth of the rank before rounding down. -/
theorem exists_light_basis_all (hd : S.DistGE 3) :
    ∃ M : Fin S.rank → Pauli ι, S.IsBasis M ∧
      ∀ j, 4 * (M j).weight ≤ 3 * Fintype.card ι + S.rank + 1 := by
  obtain ⟨M, hM⟩ := S.exists_isBasis
  obtain ⟨f, hf⟩ := S.exists_free_embedding
  have hs := Symp.Checks.span_light_of_restriction (g := fun j => (M j).toSymp) f
    (Symp.Checks.separate_iff.mpr (hM.isGeneratedBy.free_restriction hd f hf))
  have hn : Fintype.card ι - S.numLogical = S.rank := by
    have := S.rank_add_numLogical
    omega
  rw [← hM.isGeneratedBy.hat_eq, Fintype.card_fin, hn] at hs
  exact exists_basis_of_short_span hs

/-- **Sharpness for perfect codes.** All nonidentity elements,
including every member of every basis, meet the cap with equality. -/
theorem perfect_check_weight (hd : S.DistGE 3) (hp : ¬ S.IsDegenerateFor 1)
    (he : 3 * Fintype.card ι + 1 = 2 ^ S.rank) {P : Pauli ι} (hP : P ∈ S) (hP1 : P ≠ 1) :
    4 * P.weight = 3 * Fintype.card ι + 1 := by
  obtain ⟨M, hM⟩ := S.exists_isBasis
  have hv := toSymp_mem_hat hP
  rw [hM.isGeneratedBy.hat_eq] at hv
  exact (hM.isGeneratedBy.separate hd hp).perfect_weight (by rwa [Fintype.card_fin]) hv
    (mt (S.eq_one_of_toSymp_eq_zero hP) hP1)

end StabCode
