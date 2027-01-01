/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.CheckBudget.DirectSum
import FTQCLean.Stabilizer.CheckCost.Incidence.CheckSphere

/-!
# Partial sphere packing and check support for reliable memories

Set `α = m·sharp(k,t,p)`. At least a `1 - ε/α` fraction of
the weight-`t` errors on the free sites must be distinguishable
when `α > 0` and `ε < 1`. This keeps the exact layer fraction even when
`α > 1`. Consequently the syndrome entropy and weight bounds
apply even to joint decoding of the entire history, without any
assumption on the distribution of Pauli labels.
-/

open Finset IsLocalStochastic IsLocalStochastic.Count Symp QHBCrude QCode.Sphere

namespace StabCode.Memory

variable {ι κ J B : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [DecidableEq B] {S : StabCode ι} {M : κ → Pauli ι} {p ε δ C : ℝ}
  {block : J → B} {t : ℕ}

private theorem layer_of_good (hM : S.IsGeneratedBy M) (q : StageDecoder ι κ)
    (f : Fin S.numLogical ↪ ι)
    (hf : ∀ v ∈ S.hat, (↑v.support : Set ι) ⊆ Set.range f → v = 0)
    (A : Finset ↥((univ : Finset (Fin S.numLogical)).powersetCard t))
    (ha : ∀ z ∈ A, ¬ BadSupport S M q (z.val.image f))
    (hs : (1 - δ) * S.numLogical.choose t ≤ (#A : ℝ)) :
    S.ReadsLayer t δ := by
  classical
  let T := (univ : Finset (Fin S.numLogical)).powersetCard t
  let D (z : T) := univ.filter fun v : Symp (Fin S.numLogical) F2 => v.support = z.val
  have hu : (A.biUnion D).card = A.card * 3 ^ t := by
    have hd : (↑A : Set ↥T).PairwiseDisjoint D := by
      intro u _ v _ h
      apply disjoint_left.mpr
      intro w hw hw'
      exact h (Subtype.ext ((mem_filter.mp hw).2.symm.trans (mem_filter.mp hw').2))
    rw [card_biUnion hd]
    have hc (z : T) : (D z).card = 3 ^ t := by
      unfold D
      rw [card_support_eq, (mem_powersetCard.mp z.property).2]
    simp only [hc, sum_const, smul_eq_mul]
  refine ⟨f, A.biUnion D, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨z, _, hz⟩ := mem_biUnion.mp hv
    rw [Checks.mem_sphere, weight, (mem_filter.mp hz).2, (mem_powersetCard.mp z.property).2]
  · rw [hu, w]
    push_cast
    rw [mul_comm ((3 : ℝ) ^ t) _, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hs (by positivity)
  have hgood (v) (hv : v ∈ A.biUnion D) :
      embedSites f v - q (sympSyndrome M (embedSites f v)) ∈ S.hat := by
    obtain ⟨z, hz, hm⟩ := mem_biUnion.mp hv
    by_contra h
    refine ha z hz ⟨embedSites f v, ?_, h⟩
    rw [support_embedSites, (mem_filter.mp hm).2]
  intro v hv u hu hd
  have hm : embedSites f v - embedSites f u ∈ S.hat := by
    have he := (hM.sympSyndrome_eq_iff _ _).mpr hd
    have h := S.hat.sub_mem (hgood v hv) (hgood u hu)
    rwa [he, sub_sub_sub_cancel_right] at h
  have hz : embedSites f v - embedSites f u = 0 := by
    apply hf _ hm
    rw [sub_eq_add_neg]
    have h := support_add_subset (embedSites f v) (-embedSites f u)
    rw [support_neg, support_embedSites, support_embedSites] at h
    refine (coe_subset.mpr h).trans ?_
    rw [coe_union, coe_image, coe_image]
    exact Set.union_subset (Set.image_subset_range _ _) (Set.image_subset_range _ _)
  simpa using congrArg (comap f) (sub_eq_zero.mp hz)

theorem SingleStage.readsLayer (hr : SingleStage S M p ε)
    (hM : S.IsGeneratedBy M) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ht : t ≤ S.numLogical) (ha : 0 < sharp S.numLogical t p)
    (he : ε ≤ δ * sharp S.numLogical t p) : S.ReadsLayer t δ := by
  classical
  obtain ⟨q, hq⟩ := hr
  obtain ⟨f, hf⟩ := S.exists_free_embedding
  let place (z : Unit × Fin S.numLogical) := f z.2
  have hi : Function.Injective place :=
    fun _ _ h => Prod.ext (Subsingleton.elim _ _) (f.injective h)
  obtain ⟨w, hw, h⟩ := exists_layer_fraction (t := t) hp hp' place hi (by simpa)
  obtain ⟨j, hj⟩ := h (BadSupport S M q)
  have hu : sharp S.numLogical t p ≤ 1 := by
    simpa [sharp, bound] using minimum ht hp hp' 0 (Nat.zero_le _)
  rw [Fintype.card_fin, Fintype.card_unit, Nat.cast_one, one_mul, min_eq_right hu] at hj
  refine layer_of_good hM q f hf (univ.filter fun z => ¬ BadSupport S M q
    (z.val.image fun i => place (j,i))) (fun _ hz => (mem_filter.mp hz).2) ?_
  apply le_of_mul_le_mul_left _ ha
  have h₁ := hj.trans (mul_le_mul_of_nonneg_left ((hq w hw).trans he) (Nat.cast_nonneg _))
  linarith only [h₁]

/-- **Exact layer fraction.** The factor multiplying the layer
probability is the full number of stages, with no saturation. -/
theorem Reliable.readsLayer [Nonempty J] (hr : Reliable S M block p ε)
    (hM : S.IsGeneratedBy M) (hp : 0 ≤ p) (hp' : p ≤ 1) (he : ε < 1)
    (ht : t ≤ S.numLogical) (ha : 0 < sharp S.numLogical t p)
    (hu : ε / Fintype.card J ≤ δ * sharp S.numLogical t p) : S.ReadsLayer t δ :=
  (hr.singleStage he).readsLayer hM hp hp' ht ha hu

/-- **Finite converse at every layer.** The missing syndrome
fraction multiplies the full many-stage layer mass. -/
theorem Reliable.layer_packing [Nonempty J] (hr : Reliable S M block p ε)
    (hM : S.IsGeneratedBy M) (hp : 0 ≤ p) (hp' : p ≤ 1) (he : ε < 1) (he₀ : 0 ≤ ε)
    (ht : t ≤ S.numLogical) :
    Fintype.card J * sharp S.numLogical t p *
      ((w t S.numLogical : ℝ) - 2 ^ S.rank) ≤ ε * w t S.numLogical := by
  let a := sharp S.numLogical t p
  have ha : 0 ≤ a := bound_nonneg hp
  rcases ha.eq_or_lt with h|h
  · change _ * a * _ ≤ _
    rw [← h, mul_zero, zero_mul]
    positivity
  have hh := (hr.readsLayer hM hp hp' he ht h
    (div_mul_cancel₀ (ε / Fintype.card J) h.ne').ge).packing
  have hu := mul_le_mul_of_nonneg_left hh ha
  change a * ((1 - ε / Fintype.card J / a) * _) ≤ _ at hu
  rw [← mul_assoc, mul_sub, mul_one, mul_div_cancel₀ _ h.ne'] at hu
  have hv := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) (Fintype.card J))
  rw [← mul_assoc, mul_sub, mul_div_cancel₀ _ (by positivity)] at hv
  change _ * a * _ ≤ _
  linarith only [hv]

/-- At or below the mean the exceptional fraction is at most
the whole-run risk divided by the number of block-rounds. -/
theorem Reliable.reads_mean [Nonempty J] (hr : Reliable S M block p ε)
    (hM : S.IsGeneratedBy M) (hp : 0 ≤ p) (hp' : p ≤ 1) (he : ε < 1)
    (ht : (t : ℝ) ≤ S.numLogical * p) : S.ReadsLayer t (ε / Fintype.card J) := by
  have ht' : t ≤ S.numLogical := Nat.cast_le (α := ℝ) |>.mp
    (ht.trans (mul_le_of_le_one_right (by positivity) hp'))
  have h₁ : 1 ≤ sharp S.numLogical t p := by
    simpa using pow_le_of_mean ht' hp hp' zero_le_one le_rfl (by simpa)
  have h₂ : sharp S.numLogical t p ≤ 1 := by
    simpa [sharp, bound] using minimum ht' hp hp' 0 (Nat.zero_le _)
  exact hr.readsLayer hM hp hp' he ht' (zero_lt_one.trans_le h₁) (by rw [h₂.antisymm h₁, mul_one])

/-- **Readout cost of a reliable memory.** The same density
obstruction as for bounded-distance correction, with the specified
exceptional fraction. -/
theorem Reliable.sphere_cost [Nonempty J] [Fintype κ] (hr : Reliable S M block p ε)
    (hM : S.IsGeneratedBy M) (hp : 0 ≤ p) (hp' : p ≤ 1) (he : ε < 1)
    (ht₀ : 0 < t) (ht : (t : ℝ) ≤ S.numLogical * p) (hrk : 0 < S.rank)
    (hc : 0 < C) (hw : 0 < width S.numLogical t C) :
    S.rank * width S.numLogical t C * (1 - root S.numLogical t S.rank C (ε / Fintype.card J)) ≤
      4 * ((∑ j, (M j).weight : ℕ) : ℝ) :=
  (hr.reads_mean hM hp hp' he ht).cost hM ht₀
    (Nat.cast_le (α := ℝ) |>.mp (ht.trans (mul_le_of_le_one_right (by positivity) hp')))
    ((div_lt_one (by positivity)).mpr (he.trans_le
      (by exact_mod_cast Fintype.card_pos (α := J)))) hrk hc hw

end StabCode.Memory
