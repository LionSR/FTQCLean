/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.GroupLoss.DegreeProfile
import FTQCLean.FT.Erasure.GroupLoss.ProjectionRank

/-!
# The erasure profile of the commutation code

Use original checks as generators of the commutation code and select a basis
from their images. Each radical dimension reduces the local rank budget by
two. The resulting correction will pay for the kernel of the projection.
-/

open Finset Module Submodule binomialExcess

namespace GroupLoss

variable {ι β κ δ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]
  (b : ι → β) (S : StabCode ι) (g : κ → Symp ι F2)

/-- Keep the commutation bits in the selected loss groups. -/
def selectBits (E : Finset β) : (β × κ → F2) →ₗ[F2] (β × κ → F2) :=
  LinearMap.pi fun x => if x.1 ∈ E then LinearMap.proj x else 0

@[simp] theorem selectBits_apply (E : Finset β) (x : β × κ → F2) (j : β) (k : κ) :
    selectBits E x (j, k) = if j ∈ E then x (j, k) else 0 := by
  by_cases h : j ∈ E <;> simp [selectBits, h]

/-- Each projected row only depends on losses in the original support,
even when some of the original flags have become redundant. -/
def commViews (u : δ → κ) : CheckViews β δ (β × κ → F2) where
  flags i := blocks b (g (u i))
  view E := selectBits E ∘ (fun i => commBits b g (g (u i)))
  empty := by
    funext i ⟨j, k⟩
    simp
  inter := by
    intro i E
    funext ⟨j, k⟩
    by_cases hj : j ∈ blocks b (g (u i))
    · simp [hj]
    have h : commBits b g (g (u i)) (j, k) = 0 := by
      rw [commBits_apply, project_zero b hj, map_zero]
    simp only [Function.comp_apply, selectBits_apply, h, ite_self]

private theorem commViews_rank [Finite β] [Finite κ] (he : span F2 (Set.range g) = S.hat)
    (u : δ → κ) (j : β) :
    (commViews b g u).localRank j + 2 * finrank F2 (radical b S j) ≤
      2 * (Fintype.preimage b {j}).card := by
  let f : (κ → F2) →ₗ[F2] (β × κ → F2) :=
    LinearMap.pi fun x => if x.1 = j then LinearMap.proj x.2 else 0
  let K := (commCode b g S).map (localBits j)
  have h : span F2 (Set.range ((commViews b g u).view {j})) ≤ K.map f := by
    refine span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    have hi : g (u i) ∈ S.hat := by rw [← he]; exact subset_span (Set.mem_range_self _)
    refine ⟨_, ⟨_, ⟨_, hi, rfl⟩, rfl⟩, ?_⟩
    funext ⟨l, k⟩
    by_cases hl : l = j
    · subst l
      simp [f, commViews, localBits]
    simp [f, commViews, hl]
  exact le_trans (Nat.add_le_add_right ((Submodule.finrank_mono h).trans
    (Submodule.finrank_map_le _ _)) _) (localBits_rank b S g he j)

variable [Fintype β] [Fintype κ]

private theorem commViews_mean [Fintype δ] {u : δ → κ}
    (he : span F2 (Set.range fun i => commBits b g (g (u i))) = commCode b g S)
    (hli : LinearIndependent F2 (fun i => commBits b g (g (u i)))) (p : ℝ) :
    (commViews b g u).meanNullity (fun _ => p) =
      LinearCode.meanPart Prod.fst (commCode b g S) (1 - p) := by
  have hk (E : Finset β) : commCode b g S ⊓ LinearMap.ker (selectBits E) =
      LinearCode.flagPart Prod.fst (commCode b g S) Eᶜ := by
    ext x
    rw [LinearCode.mem_flagPart, Submodule.mem_inf, LinearMap.mem_ker, funext_iff]
    simp [Prod.forall]
  have ht := sum_faultWeight_compl (fun _ : β => p)
    (fun E => (finrank F2 (LinearCode.flagPart Prod.fst (commCode b g S) E) : ℝ))
  unfold LinearCode.meanPart
  rw [← ht]
  refine sum_congr rfl fun E _ => ?_
  change _ * ((rowNullity F2 (selectBits E ∘ (fun i => commBits b g (g (u i))))
    univ : ℕ) : ℝ) = _
  rw [rowNullity.comp_eq F2 _ _ hli, he, hk]

/-- **Projected overlap estimate.** The lost dimension in the kernel of
the commutation map supplies two additional trials per missing row. -/
theorem meanPart_comm_ge (he : span F2 (Set.range g) = S.hat)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {w a : ℕ}
    (hw : ∀ k, (blocks b (g k)).card ≤ w)
    (ha : ∀ j, 2 * (Fintype.preimage b {j}).card ≤ a) (t : ℕ) :
    checkFloor p w a t (finrank F2 (commCode b g S)) (Fintype.card β) +
      p * slope t a ((1 - p) ^ (w - 1)) * (2 * finrank F2 (hidden b S g)) ≤
        LinearCode.meanPart Prod.fst (commCode b g S) (1 - p) := by
  have hg : span F2 (Set.range (commBits b g ∘ g)) = commCode b g S := by
    rw [Set.range_comp, ← Submodule.map_span, he]
    rfl
  obtain ⟨v, hv, hs, hli⟩ := exists_fun_fin_finrank_span_eq F2 (Set.range (commBits b g ∘ g))
  choose u hu using hv
  have hu' : (fun i => commBits b g (g (u i))) = v := funext hu
  rw [← hu'] at hs hli
  have h := (commViews b g u).mean_ge_checkFloor hp hp' (fun i => hw (u i))
    (fun j => 2 * finrank F2 (radical b S j)) (fun j => (commViews_rank b S g he u j).trans
      (ha j)) t
  rw [commViews_mean b S g (hs.trans hg) hli, Fintype.card_fin, hg] at h
  refine le_trans ?_ h
  have hz := (slope_mem (z := (1 - p) ^ (w - 1)) (pow_nonneg (sub_nonneg.2 hp') _)
    (pow_le_one₀ (sub_nonneg.2 hp') (sub_le_self _ hp)) t a).1
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hp hz))
  have hv' := Submodule.finrank_mono (hidden_le_radicals b S g he)
  rw [finrank_radicals] at hv'
  rw [← Nat.cast_sum, ← Finset.mul_sum]
  exact_mod_cast Nat.mul_le_mul_left 2 hv'

end GroupLoss
