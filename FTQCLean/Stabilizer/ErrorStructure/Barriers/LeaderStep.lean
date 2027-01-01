/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ErrorStructure.Barriers.ClusterConfinement

/-!
# Stability of small components along a walk in syndrome space

After one error of weight `q`, choose *any* new minimum-weight
correction to the starting sector. On each component of the union
of old and new corrections and the error, the new correction is no
heavier than the old one plus the error. A large component would
therefore require a dense old correction there. By confinement this
costs many local syndrome changes.
-/

open Finset SimpleGraph Symp

namespace StabCode

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {G : κ → Pauli ι} {s t : κ → F2} {r m q : ℕ} {α : ℝ}
    {x y e : Symp ι F2} {C : Finset ι}

/-- Distance of two syndromes restricted to the checks meeting `C`. -/
def localDisagreement (G : κ → Pauli ι) (s t : κ → F2) (C : Finset ι) : ℕ :=
  #{j ∈ incidentChecks G C | s j ≠ t j}

theorem localDisagreement_eq {D : Finset ι} (hx : support x ⊆ D)
    (hc : (checkInteraction G).ClosedWithin D C) (hs : s + sympSyndromeHom G x = t) :
    localDisagreement G s t C = hammingNorm (sympSyndromeHom G (Symp.restrict (C : Set ι) x)) := by
  classical
  subst t
  unfold localDisagreement hammingNorm
  apply congrArg card
  ext j
  simp only [mem_filter, mem_univ, true_and, Pi.add_apply, syndrome_restrict hx hc]
  by_cases hj : j ∈ incidentChecks G C <;> simp [hj, eq_comm]

/-- Take the union before any Pauli cancellations. -/
def stepSupport (x e y : Symp ι F2) : Finset ι :=
  support x ∪ support e ∪ support y

omit [Fintype κ] in
private theorem local_weight [Finite κ] (hy : IsSyndromeLeader G y)
    (hs : sympSyndromeHom G y = sympSyndromeHom G (x + e))
    (hc : (checkInteraction G).ClosedWithin (stepSupport x e y) C) :
    weight (Symp.restrict (C : Set ι) y) ≤
      weight (Symp.restrict (C : Set ι) x) + weight (Symp.restrict (C : Set ι) e) := by
  have hx : support (x + e) ⊆ stepSupport x e y :=
    (support_add_subset _ _).trans subset_union_left
  have hy' : support y ⊆ stepSupport x e y := subset_union_right
  have hh : sympSyndromeHom G (Symp.restrict (C : Set ι) (x + e)) =
      sympSyndromeHom G (Symp.restrict (C : Set ι) y) := by
    classical
    let := Fintype.ofFinite κ
    funext j
    rw [syndrome_restrict hx hc, syndrome_restrict hy' hc, hs]
  rw [map_add (Symp.restrict (C : Set ι))] at hh
  exact ((hy.restrict _) _ hh).trans (weight_add_le _ _)

omit [Fintype κ] in
/-- On a component of the whole step, at least half the sites must
be covered by the old correction or the physical error. -/
theorem IsSyndromeLeader.step_card_le [Finite κ] (hy : IsSyndromeLeader G y)
    (hs : sympSyndromeHom G y = sympSyndromeHom G (x + e))
    (hc : (checkInteraction G).ClosedWithin (stepSupport x e y) C)
    (hC : C ⊆ stepSupport x e y) :
    #C ≤ 2 * (weight (Symp.restrict (C : Set ι) x) + weight e) := by
  have hw := local_weight hy hs hc
  have hu : C = support (Symp.restrict (C : Set ι) x) ∪ support (Symp.restrict (C : Set ι) e) ∪
      support (Symp.restrict (C : Set ι) y) := by
    rw [support_restrict_finset, support_restrict_finset, support_restrict_finset,
      ← inter_union_distrib_left, ← inter_union_distrib_left]
    exact (inter_eq_left.2 hC).symm
  have he := weight_restrict_add_compl (C : Set ι) e
  have hh : #C ≤ weight (Symp.restrict (C : Set ι) x) + weight (Symp.restrict (C : Set ι) e) +
      weight (Symp.restrict (C : Set ι) y) := by
    conv_lhs => rw [hu]
    exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  omega

/-- **One-step stability.** The only syndrome comparison is between
the starting sector and the sector *before* the step. -/
theorem ConfinesComponents.step (h : ConfinesComponents G r m α)
    (hα : 0 ≤ α) (hm : 2 * (m + q) ≤ r) (he : weight e ≤ q)
    (hx : IsSyndromeLeader G x) (hxc : (checkInteraction G).ComponentsLE r (support x))
    (hy : IsSyndromeLeader G y) (hs : sympSyndromeHom G y = sympSyndromeHom G (x + e))
    (ht : s + sympSyndromeHom G x = t)
    (hd : ∀ C, (checkInteraction G).IsConnectedFinset C → r < #C →
      2 * (localDisagreement G s t C : ℝ) < α * (#C - 2 * (q : ℝ))) :
    (checkInteraction G).ComponentsLE r (stepSupport x e y) := by
  apply componentsLE_of_componentOf
  intro i hi
  let C := (checkInteraction G).componentOf (stepSupport x e y) i
  have hh : (checkInteraction G).ClosedWithin (stepSupport x e y) C := closedWithin_componentOf _ _
    _
  have hC : C ⊆ stepSupport x e y := componentOf_subset _ _ _
  by_contra! hn
  have hw := hy.step_card_le hs hh hC
  have hmx : m < weight (Symp.restrict (C : Set ι) x) := by
    change r < #C at hn
    omega
  have hc : support (Symp.restrict (C : Set ι) x) ⊆ support x := by
    rw [support_restrict_finset]
    exact inter_subset_right
  have hb := h _ (hx.restrict _) (hxc.mono hc) hmx
  have ha := hd C (isConnectedFinset_componentOf hi) hn
  have hu : support x ⊆ stepSupport x e y := subset_union_left.trans subset_union_left
  rw [localDisagreement_eq hu hh ht] at ha
  have hn' : (#C : ℝ) - 2 * q ≤ 2 * (weight (Symp.restrict (C : Set ι) x) : ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show #C ≤ 2 * weight (Symp.restrict (C : Set ι) x) + 2 * q by omega)
  linarith [mul_le_mul_of_nonneg_left hn' hα]

end StabCode
