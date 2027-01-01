/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.HGP.Confinement

/-!
# Single-shot expansion confines syndrome leaders

The single-shot key of Fawzi–Grospellier–Leverrier
(arXiv:1808.03821, Lemma 18) gives a bound on the cost of lifting
syndromes even in the presence of short logical operators. Enlarge
the quotient to the full kernel before applying the decomposition
argument. The distance assumption is then automatic.
-/

open Matrix Finset StabCode CSSCode

/-- Light lifts from the single-shot key alone. -/
theorem SingleShot.Key.syndrome_lift {κ ι Q : Type*} [Fintype κ] [Fintype Q]
    {H : Matrix κ Q F2} {G : ι → Finset Q} {S : Submodule F2 (Q → F2)} {K W : ℕ}
    (h : SingleShot.Key H G S K W) (hs : ∀ z ∈ S, H *ᵥ z = 0)
    (x : Q → F2) (hw : hammingNorm x < W) :
    ∃ y, H *ᵥ y = H *ᵥ x ∧ 4 * hammingNorm y ≤ 5 * K * hammingNorm (H *ᵥ x) := by
  have hk : SingleShot.Key H G (LinearCode.ofCheck H) K W :=
    fun v hv => h v fun z hz => hv z (LinearCode.mem_ofCheck.2 (hs z hz))
  obtain ⟨z, hz, hred, hle⟩ := SingleShot.exists_red (LinearCode.ofCheck H) x
  have he : H *ᵥ (x + z) = H *ᵥ x := by
    rw [mulVec_add, LinearCode.mem_ofCheck.1 hz, add_zero]
  have hu := SingleShot.robust (fun _ hx _ => LinearCode.mem_ofCheck.2 hx) hk hred
    (hle.trans_lt hw)
  rw [he] at hu
  exact ⟨_, he, hu⟩

namespace HGPSSF

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    {H : Matrix κ ι F2} {K W r : ℕ}

/-- **Confinement at the full single-shot width** for either type of
Pauli error, including any number of disconnected components. -/
theorem confine_of_key (h : SingleShot.Key (hgpHX H H) (gen H) (stab H) K W)
    (hK : 0 < K) (hr : r < W) : ConfinesComponents (checks H) r 0 (4 / (5 * K)) := by
  apply confine_of_lift (by positivity)
  intro x hx
  obtain ⟨y, hy, hle⟩ := h.syndrome_lift (fun _ => hgpHX_mulVec_of_mem_stab) x (hx.trans_lt hr)
  refine ⟨y, hy, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm _ (5 * (K : ℝ))]
  exact_mod_cast hle

private theorem width_le_factor (hd : (hgp H H).ZDistGE W)
    {α : Type*} [Fintype α] {C : LinearCode F2 α} (hc : C ≠ ⊥)
    (ht : (hgp H H).zDistance ≤ ClassicalCode.minDist (C : Set (α → F2))) :
    W ≤ Fintype.card α := by
  obtain ⟨x, hx, hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
  exact ((LinearCode.natCast_le_minDist_iff C).1
    ((le_zDistance_iff.2 hd).trans ht) x hx hx').trans (card_le_univ _)

/-- The self-product has a logical operator on a single factor if
its encoded space is nontrivial. -/
theorem sq_le_card_of_zDistGE (hd : (hgp H H).ZDistGE W)
    (hk : 0 < (hgp H H).toStabCode.numLogical) :
    W ^ 2 ≤ Fintype.card (Qb κ ι) := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, sq]
  by_cases hc : LinearCode.ofCheck H = ⊥
  · have ht : LinearCode.ofCheck Hᵀ ≠ ⊥ := by
      intro ht
      simp [numLogical_hgp, hc, ht] at hk
    have h := width_le_factor hd ht (zDistance_hgp_le_rightTranspose H H ht)
    exact (Nat.mul_le_mul h h).trans (Nat.le_add_left _ _)
  · have h := width_le_factor hd hc (zDistance_hgp_le_left H H hc)
    exact (Nat.mul_le_mul h h).trans (Nat.le_add_right _ _)

end HGPSSF
