/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ErrorStructure.Erasure.CheckComponents

/-!
# Confinement of a minimum-weight correction on small components

It is enough to establish linear confinement on one interval
`(m, r]`, with `2 m ≤ r`. Extract whole components in this interval.
The last remainder has size at most `m` and can be charged to a
parent set of size at least `r + 1`. No energy is charged twice.

For confinement with the stabilizer quotient compare Xu et al.,
arXiv:2308.08648, Supplementary Information, Definition of Confinement.
Here we only test minimum-weight representatives modulo all errors
with zero syndrome.
-/

open Finset Symp SimpleGraph FTQC.Greedy

namespace StabCode

variable {ι κ : Type*} [Fintype ι] {S : StabCode ι} {G : κ → Pauli ι}
    {v u : Symp ι F2} {r m : ℕ} {α β : ℝ}

/-- A minimum-weight error among all errors with its syndrome. -/
def IsSyndromeLeader (G : κ → Pauli ι) (v : Symp ι F2) : Prop :=
  ∀ u, sympSyndromeHom G u = sympSyndromeHom G v → weight v ≤ weight u

theorem exists_syndromeLeader (G : κ → Pauli ι) (v : Symp ι F2) :
    ∃ u, IsSyndromeLeader G u ∧ sympSyndromeHom G u = sympSyndromeHom G v := by
  obtain ⟨f, hf⟩ := CosetDecoding.exists_isMinWeightDecoder (sympSyndromeHom G) weight
  refine ⟨_, ?_, (hf v).1⟩
  intro u hu
  rw [← hu.trans (hf v).1]
  exact (hf u).2

theorem IsSyndromeLeader.left (h : IsSyndromeLeader G (v + u))
    (hw : weight (v + u) = weight v + weight u) : IsSyndromeLeader G v := by
  intro x hx
  have hh := h (x + u) (by rw [map_add, map_add, hx])
  rw [hw] at hh
  exact Nat.le_of_add_le_add_right (hh.trans (weight_add_le _ _))

theorem IsSyndromeLeader.restrict (h : IsSyndromeLeader G v)
    (A : Set ι) [DecidablePred (· ∈ A)] :
    IsSyndromeLeader G (Symp.restrict A v) := by
  apply IsSyndromeLeader.left (u := Symp.restrict Aᶜ v)
  · rwa [restrict_add_compl]
  · rw [restrict_add_compl, weight_restrict_add_compl]

theorem IsSyndromeLeader.reducedWeight_eq (h : IsSyndromeLeader G v)
    (hG : S.IsGeneratedBy G) :
    reducedWeight S.hat.toAddSubgroup weight v = weight v := by
  refine le_antisymm (reducedWeight_le_self _ _ _) ?_
  obtain ⟨s, hs, he⟩ := exists_reducedWeight_eq S.hat.toAddSubgroup weight v
  refine (h _ ((hG.sympSyndrome_eq_iff (v + s) v).2 ?_)).trans_eq he
  rw [add_sub_cancel_left]
  exact S.hat_le_dual hs

variable [Fintype κ]

/-- Linear confinement once the weight exceeds `m`. The bound `r`
applies to individual components and not to total weight. -/
def ConfinesComponents (G : κ → Pauli ι) (r m : ℕ) (α : ℝ) : Prop :=
  ∀ v, IsSyndromeLeader G v → (checkInteraction G).ComponentsLE r (support v) →
    m < weight v → α * weight v ≤ hammingNorm (sympSyndromeHom G v)

/-- A property stable under addition on disconnected supports can
be tested on single components. -/
theorem components_induction (hc : (checkInteraction G).ComponentsLE r (support v))
    (P : Symp ι F2 → Prop) (h0 : P 0)
    (hs : ∀ p, (checkInteraction G).IsConnectedFinset (support p) → weight p ≤ r → P p)
    (ha : ∀ p q, weight (p + q) = weight p + weight q →
      hammingNorm (sympSyndromeHom G (p + q)) =
        hammingNorm (sympSyndromeHom G p) + hammingNorm (sympSyndromeHom G q) →
      P p → P q → P (p + q)) : P v := by
  classical
  induction hv : weight v using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    rcases (support v).eq_empty_or_nonempty with he | ⟨i, hi⟩
    · rwa [support_eq_empty.1 he]
    let C := (checkInteraction G).componentOf (support v) i
    have hC : (checkInteraction G).IsConnectedFinset C := isConnectedFinset_componentOf hi
    have hcv : C ⊆ support v := componentOf_subset _ _ _
    have he : support (restrict (C : Set ι) v) = C := by
      rw [support_restrict_finset, inter_eq_left.2 hcv]
    have hw := weight_restrict_add_compl (C : Set ι) v
    have ht : 0 < weight (restrict (C : Set ι) v) := by
      rw [weight, he]
      exact card_pos.2 hC.nonempty
    have hs' := hammingNorm_split (G := G) (p := v) (closedWithin_componentOf _ _ i)
    rw [← restrict_add_compl (C : Set ι) v]
    apply ha
    · rw [restrict_add_compl, hw]
    · rw [restrict_add_compl, hs']
    · apply hs
      · rwa [he]
      · rw [weight, he]
        exact hc C hcv hC
    · refine ih _ (show weight (restrict (C : Set ι)ᶜ v) < n by omega) (hc.mono ?_) rfl
      rw [support_restrict]
      exact filter_subset _ _

/-- For a bound extending down to weight one, only connected leaders
need to be tested. -/
theorem confine_of_connected
    (h : ∀ v, IsSyndromeLeader G v → (checkInteraction G).IsConnectedFinset (support v) →
      weight v ≤ r → α * weight v ≤ hammingNorm (sympSyndromeHom G v)) :
    ConfinesComponents G r 0 α := by
  intro v hv hc _
  refine components_induction hc
    (fun u => IsSyndromeLeader G u → α * weight u ≤ hammingNorm (sympSyndromeHom G u))
    (by simp) (fun u hs hu hl => h u hl hs hu) ?_ hv
  intro x y hw hs hx hy hl
  have h₁ := hx (hl.left hw)
  rw [add_comm] at hl
  have h₂ := hy (hl.left (by rw [add_comm y, hw, add_comm]))
  rw [hw, hs, Nat.cast_add, Nat.cast_add, mul_add]
  exact add_le_add h₁ h₂

theorem IsGeneratedBy.confine_of_linear (hG : S.IsGeneratedBy G)
    (h : IsLinearConfined S.hat.toAddSubgroup (sympSyndromeHom G) hammingNorm weight r α) :
    ConfinesComponents G r 0 α := by
  apply confine_of_connected
  intro v hv _ hw
  have hh := h v ((hv.reducedWeight_eq hG).trans_le hw)
  rwa [hv.reducedWeight_eq hG] at hh

/-- **Confinement from a single interval.** The loss factor accounts
for a last collection of components which may be too light to test.
No assumption on the syndrome of an error of weight `≤ m` is needed. -/
theorem confine_of_interval (hm : 2 * m ≤ r) (hα : 0 ≤ α)
    (h : ∀ v, IsSyndromeLeader G v → m < weight v → weight v ≤ r →
      α * weight v ≤ hammingNorm (sympSyndromeHom G v)) :
    ConfinesComponents G r m (α * (r + 1 - (m : ℝ)) / (r + 1)) := by
  classical
  let β := α * (r + 1 - (m : ℝ)) / (r + 1)
  have hb : β * (r + 1) = α * (r + 1 - (m : ℝ)) := div_mul_cancel₀ _ (by positivity)
  have hba : β ≤ α := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (r : ℝ) + 1)
    rw [hb]
    exact mul_le_mul_of_nonneg_left (by simp) hα
  intro v hv hc hmv
  change β * weight v ≤ _
  induction hn : weight v using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    subst n
    by_cases hl : weight v ≤ r
    · exact (mul_le_mul_of_nonneg_right hba (Nat.cast_nonneg _)).trans (h v hv hmv hl)
    obtain ⟨C, hcv, hcl, hmc, hr⟩ := hc.exists_interval hm hmv
    let x := restrict (C : Set ι) v
    let y := restrict (C : Set ι)ᶜ v
    have hx : weight x = #C := by
      unfold x
      rw [weight, support_restrict_finset, inter_eq_left.2 hcv]
    have hw : weight x + weight y = weight v := weight_restrict_add_compl (C : Set ι) v
    have he := h x (hv.restrict _) (hx ▸ hmc) (hx ▸ hr)
    rw [← hammingNorm_split hcl, Nat.cast_add]
    by_cases hy : m < weight y
    · have hy' : support y ⊆ support v := by
        unfold y
        rw [support_restrict]
        exact filter_subset _ _
      have hz := ih (weight y) (by omega) y (hv.restrict _) (hc.mono hy') hy rfl
      rw [← hw, Nat.cast_add, mul_add]
      exact add_le_add ((mul_le_mul_of_nonneg_right hba (Nat.cast_nonneg _)).trans he) hz
    · refine le_trans ?_ (le_add_of_le_of_nonneg he (Nat.cast_nonneg _))
      have h₁ : (r : ℝ) + 1 ≤ weight v := by exact_mod_cast (show r + 1 ≤ weight v by omega)
      have h₂ : (weight v : ℝ) ≤ weight x + m := by
        exact_mod_cast (show weight v ≤ weight x + m by omega)
      have h₃ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 hba)
      linarith [mul_le_mul_of_nonneg_left h₂ hα]

end StabCode
