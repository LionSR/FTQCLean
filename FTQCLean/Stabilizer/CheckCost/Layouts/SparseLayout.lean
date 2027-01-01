/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Packets.ColumnEmbed
import FTQCLean.Stabilizer.CheckCost.Layouts.CheckRealization
import FTQCLean.ForMathlib.Combinatorics.PermAvoid

/-!
# Sparse commuting layouts with three incidence constraints

The three budgets control data-site degrees, individual check
weights and total incidences. A variable-cost block can be
attached to available rows without changing any old incidence.
-/

open Finset Function

namespace Symp.Checks

variable {ι ρ κ τ : Type*}

section

variable [Fintype κ] [Fintype ι] [DecidableEq ι]

/-- Load on a data site. -/
def siteLoad (g : κ → Symp ι F2) (i : ι) :=
  #(univ.filter fun j => i ∈ support (g j))

theorem sum_siteLoad (g : κ → Symp ι F2) :
    ∑ i, siteLoad g i = ∑ j, weight (g j) := by
  simp only [siteLoad, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← card_filter, filter_mem_eq_inter, univ_inter]
  rfl

theorem siteLoad_place [Fintype τ] (g : κ → Symp ι F2) (f : κ ↪ τ) (i : ι) :
    siteLoad (place g f) i = siteLoad g i := by rw [siteLoad, used_places, card_map]; rfl

omit [DecidableEq ι] in
theorem sum_weight_place [Fintype τ] (g : κ → Symp ι F2) (f : κ ↪ τ) :
    ∑ j, weight (place g f j) = ∑ j, weight (g j) := by
  classical
  rw [← sum_siteLoad, ← sum_siteLoad]
  exact sum_congr rfl fun _ _ => siteLoad_place _ _ _

end

/-- A commuting block with a lower bound on every column weight.
The three columns of a site may have different weights. -/
structure Tile [Fintype κ] [Fintype ι] [DecidableEq ι] (g : κ → Symp ι F2)
    (s d v : ℕ) : Prop where
  separate : Separate g
  orthogonal : ∀ j k, form (g j) (g k) = 0
  layer : ∀ p, s ≤ #(labels g p)
  load : ∀ i, siteLoad g i ≤ d
  total : ∑ j, weight (g j) ≤ v

/-- Existence of a pure layout of length `n` on `r` available rows.
The three upper bounds may have slack. -/
def Layout (n r d w v : ℕ) : Prop :=
  ∃ g : Fin r → Symp (Fin n) F2, Separate g ∧ (∀ j k, form (g j) (g k) = 0) ∧
    (∀ i, siteLoad g i ≤ d) ∧ (∀ j, weight (g j) ≤ w) ∧ ∑ j, weight (g j) ≤ v

variable {n r d v w s q l t m : ℕ}

theorem Layout.of_rows [Fintype ι] [DecidableEq ι] {g : Fin r → Symp ι F2}
    (hn : Fintype.card ι = n) (hs : Separate g) (ho : ∀ j k, form (g j) (g k) = 0)
    (hi : ∀ i, siteLoad g i ≤ d) (hj : ∀ j, weight (g j) ≤ w)
    (hv : ∑ j, weight (g j) ≤ v) : Layout n r d w v := by
  let e := Fintype.equivFinOfCardEq hn
  refine ⟨_, hs.relabel e (Equiv.refl _), fun j k => (form_reindex _ _ _).trans (ho j k),
    fun i => ?_, fun j => (weight_reindex _ _).le.trans (hj j), ?_⟩
  · simpa only [siteLoad, mem_support, reindex_apply_inl, reindex_apply_inr,
      Equiv.refl_apply] using hi (e.symm i)
  simpa only [weight_reindex, Equiv.refl_apply] using hv

theorem Layout.mono {d' w' v' : ℕ} (h : Layout n r d w v)
    (hd : d ≤ d') (hw : w ≤ w') (hv : v ≤ v') : Layout n r d' w' v' := by
  obtain ⟨g, hs, ho, hi, hj, hg⟩ := h
  exact ⟨g, hs, ho, fun i => (hi i).trans hd, fun j => (hj j).trans hw, hg.trans hv⟩

theorem Layout.empty (r d w : ℕ) : Layout 0 r d w 0 :=
  ⟨fun _ => 0, ⟨by simp, injective_of_subsingleton _⟩, by simp, fun i => i.elim0, by simp, by simp⟩

/-- A layout yields genuine measurements with all bounds simultaneous. -/
theorem Layout.realize (h : Layout n r d w v) :
    ∃ (S : StabCode (Fin n)) (M : Fin r → Pauli (Fin n)), S.IsGeneratedBy M ∧
      S.DistGE 3 ∧ ¬ S.IsDegenerateFor 1 ∧ n - r ≤ S.numLogical ∧
      (∀ i, #(univ.filter fun j => i ∈ (M j).support) ≤ d) ∧
      (∀ j, (M j).weight ≤ w) ∧ ∑ j, (M j).weight ≤ v := by
  obtain ⟨g, hs, ho, hi, hj, hg⟩ := h
  obtain ⟨S, M, hM, hD, hN, hW, hI⟩ := hs.numbered ho (Equiv.refl _) (Equiv.refl _)
  have ha := S.rank_add_numLogical
  have hr := hM.rank_le_card
  rw [Fintype.card_fin] at ha hr
  exact ⟨S, M, hM, hD, hN, by omega, fun i => (hI i).le.trans (hi i),
    fun j => (hW j).le.trans (hj j), (sum_congr rfl fun j _ => hW j).le.trans hg⟩

/-- Two configurations with disjoint nonzero syndrome labels may
use the same rows. -/
theorem Separate.join [Fintype κ] {g : κ → Symp ι F2} {h : κ → Symp ρ F2}
    (hg : Separate g) (hh : Separate h) (ha : ∀ p z, labels g p ≠ labels h z) :
    Separate (fun j => sumElim (g j) (h j)) := by
  let f := fun j => sumElim (g j) (h j)
  have h₁ (i : ι) (t : Fin 3) : columns f (.inl i, t) = columns g (i, t) := by
    fin_cases t <;> rfl
  have h₂ (i : ρ) (t : Fin 3) : columns f (.inr i, t) = columns h (i, t) := by
    fin_cases t <;> rfl
  have hn (p z) : columns g p ≠ columns h z := by
    intro he
    apply ha p z
    rw [labels, labels, he]
  change Separate f
  constructor
  · rintro ⟨i | i, t⟩
    · exact (h₁ i t).symm ▸ hg.1 (i, t)
    exact (h₂ i t).symm ▸ hh.1 (i, t)
  rintro ⟨i | i, t⟩ ⟨j | j, u⟩ he
  · rw [h₁, h₁] at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hg.2 he)
    rfl
  · rw [h₁, h₂] at he
    exact (hn _ _ he).elim
  · rw [h₂, h₁] at he
    exact (hn _ _ he.symm).elim
  rw [h₂, h₂] at he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hh.2 he)
  rfl

end Symp.Checks
