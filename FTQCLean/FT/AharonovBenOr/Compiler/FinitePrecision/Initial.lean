/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Accuracy

/-!
# Density supplies the fixed initial list

There are no analytic inputs to the initialization once the
gate library is fixed. The precision-dependent choices are made
by the executable search in CompilerSearch.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision

noncomputable section

open scoped Matrix.Norms.L2Operator
open SolovayKitaev

variable {d n j k a b c m : ℕ} {Γ : Type}

local notation "N" => Fin d
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "SU" => Matrix.specialUnitaryGroup (Fin d) ℂ

variable {g : Γ → Matrix.specialUnitaryGroup (Fin d) ℂ} {rev : Γ → Γ}

theorem named_word {l : List SU} (h : IsWord (Set.range g) l) :
    ∃ w : Word Γ, w.map g = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons u l ih =>
    obtain ⟨a, ha⟩ := h u List.mem_cons_self
    obtain ⟨w, hw⟩ := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    exact ⟨a :: w, by rw [List.map_cons, ha, hw]⟩

theorem inverse_of_range (h : IsInvClosed (Set.range g)) : ∃ rev, Inverse g rev := by
  choose rev he using fun a => h (g a) ⟨a, rfl⟩
  exact ⟨rev, he⟩

theorem seed_exists (hr : IsInvClosed (Set.range g))
    (hd : Dense (Subgroup.closure (Set.range g) : Set SU))
    {ε : ℝ} (he : 0 < ε) :
    ∃ l : Table Γ, ∀ U : SU, ∃ w ∈ l, dist (run g w) U ≤ ε := by
  obtain ⟨t, _, hf, hc⟩ :=
    finite_cover_balls_of_compact (isCompact_univ (X := SU)) (half_pos he)
  have h (U : SU) : ∃ w : Word Γ, dist (run g w) U < ε / 2 := by
    obtain ⟨u, hu, hd'⟩ := Metric.mem_closure_iff.mp (hd U) _ (half_pos he)
    obtain ⟨l, hl, rfl⟩ := exists_word_of_mem_closure hr hu
    obtain ⟨w, hw⟩ := named_word hl
    exact ⟨w, by rw [run, hw, dist_comm]; exact hd'⟩
  choose w hw using h
  refine ⟨hf.toFinset.toList.map w, fun U => ?_⟩
  obtain ⟨u, hu, hU⟩ := Set.mem_iUnion₂.mp (hc (Set.mem_univ U))
  refine ⟨w u, List.mem_map.mpr ⟨u, by simp [hu], rfl⟩, ?_⟩
  have h₁ : dist U u < ε / 2 := Metric.mem_ball.mp hU
  exact (dist_triangle _ u _).trans (by rw [dist_comm u U]; linarith [hw u])

theorem ready_of_dense (hr : IsInvClosed (Set.range g))
    (hd : Dense (Subgroup.closure (Set.range g) : Set SU)) :
    ∃ q : Data Γ d, Ready q g := by
  obtain ⟨b, ho⟩ := choose_offset d
  obtain ⟨rev, hv⟩ := inverse_of_range hr
  obtain ⟨l, hl⟩ := seed_exists hr hd (radius_pos (14 * b))
  exact ⟨⟨b, rev, l, keyList d b⟩, ho, hv, charts _ _, hl⟩

end

end FTQCLean.AharonovBenOr.FinitePrecision
