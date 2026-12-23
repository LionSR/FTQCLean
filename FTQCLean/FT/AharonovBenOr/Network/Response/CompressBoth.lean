/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.Cross

/-!
# Compression of both operator histories

The physical labels are shared by the two sides of a superoperator
term. Each side can have its own Kraus indices and amplitudes.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
variable {U : Space Q B A} {V : Space Q D C} {T : Pull Q A B}

theorem cross_enclose (L : Device Q C A) (R : Device Q B D)
    (h : ∀ M ∈ U, ∀ i j, R.op i * M * L.op j ∈ V) (ht : T ∈ cross U) :
    L.adjoint.map.comp (T.comp R.adjoint.map) ∈ cross V := by
  change cascade.flip (T.comp R.adjoint.map) L.adjoint.map ∈ _
  rw [pull_sum L, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  change (cascade (sandwich (L.op j) (L.op j))) (cascade T R.adjoint.map) ∈ _
  rw [pull_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  let F := (cascade (sandwich (L.op j) (L.op j))).comp
    (cascade.flip (sandwich (R.op i) (R.op i)))
  have he : cross U ≤ (cross V).comap F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨M, hm, N, hn, rfl⟩
    change (sandwich (L.op j) (L.op j)).comp
      ((sandwich M N).comp (sandwich (R.op i) (R.op i))) ∈ cross V
    rw [sandwich_comp, sandwich_comp]
    exact cross_mem (h M hm i j) (h N hn i j)
  exact he ht

theorem cross_line (h : Thin U) :
    ∃ L : Pull Q A B, cross U ≤ Submodule.span ℂ {L} := by
  obtain ⟨M, hm⟩ := h
  refine ⟨sandwich M M, Submodule.span_le.mpr ?_⟩
  rintro _ ⟨L, hl, R, hr, rfl⟩
  obtain ⟨a, rfl⟩ := hm L hl
  obtain ⟨b, rfl⟩ := hm R hr
  refine Submodule.mem_span_singleton.mpr ⟨star a * b, ?_⟩
  apply LinearMap.ext
  intro X
  rw [LinearMap.smul_apply, sandwich_apply, sandwich_apply, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem cross_pure (K : Device Q A B) (hp : K.IsTP) (hq : Q)
    (hk : ∀ i, K.op i ∈ U) (h : Thin U) (ht : T ∈ cross U) :
    ∃ z : ℂ, T = z • K.adjoint.map := by
  obtain ⟨L, hL⟩ := cross_line h
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hL (cross_pull K hk))
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (hL ht)
  have hne : a ≠ 0 := by
    intro e
    rw [e, zero_smul] at ha
    have he := pull_one K hp
    rw [← ha, LinearMap.zero_apply] at he
    let x : Wire A Q := fun _ => hq
    have hh := congrArg (fun N : Act Q A A => N x x) he
    exact (zero_ne_one : (0 : ℂ) ≠ 1) (by
      simpa only [Matrix.zero_apply, Matrix.one_apply_eq] using hh)
  exact ⟨b / a, by rw [← ha, smul_smul, div_mul_cancel₀ _ hne, hb]⟩

end

end FTQCLean.AharonovBenOr.LevelReduction
