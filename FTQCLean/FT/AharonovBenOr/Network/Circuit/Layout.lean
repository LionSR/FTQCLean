/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Interface

/-!
# Substitution commutes with changes of wire names

Only bijections of the original ports are allowed here. An idle
physical location is still a vertex in the network.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

section Layout

variable {I J K L : Type}

def rebase (e : K ≃ I) (d : L ≃ J) : Matrix I J ℂ →ₗ[ℂ] Matrix K L ℂ where
  toFun T := T.submatrix e d
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def layout (e : K ≃ I) (d : L ≃ J) (U : Submodule ℂ (Matrix I J ℂ)) :
    Submodule ℂ (Matrix K L ℂ) := U.map (rebase e d)

theorem layout_mem (e : K ≃ I) (d : L ≃ J) {U : Submodule ℂ (Matrix I J ℂ)}
    {M : Matrix I J ℂ} (h : M ∈ U) : M.submatrix e d ∈ layout e d U :=
  ⟨M, h, rfl⟩

theorem layout_iff {e : K ≃ I} {d : L ≃ J} {U : Submodule ℂ (Matrix I J ℂ)}
    {M : Matrix K L ℂ} : M ∈ layout e d U ↔ M.submatrix e.symm d.symm ∈ U := by
  constructor
  · rintro ⟨T, ht, rfl⟩
    have hh : ((rebase e d) T).submatrix e.symm d.symm = T := by
      ext x y
      change T (e (e.symm x)) (d (d.symm y)) = _
      simp
    rwa [hh]
  · intro h
    refine ⟨_, h, ?_⟩
    ext x y
    change M (e.symm (e x)) (d.symm (d y)) = _
    simp

end Layout

def route (e : D ≃ B) (d : C ≃ A) (U : Space Q B A) : Space Q D C :=
  layout (move Q e) (move Q d) U

theorem route_mem (e : D ≃ B) (d : C ≃ A) {U : Space Q B A} {M : Act Q B A}
    (hm : M ∈ U) : rename e d M ∈ route e d U :=
  layout_mem _ _ hm

theorem Allows.reverse {M : Type} {P : M → Prop} {L : C → M} {α : A → Bool}
    {d : C ≃ A} (h : Allows P (α ∘ d) L) : Allows P α (L ∘ d.symm) := by
  intro i hi
  exact h _ (by simpa using hi)

theorem reverse_bank (d : C ≃ A) (L : C → Mat Q Q) :
    bank L = rename d d (bank (L ∘ d.symm)) := by
  rw [rename_bank]
  simp

variable {U : Space Q B A} {S : Space X B A} {b : Boundary Q X}

theorem right_route (e : D ≃ B) (d : C ≃ A) {α : A → Bool}
    (h : RightClosed U α) : RightClosed (route e d U) (α ∘ d) := by
  rintro _ ⟨M, hm, rfl⟩ L hl
  change rename e d M * bank L ∈ _
  rw [reverse_bank d L, rename_mul]
  exact route_mem e d (h hm hl.reverse)

theorem left_route (e : D ≃ B) (d : C ≃ A) {β : B → Bool}
    (h : LeftClosed U β) : LeftClosed (route e d U) (β ∘ e) := by
  rintro _ ⟨M, hm, rfl⟩ L hl
  change bank L * rename e d M ∈ _
  rw [reverse_bank e L, rename_mul]
  exact route_mem e d (h hm hl.reverse)

theorem Fits.route_mem (u : Fits b U S) (e : D ≃ B) (d : C ≃ A)
    {M : Act X B A} (hm : M ∈ S) :
    rename e d M ∈ b.through (u.input ∘ d) (u.output ∘ e) (route e d U) := by
  let W := b.through (u.input ∘ d) (u.output ∘ e) (route e d U)
  refine Submodule.span_induction (p := fun T _ => rename e d T ∈ W) ?_ ?_ ?_ ?_ (u.inside hm)
  · rintro _ ⟨L, R, G, hl, hr, hg, rfl⟩
    rw [← rename_mul e d d, ← rename_mul e e d, rename_bank, rename_bank]
    exact b.factor (hl.relabel d) (hr.relabel e) (LevelReduction.route_mem e d hg)
  · exact W.zero_mem
  · intro M N _ _ hm hn
    exact W.add_mem hm hn
  · intro c M _ hm
    exact W.smul_mem c hm

def Fits.reroute (u : Fits b U S) (e : D ≃ B) (d : C ≃ A) :
    Fits b (route e d U) (route e d S) where
  input := u.input ∘ d
  output := u.output ∘ e
  before := right_route e d u.before
  after := left_route e d u.after
  inside := by
    rintro _ ⟨M, hm, rfl⟩
    exact u.route_mem e d hm

end

end FTQCLean.AharonovBenOr.LevelReduction
