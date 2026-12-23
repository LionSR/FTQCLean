/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.Response

/-!
# A linear comparison space for simultaneous faulty transitions

A hit may disturb every input and output of a gate. This admits
faults inside the implementation of a rectangular channel, including
a fault before an intended discard. Only clean transitions are
restricted to a multiple of their designated pullback.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

theorem cross_all (M : Pull Q A B) : M ∈ cross (⊤ : Space Q B A) := by
  have he : M = ∑ a, ∑ b, ∑ x, ∑ y,
      M (Matrix.single a b 1) x y • sandwich (Matrix.single a x 1) (Matrix.single b y 1) := by
    apply LinearMap.ext
    intro T
    ext i j
    rw [pull_entries]
    simp only [LinearMap.sum_apply, Matrix.sum_apply]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    have hs (x y : Wire A Q) :
        sandwich (Matrix.single a x 1) (Matrix.single b y 1) T i j =
          if x = i ∧ y = j then T a b else 0 := by
      simp [sandwich_apply, Matrix.mul_apply, Matrix.single_apply, ite_and]
      split_ifs <;> rfl
    simp [LinearMap.smul_apply, Matrix.smul_apply, hs, ite_and, mul_comm]
  rw [he]
  refine Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ =>
    Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ => ?_
  exact Submodule.smul_mem _ _ (cross_mem Submodule.mem_top Submodule.mem_top)

namespace Net

def full (d : Hardware G J) (h : J → Bool) :
    {A B : Ports} → Net G J A B → PullSpace Q A B
  | _, _, .gate j g =>
    if h j then ⊤ else Submodule.span ℂ {(d.replace j g).adjoint.map}
  | _, _, .thenDo u v => paired cascade (full d h u) (full d h v)
  | _, _, .both u v => paired weaving (full d h u) (full d h v)
  | _, _, .wires u i o => (full d h u).map (realign i o)

variable {h : J → Bool} {u : Net G J A B} {L : Pull Q A B} {d : Hardware G J}

theorem full_seq {v : Net G J B C} {R : Pull Q B C}
    (hl : L ∈ u.full d h) (hr : R ∈ v.full d h) : L.comp R ∈ (u.thenDo v).full d h :=
  paired_mem cascade hl hr

theorem full_both {v : Net G J C D} {R : Pull Q C D}
    (hl : L ∈ u.full d h) (hr : R ∈ v.full d h) : pullPair L R ∈ (u.both v).full d h :=
  paired_mem weaving hl hr

theorem full_wires (i : C ≃ A) (o : D ≃ B) (hl : L ∈ u.full d h) :
    realign i o L ∈ (u.wires i o).full d h := ⟨_, hl, rfl⟩

theorem full_le (h : J → Bool) (u : Net G J A B) :
    u.full (G.intact J) h ≤ cross (u.path h) := by
  induction u with
  | gate j g =>
    rw [full, path]
    split
    · exact fun L _ => cross_all L
    apply Submodule.span_le.mpr
    rintro _ rfl
    exact cross_pull _ (fun i => Submodule.subset_span ⟨i, rfl⟩)
  | thenDo u v hu hv => exact paired_le fun _ hl _ hr => cross_comp (hu hl) (hv hr)
  | both u v hu hv => exact paired_le fun _ hl _ hr => cross_both (hu hl) (hv hr)
  | wires u i o hu =>
    rintro _ ⟨L, hl, rfl⟩
    exact cross_wires i o (hu hl)

end Net

end

end FTQCLean.AharonovBenOr.LevelReduction
