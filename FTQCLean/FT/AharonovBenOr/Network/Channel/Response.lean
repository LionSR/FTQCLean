/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.Cross

/-!
# Linear response of a physical circuit to marked faults

Perfect vertices retain the full channel, including their Kraus sums.
A marked vertex permits any left and right operator on its output.
Coefficients across vertices may be arbitrarily correlated.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
namespace Net

def response (h : J → Bool) : {A B : Ports} → Net G J A B → PullSpace Q A B
  | _, _, .gate j g =>
    if h j then Submodule.span ℂ {T | ∃ L R, T = (G.gate g).adjoint.map.comp (sandwich L R)}
    else Submodule.span ℂ {(G.gate g).adjoint.map}
  | _, _, .thenDo u v => paired cascade (response h u) (response h v)
  | _, _, .both u v => paired weaving (response h u) (response h v)
  | _, _, .wires u i o => (response h u).map (realign i o)

variable {h : J → Bool} {u : Net G J A B} {L : Pull Q A B}

theorem response_hit {j : J} (hj : h j = true) (g : G.Symbol)
    (X Y : Act Q (G.output g) (G.output g)) :
    (G.gate g).adjoint.map.comp (sandwich X Y) ∈ (gate (G := G) j g).response h := by
  rw [response, ite_eq_left hj]
  exact Submodule.subset_span ⟨_, _, rfl⟩

theorem response_seq {v : Net G J B C} {R : Pull Q B C}
    (hl : L ∈ u.response h) (hr : R ∈ v.response h) : L.comp R ∈ (u.thenDo v).response h :=
  paired_mem cascade hl hr

theorem response_both {v : Net G J C D} {R : Pull Q C D}
    (hl : L ∈ u.response h) (hr : R ∈ v.response h) : pullPair L R ∈ (u.both v).response h :=
  paired_mem weaving hl hr

theorem response_wires (i : C ≃ A) (o : D ≃ B) (hl : L ∈ u.response h) :
    realign i o L ∈ (u.wires i o).response h := ⟨_, hl, rfl⟩

theorem response_ideal (h : J → Bool) (u : Net G J A B) :
    u.ideal.adjoint.map ∈ u.response h := by
  induction u with
  | gate j g =>
    change (G.gate g).adjoint.map ∈ _
    by_cases he : h j = true
    · simpa only [sandwich_one, LinearMap.comp_id] using response_hit he g 1 1
    rw [response, ite_eq_right he]
    exact Submodule.subset_span rfl
  | thenDo u v hu hv =>
    have he : (v.ideal.comp u.ideal).adjoint.map = u.ideal.adjoint.map.comp v.ideal.adjoint.map :=
      LinearMap.ext (pull_comp _ _)
    exact he.symm ▸ response_seq hu hv
  | both u v hu hv =>
    rw [← show tensorDevice u.ideal v.ideal = (u.both v).ideal from rfl, ← pullPair_pull]
    exact response_both hu hv
  | wires u i o hu =>
    rw [← show u.ideal.reindex (move Q i) (move Q o) = (u.wires i o).ideal from rfl,
      ← realign_pull]
    exact response_wires i o hu

theorem response_le (h : J → Bool) (u : Net G J A B) : u.response h ≤ cross (u.path h) := by
  induction u with
  | gate j g =>
    rw [response, path]
    split
    · apply Submodule.span_le.mpr
      rintro _ ⟨L, R, rfl⟩
      exact cross_top _ L R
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
