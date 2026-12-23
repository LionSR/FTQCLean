/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.ExchangeTensor
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.ExchangeWires
import FTQCLean.FT.AharonovBenOr.Network.Channel.Struck

/-!
# Replacing the clean part of a simultaneous layer

A joint channel in the replacement space can be evaluated with any
new choice of its clean transitions. At the original choice it is the
same channel. No Kraus factorization of the damaged part is assumed.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

namespace Net

def incoming (h : J → Bool) : {A B : Ports} → Net G J A B → A → Bool
  | _, _, .gate j _ => fun _ => h j
  | _, _, .thenDo u _ => incoming h u
  | _, _, .both u v => Switch.stripe (incoming h u) (incoming h v)
  | _, _, .wires u i _ => incoming h u ∘ i

def powered (e : Hardware G J) (u : Net G J A B) := u.run (fun _ => true) e

theorem powered_tp (e : Hardware G J) (u : Net G J A B) : (u.powered e).IsTP :=
  u.run_tp _ e

def exchange (u : Net G J A B) (h : J → Bool) (x : Wire A Q) (e : Hardware G J) :
    Pull Q A B →ₗ[ℂ] Pull Q A B :=
  (Switch.splice (u.incoming h) (u.struck h) x).flip (u.powered e).adjoint.map

def carries (u : Net G J A B) (h : J → Bool) (x : Wire A Q)
    (d e : Hardware G J) : PullSpace Q A B where
  carrier := {L | u.exchange h x e L ∈ u.full e h ∧ (d = e → u.exchange h x e L = L)}
  add_mem' := by
    rintro M N ⟨hm, hm'⟩ ⟨hn, hn'⟩
    exact ⟨by rw [map_add]; exact Submodule.add_mem _ hm hn,
      fun he => by rw [map_add, hm' he, hn' he]⟩
  zero_mem' := ⟨by rw [map_zero]; exact Submodule.zero_mem _, fun _ => map_zero _⟩
  smul_mem' := by
    rintro a M ⟨hm, hm'⟩
    exact ⟨by rw [map_smul]; exact Submodule.smul_mem _ _ hm,
      fun he => by rw [map_smul, hm' he]⟩

theorem exchange_both (h : J → Bool) (u : Net G J A B) (v : Net G J C D)
    (x : Wire (side A C) Q) (e : Hardware G J) (L : Pull Q A B) (R : Pull Q C D) :
    (u.both v).exchange h x e (pullPair L R) =
      pullPair (u.exchange h (split A C Q x).1 e L) (v.exchange h (split A C Q x).2 e R) := by
  change Switch.splice (Switch.stripe (u.incoming h) (v.incoming h))
    (Switch.stripe (u.struck h) (v.struck h)) x (pullPair L R)
    (tensorDevice (u.powered e) (v.powered e)).adjoint.map = _
  rw [← pullPair_pull, Switch.splice_both]
  rfl

theorem exchange_wires (h : J → Bool) (u : Net G J A B) (i : C ≃ A) (o : D ≃ B)
    (x : Wire C Q) (e : Hardware G J) (L : Pull Q A B) :
    (u.wires i o).exchange h x e (realign i o L) =
      realign i o (u.exchange h (move Q i x) e L) := by
  change Switch.splice (u.incoming h ∘ i) (u.struck h ∘ o) x (realign i o L)
    ((u.powered e).reindex (move Q i) (move Q o)).adjoint.map = _
  rw [← realign_pull, Switch.splice_wires]
  rfl

theorem full_carries (h : J → Bool) (u : Net G J A B) (ht : u.ticks = 1)
    (x : Wire A Q) (d e : Hardware G J) : u.full d h ≤ u.carries h x d e := by
  induction u with
  | gate j g =>
    have he (L : Pull Q (G.input g) (G.output g)) :
        (gate j g).exchange h x e L =
        Switch.splice (fun _ => h j) (fun _ => h j) x L (e.replace j g).adjoint.map := rfl
    rw [full]
    split
    · rename_i hj
      intro L _
      constructor
      · rw [full, ite_eq_left hj]
        exact Submodule.mem_top
      intro _
      rw [he, hj, Switch.hit x L _ (pull_one _ (e.complete j g))]
    rename_i hj
    apply Submodule.span_le.mpr
    rintro _ rfl
    have hc := he (d.replace j g).adjoint.map
    rw [Bool.eq_false_iff.mpr hj, Switch.clear, pull_one _ (d.complete j g),
      Matrix.one_apply_eq, one_smul] at hc
    constructor
    · rw [hc, full, ite_eq_right hj]
      exact Submodule.subset_span rfl
    rintro rfl
    exact hc
  | thenDo u v _ _ =>
    rw [ticks] at ht
    have := u.ticks_pos
    have := v.ticks_pos
    omega
  | both u v hu hv =>
    rw [ticks] at ht
    have := u.ticks_pos
    have := v.ticks_pos
    refine paired_le fun L hl R hr => ?_
    obtain ⟨hl', el⟩ := hu (by omega) (split _ _ Q x).1 hl
    obtain ⟨hr', er⟩ := hv (by omega) (split _ _ Q x).2 hr
    change pullPair L R ∈ _
    constructor
    · rw [exchange_both]
      exact full_both hl' hr'
    intro p
    rw [exchange_both, el p, er p]
  | wires u i o hu =>
    rintro _ ⟨L, hl, rfl⟩
    obtain ⟨hl', el⟩ := hu ht (move Q i x) hl
    constructor
    · rw [exchange_wires]
      exact full_wires i o hl'
    intro p
    rw [exchange_wires, el p]

end Net

end

end FTQCLean.AharonovBenOr.LevelReduction
