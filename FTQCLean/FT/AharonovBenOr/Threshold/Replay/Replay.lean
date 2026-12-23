/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.SiteLinear

/-!
# Varying the clean transitions of a noisy history

A replay evaluates to the actual physical channel at the installed
choice. Each changed occurrence acts linearly, preserves trace and
stays in the stated replacement space. When requested it also keeps a
sequential cut between two complete channels.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

namespace Net

variable {u v : Net G J A B} {w : Net G J B C} {M : Device Q A B}
    {N : Device Q B C} {d : Hardware G J} {h : J → Bool} {b c : Bool}

structure Replay (u : Net G J A B) (d : Hardware G J) (h : J → Bool) (M : Device Q A B)
    (keep : Bool) where
  run : Hardware G J → Device Q A B
  original : (run d).map = M.map
  linear : SiteLinear u.events (fun e => (run e).map)
  support : ∀ e, u.Supports e h (run e)
  split : keep = true → ∀ e, u.Separate e h (run e)

theorem Replay.accounts (r : u.Replay d h M true) (e : Hardware G J) :
    u.Accounts e h (r.run e) := ⟨r.support e, r.split rfl e⟩

def Replay.back (r : v.Replay d h M b) (hr : Reorders u v) : u.Replay d h M false where
  run := r.run
  original := r.original
  linear := by
    have p {i} : i ∈ u.events ↔ i ∈ v.events := hr.events.mem_iff
    constructor
    · intro i j hh
      exact r.linear.congr fun k hk => hh k (p.mpr hk)
    intro i hi
    exact r.linear.blend (p.mp hi)
  support e := ⟨(r.support e).tp, hr.full e h (r.support e).mem⟩
  split := by simp

def Replay.chain (r : u.Replay d h M b) (s : w.Replay d h N c)
    (hn : (u.thenDo w).events.Nodup) {P : Device Q A C}
    (he : ∀ X, P.map X = N.map (M.map X)) : (u.thenDo w).Replay d h P true where
  run e := (s.run e).comp (r.run e)
  original := by
    apply LinearMap.ext
    intro X
    rw [KrausFamily.map_comp, s.original, r.original, he]
  linear := by
    have eq (e) : ((s.run e).comp (r.run e)).map =
        (s.run e).map.comp (r.run e).map := LinearMap.ext (KrausFamily.map_comp _ _)
    simp only [eq]
    exact r.linear.pair s.linear (List.nodup_append.mp hn).2.2 cascade.flip
  support e := ((r.support e).seq (s.support e)).toSupports
  split _ e := ⟨_, _, r.support e, s.support e, rfl⟩

def replayLayer (x : Wire A Q) (ht : u.ticks = 1) (hn : u.events.Nodup)
    (hm : u.Supports d h M) : u.Replay d h M false where
  run e := Switch.swapIn (u.incoming h) (u.struck h) x M (u.powered e)
  original := by
    apply map_of_pull
    rw [Switch.swapIn_pull]
    exact (u.full_carries h ht x d d hm.mem).2 rfl
  linear := by
    let L := (KrausFamily.embed (Switch.enter (u.incoming h) x)).map
    let R := (Switch.leave (u.struck h) Q).map
    let P : Pull Q B A →ₗ[ℂ] Pull Q B A :=
      (cascade R).comp ((cascade.flip L).comp (weaving M.map))
    have eq (e : Hardware G J) :
        (Switch.swapIn (u.incoming h) (u.struck h) x M (u.powered e)).map =
          P (u.powered e).map := by
      apply LinearMap.ext
      intro X
      change _ = R (pullPair M.map (u.powered e).map (L X))
      rw [Switch.swapIn, KrausFamily.map_comp, KrausFamily.map_comp, forward_product]
    simp only [eq]
    exact (powered_linear hn).post P
  support e := by
    refine ⟨Switch.swapIn_tp _ _ _ hm.tp (u.powered_tp _), ?_⟩
    rw [Switch.swapIn_pull]
    exact (u.full_carries h ht x d e hm.mem).1
  split := by simp

end Net

end

end FTQCLean.AharonovBenOr.LevelReduction
