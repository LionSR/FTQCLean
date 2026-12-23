/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Implementation.TranslationCost

/-!
# Elapsed time, space and volume through three stages

The source is approximated before recursion. The second translation
acts on the fully compiled circuit, including every physical wait.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w m k r : ℕ} {μ η ε q : ℝ} {P : Book G S m} {c : Coding Q S}
open SignedClock

variable {s₀ t₀ w₀ s₁ t₁ w₁ : ℕ} [DecidableEq J]
    {L : Implementation K G s₀} {U : Implementation G H s₁}

namespace Book

def translate (P : Book G S m) (L : Implementation K G s₀) (U : Implementation G H s₁)
    (r : ℕ) (u : Net K J A B) :=
  U.compile (P.physical r (L.compile u))

theorem translation_cost {u : Net K J A B} (hn : u.events.Nodup) (ht : u.Timed)
    (hl : L.Fits t₀ w₀) (hu : U.Fits t₁ w₁)
    (ho : P.Overhead t w k ε r (L.compile u)) (hk : 0 < k)
    (hm : 1 ≤ m) (hw : 1 ≤ t) (hp : 1 ≤ w) (hε : 0 < ε) :
    (P.translate L U r u).TranslationCost u s₀ t₀ w₀ s₁ t₁ w₁ m t w k ε := by
  obtain ⟨_, _, h₀, ha, hb⟩ := hl.compile u hn ht
  have ht' : (P.physical r (L.compile u)).Timed := (Net.timed_index _ _).mpr ho.timed
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hu.compile _ (P.physical_numbered ho.once).once ht'
  obtain ⟨hx, hy, hz⟩ := P.physical_resources r (L.compile u)
  rw [hx] at h₃
  rw [hy] at h₄
  rw [hz] at h₅
  exact ⟨h₁, h₂, scaled_cost hk hm hε hb hb ho.volume h₅,
    scaled_cost hk hw hε hb h₀.le ho.time h₃.le,
    scaled_cost hk hp hε hb ha ho.space h₄⟩

variable [Fintype O] [DecidableEq O]

theorem translated_accuracy {u : Net K J start B} {read : Wire B Q → O}
    (hl : L.Fits t₀ w₀) (ha : L.Approximates (sourceTolerance u.events.length ε))
    (hu : U.Fits t₁ w₁) (he : U.Approximates μ) (hμ : 0 ≤ μ) (hε : 0 < ε)
    (hc : P.CoherentAccuracy c r (L.compile u) read q (ε / 2)) :
    (P.translate L U r u).Reliable (read ∘ c.outcome r B) (u.expected read)
      (reducedRate q μ s₁) ε := by
  have h : (P.physical r (L.compile u)).Reliable (read ∘ c.outcome r B)
      ((L.compile u).expected read) q (ε / 2) := hc
  exact (hu.transfer he hμ _ _ _ h).transfer (hl.source u hε ha read) (by linarith)

end Book

end

end FTQCLean.AharonovBenOr.LevelReduction
