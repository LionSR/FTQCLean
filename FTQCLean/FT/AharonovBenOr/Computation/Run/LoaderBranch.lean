/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Run.LoaderClock

/-!
# The loader pays for wrong symbols, waiting controls, preparation and final waits
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target

variable {W : SetUp Q} {c : Code Q S}

namespace Definition20

variable (h : Definition20 (alphabet W) W S q ℓ)
    (D : Control (alphabet W).clocked) [Nonempty S]

local instance emptyLoaderDomain : IsEmpty start.Carrier := ⟨fun x => Empty.elim x⟩

theorem loader_mixed (hd : D.Acts h.code W.blank) (hq : k ≤ q)
    {s : Finset S} (hk : s.card + n * ℓ ≤ k)
    {M : Act Q S S} (hm : Branch (h.loader D) n M)
    {x : Wire S Q} {a : Q} (hx : ∀ i ∉ s, x i = a) :
    M * loadWord x ∈ blanks h.code a k := by
  obtain ⟨i, j, N, T, rfl, hN, hT, rfl⟩ := hm
  obtain ⟨_, r, _, Y, rfl, hZ, hY, rfl⟩ := hN
  obtain ⟨_, ⟨d, p, B, P, rfl, hB, hP, rfl⟩, rfl⟩ := hZ
  obtain ⟨_, ⟨e, f, E, F, rfl, _, hF, rfl⟩, rfl⟩ := hT
  simp only [Nat.add_mul] at hk
  have h₁ := Nat.le_mul_of_pos_right d h.positive
  have h₂ := Nat.le_mul_of_pos_right f h.positive
  have h₃ := Nat.le_mul_of_pos_right r h.positive
  have hp := h.prepare_branch le_rfl (show p * ℓ ≤ q by omega) hP
  have hb : LimitedSites B d := waits_limited (h.prepare.ticks - 1) hB
  have hf : LimitedSites F f := delayBlock_limited hF
  change Control.targetPair E F * (Y * Control.sourcePair B P) * loadWord x ∈ _
  rw [Control.row_output E F _ _ _ _ default]
  refine Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ ?_
  exact Control.preserve_blank hf (hd.transferred hp hb hx hY
    (show _ ≤ k - f by omega) z) (by omega)

theorem loader_scaled (hd : D.Acts h.code W.blank) (hq : k ≤ q)
    {s : Finset S} (hk : (s.card + n) * ℓ ≤ k)
    {M : Act Q S S} (hm : Branch (h.loader D) n M)
    {x : Wire S Q} {a : Q} (hx : ∀ i ∉ s, x i = a) :
    M * loadWord x ∈ blanks h.code a k := by
  have hn := Nat.le_mul_of_pos_right s.card h.positive
  rw [Nat.add_mul] at hk
  exact h.loader_mixed D hd hq (by omega) hm hx

end Definition20

namespace Definition20

variable (h : Definition20 (alphabet W) W S q 1)
    (D : Control (alphabet W).clocked) [Nonempty S]

theorem loader_branch (hd : D.Acts h.code W.blank) (hq : k ≤ q)
    {s : Finset S} (hk : s.card + n ≤ k)
    {M : Act Q S S} (hm : Branch (h.loader D) n M)
    {x : Wire S Q} {a : Q} (hx : ∀ i ∉ s, x i = a) :
    M * loadWord x ∈ blanks h.code a k := by
  exact h.loader_scaled D hd hq (by simpa using hk) hm hx

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
