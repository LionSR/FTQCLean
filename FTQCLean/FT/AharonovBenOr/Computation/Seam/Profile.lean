/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Seam.Uniform
import FTQCLean.FT.AharonovBenOr.Computation.Seam.Signal

/-!
# One fixed signal and one physical path through an active core and its final recoveries
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

variable {W : Target.SetUp Q} {c : Code Q S}

def Core (c : Code Q S) (ℓ : ℕ) (u : Script G (grid A S) (grid B S)) (Y : Space Q B A) :=
  ∀ {n k}, n ≤ 1 → k ≤ ℓ → (n = 0 ∨ k = 1) →
    ∀ {M}, Branch u n M → blocks M ∈ rectangleSpace c k (n * ℓ) Y

def Profile (c : Code Q S) (ℓ : ℕ) (u : Script G (grid A S) (grid B S))
    (Y : Space Q B A) :=
  ∀ {m : ℕ} (e : (Script.tag u).keys → Fin m) (a : Fin m → Bool),
    let z := Script.name u e
    ∃ (n : ℕ) (w : B → ℕ), n + ∑ i, w i = z.fired a ∧
      (n + ∑ i, w i ≤ 1 → ∀ {k}, k ≤ ℓ → (n = 0 ∨ k = 1) →
        ∀ (d : Hardware G (Fin m)) (j : (z.run a d).Index),
          blocks ((z.run a d).op j) ∈ lanes c k (fun i => w i * ℓ) Y)

open Target

variable (h : Definition20 (alphabet W) W S q ℓ) [Nonempty S] [Nonempty B]

theorem final_profile (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q)
    {u : Script (alphabet W).clocked (grid A S) (grid B S)} {Y : Space Q B A}
    (hu : Core h.code ℓ u Y) :
    Profile h.code ℓ (u.thenDo (parallelRecovery h.reserved B)) Y := by
  intro r e a
  rw [Script.name_seq]
  let g := Script.name u (fun i => e (.inl i))
  obtain ⟨w, hw, he⟩ := fixed_parallel h.reserved B (fun i => e (.inr i)) a
  refine ⟨g.fired a, w, ?_, ?_⟩
  · rw [hw]
    simp only [Net.fired, Net.events, List.filter_append, List.length_append, g]
  intro hn k hk hkn d j
  obtain ⟨H, hh, hH⟩ := he d j.1
  have hc := g.run_branch a d j.2
  rw [show g.forget = u from Script.name_forget _ _] at hc
  change blocks (_ * _) ∈ _
  rw [blocks_mul, hH]
  exact post_bank h hl hq hn hh (hu (by omega) hk hkn hc)

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
