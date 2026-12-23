/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Response.Masked

/-!
# Local coherent threshold with the code's own quantum reader
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q ρ : ℕ}

open scoped ComplexOrder

open PhysicalClock Release

variable {P : Book G S m} {c : Code Q S} {v : Script H S S} {R : Reader G S m} {D : Companion G}
variable [Nonempty S] [Nonempty Q] [Nonempty B]
    [Fintype J] [DecidableEq J] [DecidableEq O] [Fintype O] {p : ℕ}

open SignedClock

theorem Corrects.coherent (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hb : ρ + 1 ≤ q) (hl : P.LocalRule (cut c ρ) k) (hv : Consistent R c k ρ)
    (hs : P.Schedule w p) (hw : 1 ≤ w) (hp : 1 ≤ p) (hm : 1 ≤ m) (hk : 0 < k)
    (u : Net G J start B) (hu : Completed D (front u)) (hn : u.Numbered) (ht : u.Timed)
    (f : Wire B Q → O) {ε : ℝ} (hε : 0 < ε) :
    let r := SignedClock.depth k (volume u) ε
    Cost P R w p k (min (ε / 2) (1 / 2)) r u ∧
      (physical P R r u).Numbered ∧ (physical P R r u).Timed ∧
      Coherent P R r u f (limit m) ε := by
  intro r
  have ho := Release.cost P R hs hw hp hm hk (min (ε / 2) (1 / 2)) u hn ht
  refine ⟨ho, physical_numbered P R ho.once, (physical_resources P R r u).2.2.2.mpr ho.timed, ?_⟩
  intro η _ hη d hd
  refine ⟨Net.noisy_dist _ _ Matrix.PosSemidef.one ?_ _, ?_⟩
  · rw [region_identity, Complex.one_re]
  refine (hc.coherent_error hr hb hl hv hk u hu ho.once f d (hd.mono hη.le)).trans ?_
  rw [← volume_eq u hn]
  exact (mul_le_mul_of_nonneg_left (rate_at_depth m _ hk hε) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
    (by linarith)

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
