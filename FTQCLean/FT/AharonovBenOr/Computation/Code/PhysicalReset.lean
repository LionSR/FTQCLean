/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.NoisyReset
import FTQCLean.FT.AharonovBenOr.Computation.Code.Operated

/-!
# Physical reset on a single occurrence ledger

The two inclusions for the clocked path handle arbitrary joint Kraus
operators, even when a faulty row touches several locations.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable {c : Code Q S} {u : Script G S S}

def bridge (c : Code Q S) (k n : ℕ) : Space Q S S :=
  Submodule.span ℂ {M | ∃ (L : Act Q one S) (T : Act Q S one),
    Reads c k L ∧ T ∈ sector c n ∧ M = T * L}

theorem bridge_apply {M : Act Q S S} (hm : M ∈ bridge c k n)
    {T : Act Q S one} (ht : T ∈ sector c k) : M * T ∈ sector c n := by
  refine Submodule.span_induction (p := fun R _ => R * T ∈ sector c n) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨L, U, hl, hu, rfl⟩
    obtain ⟨a, ha⟩ := hl T ht
    rw [Matrix.mul_assoc, ha, Matrix.mul_smul, Matrix.mul_one]
    exact (sector c n).smul_mem _ hu
  · simp
  · intro v w _ _ hv hw
    rw [Matrix.add_mul]
    exact (sector c n).add_mem hv hw
  intro a v _ hv
  rw [Matrix.smul_mul]
  exact (sector c n).smul_mem a hv

variable {W : Target.SetUp Q}

namespace Definition20

variable (h : Definition20 G W S q 1)

def recoveryRows (r : ℕ) := schedule (passes h.recovery r) (passes_timed h.repairTime r)

theorem physical_reset (r : ℕ) :
    let z := h.recoveryRows r
    ∀ (F : Finset z.net.Live), F.card ≤ r → k + F.card ≤ q →
    ∀ (d : z.Fault F) (i : (z.operate (z.flags F) d).Index),
      (z.operate (z.flags F) d).op i ∈ bridge h.code k F.card := by
  let _ : Nonempty Q := ⟨W.blank⟩
  intro z F hn hk d i
  have hh : histories (passes h.recovery r) F.card ≤ bridge h.code k F.card :=
    Submodule.span_le.mpr (fun _ hm => Submodule.subset_span (h.noisy_reset hn hk hm))
  exact hh (operated_branch _ (passes_timed h.repairTime r) F d i)

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
