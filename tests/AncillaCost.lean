/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.PairedLatin.Prices

/-!
# A million logical qubits with variable physical space

Three trimmed squares meet the payload at 1,003,118 physical
sites. The exact affine law starts no later than 1,003,699 sites.
-/

open PauliReadout StabCode.Work

namespace AncillaCostTests

/-- Use orders 1001, 33 and 5, with four spare logical dimensions. -/
theorem design : StabCode.Work.Fits 1000000 3118 8302 := by
  have h₁ : StabCode.Work.Fits 999000 3002 8002 :=
    .trim (b := 1001) (by decide) (by decide) (by decide) (by decide)
  have h₂ : StabCode.Work.Fits 992 98 258 :=
    .trim (b := 33) (by decide) (by decide) (by decide) (by decide)
  have h₃ : StabCode.Work.Fits 8 18 42 :=
    .trim (b := 5) (by decide) (by decide) (by decide) (by decide)
  exact (h₁.add h₂).add h₃

theorem price : 7578 ≤ premium 1000000 ∧ premium 1000000 ≤ 8302 := by
  refine ⟨?_, design.premium_le⟩
  by_contra! h
  have he := Nat.pow_le_pow_left (show premium 1000000 + 3 ≤ 7580 by omega) 2
  have hh := premium_parity 1000000
  omega

theorem compact {A : ℕ} (ha : 3118 ≤ A) :
    3010696 ≤ leastGates 1003118 1000000 A ∧ leastGates 1003118 1000000 A ≤ 3011420 := by
  obtain ⟨⟨_, h⟩, hu⟩ := leastGates_spec
    (direct_of_work ha (design.at_length (n := 1003118) le_rfl))
  exact ⟨(Nat.add_le_add_left price.1 _).trans h.payload_bound, hu⟩

theorem extra {m A B : ℕ} (ha : 3699 ≤ A) (hb : 3699 + m ≤ B) :
    leastGates (1003699 + m) 1000000 B = leastGates 1003699 1000000 A + m :=
  extra_compressed m price.2 (by decide +kernel) ha (by omega)

end AncillaCostTests
