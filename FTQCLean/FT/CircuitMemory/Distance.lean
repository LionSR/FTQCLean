/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.Memory
import FTQCLean.FT.CircuitTV.Distance

/-!
# The circuit-level distance of the CSS `Z`-memory

For the circuit-level `Z`-memory of `FT/CircuitMemory/Memory.lean` the readout cuts of
`FT/CircuitTV/Distance.lean` are the final readout parities `Σ_q z_i q · M_q` of `Z`-logical
representatives `z_i = zL + Σ_b λ_i b · hZ b`. The cuts are disjoint when

* the representatives `z_i` have disjoint supports, and
* every *hook* error of an `X`-check ancilla (`hookFlip`) flips at most one of them, for instance
  because every `X`-check meets the support of at most one representative
  (`hookFlip_of_hook`), and
* every `X`-check commutes with every representative (`hX_dotProduct_rep`).

## Main results

* `CSSExtraction.distGE_memDem_hook`, `CSSExtraction.distGE_memDem_hook_of_orth`: the
  circuit-level distance from disjoint cuts such that every suffix hook meets at most one cut
  oddly.
-/

open Matrix TVExtraction

namespace CSSExtraction

variable {V : Type} {S : Sched V} {T : ℕ} [DecidableEq V] [Fintype V]

/-- The flip of the readout parity on `z` by a fault on the `CNOT` in slot `k` of `X`-check
`a`: `u` flags an `X` on the ancilla, which spreads to the data qubits of the later slots (a
*hook*), and `v` an `X` on the data qubit of slot `k`. -/
def hookFlip (S : Sched V) (z : V → F2) (a : Fin S.nX) (k : Fin S.W) (u v : F2) : F2 :=
  u * (∑ k', if k < k' then zAt z (S.sX a k') else 0) + v * zAt z (S.sX a k)

omit [DecidableEq V] [Fintype V] in
theorem exists_zAt_ne_of_hookFlip {z : V → F2} {a : Fin S.nX} {k : Fin S.W} {u v : F2}
    (h : hookFlip S z a k u v ≠ 0) : ∃ k', zAt z (S.sX a k') ≠ 0 := by
  by_contra hne
  push Not at hne
  simp [hookFlip, hne] at h

/-- **The circuit-level distance of the CSS `Z`-memory, with ordered hooks.** Let
`z i = zL + Σ_b λ i b · hZ b` (`i < d`) be `Z`-logical representatives with pairwise disjoint
supports, each commuting with every `X`-check, such that every hook of an `X`-check (the data
qubits of a suffix of its slots, possibly with the data qubit of the first of them removed)
meets at most one of them oddly. Then every undetected logical fault of the circuit-level
`Z`-memory has at least `d` faulty locations. This is the condition met by the rotated surface
code with a hook-aware `CNOT` order (Tomita–Svore `1404.3747`). -/
theorem distGE_memDem_hook {d : ℕ} (zL : V → F2) (z : Fin d → V → F2)
    (lam : Fin d → Fin S.nZ → F2) (hz : ∀ i, z i = zL + ∑ b, lam i b • S.hZ b)
    (hdisj : ∀ q i j, z i q ≠ 0 → z j q ≠ 0 → i = j)
    (hhook : ∀ a k u v i j, hookFlip S (z i) a k u v ≠ 0 → hookFlip S (z j) a k u v ≠ 0 → i = j)
    (hXz : ∀ i a, S.hX a ⬝ᵥ z i = 0) : (memDem S T zL).DistGE d :=
  distGE_memDemT_readout (S := .ofSched S T) ∅ zL z lam hz
    (fun _ c hc => absurd hc (Finset.notMem_empty c)) hdisj (fun _ => hhook) fun i _ => hXz i

omit [DecidableEq V] [Fintype V] in
/-- Representatives no `X`-check meets twice satisfy the ordered hook condition, whatever the
order of the slots. -/
theorem hookFlip_of_hook {d : ℕ} {z : Fin d → V → F2}
    (hhook : ∀ a k k' i j, zAt (z i) (S.sX a k) ≠ 0 → zAt (z j) (S.sX a k') ≠ 0 → i = j)
    (a : Fin S.nX) (k : Fin S.W) (u v : F2) (i j : Fin d) (hi : hookFlip S (z i) a k u v ≠ 0)
    (hj : hookFlip S (z j) a k u v ≠ 0) : i = j := by
  obtain ⟨k₁, h₁⟩ := exists_zAt_ne_of_hookFlip hi
  obtain ⟨k₂, h₂⟩ := exists_zAt_ne_of_hookFlip hj
  exact hhook a k₁ k₂ i j h₁ h₂

/-- A representative `zL + Σ_b λ b · hZ b` commutes with every `X`-check when `zL` does and the
checks are orthogonal. -/
theorem hX_dotProduct_rep (zL : V → F2) (lam : Fin S.nZ → F2)
    (horth : ∀ a b, S.hX a ⬝ᵥ S.hZ b = 0) (hzL : ∀ a, S.hX a ⬝ᵥ zL = 0) (a : Fin S.nX) :
    S.hX a ⬝ᵥ (zL + ∑ b, lam b • S.hZ b) = 0 := by
  simp [dotProduct_add, dotProduct_sum, dotProduct_smul, horth, hzL]

/-- **The circuit-level distance of the CSS `Z`-memory with ordered hooks**, with the commutation
of the representatives derived from the orthogonality of the checks. -/
theorem distGE_memDem_hook_of_orth {d : ℕ} (zL : V → F2) (z : Fin d → V → F2)
    (lam : Fin d → Fin S.nZ → F2) (hz : ∀ i, z i = zL + ∑ b, lam i b • S.hZ b)
    (hdisj : ∀ q i j, z i q ≠ 0 → z j q ≠ 0 → i = j)
    (hhook : ∀ a k u v i j, hookFlip S (z i) a k u v ≠ 0 → hookFlip S (z j) a k u v ≠ 0 → i = j)
    (horth : ∀ a b, S.hX a ⬝ᵥ S.hZ b = 0) (hzL : ∀ a, S.hX a ⬝ᵥ zL = 0) :
    (memDem S T zL).DistGE d :=
  distGE_memDem_hook zL z lam hz hdisj hhook fun i a => by
    rw [hz]; exact hX_dotProduct_rep zL (lam i) horth hzL a

end CSSExtraction
