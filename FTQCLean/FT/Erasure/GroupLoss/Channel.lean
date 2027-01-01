/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.GroupLoss.Independent
import FTQCLean.FT.Erasure.Capacity.PatternChannel

/-!
# Quantum channel for common loss inside each group

Flags record every erased physical site. A group is selected independently at its
specified rate. The output retains all other sites and traces out the selected ones.
With one group per site, the channel is exactly the product erasure channel used in
the library's definition of quantum capacity.
-/

open Finset Matrix Capacity

namespace GroupLoss

variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
  (b : ι → β)

/-- Common flagged loss within each group, independent between groups. -/
noncomputable def channel (r : β → ℝ) : KrausFamily (ι → F2) (ι → Option F2) :=
  PatternLoss.channel (Fintype.preimage b) (faultWeight r)

theorem channel_isTP {r : β → ℝ} (hr : ∀ j, 0 ≤ r j) (hr' : ∀ j, r j ≤ 1) :
    (channel b r).IsTP :=
  PatternLoss.channel_isTP (Fintype.preimage b) (faultWeight_nonneg hr hr') (sum_faultWeight r)

/-- The channel is the indicated convex mixture of fixed flagged erasures. -/
theorem channel_map {r : β → ℝ} (hr : ∀ j, 0 ≤ r j) (hr' : ∀ j, r j ≤ 1) :
    (channel b r).map =
      ∑ E, (faultWeight r E : ℂ) • (flaggedErasure (α := F2) (Fintype.preimage b E)).map :=
  PatternLoss.channel_map (Fintype.preimage b) (faultWeight_nonneg hr hr')

/-- Independent singleton flags recover the usual tensor product of binary erasure
channels on the physical qubits. -/
theorem channel_map_id {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (channel (id : ι → ι) (fun _ => p)).map =
      (KrausFamily.pi fun _ : ι => erasureChannel F2 p).map := by
  rw [channel_map _ (fun _ => hp) (fun _ => hp'), map_pi_erasureChannel hp hp']
  simp only [sites_id, faultWeight_eq_prod, erasureWeight]

variable {k : Type} [Fintype k] [DecidableEq k] {S : StabCode ι}

/-- Entanglement fidelity for a specified code, encoder and quantum decoder. -/
noncomputable def fidelity (r : β → ℝ) (U : Encoder S.codeSpace k)
    (D : KrausFamily (ι → Option F2) k) : ℝ :=
  entFidelity (D.map ∘ₗ (channel b r).map ∘ₗ (KrausFamily.single U.toMatrix).map)

/-- Averaging over the heralded erasure patterns is exact, including when different
patterns of loss groups give the same physical flags. -/
theorem fidelity_eq {r : β → ℝ} (hr : ∀ j, 0 ≤ r j) (hr' : ∀ j, r j ≤ 1)
    (U : Encoder S.codeSpace k) (D : KrausFamily (ι → Option F2) k) :
    fidelity b r U D = ∑ E, faultWeight r E *
      entFidelity (D.map ∘ₗ (flaggedErasure (Fintype.preimage b E)).map ∘ₗ
        (KrausFamily.single U.toMatrix).map) :=
  PatternLoss.fidelity_eq (Fintype.preimage b) (faultWeight_nonneg hr hr') _ _

/-- **Fidelity converse for grouped losses.** The decoder may be any trace-preserving
Kraus family on the flagged register. -/
theorem fidelity_le {r : β → ℝ} (hr : ∀ j, 0 ≤ r j) (hr' : ∀ j, r j ≤ 1)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    fidelity b r U D ≤ ∑ E, faultWeight r E * ((2 : ℝ) ^ S.logicalCount (Fintype.preimage b E))⁻¹ :=
  PatternLoss.fidelity_le (Fintype.preimage b) (faultWeight_nonneg hr hr') U hD

end GroupLoss
