/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.GroupLoss
import FTQCLean.Stabilizer.ErasureFidelity

/-!
# Quantum channel for common loss inside each group

Flags record every erased physical site. A group is selected independently at its
specified rate. The output retains all other sites and traces out the selected ones.
With one group per site, the channel is exactly the product erasure channel used in
the library's definition of quantum capacity.
-/

open Finset Matrix Capacity

namespace KrausFamily

variable {A B T : Type} [Fintype T] (K : T → KrausFamily A B)

/-- A random choice among channels with different Kraus index sets. -/
noncomputable def randomChoice (p : T → ℝ) : KrausFamily A B :=
  mixture (fun x : Σ i, (K i).Index => p x.1) (fun x => (K x.1).op x.2)

theorem randomChoice_isTP [DecidableEq A] [Fintype B] (hk : ∀ i, (K i).IsTP)
    {p : T → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    (randomChoice K p).IsTP := by
  refine isTP_mixture_of_sum (fun x : Σ i, (K i).Index => hp x.1) ?_
  rw [Fintype.sum_sigma]
  simp only [← Finset.smul_sum]
  change ∑ i, (p i : ℂ) • (K i).effect = _
  simp_rw [fun i => isTP_iff_effect_eq_one.1 (hk i)]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, hs, Complex.ofReal_one, one_smul]

theorem randomChoice_map [Fintype A] {p : T → ℝ} (hp : ∀ i, 0 ≤ p i) :
    (randomChoice K p).map = ∑ i, (p i : ℂ) • (K i).map := by
  refine LinearMap.ext fun ρ => ?_
  rw [randomChoice, map_mixture (fun x : Σ i, (K i).Index => hp x.1), Fintype.sum_sigma]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_apply, smul_sum]

end KrausFamily

namespace GroupLoss

variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
  (b : ι → β)

/-- Common flagged loss within each group, independent between groups. -/
noncomputable def channel (r : β → ℝ) : KrausFamily (ι → F2) (ι → Option F2) :=
  KrausFamily.randomChoice (fun E => flaggedErasure (sites b E)) (faultWeight r)

theorem channel_isTP {r : β → ℝ} (hr : ∀ j, 0 ≤ r j) (hr' : ∀ j, r j ≤ 1) :
    (channel b r).IsTP := by
  refine KrausFamily.randomChoice_isTP _ ?_ (faultWeight_nonneg hr hr') (sum_faultWeight r)
  intro E
  refine KrausFamily.IsTP.comp ?_ (KrausFamily.isTP_traceOut _)
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single,
    conjTranspose_flagEmbed_mul_self]

/-- The channel is the indicated convex mixture of fixed flagged erasures. -/
theorem channel_map {r : β → ℝ} (hr : ∀ j, 0 ≤ r j) (hr' : ∀ j, r j ≤ 1) :
    (channel b r).map =
      ∑ E, (faultWeight r E : ℂ) • (flaggedErasure (α := F2) (sites b E)).map :=
  KrausFamily.randomChoice_map _ (faultWeight_nonneg hr hr')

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
      entFidelity (D.map ∘ₗ (flaggedErasure (sites b E)).map ∘ₗ
        (KrausFamily.single U.toMatrix).map) := by
  unfold fidelity
  rw [← entFidelity_sum_smul]
  congr 1
  refine LinearMap.ext fun ρ => ?_
  rw [channel_map b hr hr']
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_sum, map_smul]

/-- **Fidelity converse for grouped losses.** The decoder may be any trace-preserving
Kraus family on the flagged register. -/
theorem fidelity_le {r : β → ℝ} (hr : ∀ j, 0 ≤ r j) (hr' : ∀ j, r j ≤ 1)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    fidelity b r U D ≤ ∑ E, faultWeight r E * ((2 : ℝ) ^ S.logicalCount (sites b E))⁻¹ := by
  rw [fidelity_eq b hr hr']
  exact sum_le_sum fun E _ => mul_le_mul_of_nonneg_left
    (S.entFidelity_flaggedErasure_le U (sites b E) hD) (faultWeight_nonneg hr hr' E)

end GroupLoss
