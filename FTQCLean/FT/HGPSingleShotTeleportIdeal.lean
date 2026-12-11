/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotTeleportFrame

/-!
# The ideal run of a chain of teleported gates

Gottesman (`arXiv:1310.2984v3`, Sections 4–5) reads the outcome of a fault-tolerant computation
at the level of states: the corrected outcome of the noisy run agrees with the outcome of the
noiseless run, and the noiseless run of a chain of teleported gates realises the logical circuit.
`FTQCLean/FT/HGPSingleShotTeleportFrame.lean` proves the first half at frame level
(`SingleShotBlocks.TeleChain.frameRun_add_defect`). This file supplies the algebra of the
noiseless run that the second half needs.

In the noiseless run every block starts at a point `π0 i` (a representative of its logical
state), the ancilla pair of step `k` contributes the point `(u₁ k, u₂ k)`, whose two halves are
related by the gate's frame correction, `Γ k (u₁ k) + u₂ k ∈ Sv`, and the Bell record of step
`k` is the point of its data block plus `u₁ k` (`TeleChain.idealRec`). The randomness of the
Bell pairs cancels against the Pauli frame: the corrected point of each block equals the frame
run of the initial points with zero records (`TeleChain.frameRun_ideal_mem`), a deterministic
linear image of the initial points. Its readout is then computed blockwise by
`TeleChain.blockRun_comp_of_inv`, which pushes a map through the run under an invariant such as
zero syndrome, on which alone the logical action of a gate is defined.

## Main statements

* `SingleShotBlocks.TeleChain.blockRun_comp_of_inv`: a map through a carried quantity, under an
  invariant.
* `SingleShotBlocks.TeleChain.frameRun_ideal_mem`,
  `SingleShotBlocks.TeleChain.frameRun_ideal_mem_zero`: the noiseless run is the frame run of
  its initial points, modulo `Sv`.
-/

open Finset

namespace SingleShotBlocks.TeleChain

variable {B T Nt : ℕ} (C : TeleChain B T Nt)

private theorem f2_add_self' {V : Type*} [AddCommGroup V] [Module F2 V] (v : V) : v + v = 0 := by
  rw [← two_smul F2 v, show (2 : F2) = 0 from rfl, zero_smul]

/-! ### Maps along a carried quantity -/

section Carried

variable {V W : Type*} [Zero V] [Zero W]

/-- **A map through a carried quantity, under an invariant**: if `φ` vanishes at `0`, and on
values with the invariant `P` it sends each output `out k F` to `out' k` of the image of `F`,
then the image of the run is the run of the images. This computes the readout of the noiseless
run of a chain from the logical action of its gates, which is defined only on points of zero
syndrome. -/
theorem blockRun_comp_of_inv (P : V → Prop) (h0 : P 0) (φ : V → W) (hφ : φ 0 = 0)
    (init : Fin B → V) (hinit : ∀ i, P (init i)) (out : Fin Nt → (Fin B → V) → V)
    (out' : Fin Nt → (Fin B → W) → W) (hout : ∀ k F, (∀ i, P (F i)) → P (out k F))
    (h : ∀ k F, (∀ i, P (F i)) → φ (out k F) = out' k fun i => φ (F i)) :
    ∀ n i, φ (C.blockRun init out n i) = C.blockRun (fun i => φ (init i)) out' n i := by
  intro n
  induction n with
  | zero => intro i; rfl
  | succ n ih =>
    intro i
    by_cases hn : n < Nt
    · rw [blockRun_succ _ _ _ hn, blockRun_succ _ _ _ hn]
      split_ifs
      · rw [h _ _ (C.blockRun_inv P h0 init hinit out hout n)]
        exact congrArg _ (funext ih)
      · exact hφ
      · exact ih i
    · simp only [blockRun, hn, dite_false]
      exact ih i

end Carried

/-! ### The noiseless run -/

section Ideal

variable {V : Type*} [AddCommGroup V] [Module F2 V]

/-- **The points of the noiseless run**: block `i` starts at `π0 i`, and step `k` writes the
second half `u₂ k` of its ancilla pair on its output block. -/
def idealRun (π0 : Fin B → V) (u₂ : Fin Nt → V) : ℕ → Fin B → V :=
  C.blockRun π0 fun k _ => u₂ k

/-- **The Bell record of the noiseless run** at step `k`: the point of the data block plus the
first half `u₁ k` of the ancilla pair (the transversal CNOT adds the data onto the first
ancilla block, and both are measured). -/
def idealRec (π0 : Fin B → V) (u₁ u₂ : Fin Nt → V) (k : Fin Nt) : V :=
  C.idealRun π0 u₂ k (C.gate k).data + u₁ k

/-- **The noiseless run is the frame run of its initial points** (Gottesman `arXiv:1310.2984v3`,
Sections 4–5, state-level reading of teleportation): if each ancilla pair satisfies the gate's
pair relation `Γ k (u₁ k) + u₂ k ∈ Sv`, then the point of every block plus the Pauli frame
computed from the noiseless records equals, modulo `Sv`, the frame run of the initial points
with zero records. The randomness of the Bell pairs cancels; with `F0 = 0` the corrected
noiseless point is `frameRun Γ π0 0`, a linear image of `π0`. -/
theorem frameRun_ideal_mem (Sv : Submodule F2 V) (Γ : Fin Nt → V →ₗ[F2] V)
    (hΓ : ∀ k, ∀ s ∈ Sv, Γ k s ∈ Sv) (π0 F0 : Fin B → V) (u₁ u₂ : Fin Nt → V)
    (hpair : ∀ k, Γ k (u₁ k) + u₂ k ∈ Sv) :
    ∀ n i, C.idealRun π0 u₂ n i + C.frameRun Γ F0 (C.idealRec π0 u₁ u₂) n i +
      C.frameRun Γ (π0 + F0) 0 n i ∈ Sv := by
  intro n
  induction n with
  | zero =>
    intro i
    simp only [idealRun, frameRun, blockRun, Pi.add_apply]
    rw [f2_add_self']
    exact Sv.zero_mem
  | succ n ih =>
    intro i
    by_cases hn : n < Nt
    · simp only [idealRun, idealRec, frameRun] at ih ⊢
      rw [blockRun_succ _ _ _ hn, blockRun_succ _ _ _ hn, blockRun_succ _ _ _ hn]
      split_ifs with h2 h01
      · have hs := Sv.add_mem (hΓ ⟨n, hn⟩ _ (ih (C.gate ⟨n, hn⟩).data)) (hpair ⟨n, hn⟩)
        convert hs using 1
        simp only [map_add, Pi.zero_apply, zero_add]
        abel
      · simp only [add_zero, Sv.zero_mem]
      · exact ih i
    · simp only [idealRun, frameRun, blockRun, hn, dite_false] at ih ⊢
      exact ih i

/-- **The corrected noiseless point** (`frameRun_ideal_mem` with the frame starting at zero): the
point of every block plus the Pauli frame of the noiseless records is, modulo `Sv`, the frame run
of the initial points with zero records. -/
theorem frameRun_ideal_mem_zero (Sv : Submodule F2 V) (Γ : Fin Nt → V →ₗ[F2] V)
    (hΓ : ∀ k, ∀ s ∈ Sv, Γ k s ∈ Sv) (π0 : Fin B → V) (u₁ u₂ : Fin Nt → V)
    (hpair : ∀ k, Γ k (u₁ k) + u₂ k ∈ Sv) (n : ℕ) (i : Fin B) :
    C.idealRun π0 u₂ n i + C.frameRun Γ 0 (C.idealRec π0 u₁ u₂) n i +
      C.frameRun Γ π0 0 n i ∈ Sv := by
  simpa using C.frameRun_ideal_mem Sv Γ hΓ π0 0 u₁ u₂ hpair n i

end Ideal

end SingleShotBlocks.TeleChain
