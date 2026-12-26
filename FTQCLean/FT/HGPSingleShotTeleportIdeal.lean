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
values with the invariant `P` it sends each output `out k F` to `out' k` of the image of `F` and
the action `lk e` of a link to the action `lk' e`, and the links preserve `P`, then the image of
the run is the run of the images. This computes the readout of the noiseless run of a chain from
the logical action of its gates, which is defined only on points of zero syndrome. -/
theorem blockRun_comp_of_inv (P : V → Prop) (h0 : P 0) (φ : V → W) (hφ : φ 0 = 0)
    (lk : Fin B × Fin B → (Fin B → V) → Fin B → V) (lk' : Fin B × Fin B → (Fin B → W) → Fin B → W)
    (hlkP : ∀ e F, (∀ i, P (F i)) → ∀ i, P (lk e F i))
    (hlk : ∀ e F, (∀ i, P (F i)) → ∀ i, φ (lk e F i) = lk' e (fun j => φ (F j)) i)
    (init : Fin B → V) (hinit : ∀ i, P (init i)) (out : Fin Nt → (Fin B → V) → V)
    (out' : Fin Nt → (Fin B → W) → W) (hout : ∀ k F, (∀ i, P (F i)) → P (out k F))
    (h : ∀ k F, (∀ i, P (F i)) → φ (out k F) = out' k fun i => φ (F i)) :
    ∀ n i, φ (C.blockRun lk init out n i) = C.blockRun lk' (fun i => φ (init i)) out' n i := by
  intro n
  induction n with
  | zero => intro i; rfl
  | succ n ih =>
    intro i
    by_cases hn : n < Nt
    · have hP := C.blockRun_inv P h0 lk hlkP init hinit out hout n
      have hw : (fun j => φ (if j = (C.gate ⟨n, hn⟩).anc₂ then
            out ⟨n, hn⟩ (C.blockRun lk init out n)
          else if j = (C.gate ⟨n, hn⟩).data ∨ j = (C.gate ⟨n, hn⟩).anc₁ then 0
          else C.blockRun lk init out n j)) = fun j =>
          if j = (C.gate ⟨n, hn⟩).anc₂ then
            out' ⟨n, hn⟩ (C.blockRun lk' (fun i => φ (init i)) out' n)
          else if j = (C.gate ⟨n, hn⟩).data ∨ j = (C.gate ⟨n, hn⟩).anc₁ then 0
          else C.blockRun lk' (fun i => φ (init i)) out' n j := by
        funext j
        split_ifs
        · rw [h _ _ hP]
          exact congrArg _ (funext ih)
        · exact hφ
        · exact ih j
      rw [blockRun_succ _ _ _ _ hn, blockRun_succ _ _ _ _ hn]
      rcases hl : C.link ⟨n, hn⟩ with _ | e
      · rw [C.linkApply_of_none _ hl, C.linkApply_of_none _ hl]
        exact congrFun hw i
      · rw [C.linkApply_of_some _ hl, C.linkApply_of_some _ hl, hlk e _ (fun j => ?_), hw]
        split_ifs
        · exact hout _ _ hP
        · exact h0
        · exact hP j
    · simp only [blockRun, hn, dite_false]
      exact ih i

end Carried

/-! ### The noiseless run -/

section Ideal

variable {V : Type*} [AddCommGroup V] [Module F2 V]

variable (lk : Fin B × Fin B → (Fin B → V) → Fin B → V)

/-- **The points of the noiseless run**: block `i` starts at `π0 i`, step `k` writes the second
half `u₂ k` of its ancilla pair on its output block, and the link of step `k` acts by `lk`. -/
def idealRun (π0 : Fin B → V) (u₂ : Fin Nt → V) : ℕ → Fin B → V :=
  C.blockRun lk π0 fun k _ => u₂ k

/-- **The Bell record of the noiseless run** at step `k`: the point of the data block plus the
first half `u₁ k` of the ancilla pair (the transversal CNOT adds the data onto the first
ancilla block, and both are measured). -/
def idealRec (π0 : Fin B → V) (u₁ u₂ : Fin Nt → V) (k : Fin Nt) : V :=
  C.idealRun lk π0 u₂ k (C.gate k).data + u₁ k

/-- A link acting additively and preserving `Sv` on every block keeps a sum of three carried
quantities in `Sv`. -/
theorem linkApply_add_mem₃ (Sv : Submodule F2 V)
    (hadd : ∀ e F G, lk e (F + G) = lk e F + lk e G)
    (hlk : ∀ e F, (∀ i, F i ∈ Sv) → ∀ i, lk e F i ∈ Sv) (k : Fin Nt) (G₁ G₂ G₃ : Fin B → V)
    (h : ∀ i, G₁ i + G₂ i + G₃ i ∈ Sv) (i : Fin B) :
    C.linkApply lk k G₁ i + C.linkApply lk k G₂ i + C.linkApply lk k G₃ i ∈ Sv := by
  rcases hl : C.link k with _ | e
  · simp only [C.linkApply_of_none _ hl]
    exact h i
  · simp only [C.linkApply_of_some _ hl]
    have := congrFun (show lk e (G₁ + G₂ + G₃) = lk e G₁ + lk e G₂ + lk e G₃ by
      rw [hadd, hadd]) i
    simp only [Pi.add_apply] at this
    rw [← this]
    exact hlk e _ (fun j => h j) i

/-- **The noiseless run is the frame run of its initial points** (Gottesman `arXiv:1310.2984v3`,
Sections 4–5, state-level reading of teleportation): if each ancilla pair satisfies the gate's
pair relation `Γ k (u₁ k) + u₂ k ∈ Sv`, and the links act additively and preserve `Sv` on every
block, then the point of every block plus the Pauli frame computed from the noiseless records
equals, modulo `Sv`, the frame run of the initial points with zero records. The randomness of the
Bell pairs cancels; with `F0 = 0` the corrected noiseless point is `frameRun lk Γ π0 0`, a linear
image of `π0`. -/
theorem frameRun_ideal_mem (Sv : Submodule F2 V) (hadd : ∀ e F G, lk e (F + G) = lk e F + lk e G)
    (hlk : ∀ e F, (∀ i, F i ∈ Sv) → ∀ i, lk e F i ∈ Sv) (Γ : Fin Nt → V →ₗ[F2] V)
    (hΓ : ∀ k, ∀ s ∈ Sv, Γ k s ∈ Sv) (π0 F0 : Fin B → V) (u₁ u₂ : Fin Nt → V)
    (hpair : ∀ k, Γ k (u₁ k) + u₂ k ∈ Sv) :
    ∀ n i, C.idealRun lk π0 u₂ n i + C.frameRun lk Γ F0 (C.idealRec lk π0 u₁ u₂) n i +
      C.frameRun lk Γ (π0 + F0) 0 n i ∈ Sv := by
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
      rw [blockRun_succ _ _ _ _ hn, blockRun_succ _ _ _ _ hn, blockRun_succ _ _ _ _ hn]
      refine C.linkApply_add_mem₃ lk Sv hadd hlk ⟨n, hn⟩ _ _ _ (fun i => ?_) i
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
theorem frameRun_ideal_mem_zero (Sv : Submodule F2 V)
    (hadd : ∀ e F G, lk e (F + G) = lk e F + lk e G)
    (hlk : ∀ e F, (∀ i, F i ∈ Sv) → ∀ i, lk e F i ∈ Sv) (Γ : Fin Nt → V →ₗ[F2] V)
    (hΓ : ∀ k, ∀ s ∈ Sv, Γ k s ∈ Sv) (π0 : Fin B → V) (u₁ u₂ : Fin Nt → V)
    (hpair : ∀ k, Γ k (u₁ k) + u₂ k ∈ Sv) (n : ℕ) (i : Fin B) :
    C.idealRun lk π0 u₂ n i + C.frameRun lk Γ 0 (C.idealRec lk π0 u₁ u₂) n i +
      C.frameRun lk Γ π0 0 n i ∈ Sv := by
  simpa using C.frameRun_ideal_mem lk Sv hadd hlk Γ hΓ π0 0 u₁ u₂ hpair n i

end Ideal

end SingleShotBlocks.TeleChain
