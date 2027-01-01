/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.FreshAncillas.CoolingSchedule

/-!
# The layers of a circuit with a pool of cooled registers (Section 15.4.3)

The circuit of `FTQCLean.FT.Noise.FreshAncillas.CoolingSchedule` in time steps: in every time step
there is a layer of gates on the wires and the registers, and after every layer the noise `K q` acts
on every qubit `q` (`NonUnitalQubit.noisyRun`). At the end the wires are read. "We prepare ancillas
at the beginning of the computation" (Gottesman, Section 15.4.3): there is no preparation and no
measurement during the computation.

## Main definitions

* `NonUnitalQubit.coolLayers`: the layers of the time steps.
* `NonUnitalQubit.wireQ`: the qubits of some of the wires.
* `NonUnitalQubit.poolOut`: the outcome distribution of a readout of the wires.

## Main statements

* `NonUnitalQubit.isLayer_coolLayers`: the gates of a layer have disjoint supports.
* `NonUnitalQubit.map_noisyRun_cooling`: **the circuit in time steps is the product of the channels
  of its locations**.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Sections 10.1.1, 15.4.3.
-/

open Matrix Finset FreshAncilla IndependentNoise NonUnital WaitingAncillas HilbertMB
open BravyiKoenig (IsLayer layerMat)

namespace NonUnitalQubit

variable {W : Type} [Fintype W] [DecidableEq W] {N L : ℕ}

/-- The qubits of the wires of `A`. -/
def wireQ (A : Finset W) : Finset (CoolQ W N L) :=
  A.map ⟨Sum.inl, Sum.inl_injective⟩

omit [Fintype W] [DecidableEq W] in
theorem inl_mem_wireQ {A : Finset W} {w : W} : (Sum.inl w : CoolQ W N L) ∈ wireQ A ↔ w ∈ A :=
  mem_map' (f := ⟨Sum.inl, Sum.inl_injective⟩)

/-- **The outcome distribution** of a readout of the wires in the computational basis, for a
function `rd` of the results. -/
def poolOut {Out : Type} [DecidableEq Out] (rd : (W → ZMod 2) → Out) (ρ : QubitOp (CoolQ W N L))
    (o : Out) : ℝ :=
  ∑ x with rd (fun w => x (Sum.inl w)) = o, (ρ x x).re

variable {m : ℕ} (T : ℕ) (S : Fin m → Finset W) (τ : Fin m → ℕ)
  (lg : Fin m → BravyiKoenig.Gate (CoolQ W N L))
  (u : W → Fin (N + 1) → ℕ → Matrix.unitaryGroup (Bits L) ℂ)

/-- **The layers of the time steps.** -/
noncomputable def coolLayers : List (List (BravyiKoenig.Gate (CoolQ W N L))) :=
  (List.range T).map (layerAt (elGate lg u) (elTime τ) (coolOps T S τ))

variable {T S τ lg u}

/-- The gates of the circuit act on a bounded number of qubits. -/
theorem card_supp_coolLayers (hlg : ∀ j, (lg j).supp = useSites (S j) (τ j)) {k : ℕ} (hk : 1 ≤ k)
    (hS : ∀ j, (S j).card ≤ k) :
    ∀ gs ∈ coolLayers T S τ lg u, ∀ g ∈ gs, g.supp.card ≤ k * (1 + 3 ^ L) := by
  intro gs hgs g hg
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hgs
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hg
  exact card_supp_elGate_le hk hS hlg e

variable (h1 : ∀ j, τ j < T) (h2 : ∀ j j' w, j < j' → w ∈ S j → w ∈ S j' → τ j < τ j')
  (hlg : ∀ j, (lg j).supp = useSites (S j) (τ j))
include h1 h2 hlg

/-- **The gates of a layer have disjoint supports.** -/
theorem isLayer_coolLayers : ∀ gs ∈ coolLayers T S τ lg u, IsLayer gs := by
  intro gs hgs
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hgs
  exact isLayer_layerAt (pairwise_coolOps h1 h2 hlg) t

/-- **The circuit in time steps is the product of the channels of its locations** (Gottesman,
Sections 10.1.1, 15.4.3), if every wire is in exactly one location in every time step, in the order
of the locations. The noise `K q` acts on every qubit `q` in every time step. -/
theorem map_noisyRun_cooling (h3 : ∀ w, ∀ s < T, ∃ j, w ∈ S j ∧ τ j = s)
    (K : CoolQ W N L → KrausFamily (ZMod 2) (ZMod 2)) :
    (noisyRun K ((coolLayers T S τ lg u).map layerMat)).map =
      (List.ofFn fun i : Fin m =>
        ((segFam T S τ lg u K i.rev).map : Module.End ℂ (QubitOp (CoolQ W N L)))).prod := by
  rw [← prod_coolOps, coolLayers, List.map_map]
  exact map_noisyRun_schedule T _ (elTime_lt h1) (pairwise_coolOps h1 h2 hlg)
    fun t ht q => exists_mem_coolOps h3 hlg ht q

end NonUnitalQubit
