/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFGeneral.KitUniversal
import FTQCLean.FT.MFGeneral.FanIn
/-!
# Adaptive computation without measurement, for every kit (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291): measurements in the middle of a computation, the
classical processing of their outcomes and the gates chosen by it are replaced by circuits
without measurement, and there is still a threshold.

The protocol is any kit of measurement-free gadgets, the final measurements are locations of the
circuit, and the threshold rate depends on the kit only: the choices, functions of any number of
outcomes, are computed by gates on at most three bits. If a choice that reads `d` outcomes is
computed by one gate on `d + 1` bits, the threshold rate depends on `d`; this version is stated for
an ideal final readout.

## Main statements

* `MFKit.threshold_adaptive`: the threshold theorem for ideal adaptive circuits.
* `MFKit.threshold_adaptive_read`: the same with an ideal final readout and choices computed by one
  gate, for codes whose readout can be decoded.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291), Section 15.1.1, Theorems 10.4, 15.1.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire MFGad MFGen MagicRealize CRec MemTower.FProg

universe u

variable {K : Type} [Fintype K] [DecidableEq K] {κ A : K → Type} [∀ k, Fintype (κ k)]
  [∀ k, DecidableEq (κ k)] [∀ k, Nonempty (κ k)] [∀ k, Fintype (A k)]
  [∀ k, DecidableEq (A k)]

-- The decidable equality of the wires is a nested sum over the qubits and the record slots; its
-- instance is larger than the default bound on the size of instances.
set_option synthInstance.maxSize 1024 in
/-- **The threshold theorem for universal computation without measurement, for a general protocol
and ideal adaptive circuits** (Gottesman, Section 15.3.1, pp. 286–291, with Section 15.1.1 and
Theorem 15.1). Let `T` be a kit of measurement-free gadgets tolerating `t ≥ 1` faults, for any
code of the qubits. For gates `V k a` chosen among finitely many kinds and parameters there is a
constant `Kc` such that for every rate `p ≤ T.threshold 3`, every ideal adaptive circuit `c`
(measurements at any time, the parameter of every gate any function of the earlier outcomes) and
every `ε > 0`, there are words `w` of the controlled unitaries, of total size at most
`Kc s log (2 + 2 s / ε) ^ 4` for the number `s` of locations of `c`, and a number `k` of rounds
of distillation such that for all sufficiently high levels `l` of the tower of the kit the final
circuit (the compiled adaptive word with its measurements, the final ones included, replaced by
copies onto bits and its choices computed by reversible gates on at most three bits, compiled to
magic state injections, distilled `k` times, concatenated `l` times), under every adversarial
noise of rate at most `p` at every location, gives the final outcomes and the records of `c`
within `ε`. Nothing is measured before the bits are read at the end. -/
theorem MFKit.threshold_adaptive {t : ℕ} (T : MFKit t) (ht : 1 ≤ t)
    (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {p : ℝ}, 0 ≤ p → p ≤ T.threshold 3 →
      ∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
        (c : ACircuit κ A ι R) (I : Type u) [Fintype I] {ε : ℝ}, 0 < ε →
        ∃ (w : ∀ k, List (RGate (κ k ⊕ A k))) (k l₀ : ℕ),
          (awsize (cword c w).get (csched c w) : ℝ) ≤ polyBound Kc 4 c.size (ε / 2) ∧
          ∀ l, l₀ ≤ l →
            ∀ ν : AdvNoise (T.tower (distN (awMFF (cword c w) cRd).comp k) l).Ws.noisy I,
              (∀ x, ν.rate x ≤ p) → statDist ν.out (aLaw V c) ≤ ε := by
  obtain ⟨Kc, hK0, hK⟩ := exists_cword V
  refine ⟨Kc, hK0, fun {p} hp0 hp ι R _ _ _ _ _ c I _ ε hε => ?_⟩
  obtain ⟨w, hlen, hw⟩ := hK c (half_pos hε)
  obtain ⟨k, l₀, hkl⟩ := T.exists_statDist_ct_le ht (awMFF (cword c w) cRd)
    (fun _ _ h => awMFF_readsBits _ _ _ _ fun w hw => h w (T.code.reads _ hw))
    (card_supp_awCTF_le _ _) I hp0 hp (half_pos hε)
  refine ⟨w, k, l₀, hlen, fun l hl ν hν => ?_⟩
  have h3 := hkl l hl ν hν
  have hnd : ((cword c w).filterMap ALetter.slot).Nodup := by
    rw [filterMap_slot_cword]
    exact c.nodup
  rw [ideal_awMFF hnd] at h3
  linarith [statDist_triangle ν.out (awLaw (cword c w).get cRd) (aLaw V c)]

/-- **The threshold theorem for universal computation without measurement, for a general protocol,
ideal adaptive circuits and an ideal final readout** (Gottesman, Section 15.3.1, pp. 286–291, with
Section 15.1.1 and Theorem 15.1), for a kit whose code of a qubit can be read (`WCode.Read`) and
choices depending on at most `d` outcomes, each computed by one gate on bits. The threshold rate
depends on the kit and on `d`; the qubits are read at the end without a fault. -/
theorem MFKit.threshold_adaptive_read {t : ℕ} (T : MFKit t) (ht : 1 ≤ t) (hT : T.code.Read false)
    (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) (d : ℕ) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {p : ℝ}, 0 ≤ p → p ≤ T.threshold (max 2 (d + 1)) →
      ∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
        (c : ACircuit κ A ι R), (∀ a ∈ c.layers.flatten, aiFan a ≤ d) →
        ∀ (I : Type u) [Fintype I] {ε : ℝ}, 0 < ε →
        ∃ (w : ∀ k, List (RGate (κ k ⊕ A k))) (k l₀ : ℕ),
          (awsize (cword c w).get (csched c w) : ℝ) ≤ polyBound Kc 4 c.size (ε / 2) ∧
          ∀ l, l₀ ≤ l →
            ∀ ν : AdvNoise (T.tower (distN (awCT (cword c w).get cRd).comp k) l).Ws.noisy I,
              (∀ x, ν.rate x ≤ p) → statDist ν.out (aLaw V c) ≤ ε := by
  obtain ⟨Kc, hK0, hK⟩ := exists_cword V
  refine ⟨Kc, hK0, fun {p} hp0 hp ι R _ _ _ _ _ c hc I _ ε hε => ?_⟩
  obtain ⟨w, hlen, hw⟩ := hK c (half_pos hε)
  obtain ⟨k, l₀, hkl⟩ := T.exists_statDist_ct_le ht (awCT (cword c w).get cRd)
    (T.read_eq_of_read hT _) (card_supp_awCT_le _ _ (alFan_cword_le c w hc)) I hp0 hp
    (half_pos hε)
  refine ⟨w, k, l₀, hlen, fun l hl ν hν => ?_⟩
  have h3 := hkl l hl ν hν
  rw [ideal_awCT _ (slotsInj_cword c w)] at h3
  linarith [statDist_triangle ν.out (awLaw (cword c w).get cRd) (aLaw V c)]

end HilbertMB
