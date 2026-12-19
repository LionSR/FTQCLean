/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MFUniversal.Compile

/-!
# One level of Theorem 10.4 for `FT(C)` with an arbitrary EC gadget of the Steane code

The compiled circuit `GSpec.compileG G` of `FTQCSkel.FT.MFUniversal.Compile` (transversal
gadgets, the EC gadget `G` on every link) is one level of a tower of channel circuits
(`HilbertMB.ChLevel`) under arbitrary block-local CP faults: the argument of
`FTQCLean.FT.ExRec.HilbertCompiledECLevel`, which uses of the gadget only the data of `ECGad`.

## Main statements

* `GSpec.chLevelG`: every realization of the compiled circuit with block-local faults
  is a realization of the noisy `FT(C)` with the same outcome distribution.
* `GSpec.levelReduces_compileG`, `GSpec.statDist_le_compileG` (**Theorem 10.4, one level, with
  any EC gadget of the Steane code as channel locations, arbitrary block-local CP faults**):
  rate `q` on the compiled circuit is simulated by rate `C(2 m N + 7, 2) q²` on the circuit.
* `GSpec.gateLocal_compileG`: the ideal channels act on the qubits of their locations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1–10.3, 10.5, 10.6, 10.10–10.18, Theorems 10.4, 12.5, 14.1, 14.6,
Lemma 14.5, Procedure 14.1, eq. (14.49).
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

namespace CompiledEC

open HilbertStrip Steane713 Hamming743 PauliFrame.TInjection PauliFrame.ECCircuit BlockCode Stab
  EnvSlice EnvCode DepthOne SteaneCh

namespace GSpec

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type} (D : GSpec B n Out)
  (G : ECGad)

section Level

variable [Fintype Out] [DecidableEq Out]

-- SKEL unit=g15.mu_compile size=L route=port of GSpec.chLevel; G.isECb replaces isECb_chain
/-- **The compiled circuit with the EC gadget `G`, under arbitrary block-local CP faults, is one
level of a tower of channel circuits**: every realization of `FT(C)` with block-local faults
confined to `F'` (every faulty location an arbitrary trace-preserving CP map on its qubits and
their environments, environments of any type) has the outcome distribution of a realization of
the circuit of idles and `CNOT`s with block-local faults confined to the bad locations of `F'`
(Procedure 14.1, at most one fault per exRec). -/
noncomputable def chLevelG [Nonempty B] :
    ChLevel (D.compileG G) (D.blk1G G) D.circuit.toCh D.lay 1 (Fin G.N) (Fin 7) :=
  sorry

omit [Fintype Out] [DecidableEq Out] in
/-- **The exRecs of the compiled circuit**: at most `2 m N + 7` locations if every location acts
on at most `m` blocks (two EC gadgets of `N` locations per block, and `7` columns). -/
theorem card_exRecG_le {m : ℕ} (hm : ∀ j, (D.blk j).card ≤ m) (j : Fin (n + 2)) :
    #(D.lay.W.exRec (Le := Fin G.N) (Lg := fun _ => Fin 7) j fun _ => false) ≤
      2 * m * G.N + 7 :=
  (D.lay.card_exRec_le_of_card_blk (Le := Fin G.N) (Lg := Fin 7) hm j _).trans (by simp)

/-- **One level of Theorem 10.4 with any EC gadget of the Steane code under arbitrary
block-local CP faults** (Gottesman, Theorems 10.4, 14.6, eq. (14.49)): noise of rate `q` on the
compiled circuit `FT(C)` with the EC gadget `G` between its locations is simulated by noise of
rate `C(2 m N + 7, 2) q²` on the circuit. -/
theorem levelReduces_compileG [Nonempty B] {m : ℕ} (hm : ∀ j, (D.blk j).card ≤ m)
    (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I ((D.compileG G).noisyLocalAny (D.blk1G G))
      (D.circuit.toCh.noisyLocalAny D.lay.blk) q ((2 * m * G.N + 7).choose 2 * q ^ 2) :=
  (D.chLevelG G).levelReduces (D.card_exRecG_le G hm) I hq

/-- **The accuracy of the compiled circuit with any EC gadget of the Steane code** (Theorem 10.4,
one level, arbitrary block-local CP faults): for every circuit of idles and `CNOT`s of any depth
on blocks acted on at most `m` at a time, any input state and any classical post-processing of
the readout, and every adversarial block-local CP noise of rate at most `q` on its compilation,
the outcome distribution is within `(n + 2) C(2 m N + 7, 2) q²` of the ideal one. -/
theorem statDist_le_compileG [Nonempty B] {m : ℕ} (hm : ∀ j, (D.blk j).card ≤ m) {I : Type*}
    [Fintype I] (ν : AdvNoise ((D.compileG G).noisyLocalAny (D.blk1G G)) I) {q : ℝ} (hq : 0 ≤ q)
    (hν : ∀ L, ν.rate L ≤ q) :
    statDist ν.out D.circuit.ideal ≤ (n + 2) * ((2 * m * G.N + 7).choose 2 * q ^ 2) := by
  obtain ⟨ν', hout, hrate⟩ := D.levelReduces_compileG G hm I hq ν hν
  rw [← hout]
  have h := ν'.statDist_out_ideal_le_card_mul hrate
  rw [Fintype.card_fin] at h
  have hid : (D.circuit.toCh.noisyLocalAny D.lay.blk).ideal = D.circuit.ideal :=
    StripCircuit.toCh_ideal _
  rw [hid] at h
  exact_mod_cast h

end Level

-- SKEL unit=g15.mu_compile size=S route=port of slotGate_local with G.loc, isSupportedOn_liftI
/-- **The ideal channels of the compiled circuit act on the qubits of their locations.** -/
theorem gateLocal_compileG : (D.compileG G).GateLocal (D.blk1G G) := by
  sorry

-- SKEL unit=g15.mu_compile size=S route=sum of lenG over the locations; cnt v ≤ #(blk v) ≤ m
/-- **The size of the compiled circuit**: at most `7 + m N` locations per location of the circuit
if every location acts on at most `m` blocks. -/
theorem n1G_add_two_le {m : ℕ} (hm : ∀ j, (D.blk j).card ≤ m) :
    D.n1G G + 2 ≤ (n + 2) * (7 + m * G.N) := by
  sorry

end GSpec

end CompiledEC

end HilbertMB
