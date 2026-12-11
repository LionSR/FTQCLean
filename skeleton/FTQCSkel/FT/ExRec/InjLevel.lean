/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FTQCSkel.FT.ExRec.InjRect

/-!
# Level reduction for the tower of Steane compilations with magic-state injections

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 14.3 (Lemma 14.5,
Theorem 14.6, eq. (14.49)) and Theorem 10.4, with Section 13.5 for the injections.

Noise of rate `p` on level `l` of the tower of a circuit with injections is simulated on the
circuit itself by noise whose rate is doubly exponentially small in `l` at the ordinary
locations and at most `43 p` at the injections.

**Scope restriction:** Steane code, `t = 1`, the memory model of the Clifford chain
(block-local CP faults seeing the selected gate, noiseless classical memory), and
`C(1363, 2) p ≤ 1 / 2`.

## Main declarations

* `HilbertMB.MemTower.QSpec.exists_simI`, `cmLevelF`: one level with fragile encoder locations.
* `HilbertMB.MemTower.exists_advNoise_towerSpec`: the two rates along the tower.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode EnvSlice EnvCode PauliFrame.TInjection SteaneCh

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} (A : QSpec Q n Out)

-- SKEL unit=g10.cp_inj_level size=M route=the proof of exists_sim of the Clifford chain with
-- the bad set badSetI and rectsOKI (simView and simView_out are generic in the bad set)
set_option synthInstance.maxSize 256 in
/-- **Lemma 14.5 with injections**: a realization of the compiled circuit with faults `F'` is
simulated by a realization of the circuit with faults in `badSetI F'`. -/
theorem exists_simI [DecidableEq Out] {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e₀ : EM Eb)
    {F' : Finset (Fin (A.nc + 2))}
    (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F') :
    ∃ r0 : A.circuit.ViewLocalRealization A.blk (Sb Eb) (A.badSetI F'),
      r0.toViewRealization.out = r.toViewRealization.out := by
  sorry

/-- One level of the tower with the encoder locations of the injections fragile. -/
noncomputable def cmLevelF [Nonempty Q] [Fintype Out] [DecidableEq Out] :
    CMLevelF A.compile.circuit A.compile.blk A.circuit A.layout 1 (Fin 226) (Fin 459) where
  e := A.siteE
  frag := A.fragSites
  sim {F'} r := by
    obtain ⟨f⟩ := DepthOne.nonempty_of_trace_eq_one r.real.toViewRealization.env_trace
    obtain ⟨q₀⟩ := ‹Nonempty Q›
    let e₀ : EM r.Eb := (0, fun _ => f (q₀, dq 0))
    obtain ⟨r0, h0⟩ := A.exists_simI e₀ r.real
    exact ⟨⟨Sb r.Eb, r0⟩, h0⟩

end QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} [Fintype Out]
  [DecidableEq Out]

-- SKEL unit=g10.cp_inj_level size=M route=exists_advNoise_zero_cmTowerF with cmLevelF at every
-- level, N = 20, A = 1363 (card_exRec_le); iterate_fragStep_false, iterate_fragStep_true_le
/-- **Theorem 10.4 for the tower of Steane compilations with injections, level reduction.**
Noise of rate `p` on level `l` is simulated on the circuit `A` by noise of rate
`(C p) ^ (2 ^ l) / C` at the ordinary locations and `43 p` at the injections,
`C = C(1363, 2)`. -/
theorem exists_advNoise_towerSpec [Nonempty Q] (A : QSpec Q n Out) {I : Type} [Fintype I]
    {p : ℝ} (hp0 : 0 ≤ p) (hp : ((1363).choose 2 : ℝ) * p ≤ 1 / 2) (l : ℕ)
    (ν : AdvNoise ((towerSpec A l).2.circuit.noisyViewAny (towerSpec A l).2.layout.blk) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    ∃ ν₀ : AdvNoise (A.circuit.noisyViewAny A.layout.blk) I, ν₀.out = ν.out ∧
      ∀ L, ν₀.rate L ≤ if A.injKind L = true then 43 * p
        else 1 / ((1363).choose 2 : ℝ) * (((1363).choose 2 : ℝ) * p) ^ 2 ^ l := by
  sorry

end MemTower

end HilbertMB
