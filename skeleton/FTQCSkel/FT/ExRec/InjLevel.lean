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

set_option synthInstance.maxSize 256 in
/-- **Lemma 14.5 with injections**: a realization of the compiled circuit with faults `F'` is
simulated by a realization of the circuit with faults in `badSetI F'`. -/
theorem exists_simI [DecidableEq Out] {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e₀ : EM Eb)
    {F' : Finset (Fin (A.nc + 2))}
    (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F') :
    ∃ r0 : A.circuit.ViewLocalRealization A.blk (Sb Eb) (A.badSetI F'),
      r0.toViewRealization.out = r.toViewRealization.out := by
  classical
  have hsub : ∀ j, j ∉ A.badSetI F' → j ∉ A.badSet F' := fun j hj h =>
    hj (mem_union_left _ h)
  let G : ∀ j, j ∉ A.badSetI F' → CMCircuit.GoodLoc (A.decRect e₀ r (A.procCut F')) j :=
    fun j hj => (A.rectsOKI Eb e₀ F' r j hj).choose
  have hG : ∀ j hj, (G j hj).Pf =
      (1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j) :=
    fun j hj => (A.rectsOKI Eb e₀ F' r j hj).choose_spec
  refine ⟨CMCircuit.simView (A.decRect e₀ r (A.procCut F')) (A.badSetI F') G (env0 r.env)
    (env0_psd r.env_psd) (env0_trace r.env_trace), ?_⟩
  funext o
  rw [CMCircuit.simView_out (A.decRect e₀ r (A.procCut F')) (A.badSetI F') G rfl
    (fun j hj d => by
      rw [hG j hj]
      exact gFilt_mul_eq _ _ _ _ fun b hb => A.leadInv Eb e₀ F' r j (hsub j hj) b hb d) o,
    A.out_eq_decRect e₀ r (A.procCut F') o]
  rfl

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

omit [Fintype Q] [DecidableEq Q] in
/-- In a segment, the only injection is the location `1` of the encoder of an injection. -/
theorem segOp_isInj {a : QK Q} {t : ℕ} (h : (segOp a t).IsInj) : a.IsInj ∧ t = 1 := by
  cases a with
  | inj q =>
    refine ⟨trivial, ?_⟩
    change (segInj q t).IsInj at h
    unfold segInj at h
    split_ifs at h with ht
    · interval_cases t <;> first | rfl | exact h.elim
    · exact (ecK_not_isInj q _ h).elim
  | _ => exact (segOp_not_isInj id t h).elim

omit [Fintype Q] [DecidableEq Q] in
/-- The encoder locations of an injection carry no EC gadget. -/
theorem ecPos_eq_none {a : QK Q} (ha : a.IsInj) {t : ℕ} (ht : t < 21) : ecPos a t = none := by
  cases a with
  | inj q =>
    simp only [ecPos]
    split_ifs with h
    · omega
    · rfl
  | _ => exact ha.elim

/-- An injection of the compiled circuit is the location `1` of the segment of an injection. -/
theorem compile_isInj {x : Fin (A.nc + 2)} (h : (A.compile.kind x).IsInj) :
    (A.kind (A.locEq.symm x).1).IsInj ∧ (A.locEq.symm x).2.val = 1 :=
  segOp_isInj h

/-- A location of the compiled circuit placed at the gadget location `a` of `j` is the location
`a` of the segment of `j`. -/
theorem siteE_eq_gad {x : Fin (A.nc + 2)} {j : Fin (n + 2)} {a : Fin 459}
    (h : A.siteE x = DagExRec.Site.gad (Lg := fun _ => Fin 459) j a) :
    (A.locEq.symm x).1 = j ∧ (A.locEq.symm x).2.val = a.val := by
  change A.siteOf (A.locEq.symm x).1 (A.locEq.symm x).2 = _ at h
  unfold siteOf at h
  split_ifs at h
  · exact absurd h (DagExRec.Site.ec_ne_gad _ _ _ _)
  · obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 (Sum.inr_injective h)
    refine ⟨h1, ?_⟩
    subst h1
    exact congrArg Fin.val (eq_of_heq h2)

/-- The location `t < 21` of the segment of an injection is placed at the gadget location `t`
of the injection. -/
theorem siteE_of_isInj {x : Fin (A.nc + 2)} (hI : (A.kind (A.locEq.symm x).1).IsInj)
    (ht : (A.locEq.symm x).2.val < 21) :
    A.siteE x = DagExRec.Site.gad (Lg := fun _ => Fin 459) (A.locEq.symm x).1
      ⟨(A.locEq.symm x).2.val, by omega⟩ := by
  change A.siteOf (A.locEq.symm x).1 (A.locEq.symm x).2 = _
  have hn : ¬ ∃ y, ecPos (A.kind (A.locEq.symm x).1) (A.locEq.symm x).2 = some y ∧
      Layout.HasNext A.blk (A.locEq.symm x).1.val y.1 := by
    rintro ⟨y, hy, -⟩
    rw [ecPos_eq_none hI ht] at hy
    cases hy
  simp only [siteOf, hn, ↓reduceDIte]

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
