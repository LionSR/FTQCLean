/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Compiled.ConcatProtocol
import FTQCLean.FT.ExRec.Hilbert.Memory.Threshold

/-!
# The Steane compiler as a concatenated protocol: Theorem 14.7 with minimal malignant sets

The compiler of `HilbertMB.MemTower.QSpec` (Steane code, `t = 1`, verified preparations, EC
gadgets on every link, classically controlled Paulis and phase gates, no magic-state injection)
is a level in decoded coordinates (`HilbertMB.DecSim`) whose exRecs with at most one fault are
correct, hence a concatenated protocol (`HilbertMB.ConcatProtocol`), and Theorem 14.7 holds for
it with its semantic minimal malignant sets.

* `QSpec.decSim`: the decoded rectangles of the compiler for any set of bad locations.
* `QSpec.decSim_correctBy` (Theorem 14.1).
* `steaneProtocol`: the protocol of the tower `towerSpec A`.
* `toleratesRate_towerSpec_minMal` (**Theorem 14.7**), `toleratesRate_towerSpec_choose` (with
  all sets of at least two locations of an exRec counted as malignant).

This is the general Theorem 14.7, `HilbertMB.ConcatProtocol.toleratesRate`, for the Steane compiler
of Clifford circuits with measurement and feed-forward, block-local CP faults seeing the selected
gate and a noiseless classical memory.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorem 14.1, Lemma 14.5, Theorem 14.7 (eq. (14.61)).
-/

open Finset

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode EnvSlice EnvCode PauliFrame.TInjection SteaneCh

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} [Fintype Out]
  [DecidableEq Out] (A : QSpec Q n Out)

/-- A reference state of the syndrome and workspace registers of a realization. -/
noncomputable def refEM [Nonempty Q] {F' : Finset (Fin (A.nc + 2))}
    (r : A.compile.circuit.AnyViewRealization A.compile.blk F') : EM r.Eb :=
  (0, fun _ => (Matrix.nonempty_of_trace_eq_one _ r.real.toViewRealization.env_trace).some
    (Classical.arbitrary Q, dq 0))

open scoped Classical in
/-- **The Steane compiler as a level in decoded coordinates**: the decoded rectangles
`QSpec.decRect` of a realization, the trailing EC gadgets feeding a location of `Bd` being moved
out of the rectangle of their producer. -/
noncomputable def decSim [Nonempty Q] :
    DecSim A.compile.circuit A.compile.blk A.circuit A.layout (Fin 226) (Fin 459) where
  e := A.siteE
  dec {_} r Bd :=
    { S := Sb r.Eb
      R := A.decRect (A.refEM r) r.real fun j q => ∃ h : Layout.HasNext A.blk j.val q,
        (⟨Layout.nextUse A.blk j.val q h, Layout.nextUse_lt A.blk _ _ h⟩ : Fin (n + 2)) ∈ Bd
      env0 := env0 r.real.env
      env0_psd := env0_psd r.real.env_psd
      env0_trace := env0_trace r.real.env_trace
      out_eq := fun o => (A.out_eq_decRect (A.refEM r) r.real _ o).symm }

omit [Fintype Out] in
/-- **Theorem 14.1 for the Steane compiler** (Gottesman, Theorem 14.1, `t = 1`, no magic-state
injection): the exRecs that Procedure 14.1 leaves good are correct. -/
theorem decSim_correctBy [Nonempty Q] (hA : A.NoInj) :
    A.decSim.CorrectBy (DagExRec.Wiring.countBad (Le := Fin 226) (Lg := fun _ => Fin 459) 1) := by
  intro F' r j hj
  obtain ⟨G, hG⟩ := A.rectsOK hA r.Eb (A.refEM r) F' r.real j hj
  refine ⟨G, fun d => ?_⟩
  rw [hG]
  exact gFilt_mul_eq _ _ _ _ fun b hb => A.leadInv r.Eb (A.refEM r) F' r.real j hj b hb d

end QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} [Fintype Out]
  [DecidableEq Out]

/-- **The concatenated protocol of the Steane compiler** on the tower of a circuit `A` without
magic-state injection: the circuit of the level `k` is `towerSpec A k`. -/
noncomputable def steaneProtocol [Nonempty Q] (A : QSpec Q n Out) (hA : A.NoInj) :
    ConcatProtocol Out 1 where
  Spec := ℕ
  n k := (towerSpec A k).1
  B k := towerQ Q k
  Lb _ := F2
  M k := towerQ Q k → F2
  Lk k := Layout.ULink (towerSpec A k).2.blk
  Le _ := Fin 226
  Lg _ := Fin 459
  circuit k := (towerSpec A k).2.circuit
  layout k := (towerSpec A k).2.layout
  ft k := k + 1
  sim k := (towerSpec A k).2.decSim
  correct k := (towerSpec A k).2.decSim_correctBy (noInj_towerSpec hA k)

/-- **Theorem 14.7 for the tower of Steane compilations, with minimal malignant sets**
(Gottesman, Theorem 14.7, eq. (14.61), `t = 1`, no magic-state injection): if the exRecs of the
tower are of finitely many types with at most `Mc i r` minimal malignant sets of `r` locations,
the tower tolerates every rate below the thresholds of eq. (14.61) of the types. -/
theorem toleratesRate_towerSpec_minMal [Nonempty Q] (A : QSpec Q n Out) (hA : A.NoInj)
    {ι : Type*} [Finite ι] [Nonempty ι] (Mc : ι → ℕ → ℝ) (hM : ∀ i r, 0 ≤ Mc i r)
    (htype : ∀ k j, ∃ i, ∀ r,
      (#(((towerSpec A k).2.decSim.minMal 1 j).filter fun U => #U = r) : ℝ) ≤ Mc i r)
    (I : Type) [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : ∀ i, p < MalignantEnumerator.fixedThreshold (Mc i) 1 1363) :
    ToleratesRate I (fun k => (towerSpec A k).2.circuit.noisyViewAny
      (towerSpec A k).2.layout.blk) p :=
  toleratesRate_decTower_minMal (Lb := fun _ => F2) (Le := fun _ => Fin 226)
    (Lg := fun _ => Fin 459) (fun k => (towerSpec A k).2.circuit)
    (fun k => (towerSpec A k).2.layout) (fun k => (towerSpec A k).2.decSim) le_rfl
    (fun k => (towerSpec A k).2.decSim_correctBy (noInj_towerSpec hA k)) Mc hM
    (card_exRec_towerSpec_le A) htype I hp0 hp

/-- **Theorem 14.7 for the tower of Steane compilations, counting every set of locations of an
exRec**: the tower tolerates every rate below the threshold of eq. (14.61) with
`M_r = C(1363, r)`. -/
theorem toleratesRate_towerSpec_choose [Nonempty Q] (A : QSpec Q n Out) (hA : A.NoInj)
    (I : Type) [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < MalignantEnumerator.fixedThreshold (fun r => ((1363).choose r : ℝ)) 1 1363) :
    ToleratesRate I (fun k => (towerSpec A k).2.circuit.noisyViewAny
      (towerSpec A k).2.layout.blk) p := by
  have htype : ∀ k j, ∃ _ : Unit, ∀ r,
      (#(((towerSpec A k).2.decSim.minMal 1 j).filter fun U => #U = r) : ℝ) ≤
        ((1363).choose r : ℝ) := fun k j => ⟨(), fun r => by
    have h1 := (DecSim.card_minMal_filter_le ((towerSpec A k).2.decSim_correctBy
        (noInj_towerSpec hA k)) j r).1
    have h2 := Nat.choose_le_choose r (card_exRec_towerSpec_le A k j)
    exact_mod_cast h1.trans h2⟩
  refine toleratesRate_towerSpec_minMal A hA (fun _ r => ((1363).choose r : ℝ))
    (fun _ _ => Nat.cast_nonneg _) htype I hp0 fun _ => ?_
  exact hp

end MemTower

end HilbertMB
