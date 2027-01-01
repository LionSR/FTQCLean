/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Program.CompCut
import FTQCLean.FT.Generic.Stabilizer.Stretch
import FTQCLean.FT.Generic.Scheduling.RegSlice
import FTQCLean.FT.Generic.Scheduling.StretchPrefix
import FTQCLean.FT.Generic.NoiseThresholds.CausalSlice
import FTQCLean.FT.Generic.Stabilizer.MagicHam

/-!
# The runs of an adaptive word on registers at a cut

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 and
Sections 13.4 and 15.8.3. The program of an adaptive word on registers with a step of wait
locations before every step (`StabKit.adaptStretch`) is cut before the step `2 (2 i + 2)`, the
step `2 i + 2` of the program and the step `i` of the composite of the factories and the consumer.
Let the faults be at injections of the program, none of them a wait location, and let no malignant
set of leaves of a factory be faulty. Then every vector reached from an arbitrary initial state by
the runs with the records `o` has its slices, at basis states of the unused places of the registers
and of the qubits outside `X`, proportional to one vector of the qubits `X` used by the consumer
before `i`: the consumer before `i` on the branch of the outcomes in `o`, applied to `|T⟩` on the
magic qubits and `|0⟩` on the others (`StabKit.prefV_adaptStretch_le`).

## Main definitions

* `StabKit.adaptBits`: the bits that the records of the circuit on registers show at the locations
  of the program.
* `StabKit.adaptGood`: the good fault sets: faults at injections and no malignant set of leaves.

## Main statements

* `FProg.wfill_prog_kind_ne_measX`: the program has no `X` measurement.
* `StabKit.locSp_pauliWait_le`: a wait location without fault performs the identity.
* `StabKit.prefV_adaptStretch_le`: **the runs at the cut, slice by slice.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Sections 13.4, 13.5 and 15.8.3.
-/

open Finset

namespace HilbertMB

namespace MemTower

namespace FProg

open CSSTower HTower STower MTower MInj SteaneCh DistillTower DistillCircuit

variable {Out : Type} (A : FCircuit Out) (J : Finset A.C.Q)

/-- The kinds of the program are not `X` measurements. -/
theorem prog_kind_ne_measX (j : Fin ((progKs A J).length + 2)) (q : UQ A) :
    (prog A J).kind j ≠ .measX q := by
  change kindOfList _ (progKs A J) j ≠ _
  unfold kindOfList
  by_cases h : j.val < (progKs A J).length
  · rw [List.getD_eq_getElem _ _ h]
    intro he
    have hm := List.getElem_mem h
    rw [he] at hm
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨x, -, hx⟩ := List.mem_map.1 hm
      unfold resetK at hx
      split_ifs at hx
    · obtain ⟨⟨l, op⟩, -, hx⟩ := List.mem_flatMap.1 hm
      cases op with
      | prep q => simp [trOp] at hx
      | cnot a b h => simp [trOp] at hx
      | meas q => simp [trOp] at hx
      | wait q =>
        simp only [trOp] at hx
        split_ifs at hx <;> simp at hx
  · rw [List.getD_eq_default _ _ (not_lt.1 h)]
    simp [QK.idle]

/-- **The filled program has no `X` measurement.** -/
theorem wfill_prog_kind_ne_measX (τ : Fin ((progKs A J).length + 2) → ℕ)
    (y : Fin ((prog A J).wn τ + 2)) (q : UQ A) : ((prog A J).wfill τ).kind y ≠ .measX q := by
  change (prog A J).wkind τ _ _ ≠ _
  unfold QSpec.wkind
  cases ((prog A J).wcells τ ((QSpec.wEq _ τ).symm y).1)[((QSpec.wEq _ τ).symm y).2.val]? with
  | none => exact prog_kind_ne_measX A J _ q
  | some c => simp [QK.idle]

end FProg

end MemTower

open HilbertStrip KitMeas MemEC MemTower FProg Kit CRec CSSTower MTower MInj DistillTower

namespace StabKit

open SteaneKit

variable {N L : ℕ} {u : Prop}

/-- **A wait location without fault performs the identity.** -/
theorem locSp_pauliWait_le {B : Type} [Fintype B] [DecidableEq B] (j₀ : Lam N L) (b : B) (o) :
    (locSp (pauliWait (u := u) j₀ b).1 False (pauliWait (u := u) j₀ b).2.2 o).map
      (liftA (pauliWait (u := u) j₀ b).2.1).toLinearMap ≤ 1 := by
  rw [Submodule.map_le_iff_le_comap, locSp, Submodule.span_le]
  rintro M (h | ⟨o', -, rfl⟩)
  · exact h.elim
  · have h : (towA N u (L + 1)).gate (pauliWait j₀ b).1 (pauliWait j₀ b).2.2 o' = 1 := by
      change (lift _ (BlockCode.place1 (0 : Fin 1) (xzMat 0 0))).submatrix _ _ = 1
      rw [MagicTwirl.xzMat_zero_zero, BlockCode.place1_one]
      erw [lift_one]
      exact Matrix.submatrix_one_equiv _
    rw [SetLike.mem_coe, Submodule.mem_comap, h, AlgHom.toLinearMap_apply, map_one]
    exact Submodule.mem_one.2 ⟨1, map_one _⟩

/-- The bit of a visible outcome of a location that is not a measurement is `0`. -/
theorem ovb_shOf_eq_zero {Q : Type} [DecidableEq Q] :
    ∀ (a : QK Q) (h : InjOK u a.op) (x : (shOf a.op h).Ov), (∀ q, a ≠ .measZ q) →
      (∀ q, a ≠ .measX q) → ovb (shOf a.op h) x = 0
  | .prep _, _, _, _, _ => rfl
  | .had _, _, _, _, _ => rfl
  | .cx _ _, _, _, _, _ => rfl
  | .measZ q, _, _, h, _ => (h q rfl).elim
  | .measX q, _, _, _, h => (h q rfl).elim
  | .pauli _ _, _, _, _, _ => rfl
  | .phase _ _, _, _, _, _ => rfl
  | .inj _, _, _, _, _ => rfl

/-! ### The program of an adaptive word at a cut -/

section Programs

variable {κ R : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype R] [DecidableEq R] {k : ℕ}
  (g : Fin k → ALetter κ R) {Out : Type} [Fintype Out] [DecidableEq Out]
  (rd : (κ → F2) → (R → F2) → Out) (σ : Fin k → ℕ)

/-- The locations of the program on registers in the order of its time steps: the wait locations
and the locations of the program. -/
noncomputable abbrev adaptEnum (r L : ℕ) (j₀ : Lam N L) :=
  timeEnum ((towSpec (adaptMem g rd σ r) L j₀).stretchTime (alinSched g rd σ r).time)
    (towSpec (adaptMem g rd σ r) L j₀).two_le_card_stretch

/-- **The bits that the records `o` of the program on registers show** at the locations of the
program. -/
noncomputable def adaptBits (r L : ℕ) (j₀ : Lam N L) (o : (adaptStretch g rd σ r L j₀).circ.Rec) :
    Fin ((adaptMem g rd σ r).n + 2) → F2 := fun y =>
  ovb _ (Equiv.piCongrLeft (fun x => (towA N True (L + 1)).Ov
    (((towSpec (adaptMem g rd σ r) L j₀).stretchData (pauliWait j₀)).sh x))
      (adaptEnum g rd σ r L j₀) ((adaptStretch g rd σ r L j₀).circ.visR o) (.inr y))

/-- **The class of the records before the step `i` of the composite**: the outcomes of the
measurements of the consumer before `i`, read from the records of the program. -/
noncomputable def adaptCls (r L : ℕ) (j₀ : Lam N L) (i : ℕ)
    (o : (adaptStretch g rd σ r L j₀).circ.Rec) : (accirc g rd).C.L → Bool :=
  consV (accirc g rd) (amag g rd) (Fac.depth r) (awLabTime g rd σ r) i
    (recBit (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))
      (adaptBits g rd σ r L j₀ o ∘ (auProg g rd r).wpos (awordTime g rd σ r)))

/-- **The good fault sets** of the program on registers: faults at injections of the program, and
no malignant set of leaves of a factory all faulty. -/
def adaptGood (r L : ℕ) (j₀ : Lam N L) : Set (Finset (Fin ((adaptStretch g rd σ r L j₀).n + 2))) :=
  {Φ | (∀ x ∈ Φ, ∃ y, adaptEnum g rd σ r L j₀ x = .inr y ∧
      ((alinSched g rd σ r).spec.kind y).IsInj) ∧
    ∀ r', ∀ S ∈ (Fac.depth r).mal, ¬ ∀ x ∈ S, (adaptEnum g rd σ r L j₀).symm (.inr
      ((auProg g rd r).wpos (awordTime g rd σ r) (rpos (awCirc g rd r)
        (leafSet (accirc g rd) (amag g rd) (Fac.depth r))
          (.inl (leafQ (accirc g rd) (amag g rd) (Fac.depth r) (r', x)))))) ∈ Φ}

variable {g σ}

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- **The runs of the program of an adaptive word on registers at a cut, slice by slice**
(Gottesman, Definition 10.1, Sections 13.4 and 15.8.3). Cut the program on registers with a step of
wait locations before every step before the step `2 (2 i + 2)`, with a good fault set `Φ`. Let the
factory of every magic qubit that the consumer uses before the step `i` have run before `i`, and let
the preparations of the consumer be on qubits that are not magic and that no earlier location
touches. Then the runs with the records `o` map every vector to one whose slices, at basis states of
the unused places of the registers and of the qubits outside the qubits `X` used by the consumer
before `i`, are multiples of the consumer before `i` on the branch of the records `o`, applied to
`|T⟩` on the magic qubits and `|0⟩` on the others. -/
theorem prefV_adaptStretch_le (hσ : AWSched g σ) (r L : ℕ) (j₀ : Lam N L) (i : ℕ)
    (hP : Plain (awCirc g rd r))
    (hfin : ∀ r', (amag g rd).ι r' ∈ usedX (accirc g rd) (amag g rd) (Fac.depth r)
      (awLabTime g rd σ r) i → ∀ l, awLabTime g rd σ r (.inl (r', l)) < i)
    (hfresh : (accirc g rd).C.prog.Pairwise fun y x => ∀ q, x.2 = .prep q → q ∉ y.2.supp)
    (hprep : ∀ x ∈ (accirc g rd).C.prog, ∀ q, x.2 = .prep q → ∀ r', (amag g rd).ι r' ≠ q)
    {Φ : Finset (Fin ((adaptStretch g rd σ r L j₀).n + 2))} (hΦ : Φ ∈ adaptGood g rd σ r L j₀)
    (o : (adaptStretch g rd σ r L j₀).circ.Rec) :
    (adaptStretch g rd σ r L j₀).circ.prefV (adaptCut g rd σ r L j₀ (2 * (2 * i + 2))) Φ
        ((adaptStretch g rd σ r L j₀).circ.visR o) ≤
      sliceSub (splitTrans (splitRegs (AWQ g rd r) F2 j₀) (splitX (compX (accirc g rd) (amag g rd)
        (Fac.depth r) (usedX (accirc g rd) (amag g rd) (Fac.depth r) (awLabTime g rd σ r) i))))
        (ℂ ∙ preVec (accirc g rd) (amag g rd) (Fac.depth r)
          (usedX (accirc g rd) (amag g rd) (Fac.depth r) (awLabTime g rd σ r) i)
          (awLabTime g rd σ r) i (adaptCls g rd σ r L j₀ i o)) := by
  classical
  set te := adaptEnum g rd σ r L j₀ with hte
  have hvis : (adaptStretch g rd σ r L j₀).circ.visR o = fun i => Equiv.piCongrLeft
      (fun x => (towA N True (L + 1)).Ov
        (((towSpec (adaptMem g rd σ r) L j₀).stretchData (pauliWait j₀)).sh x)) te
          ((adaptStretch g rd σ r L j₀).circ.visR o) (te i) :=
    funext fun i => (Equiv.piCongrLeft_apply_apply (fun x => (towA N True (L + 1)).Ov
      (((towSpec (adaptMem g rd σ r) L j₀).stretchData (pauliWait j₀)).sh x)) te _ i).symm
  have hΦ' : ∀ x ∈ Φ, ∃ j, te x = .inr j := fun x hx => by
    obtain ⟨y, hy, -⟩ := hΦ.1 x hx
    exact ⟨y, hy⟩
  rw [hvis]
  refine (KSpec.prefV_stretch_le (s := towSpec (adaptMem g rd σ r) L j₀)
    (τ := (alinSched g rd σ r).time) (w := pauliWait j₀) (isSched_towSpec_adaptMem rd hσ r L j₀)
    (map_pauliWait j₀) (fun b o => locSp_pauliWait_le j₀ b o) hΦ' (2 * i + 2) _).trans ?_
  refine (act_ops_toReg_le (adaptMem g rd σ r).circ.prog j₀ _ _ _ _).trans ?_
  refine (sliceSub_mono _ ?_).trans (sliceSub_trans_le _ _ _)
  refine (act_mono (LocData.ops_withRd (fun _ => ()) (adaptSpec g rd σ r).circ.prog.data _ _ _ _).le
    le_rfl).trans ?_
  refine (act_mono (ops_circOf (alinSched g rd σ r).spec (fun _ => injOK_true _) _ _ _ _).le
    le_rfl).trans ?_
  refine act_wfill_le_sliceSub hP (awLabTime g rd σ r) i hfin hfresh hprep
    (fun y => te.symm (.inr y) ∈ Φ) (adaptBits g rd σ r L j₀ o) (fun y hy => ?_)
    (fun y hy => ?_) hΦ.2
  · obtain ⟨y', hy', hinj⟩ := hΦ.1 _ hy
    rw [Equiv.apply_symm_apply] at hy'
    cases Sum.inr_injective hy'
    exact hinj
  · exact ovb_shOf_eq_zero _ _ _ hy (wfill_prog_kind_ne_measX _ _ _ y)

end Programs

end StabKit

end HilbertMB
