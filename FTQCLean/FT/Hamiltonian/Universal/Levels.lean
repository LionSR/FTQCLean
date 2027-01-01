/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Universal.Inject
import FTQCLean.FT.Hamiltonian.Universal.UnivTower

/-!
# The decoders of the tower of a universal circuit, for every record

The tower of a circuit with feed-forward and magic states (`QHam.jlevelW`): the magic states are
injected at every level, the levels are scheduled, and every waiting step is a location. For every
logical record `κ` a level is a Clifford circuit with a register, its slice at `κ`. This file
composes the decoder of one level with injected magic states (`QHam.exists_injectDecoder`) with
those that absorb the waits (`QHam.isRegDecoder_waitSplit`) and that turn the preparations of idle
qubits back into waits (`QHam.exists_unprepT`), and then the decoders of the levels.

## Main definitions

* `QHam.towerRecW`: the record of the circuit decoded from a record of a level, at the logical
  record `κ`.

## Main statements

* `QHam.regRec_decRecS`: the record decoded from a simulation vanishes off the measurements.
* `QHam.exists_sliceDecoder`: the decoder of one level of the scheduled tower, for every record.
* `QHam.exists_towerSliceDecoder`: **the decoder of `n` levels**, for every record: one isometry
  with junk for all fault paths and all states of the magic register.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eqs. (15.63), (15.67) and (15.91)-(15.96); Section 13.2.
-/

open Matrix Finset

/-! ### The decoded record vanishes off the measurements -/

namespace QHam

open QCoh QRead CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj

section Reg

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)}

/-- The decoder step through a location that is no measurement writes no record. -/
theorem trStepS_reg_of_notMeas (had ph β : L → Bool) (o : Bool) (rX rZ : Site P → Bool)
    (t : TrSt Q L × TrSt Q L) {x : L × CSSTower.Op Q} (hx : ∀ q, x.2 ≠ .meas q) :
    (trStepS P had ph β o rX rZ t x).1.reg = t.1.reg ∧
      (trStepS P had ph β o rX rZ t x).2.reg = t.2.reg := by
  obtain ⟨l, op⟩ := x
  cases op with
  | meas q => exact absurd rfl (hx q)
  | wait q =>
    simp only [trStepS, trStepH]
    split_ifs <;> simp [CSSTower.trEcs_reg, trStep, trGad]
  | _ =>
    simp only [trStepS, trStepH, trStep, CSSTower.trEcs_reg, trGad]
    constructor <;> split_ifs <;> rfl

/-- The decoder writes the record of the measurements only. -/
theorem trackS_reg_of_notMeas (had ph β : L → Bool) (o : Bool) (rX rZ : Site P → Bool) {j : L} :
    ∀ (xs : List (L × CSSTower.Op Q)) (t : TrSt Q L × TrSt Q L),
      (∀ x ∈ xs, x.1 = j → ∀ q, x.2 ≠ .meas q) →
      (trackS P had ph β o rX rZ xs t).1.reg j = t.1.reg j ∧
        (trackS P had ph β o rX rZ xs t).2.reg j = t.2.reg j
  | [], _, _ => ⟨rfl, rfl⟩
  | x :: xs, t, h => by
    simp only [trackS, List.foldl_cons]
    have ih := trackS_reg_of_notMeas had ph β o rX rZ xs (trStepS P had ph β o rX rZ t x)
      fun y hy => h y (List.mem_cons_of_mem _ hy)
    have h1 : (trStepS P had ph β o rX rZ t x).1.reg j = t.1.reg j ∧
        (trStepS P had ph β o rX rZ t x).2.reg j = t.2.reg j := by
      by_cases hj : j = x.1
      · have h2 := trStepS_reg_of_notMeas had ph β o rX rZ t (h x List.mem_cons_self hj.symm)
        exact ⟨congrFun h2.1 j, congrFun h2.2 j⟩
      · exact ATower.trStepS_reg_of_ne had ph β o rX rZ t x hj
    exact ⟨ih.1.trans h1.1, ih.2.trans h1.2⟩

/-- **The record decoded from a simulation is a record of the circuit**: it vanishes off the
measurements. -/
theorem regRec_decRecS (had ph β : L → Bool) (o : Bool) (r : Site P → Bool) :
    regRec P (decRecS P had ph β o r) = decRecS P had ph β o r := by
  funext l
  rw [Bool.eq_iff_iff, regRec_eq_true_iff]
  refine and_iff_right_of_imp fun h => ?_
  by_contra hne
  have h1 := trackS_reg_of_notMeas had ph β o r r (P := P) (j := l) P (⟨0, 0⟩, ⟨0, 0⟩)
    fun x hx hxl q hq => hne ⟨x, hx, hxl, q, hq⟩
  have h2 : decRecS P had ph β o r l = false := by
    unfold decRecS
    split_ifs
    · exact h1.2
    · exact h1.1
  rw [h2] at h
  exact Bool.false_ne_true h

end Reg

/-! ### One level -/

section Level

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

/-- The record of a level decoded from a record of the next level with its waits, at the logical
record `κ`. -/
noncomputable def sliceRec (lv : JLevel A R) (τ : lv.B.L → ℕ) (κ : A.C.L → Bool)
    (r : (lv.nextW τ).B.L → Bool) : lv.B.L → Bool :=
  decRecS lv.fP (lv.hadK κ) (lv.phK κ) lv.B.basis false fun s => r (Sum.inl (Sum.inr s))

/-- The logical record of the next level is that of the decoded record. -/
theorem roK_nextW (lv : JLevel A R) (τ : lv.B.L → ℕ) (κ : A.C.L → Bool)
    (r : (lv.nextW τ).B.L → Bool) : (lv.nextW τ).roK κ r = lv.roK κ (sliceRec lv τ κ r) :=
  rfl

/-- The decoder that absorbs the waits, with the junk not named: for a circuit with a schedule and
every register `inp`. -/
theorem exists_waitDecoder {Out' V : Type} (F : STower.Circuit Out') (τ : F.L → ℕ)
    (hτ : IsSched F.prog τ) (inp : V → (F.Q → F2) → ℂ) :
    ∃ (J : Type) (_ : Fintype J)
      (Dec : (Cfg (wfill F τ).L (wfill F τ).Q → ℂ) →ₗ[ℂ] (Cfg F.L F.Q × J → ℂ)),
      IsRegDecoder (wfill F τ) F inp inp (fun Φ => Φ.image (wattr F.prog τ))
        (fun r l => r (Sum.inl l)) J Dec :=
  ⟨_, inferInstance, _, (isRegDecoder_waitSplit F τ hτ).comap inp⟩

/-- **The decoder of one level of the scheduled tower of a universal circuit** (Gottesman,
Lemma 15.7 with Section 13.2), at every logical record `κ`: one isometry with junk for all fault
paths and all states of the magic register. The bad locations do not depend on `κ`. -/
theorem exists_sliceDecoder {lv : JLevel A R} (hg : JGood A lv) {τ : lv.B.L → ℕ}
    (hτ : IsSched lv.next.B.prog (lv.injTime τ)) (σ : Matrix (R → F2) (R → F2) ℂ)
    (κ : A.C.L → Bool) :
    ∃ (J : Type) (_ : Fintype J)
      (Dec : (Cfg (lv.nextW τ).B.L (lv.nextW τ).B.Q → ℂ) →ₗ[ℂ] (Cfg lv.B.L lv.B.Q × J → ℂ)),
      IsRegDecoder (((lv.nextW τ).toI σ).slice κ) ((lv.toI σ).slice κ)
        (inpR (lv.nextW τ).ι) (inpR lv.ι) (jbadW lv τ) (sliceRec lv τ κ) J Dec := by
  set E := (lv.toI σ).slice κ with hE
  have hP : PrepFirstS (Set.range lv.ι) (fixT E lv.regT).prog := by
    rw [← lv.coe_regT]
    exact prepFirstS_fixP lv.range_subset_regT (hg.pf κ).prepFirst
  have hwl : ∀ r, FirstOn (lv.ι r) (lv.wl r) (fixT E lv.regT).prog := fun r =>
    firstOn_fixP (lv.mem_regT r) (hg.first r)
  obtain ⟨J, hJ, D, hD⟩ := exists_injectDecoder (E := fixT E lv.regT) hg.inj hP hwl
  obtain ⟨U, hU⟩ := exists_unprepT E lv.regT lv.range_subset_regT (hg.pf κ)
  have hU' := hU.comap fun φ : (R → F2) → ℂ =>
    ⟨inpR lv.ι φ, zeroOff_inpR (fun r => lv.mem_regT r) φ⟩
  obtain ⟨I, hI, D₀, hW⟩ := exists_waitDecoder ((lv.next.toI σ).slice κ) (lv.injTime τ) hτ
    (inpR lv.next.ι)
  have h := (hW.comp hD).comp hU'
  refine ⟨_, inferInstance, _, ⟨⟨h.isRec.1, fun p q hq => (h.isRec.2 p q hq).trans ?_⟩,
    fun φ Φ ξ hξ => h.mem φ Φ ξ hξ⟩⟩
  exact regRec_decRecS (P := lv.fP) _ _ _ _ _

end Level

/-! ### The levels -/

section Tower

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

/-- **The record of the circuit decoded from a record of the level `n`**, at the logical record
`κ`. -/
noncomputable def towerRecW (M : MagicIn A R) (κ : A.C.L → Bool) :
    (n : ℕ) → ((jlevelW M n).B.L → Bool) → (jlevel M 0).B.L → Bool
  | 0, r => fun l => r (Sum.inl l)
  | n + 1, r => towerRecW M κ n (sliceRec (jlevelW M n) (jtimeW M n) κ r)

/-- The logical record of the level `n` is the decoded record of the circuit. -/
theorem roK_eq_towerRecW (M : MagicIn A R) (κ : A.C.L → Bool) :
    ∀ (n : ℕ) (r : (jlevelW M n).B.L → Bool), (jlevelW M n).roK κ r = towerRecW M κ n r
  | 0, _ => rfl
  | n + 1, r => roK_eq_towerRecW M κ n (sliceRec (jlevelW M n) (jtimeW M n) κ r)

/-- **The decoder of `n` levels of the tower of a universal circuit** (Gottesman, Lemma 15.7
iterated, eqs. (15.91)-(15.96), with Section 13.2), at every logical record `κ`: one isometry with
junk, for all fault paths and all states `φ` of the magic register, which maps the fault runs of the
level `n` at `κ` from the state `φ` of the encoder inputs to combinations of fault runs of the
circuit at `κ` from the magic register `φ`, with faults at the bad locations only, and the records
to the decoded records. The bad locations do not depend on `κ`. -/
theorem exists_towerSliceDecoder (M : MagicIn A R) (σ : Matrix (R → F2) (R → F2) ℂ)
    (κ : A.C.L → Bool) : ∀ n : ℕ, ∃ (J : Type) (_ : Fintype J)
      (Dec : (Cfg (jlevelW M n).B.L (jlevelW M n).B.Q → ℂ) →ₗ[ℂ]
        (Cfg (jlevel M 0).B.L (jlevel M 0).B.Q × J → ℂ)),
      IsRegDecoder (((jlevelW M n).toI σ).slice κ) (((jlevel M 0).toI σ).slice κ)
        (inpR (jlevelW M n).ι) (inpR (jlevel M 0).ι) (jbadToW M n) (towerRecW M κ n) J Dec
  | 0 => exists_waitDecoder (((jlevel0 M).toI σ).slice κ) (seqTime (jlevel0 M).B)
      (isSched_seqTime (jlevel0 M).B) (inpR (jlevel0 M).ι)
  | n + 1 => by
    obtain ⟨J₁, _, D₁, h₁⟩ := exists_sliceDecoder (jgood_levelW M n) (isSched_injTime M n) σ κ
    obtain ⟨J₂, _, D₂, h₂⟩ := exists_towerSliceDecoder M σ κ n
    exact ⟨_, inferInstance, _, h₁.comp h₂⟩

end Tower

end QHam
