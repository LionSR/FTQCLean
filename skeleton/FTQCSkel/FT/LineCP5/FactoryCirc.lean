/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.LineCP5.FactoryA
import FTQCSkel.FT.LineCP5.MagicTolerant
import FTQCLean.FT.Tower.BaconShor5InjectTower
/-!
# Circuits with magic slots, and rounds of distillation feeding them

Gottesman, Section 13.4. A circuit of the universal class that consumes magic states is
described with its *slots*: input qubits that must hold `|Y⟩` or `|A⟩`, every other qubit being
prepared by the circuit. Since no Pauli correction exists in the class, a slot may hold
`Z^f |Y⟩` or `Z^f |A⟩`: the bases and the readout of the circuit are functions of the frame bits
`f` of its slots (`FCirc`). One round of distillation (`FCirc.distill`) puts a round
`BS5Fac.yProg` in front of every slot `|Y⟩` and a round `BS5Fac.aProg` in front of every slot
`|A⟩`, the frame bits of the old slots being read from the records of the rounds; the slots of
the new circuit are the inputs of the rounds. `FCirc.rounds r` iterates.

## Main definitions

* `BS5Fac.FCirc`, `FCirc.inVec`, `FCirc.WF`, `FCirc.toU` (the universal circuit on exact
  magic states).
* `FCirc.lawOn`, `FCirc.Tol 𝔅 P`: the outcome distribution is `P` when the slots outside a
  set `B` of `𝔅` hold their magic states with the frame bits told to the circuit, whatever the
  slots of `B` hold.
* `FCirc.distill`, `FCirc.rounds`, `FCirc.cells`, `FCirc.badR` (the slots of the consumer
  whose tree of rounds has more than one bad input at some round, recursively).

## Main statements

* `FCirc.Tol.distill` (**one round**): if the circuit tolerates the sets of bad slots of `𝔅`,
  the circuit with one round of distillation tolerates the sets of bad inputs for which the
  rounds with more than one bad input form a set of `𝔅`.
* `FCirc.Tol.rounds`: the same for `r` rounds.
* `FCirc.WF.distill`: a round keeps the circuit well formed.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 13.4.
-/

open Finset Matrix
open CSSTower (Op Fault kprod qrec bf)
open BS5Tower (UCirc cellBad)

set_option synthInstance.maxSize 1024

namespace BS5Fac

/-- **A circuit with magic slots**: qubits, a program of CSS locations with distinct labels,
slots `|Y⟩` and `|A⟩` on distinct qubits, and bases, time order and readout that depend on the
frame bits of the slots. -/
structure FCirc (Out : Type) where
  /-- The qubits. -/
  Q : Type
  /-- The labels of the locations. -/
  L : Type
  /-- The slots `|Y⟩`. -/
  Y : Type
  /-- The slots `|A⟩`. -/
  A : Type
  [fintypeQ : Fintype Q]
  [decEqQ : DecidableEq Q]
  [fintypeL : Fintype L]
  [decEqL : DecidableEq L]
  [fintypeY : Fintype Y]
  [decEqY : DecidableEq Y]
  [fintypeA : Fintype A]
  [decEqA : DecidableEq A]
  /-- The locations, in the order in which they act. -/
  prog : List (L × Op Q)
  /-- Distinct locations have distinct labels. -/
  nodup : (prog.map Prod.fst).Nodup
  /-- Every label is the label of a location. -/
  complete : ∀ l : L, l ∈ prog.map Prod.fst
  /-- The qubit of a slot. -/
  sq : Y ⊕ A → Q
  /-- Distinct slots are distinct qubits. -/
  sq_inj : Function.Injective sq
  /-- The bases, on the frame bits of the slots and the record. -/
  bas : (Y ⊕ A → Bool) → (L → Bool) → L → Bool
  /-- The time order of the decisions. -/
  rk : L → ℕ
  /-- The readout, on the frame bits of the slots and the record. -/
  ro : (Y ⊕ A → Bool) → (L → Bool) → Out

attribute [instance] FCirc.fintypeQ FCirc.decEqQ FCirc.fintypeL FCirc.decEqL FCirc.fintypeY
  FCirc.decEqY FCirc.fintypeA FCirc.decEqA

variable {Out : Type}

namespace FCirc

/-- The slots. -/
abbrev S (F : FCirc Out) : Type := F.Y ⊕ F.A

/-- The kind of a slot: `false` for `|Y⟩`, `true` for `|A⟩`. -/
def kind (F : FCirc Out) : F.S → Bool := Sum.elim (fun _ => false) fun _ => true

open Classical in
/-- **The input of a circuit with slots**: the vectors `w` on the slots, `|0⟩` elsewhere. -/
noncomputable def inVec (F : FCirc Out) (w : F.S → F2 → ℂ) (σ : F.Q → F2) : ℂ :=
  (∏ s, w s (σ (F.sq s))) * if ∀ q, q ∉ Set.range F.sq → σ q = 0 then 1 else 0

/-- The exact magic states, without frame. -/
noncomputable def w0 (F : FCirc Out) (s : F.S) : F2 → ℂ := magZ (F.kind s) false

/-- **A well-formed circuit with slots**: the program is in time order, the bases are causal,
and the first location on every qubit that is not a slot prepares it. -/
structure WF (F : FCirc Out) : Prop where
  sorted : F.prog.Pairwise fun x y => F.rk x.1 ≤ F.rk y.1
  causal : ∀ f r r' s, (∀ j, F.rk j < F.rk s → r j = r' j) → F.bas f r s = F.bas f r' s
  fresh : ∀ q, q ∉ Set.range F.sq → BS5Inj.FirstPrep F.prog q

/-- **The outcome distribution on the slot vectors `w`** with the frame bits `f` told to the
circuit: the sum of the squared norms of the branches with the outcome `x` (not normalized). -/
noncomputable def lawOn [DecidableEq Out] (F : FCirc Out) (f : F.S → Bool) (w : F.S → F2 → ℂ)
    (x : Out) : ℝ :=
  ∑ r : F.L → Bool, if F.ro f r = x then
    ∑ m : F.L → Bool, if qrec (F.bas f r) 0 F.prog m = r then
      ∑ σ, ‖(kprod (F.bas f r) 0 F.prog m *ᵥ F.inVec w) σ‖ ^ 2 else 0 else 0

/-- **The circuit tolerates the sets of bad slots of `𝔅`, with the outcome distribution `P`**:
when the slots outside a set `B` of `𝔅` hold their magic states with the frame bits `f` told to
the circuit, whatever the slots of `B` hold, the outcome distribution is `P` (times the squared
norm of the input). -/
def Tol [DecidableEq Out] (F : FCirc Out) (𝔅 : Finset F.S → Prop) (P : Out → ℝ) : Prop :=
  ∀ B, 𝔅 B → ∀ (f : F.S → Bool) (w : F.S → F2 → ℂ),
    (∀ s, s ∉ B → w s = magZ (F.kind s) (f s)) →
    ∀ x, F.lawOn f w x = P x * ∑ σ, ‖F.inVec w σ‖ ^ 2

-- SKEL unit=g15.lf_feed size=S route=sum_norm of a product vector; ∑ ‖magZ k false a‖ ^ 2 = 1
/-- The input with exact magic states is a unit vector. -/
theorem isDensity_rho0 (F : FCirc Out) :
    MTower.IsDensity (vecMulVec (F.inVec F.w0) (star (F.inVec F.w0))) := by
  sorry

/-- **The universal circuit of a circuit with slots**, on exact magic states without frame. -/
noncomputable def toU (F : FCirc Out) (hF : F.WF) : UCirc Out where
  C :=
    { Q := F.Q
      L := F.L
      prog := F.prog
      nodup := F.nodup
      complete := F.complete
      basis := fun _ => false
      readout := F.ro fun _ => false }
  bas := F.bas fun _ => false
  rk := F.rk
  causal :=
    { sorted := hF.sorted
      bas := fun ρ ρ' s h => hF.causal _ ρ ρ' s h }
  ρ := vecMulVec (F.inVec F.w0) (star (F.inVec F.w0))
  hρ := F.isDensity_rho0

/-! ### One round of distillation -/

section Distill

variable (F : FCirc Out)

/-- The qubits after a round: the old ones, and the code qubits and inputs of every round. -/
abbrev DQ : Type := F.Q ⊕ (F.Y × (Fin 7 ⊕ Fin 7) ⊕ F.A × (Fin 15 ⊕ Fin 15 ⊕ Fin 15))

/-- The labels after a round. -/
abbrev DL : Type := F.L ⊕ (F.Y × YLoc ⊕ F.A × ALoc)

/-- The slots `|Y⟩` after a round: the inputs of the rounds `|Y⟩` and the inputs `|Y⟩` of the
rounds `|A⟩`. -/
abbrev DY : Type := F.Y × Fin 7 ⊕ F.A × Fin 15

/-- The slots `|A⟩` after a round. -/
abbrev DA : Type := F.A × Fin 15

/-- The qubits of the round of the slot `y`: its output is the qubit of the slot. -/
def yEmb (y : F.Y) : YQ → F.DQ
  | none => .inl (F.sq (.inl y))
  | some n => .inr (.inl (y, n))

/-- The qubits of the round of the slot `a`. -/
def aEmb (a : F.A) : AQ → F.DQ
  | none => .inl (F.sq (.inr a))
  | some n => .inr (.inr (a, n))

theorem yEmb_injective (y : F.Y) : Function.Injective (F.yEmb y) := by
  rintro (_ | n) (_ | n') h <;> simp_all [yEmb]

theorem aEmb_injective (a : F.A) : Function.Injective (F.aEmb a) := by
  rintro (_ | n) (_ | n') h <;> simp_all [aEmb]

/-- The rounds, in the order in which they act. -/
noncomputable def blocks : List F.S :=
  (List.finRange (Fintype.card F.S)).map (Fintype.equivFin F.S).symm

/-- The program of the round of a slot. -/
def blockProg : F.S → List (F.DL × Op F.DQ)
  | .inl y => yProg.map fun x =>
      (.inr (.inl (y, x.1)), x.2.map (F.yEmb y) (F.yEmb_injective y))
  | .inr a => aProg.map fun x =>
      (.inr (.inr (a, x.1)), x.2.map (F.aEmb a) (F.aEmb_injective a))

/-- **The program after a round**: the rounds of all slots, then the old program. -/
noncomputable def dprog : List (F.DL × Op F.DQ) :=
  F.blocks.flatMap F.blockProg ++
    F.prog.map fun x => (.inl x.1, x.2.map Sum.inl Sum.inl_injective)

/-- The qubits of the slots after a round. -/
def dsq : F.DY ⊕ F.DA → F.DQ
  | .inl (.inl (y, i)) => .inr (.inl (y, .inr i))
  | .inl (.inr (a, i)) => .inr (.inr (a, .inr (.inr i)))
  | .inr (a, i) => .inr (.inr (a, .inr (.inl i)))

/-- The old slot behind a new slot. -/
def parD : F.DY ⊕ F.DA → F.S
  | .inl (.inl (y, _)) => .inl y
  | .inl (.inr (a, _)) => .inr a
  | .inr (a, _) => .inr a

/-- **The frame bits of the old slots**, from the frame bits of the new slots and the records
of the rounds. -/
def dfr (f : F.DY ⊕ F.DA → Bool) (r : F.DL → Bool) : F.S → Bool
  | .inl y => yFrame (fun i => f (.inl (.inl (y, i)))) fun l => r (.inr (.inl (y, l)))
  | .inr a => aFrame (fun i => f (.inr (a, i))) (fun i => f (.inl (.inr (a, i))))
      fun l => r (.inr (.inr (a, l)))

/-- The bases after a round: those of the rounds, and the old ones on the frame bits of the
outputs of the rounds. -/
def dbas (f : F.DY ⊕ F.DA → Bool) (r : F.DL → Bool) : F.DL → Bool
  | .inl l => F.bas (F.dfr f r) (fun l => r (.inl l)) l
  | .inr (.inl (_, l)) => yBas l
  | .inr (.inr (a, l)) => aBas (fun l' => r (.inr (.inr (a, l')))) l

/-- The time order after a round: the rounds one after the other, then the old locations. -/
noncomputable def drk : F.DL → ℕ
  | .inl l => F.rk l + 2 * Fintype.card F.S
  | .inr (.inl (y, _)) => 2 * (Fintype.equivFin F.S (.inl y)).val
  | .inr (.inr (a, l)) => 2 * (Fintype.equivFin F.S (.inr a)).val + aStage l

-- SKEL unit=g15.lf_feed size=S route=labels of distinct rounds differ; yProg, aProg by decide
/-- The locations after a round have distinct labels. -/
theorem nodup_dprog : (F.dprog.map Prod.fst).Nodup := by
  sorry

-- SKEL unit=g15.lf_feed size=S route=cases on the label; blocks lists every slot
/-- Every label after a round is the label of a location. -/
theorem complete_dprog (l : F.DL) : l ∈ F.dprog.map Prod.fst := by
  sorry

theorem dsq_injective : Function.Injective F.dsq := by
  rintro ((⟨y, i⟩ | ⟨a, i⟩) | ⟨a, i⟩) ((⟨y', i'⟩ | ⟨a', i'⟩) | ⟨a', i'⟩) h <;>
    simp_all [dsq]

/-- **One round of distillation in front of every slot** (Gottesman, Section 13.4): a round
`yProg` for every slot `|Y⟩`, a round `aProg` for every slot `|A⟩`, then the circuit, which
reads the frame bits of its slots from the records of the rounds. The slots of the new circuit
are the inputs of the rounds. -/
noncomputable def distill : FCirc Out where
  Q := F.DQ
  L := F.DL
  Y := F.DY
  A := F.DA
  prog := F.dprog
  nodup := F.nodup_dprog
  complete := F.complete_dprog
  sq := F.dsq
  sq_inj := F.dsq_injective
  bas := F.dbas
  rk := F.drk
  ro f r := F.ro (F.dfr f r) fun l => r (.inl l)

/-- **The round that a new slot feeds**: the old slot behind it. -/
noncomputable def par (s : (distill F).S) : F.S := F.parD s

/-- **The inputs of the round of a slot**: seven for a slot `|Y⟩`, thirty for a slot `|A⟩`. -/
noncomputable def cells (s : F.S) : Finset (distill F).S := univ.filter fun s' => F.par s' = s

theorem cells_disjoint (a b : F.S) (h : a ≠ b) : Disjoint (F.cells a) (F.cells b) := by
  refine Finset.disjoint_left.mpr fun s ha hb => h ?_
  rw [cells, mem_filter] at ha hb
  exact ha.2.symm.trans hb.2

-- SKEL unit=g15.lf_feed size=S route=the fibres of par are images of Fin 7, Fin 15 ⊕ Fin 15
/-- A round has at most thirty inputs. -/
theorem card_cells_le (s : F.S) : #(F.cells s) ≤ 30 := by
  sorry

end Distill

-- SKEL unit=g15.lf_feed size=M route=ranks 2 idx + stage < 2 card ≤ old; aBas reads mA of stage 0
/-- **A round keeps the circuit well formed.** -/
theorem WF.distill {F : FCirc Out} (hF : F.WF) : F.distill.WF := by
  sorry

-- SKEL unit=g15.lf_feed size=L route=kprod dprog = old ∘ rounds; yblock_spec, ablock_spec; ∑ norms
/-- **One round of distillation** (Gottesman, Section 13.4). If the circuit tolerates the sets
of bad slots of `𝔅`, then the circuit with one round of distillation tolerates every set `B'`
of bad inputs such that the rounds with more than one bad input form a set of `𝔅`: a round
with at most one bad input gives its magic state with the frame bit of its record, and the
rounds preserve the norm summed over their branches. -/
theorem Tol.distill [DecidableEq Out] {F : FCirc Out} {𝔅 : Finset F.S → Prop} {P : Out → ℝ}
    (h : F.Tol 𝔅 P) :
    F.distill.Tol (fun B' => 𝔅 (cellBad F.cells (fun _ => 1) B')) P := by
  sorry


/-! ### Rounds -/

/-- **`r` rounds of distillation** in front of the slots. -/
noncomputable def rounds : ℕ → FCirc Out → FCirc Out
  | 0, F => F
  | r + 1, F => rounds r F.distill

/-- **The bad slots of the consumer** for a set of bad raw inputs, after `r` rounds: the slots
whose round has more than one bad input, the inputs of a round being bad in the same sense
one round earlier. -/
noncomputable def badR : (r : ℕ) → (F : FCirc Out) → Finset (rounds r F).S → Finset F.S
  | 0, _, B => B
  | r + 1, F, B => cellBad F.cells (fun _ => 1) (badR r F.distill B)

theorem WF.rounds : ∀ (r : ℕ) {F : FCirc Out}, F.WF → (rounds r F).WF
  | 0, _, hF => hF
  | r + 1, _, hF => WF.rounds r hF.distill

/-- **`r` rounds of distillation**: if the circuit tolerates the sets of bad slots of `𝔅`, the
circuit with `r` rounds tolerates every set of bad raw inputs whose bad slots of the consumer
form a set of `𝔅`. -/
theorem Tol.rounds [DecidableEq Out] :
    ∀ (r : ℕ) {F : FCirc Out} {𝔅 : Finset F.S → Prop} {P : Out → ℝ},
      F.Tol 𝔅 P → (rounds r F).Tol (fun B => 𝔅 (badR r F B)) P
  | 0, _, _, _, h => h
  | r + 1, _, _, _, h => Tol.rounds r h.distill

end FCirc

end BS5Fac
