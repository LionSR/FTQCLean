/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.BiasedDirect.CellSlots
import FTQCLean.FT.Threshold.BiasedDirect.DirectBlock

/-!
# The encoded circuit with direct parity measurements

A CSS circuit `D` is encoded with Bell pairs of level `j` on blocks of the repetition code. For
every location of `D` and every address of the code of level `j` there is one place. Its blocks are
those of the location (`BiasedDirect.homeOf`); two parities of them are measured several times, and
then all blocks are measured in the basis `X` (`BiasedDirect.cellCirc`). The decoder is the one of
the Fibonacci scheme on the majorities of the records. For fixed faults the outcome has the law of
the outcome of `D` with the faults made by the errors of the tests
(`BiasedDirect.lawOf_directEncode`).

## Main definitions

* `BiasedDirect.cellCirc`, `BiasedDirect.directEncode`: the circuit of a place, and the encoded
  circuit.
* `BiasedDirect.cellBit`: the error of a test at one place.

## Main statements

* `BiasedDirect.outcome_directEncode`, `BiasedDirect.lawOf_directEncode`: the outcome and its law.

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Section V and Appendix D; P. Aliferis and J. Preskill, *Fibonacci scheme for
fault-tolerant quantum computation*, arXiv:0809.5063, Section III; D. Gottesman, *Surviving as a
Quantum Computer in a Classical World* (draft of 31 March 2026), Section 15.5.
-/

open Finset CSSTower

namespace BiasedDirect

open FibonacciScheme

/-! ### The circuit -/

/-- The labels of the locations at a place. -/
abbrev CellL (t u : ℕ) : Type := Lab Slot Bool (2 * t + 1) (2 * u + 1)

/-- **The circuit of a place**: `2 u + 1` measurements of each of the two parities of blocks of
`2 t + 1` qubits, and the measurement of all qubits in the basis `X`. -/
noncomputable abbrev cellCirc (t u : ℕ) : Circuit Unit :=
  parCirc (2 * t + 1) (2 * u + 1) cellPar (fun _ => false) (fun _ => true)
    (univ : Finset Slot).toList (nodup_toList _) fun _ => mem_toList.mpr (mem_univ _)

section Encode

variable {Out : Type} (D : Circuit Out) {j t u : ℕ}

/-- The place and the slot of a block of a Bell pair. -/
noncomputable def encSlot (x : Σ _ : D.L × Bool, Bool × Addr j) : (Addr j × D.L) × Slot :=
  ((x.2.2, (homeOf D (x.1, x.2.1)).1), (homeOf D (x.1, x.2.1)).2)

theorem encSlot_injective : Function.Injective (encSlot D (j := j)) := by
  rintro ⟨i, h, a⟩ ⟨i', h', a'⟩ he
  have h1 := Prod.ext_iff.mp he
  have h2 := Prod.ext_iff.mp h1.1
  obtain rfl : a = a' := h2.1
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (homeOf_injective D (Prod.ext h2.2 h1.2))
  rfl

/-- **The records of the tests**: the majority of the measurements of a parity, and the sum of the
majorities of measured blocks. -/
noncomputable def cellRec (r : (Addr j × D.L) × CellL t u → Bool) (m : Bool) (l : D.L) (s : Bool)
    (a : Addr j) : Bool :=
  bif m then ((testPos (cellAt D l).2.1 (D.basis l ^^ m) s).map fun p =>
    recM r (a, l) (slotOf (cellAt D l).2.1 (D.basis l) p)).sum
  else recV r (a, l) (parLab (cellAt D l).2.1 (D.basis l) s)

/-- The locations of the encoded circuit, if `L` are those of an attempt at a Bell pair. -/
abbrev DirEncL (j M t u : ℕ) (L : Type) : Type :=
  (Σ _ : D.L × Bool, Fin (M + 1) × L) ⊕ ((Addr j × D.L) × CellL t u)

instance {M : ℕ} {L : Type} [DecidableEq L] : DecidableEq (DirEncL D j M t u L) :=
  instDecidableEqSum

variable (B : SelectCircuit (Bool × Frame j)) (out : (Bool × Addr j) × Fin (2 * t + 1) → B.Q)
  (M u : ℕ)

/-- **The encoded circuit**: two Bell pairs of level `j` for every location of `D`, each prepared by
`B` in `M + 1` attempts, the circuits of the places, and the decoder. -/
noncomputable abbrev directEncode : SelectCircuit Out :=
  SelectCircuit.compose (fun _ : D.L × Bool => B) (fun _ => out) (fun _ o => o.1)
    ((cellCirc t u).transversal (Addr j × D.L) fun r => decoder D (cellRec D r))
      (blkSlot (encSlot D)) M

variable {B out M u} {L : Type}

/-! ### The errors of the tests -/

/-- The error of the record of a block at a place: that of the majority, and the flips of the
ancillas by the other blocks. -/
noncomputable def slotErr (F : CellL t u → Fault) (e : Slot → LErr (2 * t + 1)) (b : Slot) : Bool :=
  failZ cellPar (fun _ => false) F b (e b) +
    ∑ z, cellPar z b * pre (ancZ cellPar F z) (univ : Finset Slot).toList b

/-- **The error of a test at one place**, for the faults `F` at the places and the errors `E` of the
blocks. -/
noncomputable def cellBit (F : (Addr j × D.L) × CellL t u → Fault)
    (E : (Addr j × D.L) × Slot → LErr (2 * t + 1)) (m : Bool) (l : D.L) (s : Bool) (a : Addr j) :
    Bool :=
  active (cellAt D l).2.1 (D.basis l ^^ m) s &&
    bif m then ((testPos (cellAt D l).2.1 (D.basis l ^^ m) s).map fun p =>
      slotErr (fun x => F ((a, l), x)) (fun b => E ((a, l), b))
        (slotOf (cellAt D l).2.1 (D.basis l) p)).sum
    else voteX cellPar (fun x => F ((a, l), x)) (parLab (cellAt D l).2.1 (D.basis l) s)

variable {acc : (B.L → Fault) → Bool} {N : (B.L → Fault) → Bool → Bool → Noise j}
  {cb : (B.L → Fault) → (B.L → Bool) → Bool → Bool}
  {e : (B.L → Fault) → Bool × Addr j → LErr (2 * t + 1)}

/-- The errors of the blocks of the chosen Bell pairs at the places. -/
noncomputable def encE (acc : (L → Fault) → Bool)
    (e : (L → Fault) → Bool × Addr j → LErr (2 * t + 1)) (F : DirEncL D j M t u L → Fault) :
    (Addr j × D.L) × Slot → LErr (2 * t + 1) :=
  stageE (encSlot D) (fun _ => acc) (fun _ => e) F

/-- The slot of a half of a Bell pair is the slot of a position. -/
theorem slotOf_ne_of_homeOf {v : (D.L × Bool) × Bool} {l : D.L} {b : Slot}
    (hv : homeOf D v = (l, b)) : ¬∀ p, slotOf (cellAt D l).2.1 (D.basis l) p ≠ b := by
  intro hb
  have h2 := Prod.ext_iff.mp hv
  refine hb (posOf D v).2 (Eq.trans ?_ h2.2)
  exact congrArg (fun k => slotOf (cellAt D k).2.1 (D.basis k) (posOf D v).2) h2.1.symm

/-- **The shifts of the blocks of a test cancel** up to the flips of the ancillas. -/
theorem sum_shiftZ {op : Op D.Q} {b s : Bool} (h : active op (!b) s = true) (F : CellL t u → Fault)
    (ω : CellL t u → Bool) :
    ((testPos op (!b) s).map fun p => shiftZ cellPar (univ : Finset Slot).toList F ω
      (slotOf op b p)).sum = ((testPos op (!b) s).map fun p => ∑ z, cellPar z (slotOf op b p) *
        pre (ancZ cellPar F z) (univ : Finset Slot).toList (slotOf op b p)).sum := by
  have h1 : ∀ z, ((testPos op (!b) s).map fun p =>
      cellPar z (slotOf op b p) * tapeZ F ω z).sum = 0 := fun z => by
    rw [List.sum_map_mul_right, sum_testPos_cellPar h z, zero_mul]
  simp only [shiftZ, mul_add, Fintype.sum_bool, List.sum_map_add, h1]
  ring

/-- **The records of a test at one place** are the values `X` of its blocks and the error of the
test, if the slots without block hold the value zero. -/
theorem cellRec_add {F : (Addr j × D.L) × CellL t u → Fault}
    {E : (Addr j × D.L) × Slot → LErr (2 * t + 1)} {ω : CellL t u → Bool}
    {rec : (Addr j × D.L) × CellL t u → Bool} {X : Bool → Slot → Bool} {m : Bool} {l : D.L}
    {s : Bool} {a : Addr j} (ha : active (cellAt D l).2.1 (D.basis l ^^ m) s = true)
    (hX : ∀ b, (∀ p, slotOf (cellAt D l).2.1 (D.basis l) p ≠ b) → X false b = 0)
    (hV : ∀ z k, rec ((a, l), .read z k) =
      ∑ b, cellPar z b * X false b + roundX cellPar (fun x => F ((a, l), x)) z k)
    (hM : ∀ b, recM rec (a, l) b = X true b +
      shiftZ cellPar (univ : Finset Slot).toList (fun x => F ((a, l), x)) ω b +
        failZ cellPar (fun _ => false) (fun x => F ((a, l), x)) b (E ((a, l), b))) :
    cellRec D rec m l s a + ((testPos (cellAt D l).2.1 (D.basis l ^^ m) s).map fun p =>
      X m (slotOf (cellAt D l).2.1 (D.basis l) p)).sum = cellBit D F E m l s a := by
  rw [cellBit, ha, Bool.true_and]
  cases m
  · rw [Bool.xor_false] at ha ⊢
    have h1 := sum_cellPar ha hX
    have h2 : recV rec (a, l) (parLab (cellAt D l).2.1 (D.basis l) s) =
        ∑ b, cellPar (parLab (cellAt D l).2.1 (D.basis l) s) b * X false b +
          voteX cellPar (fun x => F ((a, l), x)) (parLab (cellAt D l).2.1 (D.basis l) s) := by
      rw [recV, voteX, ← BiasedRep.maj_const_add]
      exact congrArg (BitTower.maj u) (funext fun k => hV _ k)
    change recV rec (a, l) _ + _ = voteX _ _ _
    rw [h2, h1]
    grind
  · rw [Bool.xor_true] at ha ⊢
    have h1 := sum_shiftZ D ha (fun x => F ((a, l), x)) ω
    change ((testPos _ (D.basis l ^^ true) s).map _).sum + _ =
      ((testPos _ (D.basis l ^^ true) s).map _).sum
    rw [Bool.xor_true]
    simp only [slotErr, hM, List.sum_map_add, h1]
    grind

/-- **The outcome of the encoded circuit**: that of `D` with the errors of the tests as faults and
the values of the Bell pairs as tape. -/
theorem outcome_directEncode (hB : IsRepBell B out acc N cb e)
    (F : DirEncL D j M t u B.L → Fault) (ω : DirEncL D j M t u B.L → Bool) :
    (directEncode D B out M u).outcome F ω = D.outcome (trackF D (errAt D
      (fun i => N (partGot (fun _ => acc) F F i)) fun m l s =>
        leafN (cellBit D (fun x => F (Sum.inr x)) (encE D acc e F) m l s)))
          (tapeAt D (blkVal D cb acc F ω)) := by
  choose w hw hc using fun i => hB.bits (partGot (fun _ => acc) F F i)
    (partGot (fun _ => acc) F ω i)
  obtain ⟨X, rec, hX, hX0, -, hout, hV, hM, -⟩ := stage_bits (S := fun _ : D.L × Bool => B)
    (out := fun _ => out) (ok := fun _ x => x.1) (M := M) (rd := fun r => decoder D (cellRec D r))
    (r := 2 * u + 1) (P := cellPar) (fr := fun _ => false) (mxd := fun _ => true)
    (bs := encSlot D) (nodup_toList (univ : Finset Slot)) (fun _ => mem_toList.mpr (mem_univ _))
    (encSlot_injective D) (fun _ => rfl) (fun _ => hB.ne_nil) (fun _ => acc) (fun _ => hB.accept)
    (fun _ => e) F ω hw
  have hX1 : ∀ m a x, x ∉ Set.range (homeOf D) → X m ((a, x.1), x.2) = 0 := fun m a x hx => by
    refine hX0 m _ ?_ rfl
    rintro ⟨⟨i, h, a'⟩, he⟩
    have h1 := Prod.ext_iff.mp he
    exact hx ⟨(i, h), Prod.ext (Prod.ext_iff.mp h1.1).2 h1.2⟩
  refine hout.trans (outcome_decoder D (X := fun m x => Sum.elim (fun _ => 0)
    (fun v => X m ((x.1, (homeOf D v).1), (homeOf D v).2)) x.2)
    (N := fun i => N (partGot (fun _ => acc) F F i))
    (c := fun m i => cb (partGot (fun _ => acc) F F i) (partGot (fun _ => acc) F ω i) m)
    (fun _ _ _ => rfl) (fun m i h => (hc i m h).congr (fun a => ?_) rfl rfl)
      fun m l s ha => (Carries.leaf
        (cellBit D (fun x => F (Sum.inr x)) (encE D acc e F) m l s)).congr (fun a => ?_) rfl rfl)
  · exact congrArg (· + _) (hX m i (h, a))
  have hs : ((testBlk (cellAt D l) (D.basis l ^^ m) s).map fun v => Sum.elim (fun _ => 0)
      (fun v => X m ((a, (homeOf D v).1), (homeOf D v).2)) v).sum =
        ((testPos (cellAt D l).2.1 (D.basis l ^^ m) s).map fun p =>
          X m ((a, l), slotOf (cellAt D l).2.1 (D.basis l) p)).sum := by
    rw [testBlk_eq_map, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun p hp =>
      (slot_of_mem_testPos D (X := fun x => X m ((a, x.1), x.2)) (hX1 m a) hp).symm)
  refine (congrArg (_ + ·) hs).trans (cellRec_add D (X := fun m b => X m ((a, l), b))
    (ω := fun x => ω (.inr ((a, l), x))) ha (fun b hb => hX1 false a (l, b) ?_) (hV (a, l))
      fun b => hM (a, l) b rfl)
  rintro ⟨v, hv⟩
  exact slotOf_ne_of_homeOf D hv hb

/-- **The law of the outcome of the encoded circuit** for fixed faults is the law of the outcome of
`D` with the faults made by the errors of the tests. -/
theorem lawOf_directEncode [DecidableEq Out] (hB : IsRepBell B out acc N cb e)
    (F : DirEncL D j M t u B.L → Fault) :
    lawOf ((directEncode D B out M u).outcome F) = lawOf (D.outcome (trackF D (errAt D
      (fun i => N (partGot (fun _ => acc) F F i)) fun m l s =>
        leafN (cellBit D (fun x => F (Sum.inr x)) (encE D acc e F) m l s)))) :=
  (congrArg lawOf (funext (outcome_directEncode D hB F))).trans (lawOf_track D hB.flip F _)

end Encode

end BiasedDirect
