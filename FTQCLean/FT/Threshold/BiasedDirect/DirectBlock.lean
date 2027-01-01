/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.BiasedDirect.StageBits
import FTQCLean.FT.Threshold.Fibonacci.BlockGood

/-!
# Block teleportation by parity measurements

Block teleportation prepares a Bell pair of level `j + 1` from twelve pairs of level `j`, which form
three pairs of blocks of level `j + 1`. In the Fibonacci scheme each pair of blocks is coupled by
`CNOT`s, and the two blocks of the first pair are teleported through the other two
(`FibonacciScheme.blockStage`). Here every qubit is a block of `2 t + 1` qubits of the repetition
code, and the three `CNOT`s and the `Z` measurement of a teleportation at a place are replaced by
one measurement of the parity of three or four blocks, repeated `2 u + 1` times. The four blocks
that are not output are then measured in the basis `X` (`BiasedDirect.dirBlock`).

From the decoded records follow the records of the two teleportations of the Fibonacci scheme
(`BiasedDirect.virtRec`), and the faults of the circuit at a place act as certain faults of the
`CNOT`s and measurements of this scheme (`BiasedDirect.eqF`).

## Main statements

* `BiasedDirect.isRepBell_dirBlock`: the output is a Bell pair of level `j + 1`, with the errors
  of a block teleportation with the faults `BiasedDirect.eqF`.

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Section V and Appendix D; P. Aliferis and J. Preskill, *Fibonacci scheme for
fault-tolerant quantum computation*, arXiv:0809.5063, Section III; D. Gottesman, *Surviving as a
Quantum Computer in a Classical World* (draft of 31 March 2026), Section 15.5.
-/

open Finset WeightedCover
open scoped ENNReal

namespace BiasedDirect

open CSSTower FibonacciScheme

/-! ### The circuit -/

/-- **The two parities at a place**: the blocks of the pair `via h`, the first block of the pair `0`
and, for the second teleportation, the other block of this pair. -/
def blkP (h : Bool) (b : PlaceQ) : Bool := b.1 == via h || b == (0, false) || (h && b == (0, true))

/-- The blocks that are measured in the basis `X`. -/
def blkMx (b : PlaceQ) : Bool := b.1 == 0 || b.2

/-- The order of the blocks in a round. -/
def blkOrd : List PlaceQ :=
  [(0, false), (0, true), (1, true), (2, true), (1, false), (2, false)]

theorem blkOrd_nodup : blkOrd.Nodup := by decide

theorem mem_blkOrd : ∀ b, b ∈ blkOrd := by decide

/-- The labels at a place. -/
abbrev DirL (t u : ℕ) : Type := Lab PlaceQ Bool (2 * t + 1) (2 * u + 1)

variable {j M t u : ℕ}

/-- The decoded record of the measured block `b` at the place `α`. -/
def recM {A β κ : Type} {t r : ℕ} (rec : A × Lab β κ (2 * t + 1) r → Bool) (α : A) (b : β) :
    Bool := BitTower.maj t fun i => rec (α, .mx b i)

/-- The decoded record of the parity `h` at the place `α`. -/
def recV {A β κ : Type} {n u : ℕ} (rec : A × Lab β κ n (2 * u + 1) → Bool) (α : A) (h : κ) :
    Bool := BitTower.maj u fun k => rec (α, .read h k)

/-- **The records of the two teleportations of the Fibonacci scheme.** -/
def virtRec (r : Addr (j + 1) × DirL t u → Bool) : Addr (j + 1) × PlaceL → Bool
  | (_, .inl _) => 0
  | (α, .inr (h, i)) => bif i == 1
      then recM r α (0, true) + recM r α (via h, true) + bif h then 0 else recM r α (0, false)
      else recV r α h

/-- **The readout**: that of the Fibonacci scheme, where the block of a pair that is measured
changes the frame of the output. -/
def dirRead (r : Addr (j + 1) × DirL t u → Bool) (x : InPair → Bool × Frame j) :
    Bool × Frame (j + 1) :=
  ((blockRead false (virtRec r) x).1, fun h m α => (blockRead false (virtRec r) x).2 h m α +
    bif m then recM r α (via h, true) else 0)

/-- **Block teleportation by parity measurements**, from twelve pairs of level `j`, each the first
accepted one of `M + 1` attempts. -/
noncomputable abbrev dirBlock (M u : ℕ) (B : SelectCircuit (Bool × Frame j))
    (out : (Bool × Addr j) × Fin (2 * t + 1) → B.Q) : SelectCircuit (Bool × Frame (j + 1)) :=
  SelectCircuit.compose (fun _ : InPair => B) (fun _ => out) (fun _ x => x.1)
    ((parCirc (2 * t + 1) (2 * u + 1) blkP (fun _ => false) blkMx blkOrd blkOrd_nodup
      mem_blkOrd).transversal (Addr (j + 1)) dirRead) (blkSlot pairSlot) M

/-- The output qubits. -/
def dirOut {u : ℕ} {B : SelectCircuit (Bool × Frame j)}
    {out : (Bool × Addr j) × Fin (2 * t + 1) → B.Q}
    (x : (Bool × Addr (j + 1)) × Fin (2 * t + 1)) : (dirBlock M u B out).Q :=
  Sum.inr (x.1.2, .data (via x.1.1, false) x.2)

/-! ### Equivalent faults -/

section Equiv

variable (F : DirL t u → Fault) (e : PlaceQ → LErr (2 * t + 1))

open scoped Classical in
/-- A block of the pair `e` is marked. -/
noncomputable def mkP (e : Fin 3) : Bool := decide (∃ b : Bool, Mark blkP F (e, b))

/-- The error of the decoded record of a block. -/
noncomputable def bErr (b : PlaceQ) : Bool := failZ blkP (fun _ => false) F b (e b)

/-- **The equivalent faults of the Fibonacci scheme.** In the X picture a wrong majority of the
records of a parity is charged to a marked block of the parity, or to the measurement if there is
none. In the Z picture the error of the decoded record of a block is charged to a `CNOT`. -/
noncomputable def eqF : PlaceL → Fault
  | .inl 0 => (((mkP F 0 && voteX blkP F false, mkP F 0 && voteX blkP F true), 0),
      ((bErr F e (0, true), bErr F e (0, true) + ancZ blkP F true (0, true)), 0))
  | .inl 1 => (((outX blkP F (1, false), !mkP F 0 && (mkP F 1 && voteX blkP F false)), 0),
      ((bErr F e (1, true) + ancZ blkP F false (1, true), bErr F e (1, true)), 0))
  | .inl 2 => (((outX blkP F (2, false), !mkP F 0 && (mkP F 2 && voteX blkP F true)), 0),
      ((bErr F e (2, true) + ancZ blkP F true (2, true), bErr F e (2, true)), 0))
  | .inr (h, i) => ((0, i == 2 && (!mkP F 0 && (!mkP F (via h) && voteX blkP F h))),
      ((!h && (i == 0 && (bErr F e (0, false) + ancZ blkP F false (0, false) +
        ancZ blkP F true (0, false))), 0), 0))

/-- The records of the `Z` measurements, in the X picture. -/
theorem eqF_x (h : Bool) (X : PlaceQ → Bool) :
    ∑ b, blkP h b * X b + voteX blkP F h = pairBit false X (eqF F e) 0 h +
      pairBit false X (eqF F e) (via h) true +
        sideF true (pic false (eqF F e (.inr (h, 0)))) +
          (pic false (eqF F e (readL false h))).2 := by
  have h1 : ∀ a b v x0 x1 x2 : Bool, x0 + x1 + x2 + v = x0 + (a && v) +
      (x1 + x2 + (!a && (b && v))) + 0 + (!a && (!b && v)) := by decide
  have h2 : ∀ a b v x0 x1 x2 x3 : Bool, x0 + x1 + x2 + x3 + v = x0 + x1 + (a && v) +
      (x2 + x3 + (!a && (b && v))) + 0 + (!a && (!b && v)) := by decide
  cases h
  · refine Eq.trans ?_ (h1 (mkP F 0) (mkP F 1) (voteX blkP F false) (X (0, false)) (X (1, true))
      (X (1, false)))
    refine congrArg (· + _) ?_
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [Fintype.sum_bool]
    change 0 * _ + 1 * _ + (1 * _ + 1 * _) + (0 * _ + 0 * _) = _
    ring
  · refine Eq.trans ?_ (h2 (mkP F 0) (mkP F 2) (voteX blkP F true) (X (0, true)) (X (0, false))
      (X (2, true)) (X (2, false)))
    refine congrArg (· + _) ?_
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [Fintype.sum_bool]
    change 1 * _ + 1 * _ + (0 * _ + 0 * _) + (1 * _ + 1 * _) = _
    ring

variable (ω : DirL t u → Bool)

/-- The bits that the parity measurements add to the blocks. -/
theorem shiftZ_blk : ∃ τ : Bool → Bool, ∀ b, shiftZ blkP blkOrd F ω b = match b with
    | (0, false) => τ false + τ true
    | (0, true) => τ true + ancZ blkP F true (0, false)
    | (1, true) => τ false + ancZ blkP F false (0, false)
    | (1, false) => τ false + (ancZ blkP F false (0, false) + ancZ blkP F false (1, true))
    | (2, true) => τ true + (ancZ blkP F true (0, false) + ancZ blkP F true (0, true))
    | (2, false) => τ true + (ancZ blkP F true (0, false) + ancZ blkP F true (0, true) +
        ancZ blkP F true (2, true)) := by
  refine ⟨tapeZ F ω, fun b => ?_⟩
  have h0 : ∀ z b, blkP z b = 0 → ancZ blkP F z b = 0 := fun z b h => by
    rw [ancZ, h, zero_mul]
  have t1 : blkP true (0, false) = 1 := rfl
  have t2 : blkP true (0, true) = 1 := rfl
  have t3 : blkP true (1, false) = 0 := rfl
  have t4 : blkP true (1, true) = 0 := rfl
  have t5 : blkP true (2, false) = 1 := rfl
  have t6 : blkP true (2, true) = 1 := rfl
  have f1 : blkP false (0, false) = 1 := rfl
  have f2 : blkP false (0, true) = 0 := rfl
  have f3 : blkP false (1, false) = 1 := rfl
  have f4 : blkP false (1, true) = 1 := rfl
  have f5 : blkP false (2, false) = 0 := rfl
  have f6 : blkP false (2, true) = 0 := rfl
  obtain ⟨b, c⟩ := b
  fin_cases b <;> cases c <;>
    simp [shiftZ, pre, blkOrd, t1, t2, t3, t4, t5, t6, f1, f2, f3, f4, f5, f6, h0 _ _ t3,
      h0 _ _ t4, h0 _ _ f2, h0 _ _ f6, add_assoc, add_comm (tapeZ F ω false) (tapeZ F ω true)]

/-- The records of the `X` measurements, in the Z picture. -/
theorem eqF_z (h : Bool) (X : PlaceQ → Bool) {R : PlaceQ → Bool}
    (hR : ∀ b, blkMx b = true → R b = X b + shiftZ blkP blkOrd F ω b + bErr F e b) :
    R (0, true) + R (via h, true) + (bif h then 0 else R (0, false)) =
      pairBit true X (eqF F e) 0 h + pairBit true X (eqF F e) (via h) true +
        sideF false (pic true (eqF F e (.inr (h, 0)))) + (pic true (eqF F e (readL true h))).2 := by
  obtain ⟨τ, hτ⟩ := shiftZ_blk F ω
  cases h
  · change R (0, true) + R (1, true) + R (0, false) = X (0, false) + X (0, true) +
      bErr F e (0, true) + (X (1, true) + bErr F e (1, true)) + (bErr F e (0, false) +
        ancZ blkP F false (0, false) + ancZ blkP F true (0, false)) + 0
    rw [hR _ rfl, hR _ rfl, hR _ rfl, hτ, hτ, hτ]
    grind
  · change R (0, true) + R (2, true) + 0 = X (0, true) + (bErr F e (0, true) +
      ancZ blkP F true (0, true)) + (X (2, true) + bErr F e (2, true)) + 0 + 0
    rw [hR _ rfl, hR _ rfl, hτ, hτ]
    grind

/-- The output blocks. -/
theorem eqF_out (m h : Bool) (X : Bool → PlaceQ → Bool) {R : PlaceQ → Bool}
    (hR : ∀ b, blkMx b = true → R b = X true b + shiftZ blkP blkOrd F ω b + bErr F e b) :
    (X m (via h, false) + bif m then shiftZ blkP blkOrd F ω (via h, false)
      else outX blkP F (via h, false)) + (bif m then R (via h, true) else 0) =
        pairBit m (X m) (eqF F e) (via h) false := by
  obtain ⟨τ, hτ⟩ := shiftZ_blk F ω
  cases m
  · cases h <;> exact add_zero _
  · cases h
    · change X true (1, false) + shiftZ blkP blkOrd F ω (1, false) + R (1, true) =
        X true (1, false) + X true (1, true) + (bErr F e (1, true) + ancZ blkP F false (1, true))
      rw [hR _ rfl, hτ, hτ]
      grind
    · change X true (2, false) + shiftZ blkP blkOrd F ω (2, false) + R (2, true) =
        X true (2, false) + X true (2, true) + (bErr F e (2, true) + ancZ blkP F true (2, true))
      rw [hR _ rfl, hτ, hτ]
      grind

end Equiv

/-! ### The output is a Bell pair -/

section Bell

variable {L : Type}

/-- The locations of the stage, for parts with the locations `L`. -/
abbrev DirBL (j M t u : ℕ) (L : Type) : Type :=
  (Σ _ : InPair, Fin (M + 1) × L) ⊕ (Addr (j + 1) × DirL t u)

/-- The errors of the blocks before the parity measurements. -/
noncomputable abbrev dirE (acc : (L → Fault) → Bool)
    (e : (L → Fault) → Bool × Addr j → LErr (2 * t + 1)) (F : DirBL j M t u L → Fault) :
    Addr (j + 1) × PlaceQ → LErr (2 * t + 1) :=
  stageE pairSlot (fun _ => acc) (fun _ => e) F

/-- **The equivalent faults of the stage.** -/
noncomputable def dirF (acc : (L → Fault) → Bool)
    (e : (L → Fault) → Bool × Addr j → LErr (2 * t + 1)) (F : DirBL j M t u L → Fault)
    (l : Addr (j + 1) × PlaceL) : Fault :=
  eqF (fun l' => F (.inr (l.1, l'))) (fun b => dirE acc e F (l.1, b)) l.2

/-- The acceptance. -/
noncomputable def dirAcc (acc : (L → Fault) → Bool) (n : (L → Fault) → Bool → Bool → Noise j)
    (e : (L → Fault) → Bool × Addr j → LErr (2 * t + 1)) (F : DirBL j M t u L → Fault) : Bool :=
  decide (∀ i, acc (partGot (fun _ => acc) F F i) = true) &&
    decide (∀ m h, (decN m (testN false (inN acc n F) (dirF acc e F) m h)).1 = false)

/-- The errors of the codewords of the output. -/
noncomputable def dirN (acc : (L → Fault) → Bool) (n : (L → Fault) → Bool → Bool → Noise j)
    (e : (L → Fault) → Bool × Addr j → LErr (2 * t + 1)) (F : DirBL j M t u L → Fault)
    (m h : Bool) : Noise (j + 1) := outN' false (inN acc n F) (dirF acc e F) m h

/-- The errors of the blocks of the output. -/
noncomputable def dirEo (acc : (L → Fault) → Bool)
    (e : (L → Fault) → Bool × Addr j → LErr (2 * t + 1)) (F : DirBL j M t u L → Fault)
    (y : Bool × Addr (j + 1)) : LErr (2 * t + 1) :=
  errZ blkP (fun _ => false) (fun l => F (.inr (y.2, l))) (via y.1, false)
    (dirE acc e F (y.2, (via y.1, false)))

/-- **Block teleportation by parity measurements prepares a Bell pair of level `j + 1`.** -/
theorem isRepBell_dirBlock (M u : ℕ) {B : SelectCircuit (Bool × Frame j)}
    {out : (Bool × Addr j) × Fin (2 * t + 1) → B.Q} {acc : (B.L → Fault) → Bool}
    {n : (B.L → Fault) → Bool → Bool → Noise j} {cb : (B.L → Fault) → (B.L → Bool) → Bool → Bool}
    {e : (B.L → Fault) → Bool × Addr j → LErr (2 * t + 1)} (hB : IsRepBell B out acc n cb e) :
    IsRepBell (dirBlock M u B out) dirOut (dirAcc acc n e) (dirN acc n e)
      (fun F ω m => blockVal acc cb F ω 0 m + tstV false (inN acc n F) (dirF acc e F) m false *
        tstV false (inN acc n F) (dirF acc e F) m true) (dirEo acc e) := by
  classical
  have key : ∀ (F : DirBL j M t u B.L → Fault) (ω : DirBL j M t u B.L → Bool),
      (((dirBlock M u B out).outcome F ω).1 = dirAcc acc n e F) ∧
        ∃ w, PartBits (dirBlock M u B out) dirOut F ω w (dirEo acc e F) ∧ ∀ m h,
          Carries m (fun a => w m (h, a) + ((dirBlock M u B out).outcome F ω).2 h m a)
            (dirN acc n e F m h) (blockVal acc cb F ω 0 m +
              tstV false (inN acc n F) (dirF acc e F) m false *
                tstV false (inN acc n F) (dirF acc e F) m true) := by
    intro F ω
    choose w hw hc using fun i => hB.bits (partGot (fun _ => acc) F F i)
      (partGot (fun _ => acc) F ω i)
    obtain ⟨X, rec, hX, -, -, hout, hV, hM, hO⟩ := stage_bits (S := fun _ : InPair => B)
      (out := fun _ => out) (ok := fun _ x => x.1) (M := M) (rd := dirRead) (r := 2 * u + 1)
      (P := blkP) (fr := fun _ => false) (mxd := blkMx) (ord := blkOrd) (bs := pairSlot)
      blkOrd_nodup mem_blkOrd pairSlot_injective (fun _ => rfl) (fun _ => hB.ne_nil) (fun _ => acc)
      (fun _ => hB.accept) (fun _ => e) F ω hw
    have hR : ∀ α b, blkMx b = true → recM rec α b = X true (α, b) +
        shiftZ blkP blkOrd (fun l => F (.inr (α, l))) (fun l => ω (.inr (α, l))) b +
          bErr (fun l => F (.inr (α, l))) (fun b => dirE acc e F (α, b)) b := hM
    have hV' : ∀ α h, recV rec α h = ∑ b, blkP h b * X false (α, b) +
        voteX blkP (fun l => F (.inr (α, l))) h := fun α h => by
      rw [recV, voteX, ← BiasedRep.maj_const_add]
      exact congrArg (BitTower.maj u) (funext fun k => hV α h k)
    obtain ⟨h1, h2⟩ := blockRead_spec (o := false) (x := X) (N := inN acc n F)
      (Fl := dirF acc e F) (c := fun m i => cb (partGot (fun _ => acc) F F i)
        (partGot (fun _ => acc) F ω i) m) (y := fun i => B.outcome (partGot (fun _ => acc) F F i)
          (partGot (fun _ => acc) F ω i)) (fun i => hB.accept _ _) (fun m i h =>
            (hc i m h).congr (fun a => congrArg (· + _) (hX m i (h, a))) rfl rfl)
      (r := virtRec rec) (fun m h α => by
        cases m
        · exact (hV' α h).trans (eqF_x (fun l => F (.inr (α, l))) (fun b => dirE acc e F (α, b)) h
            fun b => X false (α, b))
        · exact eqF_z (fun l => F (.inr (α, l))) (fun b => dirE acc e F (α, b))
            (fun l => ω (.inr (α, l))) h (fun b => X true (α, b)) (hR α))
      (v := fun m h α => (X m (α, (via h, false)) +
        bif m then shiftZ blkP blkOrd (fun l => F (.inr (α, l))) (fun l => ω (.inr (α, l)))
          (via h, false) else outX blkP (fun l => F (.inr (α, l))) (via h, false)) +
            bif m then recM rec α (via h, true) else 0)
      fun m h α => eqF_out (fun l => F (.inr (α, l))) (fun b => dirE acc e F (α, b))
        (fun l => ω (.inr (α, l))) m h (fun m b => X m (α, b)) (hR α)
    have hmx : ∀ h, blkMx (via h, false) = false := by decide
    refine ⟨(congrArg Prod.fst hout).trans h1, fun m y => X m (y.2, (via y.1, false)) +
      bif m then shiftZ blkP blkOrd (fun l => F (.inr (y.2, l))) (fun l => ω (.inr (y.2, l)))
        (via y.1, false) else outX blkP (fun l => F (.inr (y.2, l))) (via y.1, false),
      ⟨fun y => (hO y.2 _ (hmx y.1)).1, fun y i => (hO y.2 _ (hmx y.1)).2 i⟩, fun m h => ?_⟩
    refine ((h2 m h).addTop _).congr (fun α => ?_) rfl rfl
    rw [hout]
    simp only [dirRead]
    ring
  refine ⟨fun h => ?_, fun F ω => (key F ω).1, fun F ω => (key F ω).2, fun F m => ?_⟩
  · have h1 := (dirBlock M u B out).complete (.inr (Classical.arbitrary _, .anc true 0))
    rw [h] at h1
    exact List.not_mem_nil h1
  · obtain ⟨δ, hδ⟩ := flip_blockVal hB.flip F m
    exact ⟨δ, fun ω => (congrArg (· + _) (hδ ω)).trans (add_right_comm _ _ _)⟩

end Bell

end BiasedDirect
