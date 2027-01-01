/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.BiasedDirect.DirectBlock
import FTQCLean.FT.Threshold.Fibonacci.SubblockGood

/-!
# Subblock teleportation by parity measurements

In the second step of the Fibonacci scheme each of the eight subblocks of a pair of level `j + 1`
is teleported through a fresh pair of level `j` (`FibonacciScheme.subStage`). Here every qubit is a
block of `2 t + 1` qubits of the repetition code. The `CNOT` and the `Z` measurement of a
teleportation at a place are replaced by a measurement of the parity of the data block and the first
half of the fresh pair, repeated `2 u + 1` times, and both blocks are then measured in the basis `X`
(`BiasedDirect.dirSub`).

## Main statements

* `BiasedDirect.isRepBell_dirSub`: the output is a Bell pair of level `j + 1`, with the errors of a
  subblock teleportation with the faults `BiasedDirect.eqS`.

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Section V and Appendix D; P. Aliferis and J. Preskill, *Fibonacci scheme for
fault-tolerant quantum computation*, arXiv:0809.5063, Section III C; D. Gottesman, *Surviving as a
Quantum Computer in a Classical World* (draft of 31 March 2026), Section 15.5.
-/

open Finset WeightedCover
open scoped ENNReal

namespace BiasedDirect

open CSSTower FibonacciScheme

/-! ### The circuit -/

/-- **The parity at a place**: the data block `0` and the first half `1` of the fresh pair. -/
def subP (_ : Unit) (b : Fin 3) : Bool := b != 2

/-- The blocks that are measured in the basis `X`. -/
def subMx (b : Fin 3) : Bool := b != 2

/-- The order of the blocks in a round. -/
def subOrd : List (Fin 3) := [0, 1, 2]

theorem subOrd_nodup : subOrd.Nodup := by decide

theorem mem_subOrd : ∀ b, b ∈ subOrd := by decide

/-- The labels at a place. -/
abbrev DirS (t u : ℕ) : Type := Lab (Fin 3) Unit (2 * t + 1) (2 * u + 1)

variable {j M t u : ℕ}

/-- **The records of the teleportations of the Fibonacci scheme.** -/
def subVirt (r : (Bool × Addr (j + 1)) × DirS t u → Bool) (l : (Bool × Addr (j + 1)) × Fin 3) :
    Bool := bif l.2 == 1 then recM r l.1 0 + recM r l.1 1 else recV r l.1 ()

/-- The output qubits of the inputs. -/
abbrev subRepOut {P : SelectCircuit (Bool × Frame (j + 1))} {B : SelectCircuit (Bool × Frame j)}
    (oP : (Bool × Addr (j + 1)) × Fin (2 * t + 1) → P.Q)
    (oB : (Bool × Addr j) × Fin (2 * t + 1) → B.Q) :
    ∀ i : SubIn, (Bool × Addr (subLev j i)) × Fin (2 * t + 1) → (subPart P B i).Q
  | .inl _ => oP
  | .inr _ => oB

/-- **Subblock teleportation by parity measurements**: the pair `P` of level `j + 1` with its eight
subblocks teleported through pairs `B` of level `j`, each input the first accepted one of `M + 1`
attempts. -/
noncomputable abbrev dirSub (M u : ℕ) (P : SelectCircuit (Bool × Frame (j + 1)))
    (oP : (Bool × Addr (j + 1)) × Fin (2 * t + 1) → P.Q) (B : SelectCircuit (Bool × Frame j))
    (oB : (Bool × Addr j) × Fin (2 * t + 1) → B.Q) : SelectCircuit (Bool × Frame (j + 1)) :=
  SelectCircuit.compose (subPart P B) (subRepOut oP oB) (fun _ x => x.1)
    ((parCirc (2 * t + 1) (2 * u + 1) subP (fun _ => false) subMx subOrd subOrd_nodup
      mem_subOrd).transversal (Bool × Addr (j + 1)) fun r x => subRead (subVirt r) x)
        (blkSlot subSlot) M

/-- The output qubits. -/
def dirSubOut {u : ℕ} {P : SelectCircuit (Bool × Frame (j + 1))}
    {oP : (Bool × Addr (j + 1)) × Fin (2 * t + 1) → P.Q} {B : SelectCircuit (Bool × Frame j)}
    {oB : (Bool × Addr j) × Fin (2 * t + 1) → B.Q}
    (x : (Bool × Addr (j + 1)) × Fin (2 * t + 1)) : (dirSub M u P oP B oB).Q :=
  Sum.inr (x.1, .data 2 x.2)

/-! ### Equivalent faults -/

section Equiv

variable (F : DirS t u → Fault) (e : Fin 3 → LErr (2 * t + 1))

/-- The error of the decoded records of the two measured blocks. -/
noncomputable def subErr : Bool :=
  failZ subP (fun _ => false) F 0 (e 0) + ancZ subP F () 0 + failZ subP (fun _ => false) F 1 (e 1)

/-- **The equivalent faults of the Fibonacci scheme**: errors of the two records. -/
noncomputable def eqS : Fin 3 → Fault
  | 0 => 0
  | 1 => (0, (0, subErr F e))
  | 2 => ((0, voteX subP F ()), 0)

theorem eqS_x (X : Fin 3 → Bool) : ∑ b, subP () b * X b + voteX subP F () =
    X 0 + X 1 + teleF false (pic false (eqS F e 0)) + (pic false (eqS F e (readT false))).2 := by
  rw [Fin.sum_univ_three]
  change 1 * _ + 1 * _ + 0 * _ + _ = _ + _ + 0 + _
  rw [one_mul, one_mul, zero_mul]
  rfl

theorem not_mark_two : ¬Mark subP F 2 := fun ⟨_, _, _, h, _⟩ => Bool.false_ne_true h

variable (ω : DirS t u → Bool)

theorem shiftZ_zero : shiftZ subP subOrd F ω 0 = tapeZ F ω () := by
  have h : subP () 0 = 1 := rfl
  simp [shiftZ, pre, subOrd, h]

theorem shiftZ_one : shiftZ subP subOrd F ω 1 = tapeZ F ω () + ancZ subP F () 0 := by
  have h : subP () 1 = 1 := rfl
  simp [shiftZ, pre, subOrd, h]

theorem shiftZ_two : shiftZ subP subOrd F ω 2 = 0 := by
  have h : subP () 2 = 0 := rfl
  simp [shiftZ, h]

theorem eqS_z (X : Fin 3 → Bool) {R : Fin 3 → Bool} (hR : ∀ b, subMx b = true →
    R b = X b + shiftZ subP subOrd F ω b + failZ subP (fun _ => false) F b (e b)) :
    R 0 + R 1 = X 0 + X 1 + teleF true (pic true (eqS F e 0)) +
      (pic true (eqS F e (readT true))).2 := by
  rw [hR 0 rfl, hR 1 rfl, shiftZ_zero, shiftZ_one]
  change _ = X 0 + X 1 + 0 + subErr F e
  rw [subErr]
  grind

end Equiv

/-! ### The output is a Bell pair -/

section Bell

variable {P : SelectCircuit (Bool × Frame (j + 1))} {B : SelectCircuit (Bool × Frame j)}

/-- The locations of the stage. -/
abbrev DirSL (M t u : ℕ) (P : SelectCircuit (Bool × Frame (j + 1)))
    (B : SelectCircuit (Bool × Frame j)) : Type :=
  (Σ i : SubIn, Fin (M + 1) × (subPart P B i).L) ⊕ ((Bool × Addr (j + 1)) × DirS t u)

/-- The errors of the blocks of the inputs. -/
def subE (eP : (P.L → Fault) → Bool × Addr (j + 1) → LErr (2 * t + 1))
    (eB : (B.L → Fault) → Bool × Addr j → LErr (2 * t + 1)) :
    ∀ i : SubIn, ((subPart P B i).L → Fault) → Bool × Addr (subLev j i) → LErr (2 * t + 1)
  | .inl _ => eP
  | .inr _ => eB

/-- The common values of the inputs. -/
def subC (cP : (P.L → Fault) → (P.L → Bool) → Bool → Bool)
    (cB : (B.L → Fault) → (B.L → Bool) → Bool → Bool) :
    ∀ i : SubIn, ((subPart P B i).L → Fault) → ((subPart P B i).L → Bool) → Bool → Bool
  | .inl _ => cP
  | .inr _ => cB

variable (aP : (P.L → Fault) → Bool) (aB : (B.L → Fault) → Bool)
  (nP : (P.L → Fault) → Bool → Bool → Noise (j + 1)) (nB : (B.L → Fault) → Bool → Bool → Noise j)
  (eP : (P.L → Fault) → Bool × Addr (j + 1) → LErr (2 * t + 1))
  (eB : (B.L → Fault) → Bool × Addr j → LErr (2 * t + 1)) (F : DirSL M t u P B → Fault)

/-- The errors of the blocks before the parity measurements. -/
noncomputable abbrev dirSubE : (Bool × Addr (j + 1)) × Fin 3 → LErr (2 * t + 1) :=
  stageE subSlot (subA aP aB) (subE eP eB) F

/-- **The equivalent faults of the stage.** -/
noncomputable def dirSubF (l : (Bool × Addr (j + 1)) × Fin 3) : Fault :=
  eqS (fun l' => F (.inr (l.1, l'))) (fun b => dirSubE aP aB eP eB F (l.1, b)) l.2

/-- The acceptance. -/
noncomputable def dirSubAcc : Bool :=
  decide (∀ i, subA aP aB i (partGot (subA aP aB) F F i) = true) &&
    decide (∀ m h k, (decN m (subTestN (subPre aP aB nP F) (subFresh aP aB nB F)
      (dirSubF aP aB eP eB F) m h k)).1 = false)

/-- The errors of the codewords of the output. -/
noncomputable def dirSubN (m h : Bool) : Noise (j + 1) :=
  subOutN (subPre aP aB nP F) (subFresh aP aB nB F) (dirSubF aP aB eP eB F) m h

/-- The errors of the blocks of the output. -/
noncomputable def dirSubEo (y : Bool × Addr (j + 1)) : LErr (2 * t + 1) :=
  errZ subP (fun _ => false) (fun l => F (.inr (y, l))) 2 (dirSubE aP aB eP eB F (y, 2))

variable {aP aB nP nB eP eB}

/-- **Subblock teleportation by parity measurements prepares a Bell pair of level `j + 1`.** -/
theorem isRepBell_dirSub (M u : ℕ) {oP : (Bool × Addr (j + 1)) × Fin (2 * t + 1) → P.Q}
    {oB : (Bool × Addr j) × Fin (2 * t + 1) → B.Q}
    {cP : (P.L → Fault) → (P.L → Bool) → Bool → Bool}
    {cB : (B.L → Fault) → (B.L → Bool) → Bool → Bool}
    (hP : IsRepBell P oP aP nP cP eP) (hB : IsRepBell B oB aB nB cB eB) :
    IsRepBell (dirSub M u P oP B oB) dirSubOut (dirSubAcc aP aB nP nB eP eB)
      (dirSubN aP aB nP nB eP eB) (fun F ω m => subVal aP aB F cP ω m)
        (dirSubEo aP aB eP eB) := by
  classical
  have key : ∀ (F : DirSL M t u P B → Fault) (ω : DirSL M t u P B → Bool),
      (((dirSub M u P oP B oB).outcome F ω).1 = dirSubAcc aP aB nP nB eP eB F) ∧
        ∃ w, PartBits (dirSub M u P oP B oB) dirSubOut F ω w (dirSubEo aP aB eP eB F) ∧
          ∀ m h, Carries m (fun a => w m (h, a) + ((dirSub M u P oP B oB).outcome F ω).2 h m a)
            (dirSubN aP aB nP nB eP eB F m h) (subVal aP aB F cP ω m) := by
    intro F ω
    have hbits : ∀ i : SubIn, ∃ w : Bool → Bool × Addr (subLev j i) → Bool,
        PartBits (subPart P B i) (subRepOut oP oB i) (partGot (subA aP aB) F F i)
          (partGot (subA aP aB) F ω i) w (subE eP eB i (partGot (subA aP aB) F F i)) ∧
        ∀ m h, Carries m (fun a => w m (h, a) + ((subPart P B i).outcome
          (partGot (subA aP aB) F F i) (partGot (subA aP aB) F ω i)).2 h m a)
            (subN nP nB i (partGot (subA aP aB) F F i) m h)
              (subC cP cB i (partGot (subA aP aB) F F i) (partGot (subA aP aB) F ω i) m) := by
      rintro (i | i)
      · exact hP.bits _ _
      · exact hB.bits _ _
    choose w hw hc using hbits
    obtain ⟨X, rec, hX, -, -, hout, hV, hM, hO⟩ := stage_bits (S := subPart P B)
      (out := subRepOut oP oB) (ok := fun _ x => x.1) (M := M)
      (rd := fun r x => subRead (subVirt r) x) (r := 2 * u + 1) (P := subP) (fr := fun _ => false)
      (mxd := subMx) (ord := subOrd) (bs := subSlot) subOrd_nodup mem_subOrd subSlot_injective
      (fun _ => rfl) (fun i => by
        rcases i with i | i
        · exact hP.ne_nil
        · exact hB.ne_nil) (subA aP aB) (fun i => by
        rcases i with i | i
        · exact hP.accept
        · exact hB.accept) (subE eP eB) F ω hw
    have hV' : ∀ α, recV rec α () = ∑ b, subP () b * X false (α, b) +
        voteX subP (fun l => F (.inr (α, l))) () := fun α => by
      rw [recV, voteX, ← BiasedRep.maj_const_add]
      exact congrArg (BitTower.maj u) (funext fun k => hV α () k)
    obtain ⟨h1, h2⟩ := subRead_spec (X := X) (n := subPre aP aB nP F) (N := subFresh aP aB nB F)
      (Fl := dirSubF aP aB eP eB F) (c₀ := subVal aP aB F cP ω)
      (c := fun m i => cB (partGot (subA aP aB) F F (.inr i)) (partGot (subA aP aB) F ω (.inr i)) m)
      (x := fun i => (subPart P B i).outcome (partGot (subA aP aB) F F i)
        (partGot (subA aP aB) F ω i))
      (ac := fun i => subA aP aB i (partGot (subA aP aB) F F i)) (fun i => by
        rcases i with i | i
        · exact hP.accept _ _
        · exact hB.accept _ _)
      (fun m h => (hc (.inl ()) m h).congr
        (fun α => congrArg (· + _) (hX m (.inl ()) (h, α))) rfl rfl)
      (fun m h k h' => (hc (.inr (h, k)) m h').congr
        (fun a => congrArg (· + _) (hX m (.inr (h, k)) (h', a))) rfl rfl)
      (r := subVirt rec) fun m h α => by
        cases m
        · exact (hV' (h, α)).trans (eqS_x (fun l => F (.inr ((h, α), l)))
            (fun b => dirSubE aP aB eP eB F ((h, α), b)) fun b => X false ((h, α), b))
        · exact eqS_z (fun l => F (.inr ((h, α), l)))
            (fun b => dirSubE aP aB eP eB F ((h, α), b)) (fun l => ω (.inr ((h, α), l)))
              (fun b => X true ((h, α), b)) (R := recM rec (h, α)) (hM (h, α))
    refine ⟨(congrArg Prod.fst hout).trans h1, fun m y => X m (y, 2),
      ⟨fun y => ?_, fun y i => ?_⟩, fun m h => ?_⟩
    · refine ((hO y 2 rfl).1).trans ?_
      rw [outX_eq_zero _ (not_mark_two _), add_zero]
    · refine ((hO y 2 rfl).2 i).trans ?_
      rw [shiftZ_two, add_zero]
      rfl
    · rw [hout]
      exact h2 m h
  refine ⟨fun h => ?_, fun F ω => (key F ω).1, fun F ω => (key F ω).2, flip_subVal aP aB hP.flip⟩
  have h1 := (dirSub M u P oP B oB).complete (.inr ((true, Classical.arbitrary _), .anc () 0))
  rw [h] at h1
  exact List.not_mem_nil h1

end Bell

end BiasedDirect
