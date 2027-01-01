/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Fibonacci.Stage

/-!
# Block teleportation

The first step from Bell pairs of level `j` to Bell pairs of level `j + 1`. Twelve pairs of level
`j` give three pairs of blocks of level `j + 1`: in the pair `e` the block `(e, false)` is prepared
in `|+⟩` from two pairs on the subblocks `(1, 2)` and `(3, 4)`, the block `(e, true)` in `|0⟩` from
two pairs on the subblocks `(1, 3)` and `(2, 4)`, and transversal `CNOT`s from the first to the
second give an encoded Bell pair. The two blocks of the pair `0` are then teleported, each through
one of the pairs `1` and `2`; the measured blocks are decoded with flags, and the pair is rejected
when a flag is raised or an input pair is not accepted. The bit `o` says which block of the pairs
`1` and `2` is the output.

## Main definitions

* `FibonacciScheme.teleC`: the circuit on one place of the blocks.
* `FibonacciScheme.blockStage`: the preparation of a pair of level `j + 1`.
* `FibonacciScheme.blockN`, `FibonacciScheme.testN`, `FibonacciScheme.outN`: the errors of the
  blocks, of the measured blocks and of the output blocks.

## Main statements

* `FibonacciScheme.blockRead_spec`: the readout of a teleportation of codewords.
* `FibonacciScheme.isBell_blockStage`: the output is a Bell pair of level `j + 1`.

Source: P. Aliferis and J. Preskill, *Fibonacci scheme for fault-tolerant quantum computation*,
arXiv:0809.5063, Section III B and III C; D. Gottesman, *Surviving as a Quantum Computer in a
Classical World* (draft of 31 March 2026), Section 13.1.
-/

open Finset WeightedCover CSSTower
open scoped ENNReal

namespace FibonacciScheme

/-! ### The circuit on one place -/

/-- The input pairs: the pair of blocks `e`, the block, and one of the two pairs of the block. -/
abbrev InPair : Type := Fin 3 × Bool × Bool

/-- The qubits at one place of the six blocks. -/
abbrev PlaceQ : Type := Fin 3 × Bool

/-- The locations at one place: the `CNOT`s of the pairs, and for each of the two teleportations
the `CNOT`, the measurement of the data and the measurement of the half. -/
abbrev PlaceL : Type := Fin 3 ⊕ (Bool × Fin 3)

/-- The pair through which the block `h` of the pair `0` is teleported. -/
def via (h : Bool) : Fin 3 := bif h then 2 else 1

/-- **Two teleportations at one place**: the pairs `(e, false)`, `(e, true)` are prepared by a
`CNOT`, and the qubits `(0, h)` are teleported through the pairs `via h`, whose output is the
qubit `(via h, o)`. -/
abbrev teleC (o : Bool) : Circuit Unit where
  Q := PlaceQ
  L := PlaceL
  prog := [(.inl 0, .cnot (0, false) (0, true) (by decide)),
    (.inl 1, .cnot (1, false) (1, true) (by decide)),
    (.inl 2, .cnot (2, false) (2, true) (by decide)),
    (.inr (false, 0), .cnot (0, false) (1, !o) fun h => by simpa using congrArg Prod.fst h),
    (.inr (false, 1), .meas (0, false)), (.inr (false, 2), .meas (1, !o)),
    (.inr (true, 0), .cnot (0, true) (2, !o) fun h => by simpa using congrArg Prod.fst h),
    (.inr (true, 1), .meas (0, true)), (.inr (true, 2), .meas (2, !o))]
  nodup := by cases o <;> decide
  complete := by cases o <;> decide
  basis := Sum.elim (fun _ => false) fun x => x.2 == 1
  readout _ := ()

/-- The flip of the first or second qubit of a location. -/
def sideF (β : Bool) (f : PF) : Bool := bif β then f.1.2 else f.1.1

/-- The label of the measurement read in the picture `m`. -/
def readL (m h : Bool) : PlaceL := .inr (h, bif m then 1 else 2)

/-- The bit of the qubit `(e, β)` after the `CNOT` of the pair `e`, in the picture `m`. -/
def pairBit (m : Bool) (x : PlaceQ → Bool) (F : PlaceL → Fault) (e : Fin 3) (β : Bool) : Bool :=
  (bif β == m then x (e, β) else x (e, β) + x (e, !β)) + sideF β (pic m (F (.inl e)))

/-- **The run at one place.** -/
theorem picRun_teleC (o m h : Bool) (F : PlaceL → Fault) (ω : PlaceL → Bool) (x : PlaceQ → Bool) :
    (picRun (teleC o) m F ω x).v (via h, o) = pairBit m x F (via h) o ∧
      (picRun (teleC o) m F ω x).r (readL m h) =
        pairBit m x F 0 h + pairBit m x F (via h) (!o) + sideF (!m) (pic m (F (.inr (h, 0)))) +
          (pic m (F (readL m h))).2 := by
  constructor
  · cases m <;> cases o <;> cases h <;> rfl
  · cases m
    · have := congrArg (fun t => t + sideF true (pic false (F (.inr (h, 0)))) +
        (pic false (F (readL false h))).2)
          (add_comm (pairBit false x F (via h) (!o)) (pairBit false x F 0 h))
      cases o <;> cases h <;> exact this
    · cases o <;> cases h <;> rfl

/-! ### Places of the input pairs -/

/-- The subblock `k` is one of `3`, `4`. -/
def hi (k : Fin 4) : Bool := k == 2 || k == 3

/-- The subblock `k` is one of `2`, `4`. -/
def od (k : Fin 4) : Bool := k == 1 || k == 3

/-- The input pair of the subblock `k` of a block `β`. -/
def grp (β : Bool) (k : Fin 4) : Bool := bif β then od k else hi k

/-- The half of its input pair on the subblock `k` of a block `β`. -/
def hlf (β : Bool) (k : Fin 4) : Bool := bif β then hi k else od k

/-- The subblock of the half `h` of the input pair `g` of a block `β`. -/
def plc (β g h : Bool) : Fin 4 :=
  bif β then (bif g then (bif h then 3 else 1) else bif h then 2 else 0)
  else (bif g then (bif h then 3 else 2) else bif h then 1 else 0)

theorem plc_grp_hlf : ∀ (β : Bool) (k : Fin 4), plc β (grp β k) (hlf β k) = k := by decide

theorem grp_plc : ∀ β g h : Bool, grp β (plc β g h) = g ∧ hlf β (plc β g h) = h := by decide

variable {j M : ℕ}

/-- **The slots**: the half `h` of the input pair `(e, β, g)` is a subblock of the block
`(e, β)`. -/
def pairSlot (p : Σ _ : InPair, Bool × Addr j) : Addr (j + 1) × PlaceQ :=
  (Addr.cons (plc p.1.2.1 p.1.2.2 p.2.1) p.2.2, (p.1.1, p.1.2.1))

theorem pairSlot_injective : Function.Injective (pairSlot (j := j)) := by
  rintro ⟨⟨e, β, g⟩, h, a⟩ ⟨⟨e', β', g'⟩, h', a'⟩ hp
  simp only [pairSlot, Prod.mk.injEq] at hp
  obtain ⟨h1, rfl, rfl⟩ := hp
  have h2 := Addr.cons_inj h1
  have h3 : a = a' := congrArg Addr.snd h1
  have h4 := grp_plc β g h
  rw [h2] at h4
  obtain ⟨rfl, rfl⟩ : g' = g ∧ h' = h :=
    ⟨(grp_plc β g' h').1.symm.trans h4.1, (grp_plc β g' h').2.symm.trans h4.2⟩
  rw [h3]

/-! ### Errors and frames of the blocks -/

/-- A quantity of the block `(e, β)` after the `CNOT` of its pair, in the picture `m`, from the
quantities of the input pairs: the block `β ≠ m` receives that of the other block. -/
def mixP {R : Type*} [AddZeroClass R] (N : InPair → Bool → Bool → R) (m : Bool) (e : Fin 3)
    (β : Bool) (k : Fin 4) : R :=
  N (e, β, grp β k) m (hlf β k) + bif β == m then 0 else N (e, !β, grp (!β) k) m (hlf (!β) k)

/-- **The errors of the block `(e, β)`** after the `CNOT` of its pair. -/
def blockN (N : InPair → Bool → Bool → Noise j) (Fl : Addr (j + 1) × PlaceL → Fault) (m : Bool)
    (e : Fin 3) (β : Bool) : Noise (j + 1) :=
  Noise.node 0 (mixP N m e β) + leafN fun α => sideF β (pic m (Fl (α, .inl e)))

/-- **The errors of the measured blocks** of the teleportation `h`. -/
def testN (o : Bool) (N : InPair → Bool → Bool → Noise j) (Fl : Addr (j + 1) × PlaceL → Fault)
    (m h : Bool) : Noise (j + 1) :=
  blockN N Fl m 0 h + blockN N Fl m (via h) (!o) +
    leafN (fun α => sideF (!m) (pic m (Fl (α, .inr (h, 0))))) +
      leafN fun α => (pic m (Fl (α, readL m h))).2

/-- **The errors of the output block** of the teleportation `h`: those of the output block of the
pair, and the logical error of the decoded measurement. -/
def outN (o : Bool) (N : InPair → Bool → Bool → Noise j) (Fl : Addr (j + 1) × PlaceL → Fault)
    (m h : Bool) : Noise (j + 1) :=
  blockN N Fl m (via h) o + Noise.node (decN m (testN o N Fl m h)).2 0

/-- The frame of the block `(e, β)` after the `CNOT` of its pair. -/
def pairFrame (fr : InPair → Frame j) (m : Bool) (e : Fin 3) (β : Bool) (α : Addr (j + 1)) : Bool :=
  mixP (fun i m h => fr i h m α.snd) m e β α.fst

/-- The corrected record of the teleportation `h` in the picture `m`. -/
def recWord (o : Bool) (r : Addr (j + 1) × PlaceL → Bool) (fr : InPair → Frame j) (m h : Bool)
    (α : Addr (j + 1)) : Bool :=
  r (α, readL m h) + (pairFrame fr m 0 h α + pairFrame fr m (via h) (!o) α)

/-- **The readout**: the pair is accepted when all input pairs are and no decoded block has a
flag, and the frame of the output is that of the output blocks with the decoded logical bits. -/
def blockRead (o : Bool) (r : Addr (j + 1) × PlaceL → Bool) (x : InPair → Bool × Frame j) :
    Bool × Frame (j + 1) :=
  (decide (∀ i, (x i).1 = true) &&
      decide (∀ m h, (dec m (recWord o r (fun i => (x i).2) m h)).1 = false),
    fun h m α => pairFrame (fun i => (x i).2) m (via h) o α +
      (dec m (recWord o r (fun i => (x i).2) m h)).2 * lvec m α)

/-- **Block teleportation**: the preparation of a pair of level `j + 1` from twelve pairs of level
`j`, each the first accepted one of `M + 1` attempts. -/
noncomputable abbrev blockStage (o : Bool) (M : ℕ) (B : SelectCircuit (Bool × Frame j))
    (out : Bool × Addr j → B.Q) : SelectCircuit (Bool × Frame (j + 1)) :=
  SelectCircuit.compose (fun _ : InPair => B) (fun _ => out) (fun _ x => x.1)
    ((teleC o).transversal (Addr (j + 1)) (blockRead o)) pairSlot M

/-- The output qubits of a block teleportation. -/
def blockOut (o : Bool) {B : SelectCircuit (Bool × Frame j)} {out : Bool × Addr j → B.Q}
    (x : Bool × Addr (j + 1)) : (blockStage o M B out).Q :=
  Sum.inr (x.2, (via x.1, o))

/-- The locations of a block teleportation. -/
abbrev BlockL (j M : ℕ) (L : Type) : Type :=
  (Σ _ : InPair, Fin (M + 1) × L) ⊕ (Addr (j + 1) × PlaceL)

variable {L : Type}

/-- The errors of the chosen input pairs, for a stage with the own locations `K`. -/
def inN {K : Type} (acc : (L → Fault) → Bool) (n : (L → Fault) → Bool → Bool → Noise j)
    (F : (Σ _ : InPair, Fin (M + 1) × L) ⊕ K → Fault) (i : InPair) : Bool → Bool → Noise j :=
  n (partGot (fun _ => acc) F F i)

/-- The acceptance of a block teleportation. -/
def blockAcc (o : Bool) (acc : (L → Fault) → Bool) (n : (L → Fault) → Bool → Bool → Noise j)
    (F : BlockL j M L → Fault) : Bool :=
  decide (∀ i, acc (partGot (fun _ => acc) F F i) = true) &&
    decide (∀ m h, (decN m (testN o (inN acc n F) (fun l => F (.inr l)) m h)).1 = false)

/-- The errors of the output of a block teleportation. -/
def blockNoise (o : Bool) (acc : (L → Fault) → Bool) (n : (L → Fault) → Bool → Bool → Noise j)
    (F : BlockL j M L → Fault) (m h : Bool) : Noise (j + 1) :=
  outN o (inN acc n F) (fun l => F (.inr l)) m h

/-- The value of the pair `0`, which is that of the output. -/
def blockVal {K : Type} (acc : (L → Fault) → Bool)
    (cb : (L → Fault) → (L → Bool) → Bool → Bool)
    (F : (Σ _ : InPair, Fin (M + 1) × L) ⊕ K → Fault)
    (ω : (Σ _ : InPair, Fin (M + 1) × L) ⊕ K → Bool) (e : Fin 3) (m : Bool) : Bool :=
  cb (partGot (fun _ => acc) F F (e, m, false)) (partGot (fun _ => acc) F ω (e, m, false)) m +
    cb (partGot (fun _ => acc) F F (e, m, true)) (partGot (fun _ => acc) F ω (e, m, true)) m

/-- The value of the pair `0` is a uniform bit if those of the input pairs are. -/
theorem flip_blockVal {K : Type} {acc : (L → Fault) → Bool}
    {cb : (L → Fault) → (L → Bool) → Bool → Bool}
    (h : ∀ F m, ∃ δ, ∀ ω, cb F (ω + δ) m = cb F ω m + 1)
    (F : (Σ _ : InPair, Fin (M + 1) × L) ⊕ K → Fault) (m : Bool) :
    ∃ δ, ∀ ω, blockVal acc cb F (ω + δ) 0 m = blockVal acc cb F ω 0 m + 1 := by
  classical
  obtain ⟨δ, hδ⟩ := h (partGot (fun _ => acc) F F (0, m, false)) m
  refine ⟨Sum.elim (fun x => if x.1 = (0, m, false) then δ x.2.2 else 0) 0, fun ω => ?_⟩
  have h1 : partGot (fun _ => acc) F (ω + Sum.elim (fun x : Σ _ : InPair, Fin (M + 1) × L =>
      if x.1 = (0, m, false) then δ x.2.2 else 0) 0) (0, m, false) =
        partGot (fun _ => acc) F ω (0, m, false) + δ := by
    funext l
    simp [partGot]
  have h2 : partGot (fun _ => acc) F (ω + Sum.elim (fun x : Σ _ : InPair, Fin (M + 1) × L =>
      if x.1 = (0, m, false) then δ x.2.2 else 0) 0) (0, m, true) =
        partGot (fun _ => acc) F ω (0, m, true) := by
    funext l
    simp [partGot]
  refine (congrArg₂ (· + ·) (congrArg (fun t => cb _ t m) h1)
    (congrArg (fun t => cb _ t m) h2)).trans ?_
  rw [hδ]
  exact add_right_comm _ _ _

/-! ### The output is a Bell pair -/

/-- The values of the four subblocks of a block have even parity, and their logical value is the
value of its pair. -/
theorem mix_val : ∀ (m β : Bool) (c : Bool → Bool → Bool),
    par (fun k => c β (grp β k) + bif β == m then 0 else c (!β) (grp (!β) k)) = 0 ∧
      lg m (fun k => c β (grp β k) + bif β == m then 0 else c (!β) (grp (!β) k)) =
        c m false + c m true := by
  decide

theorem basis_readL (o m h : Bool) : (teleC o).basis (readL m h) = m := by
  cases m <;> rfl

/-- **The bits of a pair of blocks after its `CNOT`s** are codewords with the errors
`FibonacciScheme.blockN`. -/
theorem carries_pair {m : Bool} {x : Addr (j + 1) × PlaceQ → Bool} {fr : InPair → Frame j}
    {N : InPair → Bool → Bool → Noise j} {Fl : Addr (j + 1) × PlaceL → Fault} {c : InPair → Bool}
    (h : ∀ i h, Carries m (fun a => x (pairSlot ⟨i, h, a⟩) + fr i h m a) (N i m h) (c i))
    (e : Fin 3) (β : Bool) :
    Carries m (fun α => pairBit m (fun q => x (α, q)) (fun l => Fl (α, l)) e β +
      pairFrame fr m e β α) (blockN N Fl m e β) (c (e, m, false) + c (e, m, true)) := by
  have h0 : ∀ (β : Bool) (k : Fin 4), Carries m (fun a => x (Addr.cons k a, (e, β)) +
      fr (e, β, grp β k) (hlf β k) m a) (N (e, β, grp β k) m (hlf β k)) (c (e, β, grp β k)) :=
    fun β k => (h (e, β, grp β k) (hlf β k)).congr (fun a => by
      rw [pairSlot, plc_grp_hlf]) rfl rfl
  obtain ⟨h1, h2⟩ := mix_val m β fun β g => c (e, β, g)
  have h3 : Carries m (fun α => (bif β == m then x (α, (e, β)) else x (α, (e, β)) +
      x (α, (e, !β))) + pairFrame fr m e β α) (Noise.node 0 (mixP N m e β))
        (c (e, m, false) + c (e, m, true)) := by
    rw [← h2]
    refine Carries.node (fun k => ?_) h1
    cases hβ : β == m
    · refine ((h0 β k).add (h0 (!β) k)).congr (fun a => ?_) ?_ rfl
      · simp only [pairFrame, mixP, hβ, Bool.cond_false, Addr.fst_cons, Addr.snd_cons]
        ring
      · simp only [mixP, hβ, Bool.cond_false]
    · refine (h0 β k).congr (fun a => ?_) ?_ (by rw [Bool.cond_true, add_zero])
      · simp only [pairFrame, mixP, hβ, Bool.cond_true, Addr.fst_cons, Addr.snd_cons, add_zero]
      · simp only [mixP, hβ, Bool.cond_true, add_zero]
  refine (h3.add (Carries.leaf fun α => sideF β (pic m (Fl (α, .inl e))))).congr
    (fun α => ?_) rfl (add_zero _).symm
  simp only [pairBit]
  ring

/-- **The readout of a block teleportation of codewords.** The bits `x` of the input pairs are
codewords with the errors `N`, the record `r` is that of the teleportations with the faults `Fl`,
and `v` are the bits of the output blocks: the pair is accepted when the input pairs are and no test
has a flag, and the corrected bits are codewords with the errors `FibonacciScheme.outN`. -/
theorem blockRead_spec {o : Bool} {x : Bool → Addr (j + 1) × PlaceQ → Bool}
    {y : InPair → Bool × Frame j} {ac : InPair → Bool} {N : InPair → Bool → Bool → Noise j}
    {Fl : Addr (j + 1) × PlaceL → Fault} {c : Bool → InPair → Bool} (hy : ∀ i, (y i).1 = ac i)
    (h : ∀ m i h, Carries m (fun a => x m (pairSlot ⟨i, h, a⟩) + (y i).2 h m a) (N i m h) (c m i))
    {r : Addr (j + 1) × PlaceL → Bool} (hr : ∀ m h α, r (α, readL m h) =
      pairBit m (fun q => x m (α, q)) (fun l => Fl (α, l)) 0 h +
        pairBit m (fun q => x m (α, q)) (fun l => Fl (α, l)) (via h) (!o) +
          sideF (!m) (pic m (Fl (α, .inr (h, 0)))) + (pic m (Fl (α, readL m h))).2)
    {v : Bool → Bool → Addr (j + 1) → Bool} (hv : ∀ m h α, v m h α =
      pairBit m (fun q => x m (α, q)) (fun l => Fl (α, l)) (via h) o) :
    (blockRead o r y).1 = (decide (∀ i, ac i = true) &&
        decide (∀ m h, (decN m (testN o N Fl m h)).1 = false)) ∧
      ∀ m h, Carries m (fun α => v m h α + (blockRead o r y).2 h m α) (outN o N Fl m h)
        (c m (0, m, false) + c m (0, m, true)) := by
  set fr : InPair → Frame j := fun i => (y i).2 with hfr
  have hpair := fun m => carries_pair (m := m) (x := x m) (fr := fr) (N := N) (Fl := Fl)
    (c := c m) (h m)
  have hrec : ∀ m h, Carries m (recWord o r fr m h) (testN o N Fl m h)
      (c m (0, m, false) + c m (0, m, true) +
        (c m (via h, m, false) + c m (via h, m, true))) := by
    intro m h
    refine ((((hpair m 0 h).add (hpair m (via h) (!o))).add (Carries.leaf fun α =>
      sideF (!m) (pic m (Fl (α, .inr (h, 0)))))).add (Carries.leaf fun α =>
        (pic m (Fl (α, readL m h))).2)).congr (fun α => ?_) rfl (by rw [add_zero, add_zero])
    rw [recWord, hr]
    ring
  have hdec := fun m h => (hrec m h).dec
  refine ⟨?_, fun m h => ?_⟩
  · change (decide _ && decide (∀ m h, (dec m (recWord o r fr m h)).1 = false)) = _
    simp only [hdec, hy]
  · refine (((hpair m (via h) o).shift (dec m (recWord o r fr m h)).2).addTop
      (decN m (testN o N Fl m h)).2).congr (fun α => ?_) rfl ?_
    · rw [hv]
      exact (add_assoc _ _ _).symm
    · rw [hdec]
      grind

/-- **Block teleportation prepares a Bell pair of level `j + 1`**, with the errors
`FibonacciScheme.outN` of the chosen input pairs. -/
theorem isBell_blockStage (o : Bool) (M : ℕ) {B : SelectCircuit (Bool × Frame j)}
    {out : Bool × Addr j → B.Q} {acc : (B.L → Fault) → Bool}
    {n : (B.L → Fault) → Bool → Bool → Noise j} {cb : (B.L → Fault) → (B.L → Bool) → Bool → Bool}
    (hB : IsBell B out acc n cb) :
    IsBell (blockStage o M B out) (blockOut o) (blockAcc o acc n) (blockNoise o acc n)
      fun F ω m => blockVal acc cb F ω 0 m := by
  classical
  have key : ∀ (F : BlockL j M B.L → Fault) (ω : BlockL j M B.L → Bool),
      (((blockStage o M B out).outcome F ω).1 = blockAcc o acc n F) ∧ ∀ m h,
        Carries m (fun α => (pic m ((blockStage o M B out).run F ω)).v (blockOut o (h, α)) +
          ((blockStage o M B out).outcome F ω).2 h m α) (blockNoise o acc n F m h)
            (blockVal acc cb F ω 0 m) := by
    intro F ω
    obtain ⟨X, hX, -, hrun, hout⟩ := stage_spec (S := fun _ : InPair => B) (out := fun _ => out)
      (ok := fun _ x => x.1) (M := M) (C := teleC o) (rd := blockRead o) (slot := pairSlot)
      pairSlot_injective (fun _ => hB.ne_nil) (fun _ => acc) (fun _ => hB.accept) F ω
    obtain ⟨h1, h2⟩ := blockRead_spec (o := o) (x := X) (N := inN acc n F)
      (Fl := fun l => F (.inr l)) (c := fun m i => cb (partGot (fun _ => acc) F F i)
        (partGot (fun _ => acc) F ω i) m) (y := fun i => B.outcome (partGot (fun _ => acc) F F i)
          (partGot (fun _ => acc) F ω i)) (fun i => hB.accept _ _) (fun m i h =>
            (hB.carries (partGot (fun _ => acc) F F i) (partGot (fun _ => acc) F ω i) m
              h).congr (fun a => congrArg (· + _) (hX m i (h, a))) rfl rfl)
      (r := fun x => (picRun (teleC o) ((teleC o).basis x.2) (fun l => F (Sum.inr (x.1, l)))
        (fun l => ω (Sum.inr (x.1, l))) fun q => X ((teleC o).basis x.2) (x.1, q)).r x.2)
      (fun m h α => by
        change (picRun (teleC o) ((teleC o).basis (readL m h)) (fun l => F (Sum.inr (α, l)))
          (fun l => ω (Sum.inr (α, l))) fun q => X ((teleC o).basis (readL m h)) (α, q)).r _ = _
        rw [basis_readL]
        exact (picRun_teleC o m h _ _ _).2)
      (v := fun m h α => (pic m ((blockStage o M B out).run F ω)).v (blockOut o (h, α)))
      fun m h α => (hrun m α (via h, o)).trans (picRun_teleC o m h _ _ _).1
    rw [← hout] at h1 h2
    exact ⟨h1, h2⟩
  refine ⟨?_, fun F ω => (key F ω).1, fun F ω => (key F ω).2, flip_blockVal hB.flip⟩
  intro h
  have h1 := (blockStage o M B out).complete (.inr (Classical.arbitrary _, .inl 0))
  rw [h] at h1
  exact List.not_mem_nil h1

end FibonacciScheme
