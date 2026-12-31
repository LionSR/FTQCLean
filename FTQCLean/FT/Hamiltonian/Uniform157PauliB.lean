/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentPrefixRuns
import FTQCLean.FT.Hamiltonian.Uniform157Uncopy
import FTQCLean.FT.Hamiltonian.Uniform157Pauli
/-!
# Lemma 15.7: the Pauli frame of a run in the basis of the \*-decoder

The run of the simulation `QHam.ftW E σ` with a pattern of Pauli faults, read in the basis of
the \*-decoder (`QHam.decB`), is the ideal run in that basis moved by a binary frame
(`QHam.bfr`, `QHam.exists_runB_eq`): the frame of the faults (`QHam.gfr`) with

* the flip and the sign bit exchanged on the cells of `QHam.prepCells` (the Hadamard
  transform);
* at the measured ancilla of a measurement in the basis `Z`, the flips of the cells added to
  the `X` bits of the measured qubits and the `Z` bits of the measured qubits added to the sign
  bits of the cells; at a measurement in the basis `X`, the flips of the cells added to the `Z`
  bits and the `X` bits added to the sign bits of the cells (`QHam.measUncopy`).

The frame of the run at a block of the \*-decoder (`QHam.BFr.word`) is the word of the sign
bits of its seven cells, or of the `Z` bits of its seven qubits: a flip of the block multiplies
the sign of the frame by the sign of the pairing with this word (`QHam.BFr.sgn_fl`).

## Main definitions

* `QHam.runB`, `QHam.runB0`: the run with Pauli faults and the ideal run, in the basis of the
  decoder.
* `QHam.bfr`: the frame of a pattern of faults in the basis of the decoder.
* `QHam.BFr.word`: the frame at a block.
* `QHam.flipped`: the blocks flipped by a shift of the configurations of `E`.
* `QHam.BlockFam.sgE`: the sign of the decoded frames of a list of blocks.

## Main statements

* `QHam.exists_runB_eq`: the run in the basis of the decoder is the ideal one moved by the
  frame.
* `QHam.BFr.sgn_fl`, `QHam.BFr.sh_fl`: the flips of the blocks against a frame.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eqs. (15.63) and (15.67); Section 14.4.2; Lemma 14.5.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-- **The run of the simulation with a pattern of Pauli faults, in the basis of the decoder**
(`QHam.decB`). -/
noncomputable def runB (E : STower.Circuit Out) (σ : E.L → ℕ)
    (G : (ftW E σ).L → GFault (ftW E σ).Q) : Cfg (ftW E σ).L (ftW E σ).Q → ℂ :=
  decB E σ (runC (ftW E σ).prog (gpM (ftW E σ) G))

/-- **The ideal run of the simulation, in the basis of the decoder.** -/
noncomputable def runB0 (E : STower.Circuit Out) (σ : E.L → ℕ) :
    Cfg (ftW E σ).L (ftW E σ).Q → ℂ :=
  runB E σ fun _ => GFault.one _

/-- The list of the blocks of the \*-decoder flipped by a shift of the configurations of `E`. -/
noncomputable def flipped (E : STower.Circuit Out) (t : Cfg E.L E.Q) :
    List ({l : E.L // IsLive E l} ⊕ E.Q) :=
  (univ.filter fun i => cfgIdx (IsLive E) t i = true).toList

/-- **The sign of the decoded frames of a list of blocks**: for every block of the list, the
sign of the decoded bit of the sum of its frame estimate and the word `f` of the block. -/
def BlockFam.sgE {X ι : Type} (F : BlockFam X ι) (f : ι → W7) (is : List ι) (p : X) : ℂ :=
  (is.map fun i => if dec (F.e i p + f i) then (-1 : ℂ) else 1).prod

/-- The sign bits that the change of basis of the measured ancillas adds to the cells: on the
cells of a measurement in the basis `Z` the `Z` bits of its measured qubits, on those of a
measurement in the basis `X` their `X` bits. -/
noncomputable def mPh (E : STower.Circuit Out) (σ : E.L → ℕ)
    (W : BFr (ftW E σ).L (ftW E σ).Q) : (ftW E σ).L → Bool :=
  fun c => ∑ l : E.L, ∑ i : Fin 7,
    if measCell E σ l i = c then
      (match measKind E l with
        | some false => boolOf (W.z (ancQub E σ l i))
        | some true => boolOf (W.x (ancQub E σ l i))
        | none => false)
    else false

/-- The `Z` bits that the change of basis of the measured ancillas adds to the qubits: on the
measured qubits of a measurement in the basis `X`, the flips of its cells. -/
noncomputable def mZ (E : STower.Circuit Out) (σ : E.L → ℕ) (s : (ftW E σ).L → Bool) :
    (ftW E σ).Q → F2 :=
  fun x => ∑ l : E.L, ∑ i : Fin 7,
    if measKind E l = some true ∧ ancQub E σ l i = x then F2.ofBool (s (measCell E σ l i)) else 0

/-- **A binary frame of the simulation in the basis of the decoder**: the flip and the sign
bit are exchanged on the cells of `QHam.prepCells`, and the measured ancillas are disentangled
from the cells of their measurements. -/
noncomputable def BFr.toB (E : STower.Circuit Out) (σ : E.L → ℕ)
    (W : BFr (ftW E σ).L (ftW E σ).Q) : BFr (ftW E σ).L (ftW E σ).Q where
  c := fun l => if l ∈ prepCells E σ then W.a l else W.c l
  a := fun l => xor (if l ∈ prepCells E σ then W.c l else W.a l) (mPh E σ W l)
  x := W.x + mCopy E σ W.c
  z := W.z + mZ E σ W.c

/-- **The Pauli frame of a run of the simulation, in the basis of the decoder.** -/
noncomputable def bfr (E : STower.Circuit Out) (σ : E.L → ℕ)
    (G : (ftW E σ).L → GFault (ftW E σ).Q) : BFr (ftW E σ).L (ftW E σ).Q :=
  (gfr (ftW E σ) G).toB E σ

/-- **The frame at a block of the \*-decoder**: the word of the sign bits of the seven cells of
the block of a location, of the `Z` bits of the seven qubits of the data block of a qubit. -/
noncomputable def BFr.word (E : STower.Circuit Out) (σ : E.L → ℕ)
    (W : BFr (ftW E σ).L (ftW E σ).Q) : {l : E.L // IsLive E l} ⊕ E.Q → W7 :=
  Sum.elim (fun l j => W.a (liveCell E σ l.val j)) fun q j => boolOf (W.z (dataQub E σ q j))

/-! ### The frames through the change of basis of the decoder -/

/-- The sign `±1` of a bit is the sign `(-1)^b`. -/
theorem ite_neg_one_eq_sg (b : Bool) : (if b then (-1 : ℂ) else 1) = F2.sign ℂ (F2.ofBool b) := by
  cases b <;> simp

/-- The sign of a frame at a configuration, as a product of signs `(-1)^b`. -/
theorem BFr.sgn_eq {L Q : Type} [Fintype L] [Fintype Q] (W : BFr L Q) (p : Cfg L Q) :
    W.sgn p = (∏ l, F2.sign ℂ (F2.ofBool (W.a l && p.1 l))) * F2.sign ℂ (W.z ⬝ᵥ p.2) := by
  simp only [BFr.sgn, ite_neg_one_eq_sg]

section Frames

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q]

/-- **The action of a binary frame** on amplitude vectors: the sign of the frame at a
configuration times the amplitude at the shifted configuration. -/
noncomputable def BFr.op (W : BFr L Q) (ξ : Cfg L Q → ℂ) : Cfg L Q → ℂ :=
  fun p => W.sgn p * ξ (W.sh p)

/-- **The frame after the Hadamard transform of the cells of `C`**: the flips and the sign
bits exchanged on `C`. -/
def BFr.had (C : Finset L) (W : BFr L Q) : BFr L Q where
  c := fun l => if l ∈ C then W.a l else W.c l
  a := fun l => if l ∈ C then W.c l else W.a l
  x := W.x
  z := W.z

omit [Fintype L] [DecidableEq L] in
/-- The sign of a register on `C`, as a product of signs `(-1)^b`. -/
theorem cellSign_eq (C : Finset L) (s s' : L → Bool) :
    cellSign C s s' = ∏ l ∈ C, F2.sign ℂ (F2.ofBool (s l && s' l)) := by
  simp only [cellSign, ite_neg_one_eq_sg]

/-- **The signs of a frame through the Hadamard transform of the cells of `C`**: for a register
`s` with `s + c = p` off `C`, the sign of `s + c` against `p` on `C` times the sign of the frame
at `s + c` is a constant times the sign of the transformed frame at `p` and the sign of `s`
against the transformed configuration on `C`. -/
theorem cellSign_mul_sgn (C : Finset L) (W : BFr L Q) (s : L → Bool) (p : Cfg L Q)
    (h : ∀ l, l ∉ C → s l = p.1 l + W.c l) :
    cellSign C (s + W.c) p.1 * W.sgn (s + W.c, p.2) =
      (∏ l ∈ C, F2.sign ℂ (F2.ofBool (W.a l && W.c l))) *
        ((W.had C).sgn p * cellSign C s (p.1 + (W.had C).c)) := by
  have key : ∀ s c a q : Bool, F2.sign ℂ (F2.ofBool ((s + c) && q)) * F2.sign ℂ (F2.ofBool (a && (s
    + c))) =
      F2.sign ℂ (F2.ofBool (a && c)) * (F2.sign ℂ (F2.ofBool (c && q)) * F2.sign ℂ (F2.ofBool (s &&
        (q + a)))) := fun s c a q => by
    rw [← F2.sign_add, ← F2.sign_add, ← F2.sign_add]
    congr 1
    revert s c a q
    decide
  have hoff : ∀ l ∈ Cᶜ,
      F2.sign ℂ (F2.ofBool (W.a l && (s + W.c) l)) = F2.sign ℂ (F2.ofBool ((W.had C).a l && p.1 l))
        := by
    intro l hl
    have hl' : l ∉ C := mem_compl.mp hl
    simp only [BFr.had, hl', ↓reduceIte, Pi.add_apply, h l hl', add_assoc, BooleanRing.add_self,
      add_zero]
  have hon : ∀ l ∈ C, F2.sign ℂ (F2.ofBool ((s + W.c) l && p.1 l)) * F2.sign ℂ (F2.ofBool (W.a l &&
    (s + W.c) l)) =
      F2.sign ℂ (F2.ofBool (W.a l && W.c l)) * (F2.sign ℂ (F2.ofBool ((W.had C).a l && p.1 l)) *
        F2.sign ℂ (F2.ofBool (s l && (p.1 + (W.had C).c) l))) := by
    intro l hl
    simp only [BFr.had, hl, ↓reduceIte, Pi.add_apply]
    exact key _ _ _ _
  rw [BFr.sgn_eq, BFr.sgn_eq, cellSign_eq, cellSign_eq,
    ← prod_mul_prod_compl C (fun l => F2.sign ℂ (F2.ofBool (W.a l && (s + W.c, p.2).1 l))),
    ← prod_mul_prod_compl C (fun l => F2.sign ℂ (F2.ofBool ((W.had C).a l && p.1 l)))]
  rw [prod_congr rfl hoff]
  have e := prod_congr rfl hon
  rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib] at e
  rw [show (W.had C).z = W.z from rfl]
  dsimp only
  linear_combination (∏ l ∈ Cᶜ, F2.sign ℂ (F2.ofBool ((W.had C).a l && p.1 l))) * F2.sign ℂ (W.z ⬝ᵥ
    p.2) * e

/-- **The Hadamard transform of the cells of `C` conjugates a frame**: it turns the action of a
frame into a constant times the action of the frame with flips and sign bits exchanged on
`C`. -/
theorem cellHad_op (C : Finset L) (W : BFr L Q) (ξ : Cfg L Q → ℂ) :
    cellHad C (W.op ξ) =
      (∏ l ∈ C, F2.sign ℂ (F2.ofBool (W.a l && W.c l))) • (W.had C).op (cellHad C ξ) := by
  funext p
  rw [Pi.smul_apply, smul_eq_mul, BFr.op, cellHad_apply, cellHad_apply,
    ← Equiv.sum_comp (Equiv.addRight W.c), mul_sum, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  have hb : ∀ a b c : Bool, a + b = c ↔ a = c + b := by decide
  have hsh : ∀ l, l ∉ C → ((W.had C).sh p).1 l = p.1 l + W.c l := fun l hl => by
    simp only [BFr.had, BFr.sh, Pi.add_apply, hl, ↓reduceIte]
  have hiff : (∀ l, l ∉ C → (s + W.c) l = p.1 l) ↔
      ∀ l, l ∉ C → s l = ((W.had C).sh p).1 l :=
    forall_congr' fun l => imp_congr_right fun hl => (hb _ _ _).trans (by rw [hsh l hl])
  split_ifs with h1 h2 h2
  · have hcc : W.c + W.c = 0 := funext fun l => BooleanRing.add_self _
    have h3 : W.sh (s + W.c, p.2) = (s, ((W.had C).sh p).2) := by
      simp only [BFr.sh, BFr.had, add_assoc, hcc, add_zero]
    have hc : ∀ l, l ∉ C → s l = p.1 l + W.c l := fun l hl => (h2 l hl).trans (hsh l hl)
    simp only [Equiv.coe_addRight]
    rw [BFr.op, h3, show ((W.had C).sh p).1 = p.1 + (W.had C).c from rfl]
    linear_combination ((Real.sqrt 2 : ℂ)⁻¹ ^ C.card * ξ (s, ((W.had C).sh p).2)) *
      cellSign_mul_sgn C W s p hc
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · ring

end Frames

/-- `F2.ofBool` of a sum of bits is the sum of the `F2.ofBool`. -/
theorem bf_sum {ι : Type} (s : Finset ι) (f : ι → Bool) :
    F2.ofBool (∑ i ∈ s, f i) = ∑ i ∈ s, F2.ofBool (f i) :=
  map_sum (AddMonoidHom.mk' F2.ofBool bf_add) f s

/-- The sign of a sum is the product of the signs. -/
theorem sg_sum {ι : Type} (s : Finset ι) (f : ι → F2) :
    F2.sign ℂ (∑ i ∈ s, f i) = ∏ i ∈ s, F2.sign ℂ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, F2.sign_add, ih]

/-- The sign of a frame as the sign of one sum. -/
theorem BFr.sgn_eq_sg {L Q : Type} [Fintype L] [Fintype Q] (W : BFr L Q) (p : Cfg L Q) :
    W.sgn p = F2.sign ℂ (∑ c, F2.ofBool (W.a c) * F2.ofBool (p.1 c) + W.z ⬝ᵥ p.2) := by
  rw [BFr.sgn_eq, F2.sign_add, sg_sum]
  simp only [bf_and]

/-- The sign bit that the change of basis of the measured ancillas adds to the cell of the
measurement `l` at the position `i`: the `Z` bit (the `X` bit) of its measured qubit for a
measurement in the basis `Z` (in the basis `X`). -/
noncomputable def mBit (E : STower.Circuit Out) (σ : E.L → ℕ)
    (W : BFr (ftW E σ).L (ftW E σ).Q) (l : E.L) (i : Fin 7) : Bool :=
  match measKind E l with
  | some false => boolOf (W.z (ancQub E σ l i))
  | some true => boolOf (W.x (ancQub E σ l i))
  | none => false

/-- The measured qubits of the measurements are distinct. -/
theorem ancQub_inj {E : STower.Circuit Out} {σ : E.L → ℕ} {l l' : E.L} {i i' : Fin 7}
    (h : ancQub E σ l i = ancQub E σ l' i') : l = l' ∧ i = i' := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact ⟨(Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h1))).1, h2⟩

/-- **The sign bits that the change of basis adds, against a register**. -/
theorem sum_bf_mPh (E : STower.Circuit Out) (σ : E.L → ℕ) (W : BFr (ftW E σ).L (ftW E σ).Q)
    (s : (ftW E σ).L → Bool) :
    ∑ c, F2.ofBool (mPh E σ W c) * F2.ofBool (s c) =
      ∑ l, ∑ i, F2.ofBool (mBit E σ W l i) * F2.ofBool (s (measCell E σ l i)) := by
  have e : ∀ c, mPh E σ W c =
      ∑ l, ∑ i, if measCell E σ l i = c then mBit E σ W l i else false := fun c => rfl
  simp only [e, bf_sum, apply_ite F2.ofBool, bf_false, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [sum_ite_eq]; simp

/-- The pairing of a word with the copied cells. -/
theorem dotProduct_mCopy (E : STower.Circuit Out) (σ : E.L → ℕ) (z : (ftW E σ).Q → F2)
    (s : (ftW E σ).L → Bool) :
    z ⬝ᵥ mCopy E σ s = ∑ l, ∑ i,
      if measKind E l = some false then
        z (ancQub E σ l i) * F2.ofBool (s (measCell E σ l i)) else 0 := by
  simp only [dotProduct, mCopy, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases hk : measKind E l = some false
  · simp only [hk, true_and, ↓reduceIte, mul_ite, mul_zero]
    rw [sum_ite_eq]
    simp
  · simp [hk]

/-- The pairing of the `Z` bits added at the measurements in the basis `X` with a word. -/
theorem mZ_dotProduct (E : STower.Circuit Out) (σ : E.L → ℕ) (s : (ftW E σ).L → Bool)
    (y : (ftW E σ).Q → F2) :
    mZ E σ s ⬝ᵥ y = ∑ l, ∑ i,
      if measKind E l = some true then F2.ofBool (s (measCell E σ l i)) * y (ancQub E σ l i) else 0
        := by
  simp only [dotProduct, mZ, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases hk : measKind E l = some true
  · simp only [hk, true_and, ↓reduceIte, ite_mul, zero_mul]
    rw [sum_ite_eq]
    simp
  · simp [hk]

/-- The sign of the change of basis as the sign of one sum. -/
theorem mSign_eq (E : STower.Circuit Out) (σ : E.L → ℕ) (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    mSign E σ p = F2.sign ℂ (∑ l, ∑ i, if measKind E l = some true then
      F2.ofBool (p.1 (measCell E σ l i)) * p.2 (ancQub E σ l i) else 0) := by
  rw [mSign, sg_sum]
  refine prod_congr rfl fun l _ => ?_
  rw [sg_sum]
  refine prod_congr rfl fun i _ => ?_
  by_cases hk : measKind E l = some true
  · simp only [hk, true_and, ↓reduceIte]
    cases p.1 (measCell E σ l i) <;>
      rcases F2.eq_zero_or_eq_one (p.2 (ancQub E σ l i)) with h | h <;> simp [h]
  · simp [hk]

/-- The copy of the cells is additive. -/
theorem mCopy_add (E : STower.Circuit Out) (σ : E.L → ℕ) (s t : (ftW E σ).L → Bool) :
    mCopy E σ (s + t) = mCopy E σ s + mCopy E σ t := by
  funext x
  simp only [mCopy, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [bf_add]

/-- The copy of the cells vanishes on the measured qubits of the measurements in the basis
`X`. -/
theorem mCopy_ancQub (E : STower.Circuit Out) (σ : E.L → ℕ) (s : (ftW E σ).L → Bool)
    {l : E.L} (hl : measKind E l = some true) (i : Fin 7) :
    mCopy E σ s (ancQub E σ l i) = 0 := by
  refine sum_eq_zero fun l' _ => sum_eq_zero fun i' _ => ite_eq_right_iff.mpr fun h => ?_
  obtain ⟨rfl, -⟩ := ancQub_inj h.2
  rw [hl] at h
  exact absurd h.1 (by simp)

/-- `F2.ofBool` of an exclusive or is the sum. -/
theorem bf_xor (a b : Bool) : F2.ofBool (xor a b) = F2.ofBool a + F2.ofBool b :=
  bf_add a b

/-- **The frame after the change of basis of the measured ancillas**: the sign bits of the
cells of the measurements gain the bits of their measured qubits (`QHam.mPh`), and the measured
qubits gain the flips of the cells: as `X` bits at the measurements in the basis `Z`, as `Z`
bits at those in the basis `X`. -/
noncomputable def BFr.unc (E : STower.Circuit Out) (σ : E.L → ℕ)
    (W : BFr (ftW E σ).L (ftW E σ).Q) : BFr (ftW E σ).L (ftW E σ).Q where
  c := W.c
  a := fun l => xor (W.a l) (mPh E σ W l)
  x := W.x + mCopy E σ W.c
  z := W.z + mZ E σ W.c

/-- **The change of basis of the measured ancillas conjugates a frame**: it turns the action
of a frame into a constant sign times the action of the frame after the change of basis. -/
theorem measUncopy_op (E : STower.Circuit Out) (σ : E.L → ℕ)
    (W : BFr (ftW E σ).L (ftW E σ).Q) (ξ : Cfg (ftW E σ).L (ftW E σ).Q → ℂ) :
    measUncopy E σ (W.op ξ) = F2.sign ℂ (∑ l, ∑ i, if measKind E l = some true then
      F2.ofBool (W.c (measCell E σ l i)) * W.x (ancQub E σ l i) else 0) •
        (W.unc E σ).op (measUncopy E σ ξ) := by
  funext p
  have hsh : W.sh (mShift E σ p) = mShift E σ ((W.unc E σ).sh p) := by
    have key : ∀ a b c d : F2, a + b + c = a + (c + d) + (b + d) := by decide
    refine Prod.ext rfl (funext fun x => ?_)
    simp only [BFr.sh, mShift, BFr.unc, mCopy_add, Pi.add_apply]
    exact key _ _ _ _
  have hsg : mSign E σ p * W.sgn (mShift E σ p) =
      F2.sign ℂ (∑ l, ∑ i, if measKind E l = some true then
        F2.ofBool (W.c (measCell E σ l i)) * W.x (ancQub E σ l i) else 0) *
        ((W.unc E σ).sgn p * mSign E σ ((W.unc E σ).sh p)) := by
    rw [mSign_eq, mSign_eq, BFr.sgn_eq_sg, BFr.sgn_eq_sg, ← F2.sign_add, ← F2.sign_add,
      ← F2.sign_add]
    congr 1
    simp only [mShift, BFr.unc, BFr.sh, bf_xor, add_mul, sum_add_distrib, dotProduct_add,
      add_dotProduct, dotProduct_mCopy, mZ_dotProduct, sum_bf_mPh, Pi.add_apply]
    have e : ∀ pm cm pa xa : F2,
        pm * pa = cm * xa + xa * pm + cm * pa + (pm + cm) * (pa + xa) := by
      decide
    have key : ∀ l i, ((if measKind E l = some true then
        F2.ofBool (p.1 (measCell E σ l i)) * p.2 (ancQub E σ l i) else 0) +
        (if measKind E l = some false then
          W.z (ancQub E σ l i) * F2.ofBool (p.1 (measCell E σ l i)) else 0)) =
        (if measKind E l = some true then
          F2.ofBool (W.c (measCell E σ l i)) * W.x (ancQub E σ l i) else 0) +
        F2.ofBool (mBit E σ W l i) * F2.ofBool (p.1 (measCell E σ l i)) +
        (if measKind E l = some true then
          F2.ofBool (W.c (measCell E σ l i)) * p.2 (ancQub E σ l i) else 0) +
        (if measKind E l = some true then
          F2.ofBool (p.1 (measCell E σ l i) + W.c (measCell E σ l i)) *
            (p.2 (ancQub E σ l i) + (W.x (ancQub E σ l i) +
              mCopy E σ W.c (ancQub E σ l i))) else 0) := by
      intro l i
      cases hk : measKind E l with
      | none => simp [mBit, hk]
      | some b =>
        cases b
        · simp [mBit, hk, bf_boolOf]
        · simp only [mBit, hk, mCopy_ancQub E σ W.c hk, bf_boolOf, ↓reduceIte, bf_add,
            Option.some.injEq, Bool.true_eq_false, add_zero]
          exact e _ _ _ _
    have hs := Finset.sum_congr rfl fun l (_ : l ∈ univ) =>
      Finset.sum_congr rfl fun i (_ : i ∈ univ) => key l i
    simp only [sum_add_distrib] at hs
    linear_combination hs
  change mSign E σ p * (W.sgn (mShift E σ p) * ξ (W.sh (mShift E σ p))) = _ *
    ((W.unc E σ).sgn p * (mSign E σ ((W.unc E σ).sh p) *
      ξ (mShift E σ ((W.unc E σ).sh p))))
  rw [hsh, ← mul_assoc, hsg]
  ring

/-- The cells of the measurements are not cells of the preparations. -/
theorem measCell_notMem_prepCells (E : STower.Circuit Out) (σ : E.L → ℕ) (l : E.L)
    (i : Fin 7) : measCell E σ l i ∉ prepCells E σ := by
  simp only [prepCells, mem_filter, mem_univ, true_and, not_exists, not_and]
  intro x _ _ j _ h
  exact absurd (gs_inj (Sum.inl.inj h)).2 (by simp)

/-- The ancillas copied by the cells depend only on the cells of the measurements. -/
theorem mCopy_congr (E : STower.Circuit Out) (σ : E.L → ℕ) {s t : (ftW E σ).L → Bool}
    (h : ∀ l i, s (measCell E σ l i) = t (measCell E σ l i)) : mCopy E σ s = mCopy E σ t := by
  funext x
  simp only [mCopy, h]

/-- The `Z` bits of the cells depend only on the cells of the measurements. -/
theorem mZ_congr (E : STower.Circuit Out) (σ : E.L → ℕ) {s t : (ftW E σ).L → Bool}
    (h : ∀ l i, s (measCell E σ l i) = t (measCell E σ l i)) : mZ E σ s = mZ E σ t := by
  funext x
  simp only [mZ, h]

/-- The frame in the basis of the decoder is the frame moved by the Hadamard transform of the
cells of the preparations, then by the change of basis of the measured ancillas. -/
theorem BFr.toB_eq_unc_had (E : STower.Circuit Out) (σ : E.L → ℕ)
    (W : BFr (ftW E σ).L (ftW E σ).Q) : W.toB E σ = (W.had (prepCells E σ)).unc E σ := by
  have h : ∀ l i, (W.had (prepCells E σ)).c (measCell E σ l i) = W.c (measCell E σ l i) :=
    fun l i => by simp [BFr.had, measCell_notMem_prepCells]
  simp only [BFr.toB, BFr.unc, mCopy_congr E σ h, mZ_congr E σ h]
  rfl

/-- **The basis of the decoder moves a frame**: up to a constant sign, the change of basis of
the decoder sends the action of a frame to the action of the frame in the basis of the
decoder. -/
theorem decB_op (E : STower.Circuit Out) (σ : E.L → ℕ) (W : BFr (ftW E σ).L (ftW E σ).Q) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ ξ,
      decB E σ (W.op ξ) = κ • (W.toB E σ).op (decB E σ ξ) := by
  refine ⟨(∏ l ∈ prepCells E σ, F2.sign ℂ (F2.ofBool (W.a l && W.c l))) *
    F2.sign ℂ (∑ l, ∑ i, if measKind E l = some true then
      F2.ofBool ((W.had (prepCells E σ)).c (measCell E σ l i)) * W.x (ancQub E σ l i) else 0),
    mul_ne_zero (prod_ne_zero_iff.mpr fun _ _ => sg_ne_zero _) (sg_ne_zero _), fun ξ => ?_⟩
  simp only [decB, LinearMap.comp_apply, cellHad_op, map_smul, measUncopy_op,
    BFr.toB_eq_unc_had, smul_smul]
  rfl

/-- **The run with Pauli faults in the basis of the decoder is the ideal run moved by its
frame** (Lemma 15.7, eq. (15.63); Section 14.4.2): up to a nonzero constant, the amplitude is
the sign of the frame times the ideal amplitude at the shifted configuration. -/
theorem exists_runB_eq (E : STower.Circuit Out) (σ : E.L → ℕ)
    (G : (ftW E σ).L → GFault (ftW E σ).Q) :
    ∃ ε : ℂ, ε ≠ 0 ∧ ∀ p : Cfg (ftW E σ).L (ftW E σ).Q,
      runB E σ G p = ε * ((bfr E σ G).sgn p * runB0 E σ ((bfr E σ G).sh p)) := by
  obtain ⟨ε, hε, h₁⟩ := exists_runC_gpM_eq (ftW E σ) G
  obtain ⟨κ, hκ, h₂⟩ := decB_op E σ (gfr (ftW E σ) G)
  have h₀ : runC (ftW E σ).prog (gpM (ftW E σ) fun _ => GFault.one _) =
      runC (ftW E σ).prog (idealM (ftW E σ)) :=
    runC_congr fun x _ => gSand_one (ftW E σ) x.1
  have h₃ : runC (ftW E σ).prog (gpM (ftW E σ) G) =
      ε • (gfr (ftW E σ) G).op (runC (ftW E σ).prog (idealM (ftW E σ))) :=
    funext fun p => h₁ p
  refine ⟨ε * κ, mul_ne_zero hε hκ, fun p => ?_⟩
  rw [runB, h₃, map_smul, h₂, runB0, runB, h₀, bfr]
  simp only [Pi.smul_apply, smul_eq_mul, BFr.op]
  ring

/-! ### The signs of the flips of the blocks -/

/-- The sign of the pairing of two words is the product of the signs of their common bits. -/
theorem pairing_eq_prod_sg (u b : W7) :
    (pairing u b : ℂ) = ∏ j, F2.sign ℂ (F2.ofBool (u j && b j)) := by
  have h : ((pairing u b : ℤ) : ℂ) = if par (fun j => u j && b j) then -1 else 1 := by
    rw [pairing]
    split_ifs <;> simp
  rw [h, ite_neg_one_eq_sg]
  simp only [Fin.prod_univ_seven, par, bf_add, F2.sign_add]

/-- The sign `(-1)^(a (s + t))` is the product of the signs `(-1)^(a s)` and `(-1)^(a t)`. -/
theorem sg_bf_and_add_mul (a s t : Bool) :
    F2.sign ℂ (F2.ofBool (a && (s + t))) = F2.sign ℂ (F2.ofBool (a && s)) * F2.sign ℂ (F2.ofBool (a
      && t)) := by
  cases a <;> cases s <;> cases t <;> simp [show (true + true : Bool) = false from rfl]

/-- **The sign of the cells flipped by a word on seven distinct cells** is the sign of the
pairing of the word with the sign bits of the cells. -/
theorem prod_sg_cellWord {L : Type} [Fintype L] [DecidableEq L] (a : L → Bool)
    {c : Fin 7 → L} (hc : Function.Injective c) (u : W7) :
    ∏ l, F2.sign ℂ (F2.ofBool (a l && cellWord c u l)) = pairing u (fun j => a (c j)) := by
  rw [← prod_subset (subset_univ (univ.image c)) fun l _ hl => ?_, prod_image
    fun i _ j _ h => hc h, pairing_eq_prod_sg]
  · refine prod_congr rfl fun j _ => ?_
    rw [cellWord_apply hc, Bool.and_comm]
  · rw [cellWord_apply_of_ne u fun i h => hl (mem_image.mpr ⟨i, mem_univ i, h⟩),
      Bool.and_false, bf_false, F2.sign_zero]

/-- **The sign of the qubits flipped by a word on seven distinct qubits** is the sign of the
pairing of the word with the `Z` bits of the qubits. -/
theorem sg_dotProduct_qubWord {Q : Type} [Fintype Q] [DecidableEq Q] (z : Q → F2)
    {c : Fin 7 → Q} (hc : Function.Injective c) (u : W7) :
    F2.sign ℂ (z ⬝ᵥ qubWord c u) = pairing u (fun j => boolOf (z (c j))) := by
  have e : z ⬝ᵥ qubWord c u = ∑ j, z (c j) * (if u j then 1 else 0) := by
    rw [dotProduct, ← sum_subset (subset_univ (univ.image c)) fun x _ hx => ?_,
      sum_image fun i _ j _ h => hc h]
    · exact sum_congr rfl fun j _ => by rw [qubWord_apply hc]
    · rw [qubWord, sum_eq_zero fun i _ => ite_eq_right_iff.mpr fun h =>
        absurd (mem_image.mpr ⟨i, mem_univ i, h⟩) hx, mul_zero]
  rw [e, pairing_eq_prod_sg]
  simp only [Fin.sum_univ_seven, Fin.prod_univ_seven, F2.sign_add]
  have h : ∀ (b : Bool) (x : F2), F2.sign ℂ (x * if b then 1 else 0) =
    F2.sign ℂ (F2.ofBool (b && boolOf x)) :=
    fun b x => by
      cases b <;> rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> simp [boolOf_zero, boolOf_one]
  simp only [h]

/-- The cells of the block of a live location are distinct. -/
theorem liveCell_injective (E : STower.Circuit Out) (σ : E.L → ℕ) (l : E.L) :
    Function.Injective (liveCell E σ l) := by
  unfold liveCell
  split
  · exact measCell_injective E σ l
  · exact prepCell_injective E σ l

/-- **A flip of a block multiplies the sign of a frame by the sign of the pairing with the
frame at the block.** -/
theorem BFr.sgn_fl (E : STower.Circuit Out) (σ : E.L → ℕ) (W : BFr (ftW E σ).L (ftW E σ).Q)
    (i : {l : E.L // IsLive E l} ⊕ E.Q) (u : W7) (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    W.sgn ((starFam E σ).fl i u p) = (pairing u (W.word E σ i) : ℂ) * W.sgn p := by
  rw [BFr.sgn_eq, BFr.sgn_eq]
  rcases i with l | q
  · simp only [starFam, Sum.elim_inl, flCells, BFr.word, Pi.add_apply, sg_bf_and_add_mul,
      prod_mul_distrib, prod_sg_cellWord _ (liveCell_injective E σ l.val)]
    ring
  · have hc : Function.Injective (dataQub E σ q) := fun i j h => (Prod.mk.inj h).2
    simp only [starFam, Sum.elim_inr, flQubs, BFr.word, dotProduct_add, F2.sign_add,
      sg_dotProduct_qubWord _ hc]
    ring

/-- The flips of the blocks commute with the shift of a frame. -/
theorem BFr.sh_fl (E : STower.Circuit Out) (σ : E.L → ℕ) (W : BFr (ftW E σ).L (ftW E σ).Q)
    (i : {l : E.L // IsLive E l} ⊕ E.Q) (u : W7) (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    W.sh ((starFam E σ).fl i u p) = (starFam E σ).fl i u (W.sh p) := by
  rcases i with l | q
  · simp only [starFam, Sum.elim_inl, flCells, BFr.sh, add_right_comm]
  · simp only [starFam, Sum.elim_inr, flQubs, BFr.sh, add_right_comm]

end QHam
