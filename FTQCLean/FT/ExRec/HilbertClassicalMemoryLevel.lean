/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertClassicalMemory
import FTQCLean.FT.ExRec.HilbertCompiledEC

/-!
# A tower with noiseless classical memory and nonlinear feed-forward under block-local CP faults

`FTQCLean.FT.ExRec.HilbertClassicalMemory` sets up circuits with a noiseless classical memory
(`HilbertStrip.CMCircuit`) and reduces the multi-level threshold under arbitrary block-local CP
faults to one hypothesis per level, `HilbertMB.CMLevel`. Here `CMLevel` is discharged **at every
level** for a family of circuits that is closed under compilation into the Steane code and uses
**mid-circuit measurements into the classical memory and classical control by arbitrary
(nonlinear) functions of it**: the logical outcome of a block is the Hamming decoding of seven
raw bits, a nonlinear function computed by the noiseless controller, and the controls of the
level above become controls by the composite of the decoders at the level below.

## The model

* `AKind B`: a **measurement** `meas b` of the block `b` in the `Z` basis, writing the memory slot
  `b`; or a **classically controlled gate** `ctl S f`: the idle or `CNOT` `f m` on the blocks `S`,
  chosen by an arbitrary function `f` of the memory `m : B → F2` (for instance a `CNOT` from a
  block in `|1⟩` applied when a nonlinear predicate of the earlier outcomes holds: a classically
  controlled `X`).
* `ASpec B n Out`: `n + 2` such locations, every block acted on by at most one of them, any input
  state, and any readout map of the final memory and the final `Z` readout. `ASpec.circuit` is the
  `CMCircuit`.
* `ASpec.compile`: the compilation into the Steane code. The block `b` becomes the qubits
  `(b, i)`; `meas b` becomes the seven measurements `meas (b, i)`; `ctl S f` becomes the seven
  column gates controlled by `f ∘ memDec`, where `memDec` Hamming-decodes the seven raw bits of
  every block (`decodeBit`, nonlinear). The input is encoded with zero syndromes; the readout
  decodes the final memory and the final readout. The compilation is again an `ASpec`, so the
  tower `towerSpec` iterates it.

## Main results

* `meas_gcp` (**the transversal measurement gadget, in decoded coordinates**): a product of
  projectors on the raw bits `w` of a Steane block, with at most one column replaced by an
  arbitrary operator, acts on the code space as the projector of the logical outcome
  `decodeBit w` times an operator on the syndromes. A measurement gadget does not satisfy the
  GPP (its output is not a code state); it is never needed, the block not being used again.
* `segGcp`: the decoded gadget of a good location of the compiled circuit, with any
  memory-adaptive faults, acts on the fresh inputs as the ideal instrument of the location at the
  decoded memory, for the outcome decoded from the raw records.
* `simReal`, `state_simReal`, `out_simReal` (**Lemma 14.5 with noiseless classical memory**): a
  realization of the compiled circuit with block-local faults is simulated by a realization of the
  circuit with block-local faults on its bad locations, with the raw records as realization
  memory projecting to the decoded memory, with the same outcome distribution.
* `seg_ctl`, `seg_meas`, `memDec_segNxt`: the gadgets written column by column, with memory
  frames (a measurement writes the raw bits of its block only; the decoded memory after a gadget
  is the ideal update with the decoded outcome).
* `fresh_inv`: before its gadget, every block not used yet carries the trivial syndrome.
* `ASpec.cmLevel`: `CMLevel` for every level.
* `toleratesRate_towerSpec`, `statDist_le_towerSpec` (**Theorem 10.4 with noiseless classical
  memory and nonlinear feed-forward, multi-level, under arbitrary block-local CP faults**): every
  rate below `1 / 21`.
* `feedSpec`, `toleratesRate_feedTower`: a concrete instance, a measurement whose outcome,
  decoded at every level by the composite Hamming decoders, controls a `CNOT`.

## Restrictions

* **No error correction between locations**: every block is acted on by at most one location
  (depth one, as `FTQCLean.FT.ExRec.HilbertDepthOneTower`), so the exRecs are the gadgets. The
  classically controlled gates are idles and `CNOT`s; measurements are destructive in effect (the
  block is not used again). Compiling circuits of any depth with the Steane EC gadget written in
  the classical memory (records in the memory, the Hamming decoder of the corrections as noiseless
  processing) and a fault-tolerant preparation gadget at every level remains; see the module
  docstring of `FTQCLean.FT.ExRec.HilbertClassicalMemory`.
* A measured block is only read out afterwards; a classically controlled gate acts on blocks not
  used before. So the feed-forward goes from measurements of input blocks to gates on other input
  blocks. The ideal outcome distribution of the instance is not computed here.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1 (item 5), Definitions 10.2, 10.3, 10.5, 10.6, Section 12.3
(transversal measurement of the Steane code), Theorem 10.4, Section 14.3 (Lemma 14.5,
Theorems 14.6, 14.7).
-/

open Finset Matrix
open scoped Kronecker Pointwise ComplexOrder

namespace HilbertMB

namespace AdaptiveCM

open HilbertStrip Steane713 Hamming743 PauliFrame.TInjection BlockCode Stab EnvSlice EnvCode
  DepthOne

/-! ### Decoding the classical memory -/

/-- **The decoded memory**: the Hamming decoding of the seven raw bits of every block. -/
def memDec {B : Type} (m : B × Fin 7 → F2) : B → F2 :=
  fun b => decodeBit fun i => m (b, i)

theorem decodeBit_zero : decodeBit 0 = 0 := by decide

theorem memDec_zero {B : Type} : memDec (0 : B × Fin 7 → F2) = 0 := by
  funext b
  exact decodeBit_zero

/-! ### Projectors on one bit -/

/-- The projector of the logical qubit on the value `o`. -/
def projL (o : F2) : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ :=
  Matrix.diagonal fun x => if x 0 = o then 1 else 0

/-- The projector of a qubit on the value `o`. -/
def projF2 (o : F2) : Matrix F2 F2 ℂ :=
  Matrix.diagonal fun a => if a = o then 1 else 0

theorem projL_apply (o : F2) (x x' : Fin 1 → F2) :
    projL o x x' = if x = x' ∧ x 0 = o then 1 else 0 := by
  by_cases h : x = x' <;> simp [projL, h]

theorem projF2_apply (o a a' : F2) : projF2 o a a' = if a = a' ∧ a = o then 1 else 0 := by
  by_cases h : a = a' <;> simp [projF2, h]

theorem projL_herm (o : F2) : (projL o)ᴴ = projL o := by
  ext x y
  simp only [conjTranspose_apply, projL_apply]
  by_cases h : x = y
  · subst h
    split_ifs <;> simp
  · rw [ite_eq_right (fun h' => h h'.1.symm), ite_eq_right (fun h' => h h'.1), star_zero]

theorem projL_mul_self (o : F2) : projL o * projL o = projL o := by
  rw [projL, diagonal_mul_diagonal]
  congr 1
  funext x
  split_ifs <;> simp

theorem projL_mul_ne {o o' : F2} (h : o ≠ o') : projL o * projL o' = 0 := by
  rw [projL, projL, diagonal_mul_diagonal]
  ext x y
  simp only [diagonal_apply, Matrix.zero_apply]
  split_ifs with h1 h2 h3 <;> simp_all

theorem projL_ne_zero (o : F2) : projL o ≠ 0 := fun h => by
  have := congrFun (congrFun h fun _ => o) fun _ => o
  simp [projL] at this

theorem sum_projL : ∑ o, projL o = 1 := by
  ext x y
  rw [Matrix.sum_apply, Fintype.sum_eq_single (x 0) fun o ho => by simp [projL_apply, Ne.symm ho]]
  simp [projL_apply, one_apply]

/-! ### Locations -/

/-- **The locations of the adaptive circuits**: a classically controlled gate (the idle or `CNOT`
`f m` on the blocks `S`, chosen by any function of the memory), or the `Z` measurement of a block
into its memory slot. -/
inductive AKind (B : Type) [DecidableEq B]
  /-- A gate on the blocks `S` chosen by the memory. -/
  | ctl (S : Finset B) (f : (B → F2) → DGate B) (hf : ∀ m, (f m).blk = S)
  /-- The `Z` measurement of the block `b`. -/
  | meas (b : B)

namespace AKind

variable {B : Type} [DecidableEq B]

/-- The blocks of a location. -/
def blk : AKind B → Finset B
  | ctl S _ _ => S
  | meas b => {b}

/-- The outcomes of a location. -/
def O : AKind B → Type
  | ctl _ _ _ => Unit
  | meas _ => F2

instance instFintypeO : ∀ a : AKind B, Fintype a.O
  | ctl _ _ _ => inferInstanceAs (Fintype Unit)
  | meas _ => inferInstanceAs (Fintype F2)

instance instDecEqO : ∀ a : AKind B, DecidableEq a.O
  | ctl _ _ _ => inferInstanceAs (DecidableEq Unit)
  | meas _ => inferInstanceAs (DecidableEq F2)

/-- The Kraus operator of an outcome, given the memory. -/
noncomputable def gate [Fintype B] : (a : AKind B) → (B → F2) → a.O →
    Matrix (B → Fin 1 → F2) (B → Fin 1 → F2) ℂ
  | ctl _ f _, m, _ => (f m).mat
  | meas b, _, o => place1 b (projL o)

/-- The noiseless processing of the outcome. -/
def upd : (a : AKind B) → (B → F2) → a.O → (B → F2)
  | ctl _ _ _, m, _ => m
  | meas b, m, o => Function.update m b o

/-- The column `i` of the compiled location. -/
def lift (i : Fin 7) : AKind B → AKind (B × Fin 7)
  | ctl S f hf => ctl (S ×ˢ {i}) (fun m' => (f (memDec m')).lift i)
      (fun m' => by rw [DGate.lift_blk, hf])
  | meas b => meas (b, i)

theorem lift_blk (i : Fin 7) : ∀ a : AKind B, (a.lift i).blk = a.blk ×ˢ {i}
  | ctl _ _ _ => rfl
  | meas b => by simp [lift, blk]

variable [Fintype B]

theorem place1_apply_update {Y : Type} [DecidableEq Y] (b : B) (N : Matrix Y Y ℂ)
    (σ : B → Y) (z z' : Y) :
    place1 b N (Function.update σ b z) (Function.update σ b z') = N z z' := by
  rw [place1, piKronecker_apply, Finset.prod_eq_single b (fun c _ hc => by
    rw [Function.update_of_ne hc, Function.update_of_ne hc, Function.update_of_ne hc,
      one_apply_eq]) (fun h => absurd (mem_univ b) h)]
  simp

theorem place1_ne_zero {Y : Type} [DecidableEq Y] (b : B) {N : Matrix Y Y ℂ} (hN : N ≠ 0) :
    place1 b N ≠ 0 := fun h => hN (by
  ext z z'
  rw [← place1_apply_update b N (fun _ => z) z z', h, Matrix.zero_apply, Matrix.zero_apply])

/-- **Ideal locations are projective instruments.** -/
theorem gate_proj : ∀ (a : AKind B) (m : B → F2), (KFam.mk a.O (a.gate m)).IsProj
  | ctl _ f _, m => by
    have hu := (f m).mat_isometry
    refine ⟨?_, fun _ h => ?_, fun x y hxy => by
      change Unit at x y
      exact absurd (Subsingleton.elim x y) hxy⟩
    · change ∑ _u : Unit, ((f m).mat)ᴴ * (f m).mat = 1
      rw [Fintype.sum_unique, hu]
    · change (f m).mat = 0 at h
      have h1 : ((f m).mat)ᴴ * (f m).mat = 0 := by rw [h, Matrix.mul_zero]
      rw [hu] at h1
      exact one_ne_zero h1
  | meas b, _ => by
    refine ⟨?_, fun o => place1_ne_zero b (projL_ne_zero o), fun o o' h => ?_⟩
    · change ∑ o : F2, (place1 b (projL o))ᴴ * place1 b (projL o) = 1
      simp only [place1_conjTranspose, projL_herm, place1_mul, projL_mul_self]
      change ∑ o : F2, place1Hom (B := B) (Y := Fin 1 → F2) b (projL o) = 1
      rw [← map_sum, sum_projL]
      exact place1_one b
    · change F2 at o o'
      change (place1 b (projL o))ᴴ * place1 b (projL o) *
        ((place1 b (projL o'))ᴴ * place1 b (projL o')) = 0
      rw [place1_conjTranspose, place1_conjTranspose, projL_herm, projL_herm, place1_mul,
        place1_mul, place1_mul, projL_mul_self, projL_mul_self, projL_mul_ne h]
      exact map_zero (place1Hom (B := B) (Y := Fin 1 → F2) b)

/-- The ideal Kraus operators act on the blocks of their location. -/
theorem gate_local : ∀ (a : AKind B) m o,
    ManyBody.IsSupportedOn (X := fun _ : B => Fin 1 → F2) (a.gate m o) a.blk
  | ctl S f hf, m, _ => hf m ▸ (f m).isSupportedOn_mat
  | meas b, _, o => isSupportedOn_place1 b _

/-- The raw bit of an outcome (`0` for a gate). -/
def outBit : (a : AKind B) → a.O → F2
  | ctl _ _ _, _ => 0
  | meas _, o => o

/-- **The outcome of a location read from the decoded memory of the next level**: the decoded bit
of the block for a measurement. -/
def outOf : (a : AKind B) → ((B × Fin 7) → F2) → a.O
  | ctl _ _ _, _ => ()
  | meas b, m' => memDec m' b

omit [Fintype B] in
theorem upd_of_eq_ctl {a : AKind B} {S : Finset B} {f : (B → F2) → DGate B}
    {hf : ∀ m, (f m).blk = S} (h : a = ctl S f hf) (m : B → F2) (o : a.O) : a.upd m o = m := by
  subst h
  rfl

omit [Fintype B] in
theorem upd_of_eq_meas {a : AKind B} {b : B} (h : a = meas b) (m : B → F2) (o : a.O) :
    a.upd m o = Function.update m b (a.outBit o) := by
  subst h
  rfl

theorem gate_of_eq_ctl {a : AKind B} {S : Finset B} {f : (B → F2) → DGate B}
    {hf : ∀ m, (f m).blk = S} (h : a = ctl S f hf) (m : B → F2) (o : a.O) :
    a.gate m o = (f m).mat := by
  subst h
  rfl

theorem gate_of_eq_meas {a : AKind B} {b : B} (h : a = meas b) (m : B → F2)
    (o : a.O) : a.gate m o = place1 b (projL (a.outBit o)) := by
  subst h
  rfl

end AKind

/-! ### Adaptive depth-one circuits and their compilation -/

/-- **An adaptive depth-one circuit**: measurements into the classical memory and classically
controlled idles and `CNOT`s, every block acted on by at most one location, with an arbitrary
input state and an arbitrary classical post-processing of the final memory and readout. -/
structure ASpec (B : Type) [Fintype B] [DecidableEq B] (n : ℕ) (Out : Type) where
  /-- The kind of each location. -/
  kind : Fin (n + 2) → AKind B
  /-- Different locations act on different blocks. -/
  disj : ∀ j j', j ≠ j' → Disjoint (kind j).blk (kind j').blk
  /-- The input state. -/
  input : (B → Fin 1 → F2) → ℂ
  input_norm : star input ⬝ᵥ input = 1
  /-- The classical post-processing of the final memory and readout. -/
  read : (B → F2) → (B → Fin 1 → F2) → Out

namespace ASpec

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type}

/-- The blocks of each location. -/
def blk (A : ASpec B n Out) (j : Fin (n + 2)) : Finset B :=
  (A.kind j).blk

/-- **The circuit with noiseless classical memory** `B → F2` (one slot per block), starting at
`0`. -/
noncomputable def circuit (A : ASpec B n Out) : CMCircuit n (B → Fin 1 → F2) (B → F2) Out where
  O j := (A.kind j).O
  gate j := (A.kind j).gate
  gate_proj j := (A.kind j).gate_proj
  upd j := (A.kind j).upd
  input := A.input
  input_norm := A.input_norm
  m0 := 0
  read := A.read

theorem gateLocal (A : ASpec B n Out) : A.circuit.GateLocal A.blk :=
  fun j => (A.kind j).gate_local

/-- **The compilation into the Steane code**: every location `j` becomes the `7` locations
`(j, i)`, the column `i` of its gadget; the controls read the decoded memory; the input is encoded
with zero syndromes; the readout decodes the final memory and the final readout block by block
with the Hamming decoder. -/
noncomputable def compile (A : ASpec B n Out) : ASpec (B × Fin 7) (7 * n + 12) Out where
  kind j' := (A.kind ((locE n).symm j').1).lift ((locE n).symm j').2
  disj j₁ j₂ h := by
    rw [AKind.lift_blk, AKind.lift_blk]
    by_cases hj : ((locE n).symm j₁).1 = ((locE n).symm j₂).1
    · have hi : ((locE n).symm j₁).2 ≠ ((locE n).symm j₂).2 :=
        fun hi => h ((locE n).symm.injective (Prod.ext hj hi))
      exact disjoint_product.2 (Or.inr (disjoint_singleton.2 hi))
    · exact disjoint_product.2 (Or.inl (A.disj _ _ hj))
  input y := encIn A.input (qE B y)
  input_norm := by
    rw [← encIn_norm A.input_norm]
    exact (qE B).sum_comp fun w => star (encIn A.input w) * encIn A.input w
  read m' y := A.read (memDec m') fun b _ => decodeBit (qE B y b)

theorem compile_kind_locE (A : ASpec B n Out) (p : Fin (n + 2) × Fin 7) :
    A.compile.kind (locE n p) = (A.kind p.1).lift p.2 := by
  simp [compile]

theorem compile_blk_locE (A : ASpec B n Out) (p : Fin (n + 2) × Fin 7) :
    A.compile.blk (locE n p) = A.blk p.1 ×ˢ {p.2} := by
  rw [blk, compile_kind_locE, AKind.lift_blk]
  rfl

end ASpec

/-! ### The transversal measurement gadget in decoded coordinates -/

section Meas

theorem sCode_filt_zero_apply (s s' : Fin Steane713.code.rank → F2) :
    sCode.filt 0 s s' = if s = s' ∧ s = 0 then 1 else 0 := by
  change Pauli.syndromeFilter sFrame.gen 0 s s' = _
  rw [Pauli.syndromeFilter, diagonal_apply]
  have hiff : (∃ E : Pauli (Fin 7), E.weight ≤ 0 ∧ Pauli.syndrome sFrame.gen E = s) ↔ s = 0 := by
    constructor
    · rintro ⟨E, hE, rfl⟩
      rw [GenPauli.weight_eq_zero.1 (Nat.le_zero.1 hE), Pauli.syndrome_scalar]
    · rintro rfl
      exact ⟨1, by simp, Pauli.syndrome_one _⟩
  by_cases h : s = s'
  · subst h
    rw [ite_eq_left rfl]
    by_cases hs : s = 0
    · rw [ite_eq_left (hiff.2 hs), ite_eq_left ⟨rfl, hs⟩]
    · rw [ite_eq_right (fun h => hs (hiff.1 h)), ite_eq_right (fun h => hs h.2)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.1)]

theorem sCode_D_apply (x : Fin 1 → F2) (s : Fin Steane713.code.rank → F2) (y : Fin 7 → F2) :
    sCode.D (x, s) y = star (sFrame.embed sZero y (x, s)) :=
  rfl

theorem embed_zero_apply (y : Fin 7 → F2) (x : Fin 1 → F2) :
    sFrame.embed sZero y (x, 0) =
      sZero.vec 0 * (if checkMatrix *ᵥ y = 0 ∧ parity y = x 0 then 1 else 0) := by
  have h := congrFun (congrFun (sFrame.embed_submatrix_zero sZero) y) x
  simp only [submatrix_apply, id] at h
  rw [h]
  exact CodeSim.encoderMatrix_apply sFrame sFrame_zbar sFrame_xbar sZero y x

theorem hammingNorm_le_card_of_agree {w y : Fin 7 → F2} {Fs : Finset (Fin 7)}
    (h : ∀ i ∉ Fs, y i = w i) : hammingNorm (y + w) ≤ Fs.card := by
  unfold hammingNorm
  refine card_le_card fun i hi => ?_
  by_contra hiF
  have := (mem_filter.1 hi).2
  rw [Pi.add_apply, h i hiF, PauliFrame.f2_add_self (w i)] at this
  exact this rfl

theorem decodeBit_of_agree {c w : Fin 7 → F2} {Fs : Finset (Fin 7)} (hFs : Fs.card ≤ 1)
    (hc : checkMatrix *ᵥ c = 0) (h : ∀ i ∉ Fs, w i = c i) : decodeBit w = parity c := by
  have hw : w = c + (w + c) := by
    funext i
    simp only [Pi.add_apply]
    rw [← add_assoc, add_comm (c i) (w i), add_assoc, PauliFrame.f2_add_self, add_zero]
  rw [hw]
  exact decodeBit_add hc ((hammingNorm_le_card_of_agree h).trans hFs)

/-- **The transversal measurement gadget of a Steane block in decoded coordinates** (Gottesman,
Section 12.3): a product of the projectors on the raw bits `w i` of the qubits of the block,
except on at most one column where the operator is arbitrary (a faulty measurement), acts on the
code space as the projector of the logical value `decodeBit w` times an operator on the
syndromes. -/
theorem meas_gcp {W : Fin 7 → Matrix F2 F2 ℂ} {w : Fin 7 → F2} {Fs : Finset (Fin 7)}
    (hFs : Fs.card ≤ 1) (hW : ∀ i ∉ Fs, W i = projF2 (w i)) :
    ∃ A : Matrix (Fin Steane713.code.rank → F2) (Fin Steane713.code.rank → F2) ℂ,
      sCode.D * piKronecker W * sCode.Dᴴ * ((1 : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) ⊗ₖ
        sCode.filt 0) = projL (decodeBit w) ⊗ₖ A := by
  set o := decodeBit w
  set M := sCode.D * piKronecker W * sCode.Dᴴ * ((1 : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) ⊗ₖ
    sCode.filt 0) with hM
  have key : ∀ x s x' s', M (x, s) (x', s') ≠ 0 → x 0 = o ∧ x' 0 = o := by
    intro x s x' s' hne
    have e1 : M (x, s) (x', s') = if s' = 0 then
        ∑ y, ∑ y', star (sFrame.embed sZero y (x, s)) * piKronecker W y y' *
          sFrame.embed sZero y' (x', 0) else 0 := by
      rw [hM, Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x' (fun x'' _ hx'' => Finset.sum_eq_zero fun s'' _ => by
        simp [kroneckerMap_apply, one_apply, hx'']) (by simp)]
      simp only [kroneckerMap_apply, one_apply_eq, one_mul, sCode_filt_zero_apply]
      rw [Finset.sum_eq_single s' (fun s'' _ hs'' => by simp [hs'']) (by simp)]
      by_cases hs' : s' = 0
      · subst hs'
        simp only [and_self, ↓reduceIte, mul_one]
        simp only [Matrix.mul_apply, sCode_D_apply, conjTranspose_apply, star_star,
          Finset.sum_mul]
        rw [Finset.sum_comm]
      · simp [hs']
    rw [e1] at hne
    split_ifs at hne with hs'
    · subst hs'
      obtain ⟨y, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      obtain ⟨y', hy'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy.2
      have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul hy'.2)
      have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul hy'.2)
      have h3 := right_ne_zero_of_mul hy'.2
      rw [embed_zero_apply] at h3
      have hc : checkMatrix *ᵥ y' = 0 ∧ parity y' = x' 0 := by
        by_contra hc
        rw [ite_eq_right hc, mul_zero] at h3
        exact h3 rfl
      have hagree : ∀ i ∉ Fs, y i = w i ∧ y' i = w i := by
        intro i hi
        rw [piKronecker_apply] at h2
        have := Finset.prod_ne_zero_iff.1 h2 i (mem_univ i)
        rw [hW i hi, projF2_apply] at this
        by_contra hc
        rw [ite_eq_right (fun (h : y i = y' i ∧ y i = w i) => hc ⟨h.2, h.1 ▸ h.2⟩)] at this
        exact this rfl
      have hw : o = parity y' := decodeBit_of_agree hFs hc.1 fun i hi => (hagree i hi).2.symm
      have hy1 : decodeBit y = parity y' := decodeBit_of_agree hFs hc.1 fun i hi =>
        (hagree i hi).1.trans (hagree i hi).2.symm
      have hx : decodeBit y = x 0 := by
        by_contra hxy
        exact h1 (by rw [embed_apply_eq_zero sFrame_zbar sFrame_xbar sFrame_dec sZero s hxy,
          star_zero])
      exact ⟨by rw [← hx, hy1, ← hw], by rw [← hc.2, ← hw]⟩
    · exact absurd rfl hne
  refine ⟨Matrix.of fun s s' => M (fun _ => o, s) (fun _ => o, s'), ?_⟩
  ext ⟨x, s⟩ ⟨x', s'⟩
  rw [kroneckerMap_apply, projL_apply, of_apply]
  dsimp only
  by_cases h : x 0 = o ∧ x' 0 = o
  · have hx : x = fun _ => o := funext fun i => by rw [Fin.fin_one_eq_zero i, h.1]
    have hx' : x' = fun _ => o := funext fun i => by rw [Fin.fin_one_eq_zero i, h.2]
    subst hx hx'
    simp
  · have h0 : M (x, s) (x', s') = 0 := by
      by_contra hne
      exact h (key x s x' s' hne)
    rw [h0]
    split_ifs with h'
    · exact absurd ⟨h'.2, by rw [← h'.1]; exact h'.2⟩ h
    · rw [zero_mul]

end Meas

/-! ### The gate-correctness property on fresh inputs -/

section Gcp

variable {Y Lb Rb : Type} [Fintype Y] [DecidableEq Y] [Fintype Lb] [DecidableEq Lb] [Fintype Rb]
  [DecidableEq Rb] (Q : BlockCode Y Lb Rb) {B : Type} [Fintype B] [DecidableEq B]

/-- **The GCP on fresh inputs** (Definition 10.11 for inputs without errors): in decoded
coordinates, `op` acts on the states whose blocks of `S` have the trivial syndrome as the logical
operator `U` times an operator on the syndromes. This is all a gadget whose blocks enter fresh and
are not used afterwards needs (no GPP). -/
def Gcp0 (S : Finset B) (U : Matrix (B → Lb) (B → Lb) ℂ) (op : Matrix (B → Y) (B → Y) ℂ) :
    Prop :=
  ∃ A : Matrix (B → Rb) (B → Rb) ℂ, Q.gDec B * op * (Q.gDec B)ᴴ *
    ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S fun _ => 0) = U ⊗ₖ A

variable {Q}

theorem gcp0_of_isGaMB {t : ℕ} {S : Finset B} {U : Matrix (B → Lb) (B → Lb) ℂ}
    {op : Matrix (B → Y) (B → Y) ℂ} {s : ℕ} (h : Q.IsGaMB t S U op s) (hs : s ≤ t) :
    Gcp0 Q S U op :=
  h.gcp (fun _ => 0) (by simpa using hs)

theorem gcp0_zero (S : Finset B) (U : Matrix (B → Lb) (B → Lb) ℂ) : Gcp0 Q S U 0 :=
  ⟨0, by simp⟩

theorem Gcp0.add {S : Finset B} {U : Matrix (B → Lb) (B → Lb) ℂ} {op op' : Matrix (B → Y) (B → Y) ℂ}
    (h : Gcp0 Q S U op) (h' : Gcp0 Q S U op') : Gcp0 Q S U (op + op') := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨A', hA'⟩ := h'
  exact ⟨A + A', by rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hA, hA', kronecker_add]⟩

theorem Gcp0.smul {S : Finset B} {U : Matrix (B → Lb) (B → Lb) ℂ} {op : Matrix (B → Y) (B → Y) ℂ}
    (h : Gcp0 Q S U op) (c : ℂ) : Gcp0 Q S U (c • op) := by
  obtain ⟨A, hA⟩ := h
  exact ⟨c • A, by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, hA, kronecker_smul]⟩

theorem gcp0_of_mem_span {S : Finset B} {U : Matrix (B → Lb) (B → Lb) ℂ}
    {T : Set (Matrix (B → Y) (B → Y) ℂ)} (hT : ∀ op ∈ T, Gcp0 Q S U op)
    {op : Matrix (B → Y) (B → Y) ℂ} (h : op ∈ Submodule.span ℂ T) : Gcp0 Q S U op := by
  induction h using Submodule.span_induction with
  | mem x hx => exact hT x hx
  | zero => exact gcp0_zero S U
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact hx.smul c

variable (Q) in
/-- **A one-block gadget on fresh inputs, placed on the block `b`.** -/
theorem gcp0_place1 {U : Matrix Lb Lb ℂ} {N : Matrix Y Y ℂ} {A : Matrix Rb Rb ℂ}
    (h : Q.D * N * Q.Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt 0) = U ⊗ₖ A) (b : B) :
    Gcp0 Q {b} (place1 b U) (place1 b N) := by
  refine ⟨piKronecker (Function.update (fun c => if c ∈ ({b} : Finset B) then Q.filt 0 else 1)
    b A), ?_⟩
  rw [gDec_conj, one_kronecker_gFilt, piKron_place1_conj Q.D_unitary, submatrix_mul_equiv,
    place1_mul_piKron, place1, ← piKron_kronecker_submatrix]
  congr 2
  funext c
  by_cases hc : c = b
  · subst hc
    simpa using h
  · simp [hc]

/-- **The GCP on fresh inputs for the code with environments** from that of the environment
slices (the GCP half of `BlockCode.isGaMB_envExt`). -/
theorem gcp0_envExt {E : Type} [Fintype E] [DecidableEq E] (e₀ : E) {S : Finset B}
    {U : Matrix (B → Lb) (B → Lb) ℂ} {op : Matrix (B → Y × E) (B → Y × E) ℂ}
    (h : ∀ u u' : B → E, Gcp0 Q S U (esl u u' (op.submatrix (eP B Y E).symm (eP B Y E).symm))) :
    Gcp0 (Q.envExt E e₀) S U op := by
  have hX : ∀ (u u' : B → E) (C : Matrix ((B → Lb) × (B → Rb)) ((B → Lb) × (B → Rb)) ℂ),
      esl u u' ((Q.gDec B ⊗ₖ (1 : Matrix (B → E) (B → E) ℂ)) *
        op.submatrix (eP B Y E).symm (eP B Y E).symm *
        ((Q.gDec B)ᴴ ⊗ₖ (1 : Matrix (B → E) (B → E) ℂ)) * (C ⊗ₖ (1 : Matrix (B → E) (B → E) ℂ))) =
        Q.gDec B * esl u u' (op.submatrix (eP B Y E).symm (eP B Y E).symm) * (Q.gDec B)ᴴ * C := by
    intro u u' C
    simp only [esl_mul_kron_one, esl_kron_one_mul]
  choose A hA using h
  refine ⟨Matrix.of fun q q' => A (fun b => (q b).2) (fun b => (q' b).2) (fun b => (q b).1)
    (fun b => (q' b).1), ?_⟩
  rw [conj_gDec_envExt, one_kronecker_gFilt_envExt, submatrix_mul_equiv]
  ext ⟨x, q⟩ ⟨x', q'⟩
  have h1 := congrFun (congrFun (hA (fun b => (q b).2) (fun b => (q' b).2))
    (x, fun b => (q b).1)) (x', fun b => (q' b).1)
  rw [← hX] at h1
  exact h1

end Gcp

/-! ### Columns of the measurement gadget -/

section Columns

variable {B : Type} [Fintype B] [DecidableEq B]

/-- **A measurement location of the next level, in the coordinates of the Steane blocks**: the
projector on the raw bit `o` of the qubit `i` of the block `b`. -/
theorem place1_projL_submatrix (b : B) (i : Fin 7) (o : F2) :
    (place1 (b, i) (projL o)).submatrix (qE B).symm (qE B).symm =
      place1 b (place1 i (projF2 o)) := by
  ext w w'
  rw [submatrix_apply, CompiledEC.place1_apply, CompiledEC.place1_apply,
    CompiledEC.place1_apply]
  simp only [qE_symm_apply, projL_apply, projF2_apply]
  by_cases h1 : ∀ c, c ≠ b → w c = w' c
  · rw [ite_eq_left h1]
    by_cases h2 : ∀ j, j ≠ i → w b j = w' b j
    · have h12 : ∀ c : B × Fin 7, c ≠ (b, i) → (fun _ : Fin 1 => w c.1 c.2) =
          (fun _ => w' c.1 c.2) := by
        rintro ⟨c, j⟩ hcj
        by_cases hc : c = b
        · subst hc
          exact funext fun _ => h2 j fun h => hcj (by rw [h])
        · exact funext fun _ => congrFun (h1 c hc) j
      rw [ite_eq_left h12, ite_eq_left h2]
      by_cases h3 : w b i = w' b i
      · simp [h3]
      · rw [ite_eq_right (fun h => h3 (congrFun h.1 0)), ite_eq_right (fun h => h3 h.1)]
    · push Not at h2
      obtain ⟨j, hj, hne⟩ := h2
      rw [ite_eq_right fun h => hne (congrFun (h (b, j) fun h' => hj
        (congrArg Prod.snd h')) 0), ite_eq_right fun h => hne (h j hj)]
  · push Not at h1
    obtain ⟨c, hc, hne⟩ := h1
    obtain ⟨j, hj⟩ : ∃ j, w c j ≠ w' c j := by
      by_contra h
      push Not at h
      exact hne (funext h)
    rw [ite_eq_right fun h => hj (congrFun (h (c, j) fun h' => hc (congrArg Prod.fst h')) 0),
      ite_eq_right fun h => hne (h c hc)]

/-- **An operator of the next level on the qubit `(b, i)` alone**, in the coordinates of the Steane
blocks, acts on the qubit `i` of the block `b`. -/
theorem exists_place1_of_isSupportedOn {b : B} {i : Fin 7}
    {M : Matrix ((B × Fin 7) → Fin 1 → F2) ((B × Fin 7) → Fin 1 → F2) ℂ}
    (hM : ManyBody.IsSupportedOn (X := fun _ : B × Fin 7 => Fin 1 → F2) M {(b, i)}) :
    ∃ K : Matrix F2 F2 ℂ, M.submatrix (qE B).symm (qE B).symm = place1 b (place1 i K) := by
  let base : F2 → B → Fin 7 → F2 := fun a c j => if c = b ∧ j = i then a else 0
  refine ⟨Matrix.of fun a a' => M ((qE B).symm (base a)) ((qE B).symm (base a')), ?_⟩
  ext w w'
  rw [submatrix_apply, CompiledEC.place1_apply, CompiledEC.place1_apply]
  by_cases hag : ∀ c j, (c, j) ≠ (b, i) → w c j = w' c j
  · have h1 : ∀ c, c ≠ b → w c = w' c := fun c hc =>
      funext fun j => hag c j fun h => hc (congrArg Prod.fst h)
    have h2 : ∀ j, j ≠ i → w b j = w' b j := fun j hj =>
      hag b j fun h => hj (congrArg Prod.snd h)
    rw [ite_eq_left h1, ite_eq_left h2, of_apply]
    refine hM.2 _ _ _ _ (fun v hv => ?_) (fun v hv => ?_) (fun v hv => ?_) (fun v hv => ?_)
    · rw [mem_singleton.1 hv]
      simp [base]
    · rw [mem_singleton.1 hv]
      simp [base]
    · obtain ⟨c, j⟩ := v
      exact funext fun _ => hag c j fun h => hv (by rw [h]; exact mem_singleton_self _)
    · obtain ⟨c, j⟩ := v
      have hcj : ¬ (c = b ∧ j = i) := fun h => hv (by rw [h.1, h.2]; exact mem_singleton_self _)
      simp [base, hcj]
  · push Not at hag
    obtain ⟨c, j, hcj, hne⟩ := hag
    rw [hM.1 _ _ ⟨(c, j), fun h => hcj (mem_singleton.1 h), fun h => hne (by
      simpa using congrFun h 0)⟩]
    by_cases hc : c = b
    · subst hc
      have hj : j ≠ i := fun h => hcj (by rw [h])
      split_ifs with h1 h2
      · exact absurd (h2 j hj) hne
      · rfl
      · rfl
    · rw [ite_eq_right fun h => hne (congrFun (h c hc) j)]

/-- The partial measurement gadgets after the first `m` columns: the projectors on the raw bits
`w` on the good columns before `m`, anything on the faulty columns before `m`. -/
def partM (b : B) (w : Fin 7 → F2) (Fs : Finset (Fin 7)) (m : ℕ) :
    Set (Matrix (B → Fin 7 → F2) (B → Fin 7 → F2) ℂ) :=
  {N | ∃ W : Fin 7 → Matrix F2 F2 ℂ, (∀ i : Fin 7, m ≤ i.val → W i = 1) ∧
    (∀ i : Fin 7, i.val < m → i ∉ Fs → W i = projF2 (w i)) ∧ N = place1 b (piKronecker W)}

/-- The operators of the column `i` of the measurement gadget with the raw bit `o`. -/
def colM (b : B) (o : F2) (Fs : Finset (Fin 7)) (i : Fin 7) :
    Set (Matrix (B → Fin 7 → F2) (B → Fin 7 → F2) ℂ) :=
  {N | ∃ K : Matrix F2 F2 ℂ, (i ∈ Fs ∨ K = projF2 o) ∧ N = place1 b (place1 i K)}

theorem one_mem_partM (b : B) (w : Fin 7 → F2) (Fs : Finset (Fin 7)) : 1 ∈ partM b w Fs 0 :=
  ⟨fun _ => 1, fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero _), by
    rw [piKronecker_one, place1_one]⟩

theorem partM_congr {b : B} {w w' : Fin 7 → F2} {Fs : Finset (Fin 7)} {m : ℕ}
    (h : ∀ i : Fin 7, i.val < m → w i = w' i) : partM b w Fs m = partM b w' Fs m := by
  ext N
  constructor
  · rintro ⟨W, h1, h2, rfl⟩
    exact ⟨W, h1, fun i hi hF => (h2 i hi hF).trans (by rw [h i hi]), rfl⟩
  · rintro ⟨W, h1, h2, rfl⟩
    exact ⟨W, h1, fun i hi hF => (h2 i hi hF).trans (by rw [h i hi]), rfl⟩

theorem colM_mul_partM (b : B) (w : Fin 7 → F2) (Fs : Finset (Fin 7)) (i : Fin 7) :
    colM b (w i) Fs i * partM b w Fs i.val ⊆ partM b w Fs (i.val + 1) := by
  rintro _ ⟨_, ⟨K, hK, rfl⟩, _, ⟨W, hW1, hW2, rfl⟩, rfl⟩
  refine ⟨Function.update W i K, fun l hl => ?_, fun l hl hlF => ?_, ?_⟩
  · have hli : l ≠ i := fun h => by subst h; omega
    rw [Function.update_of_ne hli]
    exact hW1 l (by omega)
  · by_cases hli : l = i
    · subst hli
      rw [Function.update_self]
      exact hK.resolve_left hlF
    · rw [Function.update_of_ne hli]
      exact hW2 l (by have : l.val ≠ i.val := fun h => hli (Fin.ext h); omega) hlF
  · change place1 b (place1 i K) * place1 b (piKronecker W) = _
    rw [place1_mul, place1_mul_piKron, hW1 i le_rfl, Matrix.mul_one]

/-- **Every operator in the span of the complete measurement gadgets with at most one faulty
column satisfies the GCP on fresh inputs** for the projector of the decoded outcome. -/
theorem gcp0_of_mem_span_partM (b : B) (w : Fin 7 → F2) {Fs : Finset (Fin 7)}
    (hFs : Fs.card ≤ 1) {N : Matrix (B → Fin 7 → F2) (B → Fin 7 → F2) ℂ}
    (hN : N ∈ Submodule.span ℂ (partM b w Fs 7)) :
    Gcp0 sCode {b} (place1 b (projL (decodeBit w))) N := by
  refine gcp0_of_mem_span (fun op hop => ?_) hN
  obtain ⟨W, -, hW, rfl⟩ := hop
  obtain ⟨A, hA⟩ := meas_gcp hFs fun i hi => hW i i.isLt hi
  exact gcp0_place1 sCode hA b

end Columns

/-! ### Chains of memory-controlled instruments -/

section CChain

variable {X Mr : Type} [Fintype X] [DecidableEq X]

/-- **The memory along a chain** stays in a reflexive and transitive relation with the initial
one when every step does. -/
theorem cmChain_nxt {M : Type} (f : ℕ → CKFam X Mr) (proj : Mr → M) (Rel : M → M → Prop)
    (hrefl : ∀ m, Rel m m) (htrans : ∀ a b c, Rel a b → Rel b c → Rel a c) (a0 N : ℕ)
    (hf : ∀ i < N, ∀ mr k, Rel (proj mr) (proj ((f (a0 + i)).nxt mr k))) :
    ∀ m ≤ N, ∀ mr p, Rel (proj mr) (proj ((CKFam.chain f a0 m).nxt mr p))
  | 0, _, mr, _ => hrefl (proj mr)
  | m + 1, hm, mr, ⟨p, k⟩ =>
    htrans _ _ _ (cmChain_nxt f proj Rel hrefl htrans a0 N hf m (by omega) mr p)
      (hf m (by omega) _ k)

/-- **A chain of maps acting on the blocks of `T` and their environments acts on them**, for
every memory and Kraus operator. -/
theorem isBlockLocal_cmChain {B' Lb E : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb]
    [DecidableEq Lb] [Fintype E] [DecidableEq E] {T : Finset B'}
    (f : ℕ → CKFam ((B' → Lb) × (B' → E)) Mr) (a0 N : ℕ)
    (hf : ∀ i < N, ∀ mr k, IsBlockLocal (((f (a0 + i)).fam mr).op k) T) :
    ∀ m ≤ N, ∀ mr p, IsBlockLocal (((CKFam.chain f a0 m).fam mr).op p) T
  | 0, _, _, _ => by
    change IsBlockLocal 1 T
    unfold IsBlockLocal regroupOp
    rw [submatrix_one_equiv]
    exact ManyBody.isSupportedOn_one T
  | m + 1, hm, mr, ⟨p, k⟩ => (hf m (by omega) _ k).mul
    (isBlockLocal_cmChain f a0 N hf m (by omega) mr p)

end CChain

/-! ### The gadget of a location of the compiled circuit -/

section Segment

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type} (A : ASpec B n Out)
  {F' : Finset (Fin (7 * n + 12 + 2))} {Eb : Type} [Fintype Eb] [DecidableEq Eb]
  (r : A.compile.circuit.LocalRealization A.compile.blk Eb F')

/-- **The gadget of the location `j`**: the composition of the `7` locations `(j, i)` of the
compiled circuit, a memory-controlled instrument on the next level. -/
noncomputable def segK (j : Fin (n + 2)) : CKFam (NReg B Eb) r.Mr :=
  CKFam.chain r.toRealization.locN (7 * j.val) 7

/-- A Kraus operator of the gadget, on the Steane blocks with the environments of their qubits. -/
noncomputable def segOp (j : Fin (n + 2)) (mr : r.Mr) (p : ((segK A r j).fam mr).idx) :
    Matrix (B → (Fin 7 → F2) × (Fin 7 → Eb)) (B → (Fin 7 → F2) × (Fin 7 → Eb)) ℂ :=
  (((segK A r j).fam mr).op p).submatrix (tauE B Eb) (tauE B Eb)

theorem locN_locE (j : Fin (n + 2)) (i : Fin 7) :
    r.toRealization.locN (7 * j.val + i.val) = r.loc (locE n (j, i)) := by
  have h : 7 * j.val + i.val < 7 * n + 12 + 2 := by
    have := j.isLt
    have := i.isLt
    omega
  rw [CMCircuit.Realization.locN, dite_eq_left h]
  congr 1
  ext
  rw [locE_val]
  simp only
  ring

theorem kind_locE (j : Fin (n + 2)) (i : Fin 7) :
    A.compile.circuit.O (locE n (j, i)) = ((A.kind j).lift i).O := by
  change (A.compile.kind (locE n (j, i))).O = _
  rw [A.compile_kind_locE]

/-- **The column `i` of the gadget of a classically controlled gate**: with the memory unchanged,
every Kraus operator acts on the column `i` of the blocks of the gate chosen by the decoded
memory, as the column gate if the location is not faulty. -/
theorem col_ctl (j : Fin (n + 2)) {S : Finset B} {f : (B → F2) → DGate B}
    {hf : ∀ m, (f m).blk = S} (hk : A.kind j = AKind.ctl S f hf) (i : Fin 7) :
    ∀ mr (k : ((r.toRealization.locN (7 * j.val + i.val)).fam mr).idx),
      r.proj ((r.toRealization.locN (7 * j.val + i.val)).nxt mr k) = r.proj mr ∧
      ∀ e e', tsl e e' (((r.toRealization.locN (7 * j.val + i.val)).fam mr).op k) ∈
        Submodule.span ℂ (colOps (f (memDec (r.proj mr))) (colFaults F' j) i) := by
  have hkc : A.compile.kind (locE n (j, i)) = AKind.ctl (S ×ˢ {i})
      (fun m' => (f (memDec m')).lift i) (fun m' => by rw [DGate.lift_blk, hf]) := by
    rw [A.compile_kind_locE, hk]
    rfl
  rw [locN_locE]
  intro mr k
  refine ⟨?_, fun e e' => ?_⟩
  · rw [r.proj_nxt]
    exact AKind.upd_of_eq_ctl hkc _ _
  · set g := f (memDec (r.proj mr))
    by_cases hF : locE n (j, i) ∈ F'
    · have hloc := r.loc_local (locE n (j, i)) mr k
      rw [A.compile_blk_locE] at hloc
      have hS : A.blk j = g.blk := by
        change (A.kind j).blk = _
        rw [hk, hf]
        rfl
      rw [hS] at hloc
      obtain ⟨K, hK⟩ := exists_column_of_isSupportedOn (isSupportedOn_esl hloc e e')
      exact Submodule.subset_span ⟨K, Or.inl (by simp [colFaults, hF]), hK⟩
    · obtain ⟨Aop, hA, -⟩ := r.loc_ideal _ hF mr
      rw [hA k, tsl_kron]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨g.colGate, Or.inr rfl, ?_⟩)
      exact (congrArg (fun M => Matrix.submatrix M (qE B).symm (qE B).symm)
        (AKind.gate_of_eq_ctl hkc (r.proj mr) (r.outc _ mr k))).trans
        (DGate.lift_mat_submatrix i g)

/-- **The column `i` of the measurement gadget**: every Kraus operator writes its reported raw bit
into the slot `(b, i)` of the memory, changes no slot of another block, and acts on the qubit
`(b, i)`, as the projector on the reported bit if the location is not faulty. -/
theorem col_meas (j : Fin (n + 2)) {b : B} (hk : A.kind j = AKind.meas b) (i : Fin 7) :
    ∀ mr (k : ((r.toRealization.locN (7 * j.val + i.val)).fam mr).idx),
      r.proj ((r.toRealization.locN (7 * j.val + i.val)).nxt mr k) =
        Function.update (r.proj mr) (b, i)
          (r.proj ((r.toRealization.locN (7 * j.val + i.val)).nxt mr k) (b, i)) ∧
      ∀ e e', tsl e e' (((r.toRealization.locN (7 * j.val + i.val)).fam mr).op k) ∈
        Submodule.span ℂ (colM b (r.proj ((r.toRealization.locN (7 * j.val + i.val)).nxt mr k)
          (b, i)) (colFaults F' j) i) := by
  have hkc : A.compile.kind (locE n (j, i)) = AKind.meas (b, i) := by
    rw [A.compile_kind_locE, hk]
    rfl
  rw [locN_locE]
  intro mr k
  have hupd : r.proj ((r.loc (locE n (j, i))).nxt mr k) = Function.update (r.proj mr) (b, i)
      ((A.compile.kind (locE n (j, i))).outBit (r.outc _ mr k)) := by
    rw [r.proj_nxt]
    exact AKind.upd_of_eq_meas hkc _ _
  have hbit : r.proj ((r.loc (locE n (j, i))).nxt mr k) (b, i) =
      (A.compile.kind (locE n (j, i))).outBit (r.outc _ mr k) := by
    rw [hupd, Function.update_self]
  refine ⟨by rw [hbit]; exact hupd, fun e e' => ?_⟩
  by_cases hF : locE n (j, i) ∈ F'
  · have hloc := r.loc_local (locE n (j, i)) mr k
    rw [A.compile_blk_locE] at hloc
    have hS : A.blk j ×ˢ {i} = {(b, i)} := by
      change (A.kind j).blk ×ˢ {i} = _
      rw [hk]
      simp [AKind.blk]
    rw [hS] at hloc
    obtain ⟨K, hK⟩ := exists_place1_of_isSupportedOn (isSupportedOn_esl hloc e e')
    exact Submodule.subset_span ⟨K, Or.inl (by simp [colFaults, hF]), hK⟩
  · obtain ⟨Aop, hA, -⟩ := r.loc_ideal _ hF mr
    rw [hA k, tsl_kron, hbit]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨projF2 _, Or.inr rfl, ?_⟩)
    exact (congrArg (fun M => Matrix.submatrix M (qE B).symm (qE B).symm)
      (AKind.gate_of_eq_meas hkc (r.proj mr) (r.outc _ mr k))).trans
      (place1_projL_submatrix b i _)

/-- **The gadget of a classically controlled gate**: the memory is unchanged and the environment
slices are partial transversal gadgets of the gate chosen by the decoded memory. -/
theorem seg_ctl (j : Fin (n + 2)) {S : Finset B} {f : (B → F2) → DGate B}
    {hf : ∀ m, (f m).blk = S} (hk : A.kind j = AKind.ctl S f hf) :
    ∀ m ≤ 7, ∀ mr (p : ((CKFam.chain r.toRealization.locN (7 * j.val) m).fam mr).idx),
      r.proj ((CKFam.chain r.toRealization.locN (7 * j.val) m).nxt mr p) = r.proj mr ∧
      ∀ e e', tsl e e' (((CKFam.chain r.toRealization.locN (7 * j.val) m).fam mr).op p) ∈
        Submodule.span ℂ (partGad (f (memDec (r.proj mr))) (colFaults F' j) m)
  | 0, _, mr, p => ⟨rfl, fun e e' => by
    change tsl e e' 1 ∈ _
    rw [tsl_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (one_mem_partGad _ _))⟩
  | m + 1, hm, mr, ⟨p, k⟩ => by
    obtain ⟨h1, h2⟩ := seg_ctl j hk m (by omega) mr p
    obtain ⟨h3, h4⟩ := col_ctl A r j hk ⟨m, by omega⟩ _ k
    refine ⟨h3.trans h1, fun e e' => ?_⟩
    change tsl e e' (((r.toRealization.locN (7 * j.val + m)).fam _).op k *
      ((CKFam.chain r.toRealization.locN (7 * j.val) m).fam mr).op p) ∈ _
    rw [tsl_mul]
    refine Submodule.sum_mem _ fun e'' _ => ?_
    have h5 := h4 e e''
    rw [h1] at h5
    have h := Submodule.mul_mem_mul h5 (h2 e'' e')
    rw [Submodule.span_mul_span] at h
    exact Submodule.span_mono (colOps_mul_partGad _ _ ⟨m, by omega⟩) h

/-- **The measurement gadget**: no slot of another block changes, and the environment slices are
partial measurement gadgets for the raw bits written in the memory. -/
theorem seg_meas (j : Fin (n + 2)) {b : B} (hk : A.kind j = AKind.meas b) :
    ∀ m ≤ 7, ∀ mr (p : ((CKFam.chain r.toRealization.locN (7 * j.val) m).fam mr).idx),
      (∀ c i, c ≠ b →
        r.proj ((CKFam.chain r.toRealization.locN (7 * j.val) m).nxt mr p) (c, i) =
          r.proj mr (c, i)) ∧
      ∀ e e', tsl e e' (((CKFam.chain r.toRealization.locN (7 * j.val) m).fam mr).op p) ∈
        Submodule.span ℂ (partM b
          (fun i => r.proj ((CKFam.chain r.toRealization.locN (7 * j.val) m).nxt mr p) (b, i))
          (colFaults F' j) m)
  | 0, _, mr, p => ⟨fun _ _ _ => rfl, fun e e' => by
    change tsl e e' 1 ∈ _
    rw [tsl_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (one_mem_partM _ _ _))⟩
  | m + 1, hm, mr, ⟨p, k⟩ => by
    obtain ⟨h1, h2⟩ := seg_meas j hk m (by omega) mr p
    obtain ⟨h3, h4⟩ := col_meas A r j hk ⟨m, by omega⟩ _ k
    have hm2 : r.proj ((r.toRealization.locN (7 * j.val + m)).nxt
        ((CKFam.chain r.toRealization.locN (7 * j.val) m).nxt mr p) k) =
        Function.update (r.proj ((CKFam.chain r.toRealization.locN (7 * j.val) m).nxt mr p))
          (b, ⟨m, by omega⟩) (r.proj ((r.toRealization.locN (7 * j.val + m)).nxt
            ((CKFam.chain r.toRealization.locN (7 * j.val) m).nxt mr p) k) (b, ⟨m, by omega⟩)) :=
      h3
    refine ⟨fun c i hc => ?_, fun e e' => ?_⟩
    · change r.proj ((r.toRealization.locN (7 * j.val + m)).nxt
        ((CKFam.chain r.toRealization.locN (7 * j.val) m).nxt mr p) k) (c, i) = _
      rw [hm2, Function.update_of_ne (fun h => hc (congrArg Prod.fst h))]
      exact h1 c i hc
    · change tsl e e' (((r.toRealization.locN (7 * j.val + m)).fam
        ((CKFam.chain r.toRealization.locN (7 * j.val) m).nxt mr p)).op k *
        ((CKFam.chain r.toRealization.locN (7 * j.val) m).fam mr).op p) ∈
        Submodule.span ℂ (partM b (fun i => r.proj ((r.toRealization.locN (7 * j.val + m)).nxt
          ((CKFam.chain r.toRealization.locN (7 * j.val) m).nxt mr p) k) (b, i)) (colFaults F' j)
          (m + 1))
      rw [tsl_mul]
      refine Submodule.sum_mem _ fun e'' _ => ?_
      have h6 := h2 e'' e'
      rw [partM_congr (w' := fun i => r.proj ((r.toRealization.locN (7 * j.val + m)).nxt
          ((CKFam.chain r.toRealization.locN (7 * j.val) m).nxt mr p) k) (b, i)) fun i hi => by
        rw [hm2, Function.update_of_ne (fun h => by
          have := congrArg (fun x => x.2.val) h
          simp only at this
          omega)]] at h6
      have h := Submodule.mul_mem_mul (h4 e e'') h6
      rw [Submodule.span_mul_span] at h
      exact Submodule.span_mono (colM_mul_partM b _ _ ⟨m, by omega⟩) h

/-- **The gadget of `j` acts on the Steane blocks of `j` and their environments.** -/
theorem isSupportedOn_segOp (j : Fin (n + 2)) (mr : r.Mr) (p : ((segK A r j).fam mr).idx) :
    ManyBody.IsSupportedOn (X := fun _ : B => (Fin 7 → F2) × (Fin 7 → Eb)) (segOp A r j mr p)
      (A.kind j).blk := by
  have h1 : IsBlockLocal (((segK A r j).fam mr).op p) ((A.kind j).blk ×ˢ univ) := by
    refine isBlockLocal_cmChain _ _ 7 (fun i hi mr' k => ?_) 7 le_rfl mr p
    have h := locN_locE A r j ⟨i, hi⟩
    simp only at h
    revert k
    rw [h]
    intro k
    have hloc := r.loc_local (locE n (j, ⟨i, hi⟩)) mr' k
    rw [A.compile_blk_locE] at hloc
    exact ManyBody.IsSupportedOn.mono hloc (product_subset_product_right (subset_univ _))
  set M := ((segK A r j).fam mr).op p
  let g : B × Fin 7 → (Fin 7 → F2) × (Fin 7 → Eb) → (Fin 1 → F2) × Eb :=
    fun q y => ((fun _ => y.1 q.2), y.2 q.2)
  have hE : segOp A r j mr p = (regroupOp M).submatrix (fun u b' => g b' (u b'.1))
      (fun u b' => g b' (u b'.1)) := by
    ext u u'
    rfl
  have hT : ∀ b' : B × Fin 7, b' ∈ (A.kind j).blk ×ˢ univ ↔ b'.1 ∈ (A.kind j).blk := fun b' => by
    simp only [mem_product, mem_univ, and_true]
  have hinj : ∀ (v : B) (x x' : (Fin 7 → F2) × (Fin 7 → Eb)),
      (∀ b' : B × Fin 7, b'.1 = v → g b' x = g b' x') → x = x' := fun v x x' hx =>
    Prod.ext (funext fun i => congrFun (congrArg Prod.fst (hx (v, i) rfl)) 0)
      (funext fun i => congrArg Prod.snd (hx (v, i) rfl))
  rw [hE]
  exact isSupportedOn_submatrix_regroup h1 Prod.fst g hT hinj

/-- **The decoded gadget of a location with at most one faulty column acts on fresh inputs as the
ideal instrument at the decoded memory, for the outcome decoded from the raw records**: for a
classically controlled gate, the gate chosen by the decoded memory (Proposition 11.1); for a
measurement, the projector of the Hamming decoding of the seven raw bits (`meas_gcp`). The faults
are arbitrary block-local CP maps, chosen adaptively from the memory. -/
theorem segGcp (e₀ : Fin 7 → Eb) (j : Fin (n + 2)) (hF : (colFaults F' j).card ≤ 1)
    (mr : r.Mr) (p : ((segK A r j).fam mr).idx) :
    Gcp0 (sCode.envExt (Fin 7 → Eb) e₀) (A.kind j).blk
      ((A.kind j).gate (memDec (r.proj mr))
        ((A.kind j).outOf (r.proj ((segK A r j).nxt mr p)))) (segOp A r j mr p) := by
  have hsupp := isSupportedOn_segOp A r j mr p
  rcases hk : A.kind j with ⟨S, f, hf⟩ | b
  · rw [hk] at hsupp
    have hS : (f (memDec (r.proj mr))).blk = S := hf _
    refine gcp0_of_isGaMB (t := 1) (isGaMB_envExt sCode e₀ hsupp fun u u' => ?_) hF
    have h := isGaMB_of_mem_span (z := sZero) sFrame_zbar sFrame_xbar sFrame_isMinWeight
      (f (memDec (r.proj mr))) (colFaults F' j)
      ((seg_ctl A r j hk 7 le_rfl mr p).2 ((Equiv.curry B (Fin 7) Eb).symm u)
        ((Equiv.curry B (Fin 7) Eb).symm u'))
    rw [hS] at h
    exact h
  · exact gcp0_envExt e₀ fun u u' =>
      gcp0_of_mem_span_partM b _ hF ((seg_meas A r j hk 7 le_rfl mr p).2
        ((Equiv.curry B (Fin 7) Eb).symm u) ((Equiv.curry B (Fin 7) Eb).symm u'))

/-- **The decoded memory after a gadget is the ideal update of the decoded memory with the decoded
outcome.** -/
theorem memDec_segNxt (j : Fin (n + 2)) (mr : r.Mr) (p : ((segK A r j).fam mr).idx) :
    memDec (r.proj ((segK A r j).nxt mr p)) = (A.kind j).upd (memDec (r.proj mr))
      ((A.kind j).outOf (r.proj ((segK A r j).nxt mr p))) := by
  rcases hk : A.kind j with ⟨S, f, hf⟩ | b
  · change memDec _ = memDec _
    exact congrArg memDec (seg_ctl A r j hk 7 le_rfl mr p).1
  · change _ = Function.update (memDec (r.proj mr)) b (memDec _ b)
    funext c
    by_cases hc : c = b
    · subst hc
      rw [Function.update_self]
    · rw [Function.update_of_ne hc]
      change decodeBit _ = decodeBit _
      congr 1
      funext i
      exact (seg_meas A r j hk 7 le_rfl mr p).1 c i hc

end Segment

/-! ### The simulating realization -/

section Algebra

variable {L R ι : Type} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R] [Fintype ι]

open scoped Classical in
/-- **The syndrome operators of a good gadget, outcome by outcome, form a trace-preserving family
on the filtered syndromes** (the argument of `HilbertStrip.goodFamCh_spec`): if the Kraus
operators `K p` of a trace-preserving family act on the inputs filtered by `1 ⊗ P` as
`G (cl p) ⊗ A p` for a projective instrument `G`, then `∑_{cl p = a} A p† A p = P`. -/
theorem fiber_eq {G : KFam L} (hG : G.IsProj) {P : Matrix R R ℂ} (hP : P.IsHermitian)
    (hPP : P * P = P) (K : ι → Matrix (L × R) (L × R) ℂ) (hK : ∑ p, (K p)ᴴ * K p = 1)
    (cl : ι → G.idx) (A : ι → Matrix R R ℂ)
    (hA : ∀ p, K p * ((1 : Matrix L L ℂ) ⊗ₖ P) = G.op (cl p) ⊗ₖ A p) (a : G.idx) :
    ∑ p with cl p = a, (A p)ᴴ * A p = P := by
  have h𝒬 : ((1 : Matrix L L ℂ) ⊗ₖ P).IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one, hP.eq]
  have h𝒬𝒬 : ((1 : Matrix L L ℂ) ⊗ₖ P) * ((1 : Matrix L L ℂ) ⊗ₖ P) =
      (1 : Matrix L L ℂ) ⊗ₖ P := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hPP]
  have hsum : ∑ p, ((G.op (cl p))ᴴ * G.op (cl p)) ⊗ₖ ((A p)ᴴ * A p) =
      (1 : Matrix L L ℂ) ⊗ₖ P := by
    have h1 : ((1 : Matrix L L ℂ) ⊗ₖ P) * (∑ p, (K p)ᴴ * K p) * ((1 : Matrix L L ℂ) ⊗ₖ P) =
        (1 : Matrix L L ℂ) ⊗ₖ P := by
      rw [hK, Matrix.mul_one, h𝒬𝒬]
    rw [Matrix.mul_sum, Matrix.sum_mul] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun p _ => ?_
    have e : ((1 : Matrix L L ℂ) ⊗ₖ P) * ((K p)ᴴ * K p) * ((1 : Matrix L L ℂ) ⊗ₖ P) =
        (K p * ((1 : Matrix L L ℂ) ⊗ₖ P))ᴴ * (K p * ((1 : Matrix L L ℂ) ⊗ₖ P)) := by
      rw [conjTranspose_mul (K p), h𝒬.eq]
      simp only [Matrix.mul_assoc]
    rw [e, hA p, conjTranspose_kronecker, ← mul_kronecker_mul]
  have hs : ∑ a, ((G.op a)ᴴ * G.op a) ⊗ₖ (∑ p with cl p = a, (A p)ᴴ * A p) =
      (1 : Matrix L L ℂ) ⊗ₖ P := by
    rw [← hsum, ← Finset.sum_fiberwise univ cl]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [HilbertExRec.kronecker_sum]
    exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]
  exact hG.eq_of_sum_kronecker hs a

omit [DecidableEq L] [DecidableEq R] in
theorem conj_kron_mul (G : Matrix L L ℂ) (X : Matrix R R ℂ) :
    (G ⊗ₖ X)ᴴ * (G ⊗ₖ X) = (Gᴴ * G) ⊗ₖ (Xᴴ * X) := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul]

omit [Fintype L] [DecidableEq L] in
open scoped Classical in
/-- **An ideal location from Kraus operators `G (cl p) ⊗ A1 p` completed by `G a ⊗ A2 a`**: the
reported outcomes are `cl` and the labels of the completion. -/
theorem idealCM_sum {G : KFam L} (K1 : ι → Matrix (L × R) (L × R) ℂ) (cl1 : ι → G.idx)
    (A1 : ι → Matrix R R ℂ) (A2 : G.idx → Matrix R R ℂ)
    (h1 : ∀ p, K1 p = G.op (cl1 p) ⊗ₖ A1 p)
    (hfib : ∀ a, ∑ p with cl1 p = a, (A1 p)ᴴ * A1 p + (A2 a)ᴴ * A2 a = 1) :
    IdealCM G ⟨ι ⊕ G.idx, Sum.elim K1 fun a => G.op a ⊗ₖ A2 a⟩ (Sum.elim cl1 id) := by
  refine ⟨Sum.elim A1 A2, fun x => ?_, fun a => ?_⟩
  · rcases x with p | a
    · exact h1 p
    · rfl
  · rw [← hfib a, Finset.sum_filter, Fintype.sum_sum_type, Finset.sum_filter]
    congr 1
    rw [Finset.sum_eq_single a (fun b _ hb => by
      change (if b = a then _ else _) = _
      rw [ite_eq_right hb]) (fun h => absurd (mem_univ a) h)]
    change (if a = a then _ else _) = _
    rw [ite_eq_left rfl]
    rfl

end Algebra

section Sim

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type} (A : ASpec B n Out)
  {F' : Finset (Fin (7 * n + 12 + 2))} {Eb : Type} [Fintype Eb] [DecidableEq Eb]
  (r : A.compile.circuit.LocalRealization A.compile.blk Eb F') (e₀ : Fin 7 → Eb)

/-- The register of a block of syndromes with the environments of its qubits. -/
abbrev RS (Eb : Type) : Type := (Fin Steane713.code.rank → F2) × (Fin 7 → Eb)

/-- **The bad locations** of the fault path of the compiled circuit (Procedure 14.1, `t = 1`): the
locations with at least two faulty columns. -/
noncomputable def badSet (F' : Finset (Fin (7 * n + 12 + 2))) : Finset (Fin (n + 2)) :=
  (Layout.ofUses A.blk).W.badBy (DagExRec.Wiring.countBad (Le := Empty) (Lg := fun _ => Fin 7) 1)
    (F'.map (gEmb n (Layout.ULink A.blk)))

/-- A good location has at most one faulty column. -/
theorem colFaults_card_le {j : Fin (n + 2)} (hj : j ∉ badSet A F') :
    (colFaults F' j).card ≤ 1 := by
  rw [badSet, DagExRec.Wiring.mem_badBy_iff] at hj
  simp only [DagExRec.Wiring.countBad, not_le] at hj
  rw [← gadFaults_map_gEmb (Lk := Layout.ULink A.blk) F' j]
  calc (gadFaults (F'.map (gEmb n (Layout.ULink A.blk))) j).card
      ≤ ((Layout.ofUses A.blk).W.faultsIn (F'.map (gEmb n (Layout.ULink A.blk))) j
          ((Layout.ofUses A.blk).W.cutBy (DagExRec.Wiring.countBad (Le := Empty)
            (Lg := fun _ => Fin 7) 1) (F'.map (gEmb n (Layout.ULink A.blk))) j)).card :=
        card_le_card_of_injOn (fun i => DagExRec.Site.gad j i)
          (fun i hi => mem_filter.2 ⟨(mem_filter.1 hi).2,
            (DagExRec.Wiring.inExRec_gad _ _ _ _ _).2 rfl⟩)
          (fun i _ i' _ h => DagExRec.Site.gad_injective j h)
    _ ≤ 1 := by omega

/-- The decoded Kraus operators of the gadget of `j`. -/
noncomputable def dS (j : Fin (n + 2)) (mr : r.Mr) (p : ((segK A r j).fam mr).idx) :
    Matrix ((B → Fin 1 → F2) × (B → RS Eb)) ((B → Fin 1 → F2) × (B → RS Eb)) ℂ :=
  (sCode.envExt (Fin 7 → Eb) e₀).gDec B * segOp A r j mr p *
    ((sCode.envExt (Fin 7 → Eb) e₀).gDec B)ᴴ

/-- The fresh filter of the blocks of `j`: the trivial syndrome on every block of `j`. -/
noncomputable def pf (j : Fin (n + 2)) : Matrix (B → RS Eb) (B → RS Eb) ℂ :=
  (sCode.envExt (Fin 7 → Eb) e₀).gFilt (A.kind j).blk fun _ => 0

theorem pf_herm (j : Fin (n + 2)) : (pf A e₀ j (Eb := Eb)).IsHermitian :=
  BlockCode.gFilt_isHermitian _ _ _

theorem pf_idem (j : Fin (n + 2)) : pf A e₀ j (Eb := Eb) * pf A e₀ j = pf A e₀ j :=
  BlockCode.gFilt_mul_self _ _ _

theorem sum_dS (j : Fin (n + 2)) (mr : r.Mr) : ∑ p, (dS A r e₀ j mr p)ᴴ * dS A r e₀ j mr p = 1 :=
  KFam.IsTP.conj (F := ⟨_, fun p => segOp A r j mr p⟩) (BlockCode.gDec_isometry _)
    (BlockCode.gDec_unitary _)
    (isTP_kReindex (tauE B Eb) (CKFam.isTP_chain r.toRealization.isTP_locN _ 7 mr))

/-- The operator on the syndromes and environments completing the simulating location. -/
noncomputable def compl (j : Fin (n + 2)) (q : r.Mr × (B → F2)) :
    Matrix (B → RS Eb) (B → RS Eb) ℂ :=
  if q.2 = memDec (r.proj q.1) then (if j ∈ badSet A F' then 0 else 1 - pf A e₀ j) else 1

/-- The Kraus operators of the simulating location. -/
noncomputable def simOp (j : Fin (n + 2)) (q : r.Mr × (B → F2)) :
    ((segK A r j).fam q.1).idx ⊕ (A.kind j).O →
      Matrix ((B → Fin 1 → F2) × (B → RS Eb)) ((B → Fin 1 → F2) × (B → RS Eb)) ℂ :=
  Sum.elim
    (fun p => if q.2 = memDec (r.proj q.1) then
      (if j ∈ badSet A F' then dS A r e₀ j q.1 p
        else dS A r e₀ j q.1 p * ((1 : Matrix (B → Fin 1 → F2) (B → Fin 1 → F2) ℂ) ⊗ₖ pf A e₀ j))
      else 0)
    (fun o => (A.kind j).gate q.2 o ⊗ₖ compl A r e₀ j q)

/-- **The location `j` of the simulating realization** at the realization memory `q` (the raw
memory of the next level and a memory of the circuit). If the memory of the circuit is the
decoded raw memory: the decoded gadget (bad location), or the decoded gadget on fresh inputs
completed by the ideal instrument on the other syndromes (good location, as
`HilbertStrip.goodFamCh`). Otherwise (never reached) the ideal instrument. -/
noncomputable def simLoc (j : Fin (n + 2)) : CKFam ((B → Fin 1 → F2) × (B → RS Eb))
    (r.Mr × (B → F2)) :=
  ⟨fun q => ⟨_, simOp A r e₀ j q⟩, fun q => Sum.elim
    (fun p => ((segK A r j).nxt q.1 p,
      (A.kind j).upd q.2 ((A.kind j).outOf (r.proj ((segK A r j).nxt q.1 p)))))
    (fun o => (q.1, (A.kind j).upd q.2 o))⟩

/-- The outcomes reported by the simulating location. -/
noncomputable def simOutc (j : Fin (n + 2)) (q : r.Mr × (B → F2)) :
    ((simLoc A r e₀ j).fam q).idx → (A.kind j).O :=
  Sum.elim (fun p => (A.kind j).outOf (r.proj ((segK A r j).nxt q.1 p))) id

theorem compl_sq (j : Fin (n + 2)) (q : r.Mr × (B → F2)) (hc : q.2 = memDec (r.proj q.1))
    (hb : j ∉ badSet A F') : (compl A r e₀ j q)ᴴ * compl A r e₀ j q = 1 - pf A e₀ j := by
  have hP := pf_herm A e₀ j (Eb := Eb)
  have hPP := pf_idem A e₀ j (Eb := Eb)
  rw [compl, ite_eq_left hc, ite_eq_right hb, conjTranspose_sub, conjTranspose_one, hP.eq,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self, sub_zero]

theorem isTP_simLoc (j : Fin (n + 2)) : (simLoc A r e₀ j).IsTP := by
  intro q
  have hG := ((A.kind j).gate_proj q.2).tp
  unfold KFam.IsTP at hG ⊢
  change ∑ o : (A.kind j).O, ((A.kind j).gate q.2 o)ᴴ * (A.kind j).gate q.2 o = 1 at hG
  change ∑ x, (simOp A r e₀ j q x)ᴴ * simOp A r e₀ j q x = 1
  rw [Fintype.sum_sum_type]
  simp only [simOp, Sum.elim_inl, Sum.elim_inr, conj_kron_mul]
  rw [← KFam.sum_kronecker_left, hG]
  have hP := pf_herm A e₀ j (Eb := Eb)
  have hPP := pf_idem A e₀ j (Eb := Eb)
  by_cases hc : q.2 = memDec (r.proj q.1)
  · simp only [ite_eq_left hc]
    by_cases hb : j ∈ badSet A F'
    · simp only [ite_eq_left hb, compl, ite_eq_left hc, conjTranspose_zero, Matrix.zero_mul,
        kronecker_zero, add_zero]
      exact sum_dS A r e₀ j q.1
    · simp only [ite_eq_right hb]
      rw [compl_sq A r e₀ j q hc hb]
      have e1 : ∀ p, (dS A r e₀ j q.1 p * ((1 : Matrix (B → Fin 1 → F2) (B → Fin 1 → F2) ℂ) ⊗ₖ
          pf A e₀ j))ᴴ * (dS A r e₀ j q.1 p * ((1 : Matrix (B → Fin 1 → F2) (B → Fin 1 → F2) ℂ)
            ⊗ₖ pf A e₀ j)) = ((1 : Matrix (B → Fin 1 → F2) (B → Fin 1 → F2) ℂ) ⊗ₖ pf A e₀ j) *
          ((dS A r e₀ j q.1 p)ᴴ * dS A r e₀ j q.1 p) *
            ((1 : Matrix (B → Fin 1 → F2) (B → Fin 1 → F2) ℂ) ⊗ₖ pf A e₀ j) := by
        intro p
        rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hP.eq]
        simp only [Matrix.mul_assoc]
      simp only [e1]
      rw [← Finset.sum_mul, ← Finset.mul_sum, sum_dS, Matrix.mul_one, ← mul_kronecker_mul,
        Matrix.one_mul, hPP, ← kronecker_add, add_sub_cancel, one_kronecker_one]
  · simp only [ite_eq_right hc, conjTranspose_zero, Matrix.zero_mul, Finset.sum_const_zero,
      zero_add, compl, conjTranspose_one, Matrix.one_mul, one_kronecker_one]

/-- **A good simulating location is an ideal location of its instrument** (Lemma 14.5): its Kraus
operators are those of the ideal instrument at the memory of the circuit, for the decoded
outcomes, times trace-preserving families of operators on the syndromes and environments. -/
theorem idealCM_simLoc (j : Fin (n + 2)) (hj : j ∉ badSet A F') (q : r.Mr × (B → F2)) :
    IdealCM (A.circuit.gateK j q.2) ((simLoc A r e₀ j).fam q) (simOutc A r e₀ j q) := by
  classical
  have hG : (A.circuit.gateK j q.2).IsProj := (A.kind j).gate_proj q.2
  have hP := pf_herm A e₀ j (Eb := Eb)
  have hPP := pf_idem A e₀ j (Eb := Eb)
  by_cases hc : q.2 = memDec (r.proj q.1)
  · have hg := fun p => segGcp A r e₀ j (colFaults_card_le A hj) q.1 p
    choose Ap hAp using hg
    rw [← hc] at hAp
    refine idealCM_sum (G := A.circuit.gateK j q.2) _ _ Ap (fun _ => compl A r e₀ j q)
      (fun p => ?_) (fun o => ?_)
    · change (if q.2 = memDec (r.proj q.1) then (if j ∈ badSet A F' then _ else _) else _) = _
      rw [ite_eq_left hc, ite_eq_right hj]
      exact hAp p
    · rw [fiber_eq hG hP hPP (dS A r e₀ j q.1) (sum_dS A r e₀ j q.1) _ Ap hAp o,
        compl_sq A r e₀ j q hc hj, add_sub_cancel]
  · refine idealCM_sum (G := A.circuit.gateK j q.2) _ _ (fun _ => 0)
      (fun _ => compl A r e₀ j q) (fun p => ?_) (fun o => ?_)
    · change (if q.2 = memDec (r.proj q.1) then _ else 0) = _
      rw [ite_eq_right hc]
      exact (kronecker_zero _).symm
    · simp only [compl, ite_eq_right hc, conjTranspose_zero, Matrix.zero_mul,
        Finset.sum_const_zero, zero_add, conjTranspose_one, Matrix.one_mul]

/-- **The simulating locations act on the blocks of their locations and their syndromes and
environments only.** -/
theorem isBlockLocal_simLoc (j : Fin (n + 2)) (q : r.Mr × (B → F2))
    (x : ((simLoc A r e₀ j).fam q).idx) :
    IsBlockLocal (((simLoc A r e₀ j).fam q).op x) (A.blk j) := by
  have hpf : ManyBody.IsSupportedOn (X := fun _ : B => RS Eb) (pf A e₀ j) (A.blk j) :=
    (show ManyBody.IsSupportedOn (piKronecker fun i ↦ if i ∈ _ then _ else 1) _ from
        ManyBody.piKronecker_mem_supportedOperators fun _ hi ↦ ite_eq_right hi)
  have hdS : ∀ p, IsBlockLocal (dS A r e₀ j q.1 p) (A.blk j) := fun p =>
    isBlockLocal_gDec_conj _ (isSupportedOn_segOp A r j q.1 p)
  have h0 : IsBlockLocal (0 : Matrix ((B → Fin 1 → F2) × (B → RS Eb))
      ((B → Fin 1 → F2) × (B → RS Eb)) ℂ) (A.blk j) := by
    unfold IsBlockLocal regroupOp
    rw [submatrix_zero]
    exact ManyBody.IsSupportedOn.zero _
  have hcompl : ManyBody.IsSupportedOn (X := fun _ : B => RS Eb) (compl A r e₀ j q) (A.blk j) := by
    unfold compl
    split_ifs
    · exact ManyBody.IsSupportedOn.zero _
    · exact (ManyBody.isSupportedOn_one _).sub hpf
    · exact ManyBody.isSupportedOn_one _
  change IsBlockLocal (simOp A r e₀ j q x) _
  rcases x with p | o
  · change IsBlockLocal (if q.2 = memDec (r.proj q.1) then (if j ∈ badSet A F' then _ else _)
      else 0) _
    split_ifs
    · exact hdS p
    · exact (hdS p).mul (isBlockLocal_kronecker (ManyBody.isSupportedOn_one _) hpf)
    · exact h0
  · exact isBlockLocal_kronecker ((A.kind j).gate_local _ _) hcompl

/-- The decoded initial state of the syndromes (zero) and of the environments of the qubits. -/
noncomputable def sigma0 : Matrix (B → RS Eb) (B → RS Eb) ℂ :=
  (sCode.synZeroG B ⊗ₖ r.env.submatrix (Equiv.curry B (Fin 7) Eb).symm
    (Equiv.curry B (Fin 7) Eb).symm).submatrix (EnvCode.eP B _ _) (EnvCode.eP B _ _)

theorem sigma0_psd : (sigma0 A r).PosSemidef :=
  ((posSemidef_vecMulVec_self_star _).kronecker (r.env_psd.submatrix _)).submatrix _

theorem sigma0_trace : (sigma0 A r).trace = 1 := by
  rw [sigma0, DepthOne.trace_submatrix_equiv, trace_kronecker, synZeroG_trace,
    DepthOne.trace_submatrix_equiv, r.env_trace, one_mul]

/-- **The realization of the circuit with block-local faults simulating `r`** (Lemma 14.5 with
noiseless classical memory): the realization memory is the raw memory of the next level with a
memory of the circuit, projecting to the latter; the environment of a block is its syndromes and
the environments of its seven qubits; good locations are ideal, bad ones the decoded gadgets. -/
noncomputable def simReal : A.circuit.LocalRealization A.blk (RS Eb) (badSet A F') where
  Mr := r.Mr × (B → F2)
  proj := Prod.snd
  mr0 := (r.mr0, 0)
  proj_mr0 := rfl
  env := sigma0 A r
  env_psd := sigma0_psd A r
  env_trace := sigma0_trace A r
  loc := simLoc A r e₀
  loc_tp := isTP_simLoc A r e₀
  outc j q := simOutc A r e₀ j q
  proj_nxt j q x := by rcases x with p | o <;> rfl
  loc_ideal j hj q := idealCM_simLoc A r e₀ j hj q
  loc_local := isBlockLocal_simLoc A r e₀

end Sim

/-! ### The simulation follows the decoded state of the compiled circuit -/

section State

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type} (A : ASpec B n Out)
  {F' : Finset (Fin (7 * n + 12 + 2))} {Eb : Type} [Fintype Eb] [DecidableEq Eb]
  (r : A.compile.circuit.LocalRealization A.compile.blk Eb F') (e₀ : Fin 7 → Eb)

/-- **The decoded state**: an operator of the next level read on the Steane blocks with the
environments of their qubits and decoded. -/
noncomputable def dec (N : Matrix (NReg B Eb) (NReg B Eb) ℂ) :
    Matrix ((B → Fin 1 → F2) × (B → RS Eb)) ((B → Fin 1 → F2) × (B → RS Eb)) ℂ :=
  (sCode.envExt (Fin 7 → Eb) e₀).gDec B * N.submatrix (tauE B Eb) (tauE B Eb) *
    ((sCode.envExt (Fin 7 → Eb) e₀).gDec B)ᴴ

theorem dec_conj (N ρ : Matrix (NReg B Eb) (NReg B Eb) ℂ) :
    dec e₀ (N * ρ * Nᴴ) = dec e₀ N * dec e₀ ρ * (dec e₀ N)ᴴ := by
  have hI := BlockCode.gDec_isometry (sCode.envExt (Fin 7 → Eb) e₀) (B := B)
  set Dg := (sCode.envExt (Fin 7 → Eb) e₀).gDec B
  have e1 : (N * ρ * Nᴴ).submatrix (tauE B Eb) (tauE B Eb) = N.submatrix (tauE B Eb) (tauE B Eb) *
      ρ.submatrix (tauE B Eb) (tauE B Eb) * (N.submatrix (tauE B Eb) (tauE B Eb))ᴴ := by
    rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
  unfold dec
  rw [e1, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Dgᴴ Dg, hI, Matrix.one_mul, ← Matrix.mul_assoc Dgᴴ Dg, hI,
    Matrix.one_mul]

theorem dec_add (N N' : Matrix (NReg B Eb) (NReg B Eb) ℂ) :
    dec e₀ (N + N') = dec e₀ N + dec e₀ N' := by
  unfold dec
  rw [show (N + N').submatrix (tauE B Eb) (tauE B Eb) = N.submatrix (tauE B Eb) (tauE B Eb) +
    N'.submatrix (tauE B Eb) (tauE B Eb) from rfl, Matrix.mul_add, Matrix.add_mul]

theorem dec_zero : dec e₀ (0 : Matrix (NReg B Eb) (NReg B Eb) ℂ) = 0 := by
  simp [dec]

theorem dec_sum {ι : Type} (s : Finset ι) (N : ι → Matrix (NReg B Eb) (NReg B Eb) ℂ) :
    dec e₀ (∑ i ∈ s, N i) = ∑ i ∈ s, dec e₀ (N i) :=
  map_sum (⟨⟨dec e₀, dec_zero e₀⟩, dec_add e₀⟩ : Matrix (NReg B Eb) (NReg B Eb) ℂ →+ _) N s

theorem dec_ite (c : Prop) [Decidable c] (N : Matrix (NReg B Eb) (NReg B Eb) ℂ) :
    dec e₀ (if c then N else 0) = if c then dec e₀ N else 0 := by
  split_ifs
  · rfl
  · exact dec_zero e₀

/-- **The filters of the code with the environments of the qubits.** -/
theorem gFilt_envExt (S : Finset B) (k : B → ℕ) :
    (sCode.envExt (Fin 7 → Eb) e₀).gFilt S k = (sCode.gFilt S k ⊗ₖ
      (1 : Matrix (B → Fin 7 → Eb) (B → Fin 7 → Eb) ℂ)).submatrix (EnvCode.eP B _ _)
        (EnvCode.eP B _ _) := by
  ext u v
  have hf : ∀ b, (if b ∈ S then (sCode.envExt (Fin 7 → Eb) e₀).filt (k b) else 1) =
      (if b ∈ S then sCode.filt (k b) else 1) ⊗ₖ (1 : Matrix (Fin 7 → Eb) (Fin 7 → Eb) ℂ) := by
    intro b
    split_ifs
    · rfl
    · rw [one_kronecker_one]
  simp only [gFilt, submatrix_apply, kroneckerMap_apply, piKronecker_apply, hf,
      EnvCode.one_apply_pi,
    Finset.prod_mul_distrib]
  rfl

/-- **The decoded initial state has the trivial syndrome on every block.** -/
theorem gFilt_mul_sigma0 (S : Finset B) :
    (sCode.envExt (Fin 7 → Eb) e₀).gFilt S (fun _ => 0) * sigma0 A r = sigma0 A r := by
  rw [gFilt_envExt, sigma0, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul,
    synZeroG, Matrix.mul_vecMulVec, gFilt_mulVec_single]

/-- **The decoded initial state** of the compiled circuit: the input of the circuit with zero
syndromes and the initial environment of the realization. -/
theorem dec_initState :
    dec e₀ r.initState = A.circuit.inState ⊗ₖ sigma0 A r := by
  set v : (B → Fin 1 → F2) × (B → Fin Steane713.code.rank → F2) → ℂ :=
    fun p => A.input p.1 * synZ B p.2 with hv
  have h1 : A.circuit.inState ⊗ₖ sigma0 A r =
      (vecMulVec v (star v) ⊗ₖ r.env.submatrix (Equiv.curry B (Fin 7) Eb).symm
        (Equiv.curry B (Fin 7) Eb).symm).submatrix (EnvCode.eD B (Fin 7 → Eb) (Fin 1 → F2)
        (Fin Steane713.code.rank → F2)) (EnvCode.eD B (Fin 7 → Eb) (Fin 1 → F2)
        (Fin Steane713.code.rank → F2)) := by
    ext ⟨x, q⟩ ⟨x', q'⟩
    simp only [sigma0, synZeroG, kroneckerMap_apply, submatrix_apply, vecMulVec_apply,
      Pi.star_apply, star_mul', hv, synZ, CMCircuit.inState, ASpec.circuit]
    have e1 : (EnvCode.eD B (Fin 7 → Eb) (Fin 1 → F2) (Fin Steane713.code.rank → F2) (x, q)) =
        ((x, (EnvCode.eP B _ _ q).1), (EnvCode.eP B _ _ q).2) := rfl
    have e2 : (EnvCode.eD B (Fin 7 → Eb) (Fin 1 → F2) (Fin Steane713.code.rank → F2) (x', q')) =
        ((x', (EnvCode.eP B _ _ q').1), (EnvCode.eP B _ _ q').2) := rfl
    rw [e1, e2]
    ring
  have h2 : (sCode.gDec B)ᴴ * vecMulVec v (star v) * sCode.gDec B =
      vecMulVec (encIn A.input) (star (encIn A.input)) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, encIn, Matrix.star_mulVec,
      conjTranspose_conjTranspose]
  have h3 : ((sCode.envExt (Fin 7 → Eb) e₀).gDec B)ᴴ * (A.circuit.inState ⊗ₖ sigma0 A r) *
      (sCode.envExt (Fin 7 → Eb) e₀).gDec B = r.initState.submatrix (tauE B Eb) (tauE B Eb) := by
    rw [h1, conjTranspose_gDec_envExt_mul, h2]
    ext u u'
    rfl
  have hU := BlockCode.gDec_unitary (sCode.envExt (Fin 7 → Eb) e₀) (B := B)
  rw [dec, ← h3]
  simp only [← Matrix.mul_assoc]
  rw [hU, Matrix.one_mul, Matrix.mul_assoc, hU, Matrix.mul_one]

/-- Operators acting on disjoint sets of blocks and their environments commute. -/
theorem isBlockLocal_commute {B' Lb E : Type} [Fintype B'] [DecidableEq B']
    [Fintype Lb] [Fintype E] {M N : Matrix ((B' → Lb) × (B' → E)) ((B' → Lb) × (B' → E)) ℂ}
    {S T : Finset B'} (hM : IsBlockLocal M S) (hN : IsBlockLocal N T) (hST : Disjoint S T) :
    M * N = N * M := by
  have h : regroupOp (M * N) = regroupOp (N * M) := by
    rw [regroupOp_mul, regroupOp_mul]
    exact hM.commute_of_disjoint hN hST
  have h' := congrArg (fun Z => Z.submatrix (BlockCode.pairEquiv B' Lb E).symm
    (BlockCode.pairEquiv B' Lb E).symm) h
  simpa [regroupOp, submatrix_submatrix] using h'

/-- The state of the compiled circuit after the gadget of the location `t`. -/
theorem state_seven_succ (t : ℕ) :
    r.state (7 * t + 7) = (CKFam.chain r.toRealization.locN (7 * t) 7).step (r.state (7 * t)) := by
  rw [CMCircuit.Realization.state, CMCircuit.Realization.state, CKFam.step_chain_add, zero_add]

theorem state_zero : r.state 0 = Pi.single r.mr0 r.initState := by
  rw [CMCircuit.Realization.state]
  exact CKFam.step_one _

theorem dec_step (t : ℕ) (mr'' : r.Mr) :
    dec e₀ (r.state (7 * t + 7) mr'') = ∑ mr, ∑ p, if (CKFam.chain r.toRealization.locN
      (7 * t) 7).nxt mr p = mr'' then dec e₀ (((CKFam.chain r.toRealization.locN (7 * t) 7).fam
        mr).op p) * dec e₀ (r.state (7 * t) mr) * (dec e₀ (((CKFam.chain r.toRealization.locN
          (7 * t) 7).fam mr).op p))ᴴ else 0 := by
  rw [state_seven_succ, CKFam.step, dec_sum]
  refine Finset.sum_congr rfl fun mr _ => ?_
  rw [dec_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [dec_ite, dec_conj]

/-- **The blocks not yet used carry the trivial syndrome**: before the gadget of the location `t`,
the decoded state passes the fresh filter of every set of blocks not acted on earlier. -/
theorem fresh_inv : ∀ t, t ≤ n + 2 → ∀ S : Finset B,
    (∀ j' : Fin (n + 2), j'.val < t → Disjoint S (A.kind j').blk) → ∀ mr,
      ((1 : Matrix (B → Fin 1 → F2) (B → Fin 1 → F2) ℂ) ⊗ₖ
        (sCode.envExt (Fin 7 → Eb) e₀).gFilt S (fun _ => 0)) * dec e₀ (r.state (7 * t) mr) =
          dec e₀ (r.state (7 * t) mr) ∧
      dec e₀ (r.state (7 * t) mr) * ((1 : Matrix (B → Fin 1 → F2) (B → Fin 1 → F2) ℂ) ⊗ₖ
        (sCode.envExt (Fin 7 → Eb) e₀).gFilt S (fun _ => 0)) = dec e₀ (r.state (7 * t) mr)
  | 0, _, S, _, mr => by
    have hG := BlockCode.gFilt_isHermitian (sCode.envExt (Fin 7 → Eb) e₀) S (fun _ => 0)
    have hl : (sCode.envExt (Fin 7 → Eb) e₀).gFilt S (fun _ => 0) * sigma0 A r = sigma0 A r :=
      gFilt_mul_sigma0 A r e₀ S
    have hr : sigma0 A r * (sCode.envExt (Fin 7 → Eb) e₀).gFilt S (fun _ => 0) = sigma0 A r := by
      have h := congrArg conjTranspose hl
      rwa [conjTranspose_mul, hG.eq, (sigma0_psd A r).isHermitian.eq] at h
    rw [Nat.mul_zero, state_zero]
    by_cases hmr : mr = r.mr0
    · subst hmr
      rw [Pi.single_eq_same, dec_initState, ← mul_kronecker_mul, ← mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one, hl, hr]
      exact ⟨rfl, rfl⟩
    · rw [Pi.single_eq_of_ne hmr, dec_zero, Matrix.mul_zero, Matrix.zero_mul]
      exact ⟨rfl, rfl⟩
  | t + 1, ht, S, hS, mr'' => by
    have ih := fresh_inv t (by omega) S (fun j' hj' => hS j' (by omega))
    have hdisj := hS ⟨t, by omega⟩ (by simp)
    set G := ((1 : Matrix (B → Fin 1 → F2) (B → Fin 1 → F2) ℂ) ⊗ₖ
      (sCode.envExt (Fin 7 → Eb) e₀).gFilt S (fun _ => 0))
    have hGl : IsBlockLocal G S :=
      isBlockLocal_kronecker (ManyBody.isSupportedOn_one _) ((show ManyBody.IsSupportedOn
          (piKronecker fun i ↦ if i ∈ _ then _ else 1) _ from
          ManyBody.piKronecker_mem_supportedOperators fun _ hi ↦ ite_eq_right hi))
    have hcomm : ∀ mr p, G * dec e₀ (((CKFam.chain r.toRealization.locN (7 * t) 7).fam mr).op p) =
        dec e₀ (((CKFam.chain r.toRealization.locN (7 * t) 7).fam mr).op p) * G := by
      intro mr p
      exact isBlockLocal_commute hGl (isBlockLocal_gDec_conj _
        (isSupportedOn_segOp A r ⟨t, by omega⟩ mr p)) hdisj
    have hcomm' : ∀ mr p, (dec e₀ (((CKFam.chain r.toRealization.locN (7 * t) 7).fam mr).op p))ᴴ
        * G = G * (dec e₀ (((CKFam.chain r.toRealization.locN (7 * t) 7).fam mr).op p))ᴴ := by
      intro mr p
      have h := congrArg conjTranspose (hcomm mr p)
      have hGh : Gᴴ = G := by
        rw [conjTranspose_kronecker, conjTranspose_one,
          (BlockCode.gFilt_isHermitian _ S _).eq]
      rwa [conjTranspose_mul, conjTranspose_mul, hGh] at h
    rw [show 7 * (t + 1) = 7 * t + 7 by ring, dec_step]
    constructor
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun mr _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs
      · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc _ G,
          (ih mr).1]
      · rw [Matrix.mul_zero]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun mr _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs
      · rw [Matrix.mul_assoc _ _ G, hcomm' mr p, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ G,
          (ih mr).2]
      · rw [Matrix.zero_mul]

theorem simOp_inl (j : Fin (n + 2)) (q : r.Mr × (B → F2)) (hc : q.2 = memDec (r.proj q.1))
    (p : ((segK A r j).fam q.1).idx) {σ : Matrix ((B → Fin 1 → F2) × (B → RS Eb))
      ((B → Fin 1 → F2) × (B → RS Eb)) ℂ}
    (h1 : ((1 : Matrix (B → Fin 1 → F2) (B → Fin 1 → F2) ℂ) ⊗ₖ pf A e₀ j) * σ = σ)
    (h2 : σ * ((1 : Matrix (B → Fin 1 → F2) (B → Fin 1 → F2) ℂ) ⊗ₖ pf A e₀ j) = σ) :
    simOp A r e₀ j q (Sum.inl p) * σ * (simOp A r e₀ j q (Sum.inl p))ᴴ =
      dS A r e₀ j q.1 p * σ * (dS A r e₀ j q.1 p)ᴴ := by
  change (if q.2 = memDec (r.proj q.1) then (if j ∈ badSet A F' then _ else _) else 0) * σ *
    (if q.2 = memDec (r.proj q.1) then (if j ∈ badSet A F' then _ else _) else 0)ᴴ = _
  rw [ite_eq_left hc]
  split_ifs
  · rfl
  · have hP : ((1 : Matrix (B → Fin 1 → F2) (B → Fin 1 → F2) ℂ) ⊗ₖ pf A e₀ j)ᴴ =
        (1 : Matrix (B → Fin 1 → F2) (B → Fin 1 → F2) ℂ) ⊗ₖ pf A e₀ j := by
      rw [conjTranspose_kronecker, conjTranspose_one, (pf_herm A e₀ j).eq]
    rw [conjTranspose_mul, hP, Matrix.mul_assoc (dS A r e₀ j q.1 p), h1, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ σ, h2]

theorem simOp_inr (j : Fin (n + 2)) (q : r.Mr × (B → F2)) (hc : q.2 = memDec (r.proj q.1))
    (o : (A.kind j).O) {σ : Matrix ((B → Fin 1 → F2) × (B → RS Eb))
      ((B → Fin 1 → F2) × (B → RS Eb)) ℂ}
    (h1 : ((1 : Matrix (B → Fin 1 → F2) (B → Fin 1 → F2) ℂ) ⊗ₖ pf A e₀ j) * σ = σ) :
    simOp A r e₀ j q (Sum.inr o) * σ * (simOp A r e₀ j q (Sum.inr o))ᴴ = 0 := by
  change ((A.kind j).gate q.2 o ⊗ₖ compl A r e₀ j q) * σ * _ = 0
  have hz : ((A.kind j).gate q.2 o ⊗ₖ compl A r e₀ j q) * σ = 0 := by
    rw [show (A.kind j).gate q.2 o ⊗ₖ compl A r e₀ j q = ((A.kind j).gate q.2 o ⊗ₖ
        (1 : Matrix (B → RS Eb) (B → RS Eb) ℂ)) *
        ((1 : Matrix (B → Fin 1 → F2) (B → Fin 1 → F2) ℂ) ⊗ₖ compl A r e₀ j q) by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul], Matrix.mul_assoc]
    have h0 : ((1 : Matrix (B → Fin 1 → F2) (B → Fin 1 → F2) ℂ) ⊗ₖ compl A r e₀ j q) * σ = 0 := by
      rw [compl, ite_eq_left hc]
      split_ifs
      · rw [kronecker_zero, Matrix.zero_mul]
      · rw [← h1, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.sub_mul,
          Matrix.one_mul, pf_idem, sub_self, kronecker_zero, Matrix.zero_mul]
    rw [h0, Matrix.mul_zero]
  rw [hz, Matrix.zero_mul]

theorem simLoc_nxt_inl (j : Fin (n + 2)) (q : r.Mr × (B → F2)) (hc : q.2 = memDec (r.proj q.1))
    (p : ((segK A r j).fam q.1).idx) :
    (simLoc A r e₀ j).nxt q (Sum.inl p) =
      ((segK A r j).nxt q.1 p, memDec (r.proj ((segK A r j).nxt q.1 p))) := by
  change ((segK A r j).nxt q.1 p, (A.kind j).upd q.2 _) = _
  rw [hc, ← memDec_segNxt]

theorem rstate_zero {n' : ℕ} {L M Out' R : Type} [Fintype L] [DecidableEq L] [Fintype R]
    [DecidableEq R] {C : CMCircuit n' L M Out'}
    {F : Finset (Fin (n' + 2))} (r' : C.Realization R F) :
    r'.state 0 = Pi.single r'.mr0 r'.initState := by
  rw [CMCircuit.Realization.state]
  exact CKFam.step_one _

/-- **The simulating realization follows the decoded state of the compiled circuit** (the
induction of Lemma 14.5): after the first `t` locations, its branch of a realization memory is
the decoded branch of the raw memory after the first `7 t` locations of the compiled circuit when
the memory of the circuit is the decoded raw memory, and zero otherwise. -/
theorem state_simReal : ∀ t, t ≤ n + 2 → ∀ (mr : r.Mr) (m : B → F2),
    (simReal A r e₀).toRealization.state t (mr, m) =
      if m = memDec (r.proj mr) then dec e₀ (r.state (7 * t) mr) else 0
  | 0, _, mr, m => by
    have h0 : memDec (r.proj r.mr0) = 0 := by
      rw [r.proj_mr0]
      exact memDec_zero
    have hL : (simReal A r e₀).toRealization.state 0 (mr, m) =
        if (mr, m) = (r.mr0, (0 : B → F2)) then A.circuit.inState ⊗ₖ sigma0 A r else 0 := by
      rw [rstate_zero]
      exact Pi.single_apply _ _ _
    rw [hL, Nat.mul_zero, rstate_zero]
    by_cases h1 : mr = r.mr0
    · subst h1
      by_cases h2 : m = 0
      · subst h2
        rw [ite_eq_left rfl, ite_eq_left h0.symm, Pi.single_eq_same, dec_initState]
      · rw [ite_eq_right (fun h => h2 (congrArg Prod.snd h)),
          ite_eq_right (fun h => h2 (h.trans h0))]
    · rw [ite_eq_right (fun h => h1 (congrArg Prod.fst h)), Pi.single_eq_of_ne h1, dec_zero,
        ite_self]
  | t + 1, ht, mr'', m'' => by
    have ht' : t < n + 2 := by omega
    have ih := state_simReal t (by omega)
    set j : Fin (n + 2) := ⟨t, ht'⟩ with hj
    have hfil : ∀ mr, ((1 : Matrix (B → Fin 1 → F2) (B → Fin 1 → F2) ℂ) ⊗ₖ pf A e₀ j) *
        dec e₀ (r.state (7 * t) mr) = dec e₀ (r.state (7 * t) mr) ∧
        dec e₀ (r.state (7 * t) mr) * ((1 : Matrix (B → Fin 1 → F2) (B → Fin 1 → F2) ℂ) ⊗ₖ
          pf A e₀ j) = dec e₀ (r.state (7 * t) mr) :=
      fresh_inv A r e₀ t (by omega) _ (fun j' hj' => A.disj j j' (fun h => by
        rw [← h] at hj'
        exact lt_irrefl _ hj'))
    have hloc : (simReal A r e₀).toRealization.locN t = simLoc A r e₀ j := by
      simp only [CMCircuit.Realization.locN, ht', dite_true]
      rfl
    rw [CMCircuit.Realization.state_succ, hloc, show 7 * (t + 1) = 7 * t + 7 by ring, dec_step]
    change ∑ q : r.Mr × (B → F2), ∑ x : ((simLoc A r e₀ j).fam q).idx, _ = _
    rw [Fintype.sum_prod_type]
    have hcons : ∀ mr : r.Mr, ∑ m : B → F2, ∑ x : ((simLoc A r e₀ j).fam (mr, m)).idx,
        (if (simLoc A r e₀ j).nxt (mr, m) x = (mr'', m'') then
          ((simLoc A r e₀ j).fam (mr, m)).op x *
          (simReal A r e₀).toRealization.state t (mr, m) *
            (((simLoc A r e₀ j).fam (mr, m)).op x)ᴴ else 0) =
        ∑ p : ((segK A r j).fam mr).idx, (if ((segK A r j).nxt mr p,
          memDec (r.proj ((segK A r j).nxt mr p))) = (mr'', m'') then dS A r e₀ j mr p *
            dec e₀ (r.state (7 * t) mr) * (dS A r e₀ j mr p)ᴴ else 0) := by
      intro mr
      rw [Finset.sum_eq_single (memDec (r.proj mr)) (fun m _ hm => Finset.sum_eq_zero
        fun x _ => by rw [ih, ite_eq_right hm, Matrix.mul_zero, Matrix.zero_mul, ite_self])
        (fun h => absurd (mem_univ _) h)]
      rw [ih, ite_eq_left rfl]
      change ∑ x : ((segK A r j).fam mr).idx ⊕ (A.kind j).O, _ = _
      rw [Fintype.sum_sum_type]
      refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => ?_)
        (Finset.sum_eq_zero fun o _ => ?_)).trans (add_zero _)
      swap
      · change (if _ then simOp A r e₀ j _ (Sum.inr o) * _ * (simOp A r e₀ j _ (Sum.inr o))ᴴ
          else 0) = 0
        rw [simOp_inr A r e₀ j _ rfl o (hfil mr).1, ite_self]
      have hn := simLoc_nxt_inl A r e₀ j (mr, memDec (r.proj mr)) rfl p
      by_cases h : ((segK A r j).nxt mr p, memDec (r.proj ((segK A r j).nxt mr p))) = (mr'', m'')
      · rw [ite_eq_left (hn.trans h), ite_eq_left h]
        exact simOp_inl A r e₀ j (mr, memDec (r.proj mr)) rfl p (hfil mr).1 (hfil mr).2
      · rw [ite_eq_right (fun h' => h (hn.symm.trans h')), ite_eq_right h]
    refine (Finset.sum_congr rfl fun mr _ => hcons mr).trans ?_
    by_cases hq : m'' = memDec (r.proj mr'')
    · rw [ite_eq_left hq]
      refine Finset.sum_congr rfl fun mr _ => Finset.sum_congr rfl fun p _ => ?_
      by_cases h : (CKFam.chain r.toRealization.locN (7 * t) 7).nxt mr p = mr''
      · have h2 : ((segK A r j).nxt mr p, memDec (r.proj ((segK A r j).nxt mr p))) =
            (mr'', m'') := Prod.ext h (by
          change memDec (r.proj ((CKFam.chain r.toRealization.locN (7 * t) 7).nxt mr p)) = m''
          rw [h, hq])
        rw [ite_eq_left h2, ite_eq_left h]
        rfl
      · rw [ite_eq_right (fun h' => h (congrArg Prod.fst h')), ite_eq_right h]
    · rw [ite_eq_right hq]
      refine Finset.sum_eq_zero fun mr _ => Finset.sum_eq_zero fun p _ => ?_
      rw [ite_eq_right]
      intro h
      apply hq
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      rw [← h2, h1]

/-- **The decoded logical readout is the physical readout followed by the Hamming decoding of
every block**, for any readout map of the logical values. -/
theorem readout_dec [DecidableEq Out] (ρ : Matrix (NReg B Eb) (NReg B Eb) ℂ)
    (rd : (B → Fin 1 → F2) → Out) (o : Out) :
    ∑ x with rd x = o, ∑ q, ((dec e₀ ρ) (x, q) (x, q)).re =
      ∑ y with rd (fun b _ => decodeBit (qE B y b)) = o, ∑ e, (ρ (y, e) (y, e)).re := by
  set Ge := (sCode.envExt (Fin 7 → Eb) e₀).gDec B
  set f : (B → Fin 7 → F2) → (B → Fin 7 → Eb) → ℂ :=
    fun y u => ρ ((qE B).symm y, (Equiv.curry B (Fin 7) Eb).symm u)
      ((qE B).symm y, (Equiv.curry B (Fin 7) Eb).symm u) with hf
  calc ∑ x with rd x = o, ∑ q, ((Ge * ρ.submatrix (tauE B Eb) (tauE B Eb) * Geᴴ) (x, q)
        (x, q)).re
      = ∑ x with rd x = o, ∑ y with dmap y = x, ∑ u, (f y u).re := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Complex.re_sum, sum_conj_gDec_envExt_apply]
        simp only [sum_gDec_conj_apply sFrame_zbar sFrame_xbar sFrame_dec sZero x,
          Complex.re_sum]
        rw [Finset.sum_comm, Finset.filter_congr (fun y _ => decodeBit_eq_iff x y)]
        rfl
    _ = ∑ y with rd (dmap y) = o, ∑ u, (f y u).re := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter fun y => rd (dmap y) = o)
          (t := univ.filter fun x => rd x = o) (g := dmap)
          (fun y hy => by simpa using hy)]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.filter_filter]
        refine Finset.sum_congr (Finset.filter_congr fun y _ => ?_) fun _ _ => rfl
        have hx' := (mem_filter.1 hx).2
        exact ⟨fun h => ⟨h ▸ hx', h⟩, fun h => h.2⟩
    _ = _ := by
        rw [Finset.sum_filter, Finset.sum_filter, ← (qE B).symm.sum_comp]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hr : (fun b (_ : Fin 1) => decodeBit (qE B ((qE B).symm y) b)) = dmap y := rfl
        rw [hr]
        split_ifs
        · exact ((Equiv.curry B (Fin 7) Eb).symm.sum_comp
            fun e => (ρ ((qE B).symm y, e) ((qE B).symm y, e)).re)
        · rfl

/-- **Lemma 14.5 with noiseless classical memory, into block-local noise**: the simulating
realization has the outcome distribution of the realization of the compiled circuit. -/
theorem out_simReal [DecidableEq Out] :
    (simReal A r e₀).toRealization.out = r.out := by
  funext o
  unfold CMCircuit.Realization.out
  change ∑ q : r.Mr × (B → F2), _ = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun mr _ => ?_
  rw [Finset.sum_eq_single (memDec (r.proj mr)) (fun m _ hm => Finset.sum_eq_zero fun x _ =>
    Finset.sum_eq_zero fun e _ => by
      rw [state_simReal A r e₀ (n + 2) le_rfl, ite_eq_right hm]
      simp) (fun h => absurd (mem_univ _) h)]
  simp only [state_simReal A r e₀ (n + 2) le_rfl, ite_true]
  change ∑ x with A.read (memDec (r.proj mr)) x = o, ∑ e,
    ((dec e₀ (r.state (7 * (n + 2)) mr)) (x, e) (x, e)).re = _
  rw [readout_dec, show 7 * (n + 2) = 7 * n + 12 + 2 by ring]
  rfl

end State

/-! ### One level of the tower, and the multi-level threshold -/

namespace ASpec

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type} [Fintype Out]
  [DecidableEq Out]

/-- **One level of the tower with noiseless classical memory** (`CMLevel` discharged): every
realization of the compiled circuit with arbitrary block-local CP faults (chosen adaptively from
the raw memory, with any classical side information and any environments) has the outcome
distribution of a realization of the circuit with block-local faults on the locations with at
least two faulty columns. -/
noncomputable def cmLevel [Nonempty B] (A : ASpec B n Out) :
    CMLevel A.compile.circuit A.compile.blk A.circuit (Layout.ofUses A.blk) 1 Empty (Fin 7) where
  e := gEmb n _
  sim {F'} r := by
    obtain ⟨f⟩ := nonempty_of_trace_eq_one r.real.toRealization.env_trace
    obtain ⟨b₀⟩ := ‹Nonempty B›
    let e₀ : Fin 7 → r.Eb := fun _ => f (b₀, 0)
    exact ⟨⟨RS r.Eb, simReal A r.real e₀⟩, out_simReal A r.real e₀⟩

end ASpec

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type} [Fintype Out]
  [DecidableEq Out]

/-- **The tower of compilations** of an adaptive depth-one circuit: the level `k + 1` is the
compilation of the level `k` into the Steane code; its controls read the composite of `k + 1`
Hamming decoders of the raw memory. -/
noncomputable def towerSpec (A : ASpec B n Out) : ∀ k, ASpec (towerB B k) (towerN n k) Out
  | 0 => A
  | k + 1 => (towerSpec A k).compile

omit [Fintype Out] [DecidableEq Out] in
theorem card_exRec_towerSpec_le (A : ASpec B n Out) (k : ℕ) (j : Fin (towerN n k + 2)) :
    #((Layout.ofUses (towerSpec A k).blk).W.exRec (Le := Empty) (Lg := fun _ => Fin 7) j
      fun _ => false) ≤ 7 :=
  ((Layout.ofUses (towerSpec A k).blk).card_exRec_le_of_card_blk (Le := Empty) (Lg := Fin 7)
    (m := Fintype.card (towerB B k)) (fun _ => card_le_univ _) j _).trans (by simp)

/-- **Theorem 10.4 with noiseless classical memory and nonlinear feed-forward, multi-level, under
arbitrary block-local CP faults** (Gottesman, Theorem 10.4 with Definition 10.1 item 5,
Definitions 10.2, 10.3, Theorem 14.7, eq. (14.50)): the tower of Steane compilations of an
adaptive depth-one circuit (measurements into the classical memory, idles and `CNOT`s chosen by
arbitrary functions of the memory, any input state, any classical post-processing of the final
memory and readout), where every faulty location of every level applies an arbitrary
trace-preserving CP map to its qubits and their environments, chosen adaptively from the
classical memory, tolerates every rate below `1 / 21`. -/
theorem toleratesRate_towerSpec [Nonempty B] (A : ASpec B n Out) (I : Type) [Fintype I] {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p < 1 / 21) :
    ToleratesRate I (fun k => (towerSpec A k).circuit.noisyLocalAny
      (Layout.ofUses (towerSpec A k).blk).blk) p :=
  toleratesRate_cmTower (Lb := fun _ => Fin 1 → F2) (Le := fun _ => Empty)
    (Lg := fun _ => Fin 7) (fun k => (towerSpec A k).circuit)
    (fun k => Layout.ofUses (towerSpec A k).blk) (fun k => (towerSpec A k).cmLevel)
    one_ne_zero (by norm_num) (card_exRec_towerSpec_le A) I hp0 (thresholdRate_seven ▸ hp)

/-- **The accuracy of the level `l` of the tower** (Gottesman, Theorem 14.7, eq. (14.57)): under
arbitrary block-local CP faults of rate `p ≤ 1 / 21` at the level `l`, the outcome distribution is
within `(n + 2) / 21 * (21 p) ^ (2 ^ l)` of the ideal outcome distribution of the circuit. -/
theorem statDist_le_towerSpec [Nonempty B] (A : ASpec B n Out) {I : Type} [Fintype I] {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ 1 / 21) (l : ℕ)
    (ν : AdvNoise ((towerSpec A l).circuit.noisyLocalAny (Layout.ofUses (towerSpec A l).blk).blk)
      I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out A.circuit.ideal ≤ (n + 2 : ℕ) * (1 / 21 * (p / (1 / 21)) ^ (2 ^
        l)) := by
  have h := statDist_le_cmTower (Lb := fun _ => Fin 1 → F2) (Le := fun _ => Empty)
    (Lg := fun _ => Fin 7) (fun k => (towerSpec A k).circuit)
    (fun k => Layout.ofUses (towerSpec A k).blk) (fun k => (towerSpec A k).cmLevel)
    one_ne_zero (by norm_num) (card_exRec_towerSpec_le A) hp0 (thresholdRate_seven ▸ hp) l ν hν
  rw [thresholdRate_seven] at h
  exact h

/-! ### A concrete instance: a measurement controlling a `CNOT` -/

/-- The gate of the instance: a `CNOT` from the block `1` to the block `2` if the memory slot of
the block `0` holds `1`, the idle of the two blocks otherwise. -/
noncomputable def feedGate (m : Fin 3 → F2) : DGate (Fin 3) :=
  if m 0 = 1 then DGate.cx 1 2 (by decide) else DGate.idle (pairBlocks 1 2)

theorem feedGate_blk (m : Fin 3 → F2) : (feedGate m).blk = pairBlocks 1 2 := by
  unfold feedGate
  split_ifs <;> rfl

/-- **A measurement controlling a `CNOT`**: from the input `|1⟩|1⟩|0⟩`, the block `0` is measured
into the memory; if the outcome is `1`, a `CNOT` from the block `1` to the block `2` (a
classically controlled `X` on the block `2`); the block `2` is read out. At the level `k` of the
tower the control is the outcome decoded from the raw records by `k` nested Hamming decoders. -/
noncomputable def feedSpec : ASpec (Fin 3) 1 F2 where
  kind j := if j = 0 then AKind.meas 0 else if j = 1 then AKind.ctl _ feedGate feedGate_blk
    else AKind.ctl ∅ (fun _ => DGate.idle ∅) (fun _ => rfl)
  disj j j' h := by
    fin_cases j <;> fin_cases j' <;> simp_all [AKind.blk, pairBlocks]
  input := Pi.single (fun b _ => if b = 2 then 0 else 1) 1
  input_norm := by
    simp [dotProduct, Pi.single_apply]
  read _ x := x 2 0

/-- **A concrete instance of the multi-level threshold with nonlinear feed-forward through a
noiseless classical memory under arbitrary block-local CP faults.** -/
theorem toleratesRate_feedTower (I : Type) [Fintype I] {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 1 / 21) :
    ToleratesRate I (fun k => (towerSpec feedSpec k).circuit.noisyLocalAny
      (Layout.ofUses (towerSpec feedSpec k).blk).blk) p :=
  toleratesRate_towerSpec feedSpec I hp0 hp

end AdaptiveCM

end HilbertMB
