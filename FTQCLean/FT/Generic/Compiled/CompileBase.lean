/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Compiled.DecGadget
import FTQCLean.FT.ExRec.Hilbert.Memory.FragileLevel
import FTQCLean.FT.ExRec.Hilbert.EnvCode

/-!
# A level compiled from gadgets: the interface

Gottesman's Theorem 14.7 is about any fault-tolerant protocol in the sense of Definition 10.5.
`FTQCLean.FT.Generic.Compiled.DecSim` asks one level of a protocol for its decoded rectangles and
for Theorem 14.1. This file states what a compilation of a circuit `C` into gadgets has to provide
for them to be derived: the compiled circuit `C'` on physical systems `B' ≃ B × W` (`W` the
systems of one block, workspace included), its locations laid out as gadgets of the locations
of `C` and EC gadgets of the links of `C`, the code as a block code with a unitary \*-decoder,
and the gadget properties of Definition 10.5 in decoded coordinates, inside every realization
of `C'`.

## Main definitions

* `CMCircuit.OPath`, `OPath.left`, `OPath.right`, `runMem`, `SameGates`, `MemIndep`: outcomes
  along a list of locations, the
  memory after them, the gates they select, and locations independent through the memory.
* `CMCircuit.ViewRealization.PIdx`, `pOut`, `pOp`, `pNxt`: the paths of a realization through a
  list of locations.
* `Compile.segOf`, `IsEC`, `IsGad`, `ecList`, `gadList`, `movedList`, `keptList`, `rectList`:
  the gadgets and the rectangles of a truncation (Definitions 14.2, 14.3) as lists of locations
  of the compiled circuit.
* `Compile.cur`, `regE`, `synE`, `wd`, `dconj`, `gd`: the \*-decoder of all the blocks with the
  environments in the syndrome registers (Section 14.4.2).
* `Compile.ChanIdeal`: a family of operators acting on filtered inputs as an ideal location, as a
  channel, with filtered outputs (GPP and GCP, PPP and PCP, MCP of Definitions 10.10–10.15).
* `Compile.blkOp`: an operator on the systems of every block.
* `Compile.ChanIdealL`: `Compile.ChanIdeal` on the inputs passing a filter of the decoded
  register as well.
* `SegLevel`: the layout, memory, frame, input and readout data of a compiled level.
* `SegLevel.IsFTF`, `SegLevel.IsFT`: the gadgets are fault tolerant for a code correcting `t`
  errors (Definitions 10.10–10.18), outside given fragile gadget locations.
* `SegLevel.frameOp`, `gdF`, `wdF`, `dconjF`, `dPath`, `regDecF`, `regDecP`: the frame operators
  and the \*-decoders in the frames of the level (Section 12.5.2).
* `SegLevel.inF`, `SegLevel.FreshOK`: the logical filter of the fresh blocks of a location, and
  the condition on the locations receiving fresh blocks.
* `SegLevel.inBlk`: the blocks of a location whose input is filtered, all but its fresh blocks
  with a raw input.
* `SegLevel.ECMeetsF`: the ECRP and the ECCP in the frames of the level.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.6, 10.7, 10.10–10.18, 14.2, 14.3, Sections 12.5.2, 14.4.2,
Theorem 14.1, Lemma 14.5, Theorem 14.7.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertStrip

namespace CMCircuit

variable {n : ℕ} {L M Out : Type} [Fintype L] [DecidableEq L] (C : CMCircuit n L M Out)

/-- The outcomes of the locations of a list. -/
def OPath : List (Fin (n + 2)) → Type
  | [] => Unit
  | x :: l => C.O x × OPath l

/-- The outcomes of the first part of a list. -/
def OPath.left : ∀ {l₁ l₂ : List (Fin (n + 2))}, C.OPath (l₁ ++ l₂) → C.OPath l₁
  | [], _, _ => ()
  | _ :: _, _, o => (o.1, OPath.left o.2)

/-- The outcomes of the second part of a list. -/
def OPath.right : ∀ {l₁ l₂ : List (Fin (n + 2))}, C.OPath (l₁ ++ l₂) → C.OPath l₂
  | [], _, o => o
  | _ :: _, _, o => OPath.right o.2

/-- The memory after the locations of a list with given outcomes. -/
def runMem : ∀ l : List (Fin (n + 2)), M → C.OPath l → M
  | [], m, _ => m
  | x :: l, m, o => runMem l (C.upd x m o.1) o.2

/-- Along the locations of a list with given outcomes, the two initial memories select the same
instruments. -/
def SameGates : ∀ l : List (Fin (n + 2)), M → M → C.OPath l → Prop
  | [], _, _, _ => True
  | x :: l, m₁, m₂, o =>
    C.gate x m₁ = C.gate x m₂ ∧ SameGates l (C.upd x m₁ o.1) (C.upd x m₂ o.1) o.2

/-- **Two locations independent through the memory**: neither changes the instrument the other
selects, and their memory updates commute. -/
def MemIndep (x y : Fin (n + 2)) : Prop :=
  ∀ m, (∀ o, C.gate y (C.upd x m o) = C.gate y m) ∧
    (∀ o, C.gate x (C.upd y m o) = C.gate x m) ∧
    ∀ ox oy, C.upd y (C.upd x m ox) oy = C.upd x (C.upd y m oy) ox

namespace ViewRealization

variable {C} {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (n + 2))}
  (r : C.ViewRealization R F)

/-- The Kraus indices of the paths through a list of locations. -/
def PIdx : List (Fin (n + 2)) → Type
  | [] => Unit
  | x :: l => r.I x × PIdx l

instance PIdx.instFintype : ∀ l, Fintype (r.PIdx l)
  | [] => inferInstanceAs (Fintype Unit)
  | x :: l =>
    letI := PIdx.instFintype l
    inferInstanceAs (Fintype (r.I x × r.PIdx l))

instance PIdx.instDecidableEq : ∀ l, DecidableEq (r.PIdx l)
  | [] => inferInstanceAs (DecidableEq Unit)
  | x :: l =>
    letI := PIdx.instDecidableEq l
    inferInstanceAs (DecidableEq (r.I x × r.PIdx l))

/-- The outcomes reported along a path, the memory being `m` before the first location. -/
def pOut : ∀ l : List (Fin (n + 2)), M → r.PIdx l → C.OPath l
  | [], _, _ => ()
  | x :: l, m, p =>
    (r.outc x (C.gate x m) p.1, pOut l (C.upd x m (r.outc x (C.gate x m) p.1)) p.2)

/-- **The Kraus operator of a path**, the memory being `m` before the first location. -/
def pOp : ∀ l : List (Fin (n + 2)), M → r.PIdx l → Matrix (L × R) (L × R) ℂ
  | [], _, _ => 1
  | x :: l, m, p =>
    pOp l (C.upd x m (r.outc x (C.gate x m) p.1)) p.2 * r.op x (C.gate x m) p.1

/-- **The memory after a path.** -/
def pNxt (l : List (Fin (n + 2))) (m : M) (p : r.PIdx l) : M :=
  C.runMem l m (r.pOut l m p)

end ViewRealization

end CMCircuit

end HilbertStrip

namespace HilbertMB

open HilbertStrip

namespace Compile

section Lists

variable {n n' : ℕ} {B Lk Le Lg : Type} [DecidableEq Lk] [Fintype Le] [DecidableEq Le]
  [DecidableEq Lg] (e : Fin (n' + 2) → Site n Lk Le Lg) (Λ : Layout n B Lk)

/-- The location of `C` in whose segment the location `x` of the compiled circuit runs: the
producer of its link for a location of an EC gadget. -/
def segOf (x : Fin (n' + 2)) : Fin (n + 2) :=
  match e x with
  | Sum.inl (k, _) => Λ.W.prod k
  | Sum.inr ⟨j, _⟩ => j

/-- The location `x` belongs to the EC gadget of the link `k`. -/
def IsEC (x : Fin (n' + 2)) (k : Lk) : Prop :=
  ∃ a, e x = DagExRec.Site.ec k a

/-- The location `x` belongs to the gadget of the location `j`. -/
def IsGad [Fintype Lg] (x : Fin (n' + 2)) (j : Fin (n + 2)) : Prop :=
  ∃ a, e x = DagExRec.Site.gad (Lg := fun _ => Lg) j a

instance (x : Fin (n' + 2)) (k : Lk) : Decidable (IsEC e x k) := by
  unfold IsEC
  infer_instance

instance [Fintype Lg] (x : Fin (n' + 2)) (j : Fin (n + 2)) : Decidable (IsGad e x j) := by
  unfold IsGad
  infer_instance

/-- The locations of the EC gadget of the link `k`, in time order. -/
def ecList (k : Lk) : List (Fin (n' + 2)) :=
  (List.finRange (n' + 2)).filter fun x => decide (IsEC e x k)

/-- The locations of the gadget of the location `j`, in time order. -/
def gadList [Fintype Lg] (j : Fin (n + 2)) : List (Fin (n' + 2)) :=
  (List.finRange (n' + 2)).filter fun x => decide (IsGad e x j)

variable [Fintype Lk]

/-- The locations of the EC gadgets of the links entering `j`, moved into the rectangle of `j`
when `j ∈ Bd` (Definition 14.3), in time order. -/
def movedList (Bd : Finset (Fin (n + 2))) (j : Fin (n + 2)) : List (Fin (n' + 2)) :=
  (List.finRange (n' + 2)).filter fun x =>
    decide (j ∈ Bd ∧ ∃ k, IsEC e x k ∧ Λ.W.cons k = j)

/-- The locations of the EC gadgets of the links leaving `j` whose consumer is not in `Bd`, in
time order. -/
def keptList (Bd : Finset (Fin (n + 2))) (j : Fin (n + 2)) : List (Fin (n' + 2)) :=
  (List.finRange (n' + 2)).filter fun x =>
    decide (∃ k, IsEC e x k ∧ Λ.W.prod k = j ∧ Λ.W.cons k ∉ Bd)

/-- **The rectangle of `j` for the truncation `Bd`** (Definitions 14.2, 14.3): the EC gadgets
moved in from the links entering `j`, the gadget of `j`, and the EC gadgets of the links leaving
`j` that are kept. -/
def rectList [Fintype Lg] (Bd : Finset (Fin (n + 2))) (j : Fin (n + 2)) :
    List (Fin (n' + 2)) :=
  movedList e Λ Bd j ++ gadList e j ++ keptList e Λ Bd j

/-- The number of faulty locations among those of a list. -/
def nFaults (F' : Finset (Fin (n' + 2))) (l : List (Fin (n' + 2))) : ℕ :=
  #(F'.filter fun x => x ∈ l)

end Lists

section Decoder

variable {B B' W Lb Lb' Rb : Type} [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
  [Fintype W] [DecidableEq W] [Fintype Lb] [DecidableEq Lb] [Fintype Lb'] [DecidableEq Lb']
  [Fintype Rb] [DecidableEq Rb]

/-- The configurations of the physical systems `B'`, block by block. -/
def cur (eb : B' ≃ B × W) (X : Type) : (B → W → X) ≃ (B' → X) :=
  (Equiv.curry B W X).symm.trans (Equiv.arrowCongr eb.symm (Equiv.refl X))

/-- The register of the compiled circuit and its environments, block by block. -/
def regE (eb : B' ≃ B × W) (X E : Type) :
    (B → (W → X) × (W → E)) ≃ (B' → X) × (B' → E) :=
  (BlockCode.pairEquiv B (W → X) (W → E)).trans (Equiv.prodCongr (cur eb X) (cur eb E))

/-- The syndrome registers of the blocks, each with the environments of its block, as the
syndrome registers and the environments of the physical systems. -/
def synE (eb : B' ≃ B × W) (R E : Type) : (B → R × (W → E)) ≃ (B → R) × (B' → E) :=
  (BlockCode.pairEquiv B R (W → E)).trans (Equiv.prodCongr (Equiv.refl _) (cur eb E))

variable (Q : BlockCode (W → Lb') Lb Rb) (eb : B' ≃ B × W)

/-- **The \*-decoder of the compiled circuit** (Section 14.4.2): the product over the blocks of
the \*-decoder of the code, the environments of a block carried in its syndrome register. -/
noncomputable def wd {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e₀ : W → Eb) :
    Matrix ((B → Lb) × (B → Rb × (W → Eb))) ((B' → Lb') × (B' → Eb)) ℂ :=
  ((Q.envExt (W → Eb) e₀).gDec B).submatrix id (regE eb Lb' Eb).symm

/-- An operator on the register of the compiled circuit and its environments, in decoded
coordinates. -/
noncomputable def dconj {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e₀ : W → Eb)
    (X : Matrix ((B' → Lb') × (B' → Eb)) ((B' → Lb') × (B' → Eb)) ℂ) :
    Matrix ((B → Lb) × (B → Rb × (W → Eb))) ((B → Lb) × (B → Rb × (W → Eb))) ℂ :=
  wd Q eb e₀ * X * (wd Q eb e₀)ᴴ

/-- The \*-decoder of the register of the compiled circuit, without environments. -/
def gd : Matrix ((B → Lb) × (B → Rb)) (B' → Lb') ℂ :=
  (Q.gDec B).submatrix id (cur eb Lb').symm

/-- **An operator on the systems of every block**: the operator `A b` on the systems `W` of the
block `b`, placed on the physical systems along `eb`. -/
def blkOp {Y : Type} (A : B → Matrix (W → Y) (W → Y) ℂ) : Matrix (B' → Y) (B' → Y) ℂ :=
  (piKron A).submatrix (cur eb Y).symm (cur eb Y).symm

omit [DecidableEq B] [DecidableEq B'] [DecidableEq W] in
/-- The identity on the systems of every block is the identity. -/
theorem blkOp_one {Y : Type} [DecidableEq Y] :
    blkOp eb (fun _ => (1 : Matrix (W → Y) (W → Y) ℂ)) = 1 := by
  rw [blkOp, piKron_one, submatrix_one_equiv]

end Decoder

section ChanIdeal

variable {n : ℕ} {B Lb M Out Lk S : Type} [Fintype B] [DecidableEq B] [Fintype Lb]
  [DecidableEq Lb] [Fintype S] [DecidableEq S]

/-- **A family of operators acting as an ideal location on filtered inputs** (Gottesman,
Definitions 10.10, 10.11, 10.13–10.15 in decoded coordinates, as a channel): the operators
`G i`, sorted into branches `gbr i` with decoded outcomes `lab`, send the inputs passing the
filter `Fi` to states passing the filter `Fo`, and there is an ideal location of the instrument
selected by the memory `d`, block-local, with the same property, whose Kraus operators are
sorted into the same branches or vanish on the inputs passing `Fi`, update the memory as the
decoded outcome of their branch does, and on every Hermitian input passing `Fi` agree with the
family branch by branch. For a gate or a measurement this holds when every `G i` is the Kraus
operator of the outcome of its branch times a syndrome operator on the filtered inputs; for a
preparation, whose Kraus operators are not determined by the branch, it holds in this form. -/
def ChanIdeal (C : CMCircuit n (B → Lb) M Out) (Λ : Layout n B Lk) (j : Fin (n + 2)) (d : M)
    (Fi Fo : Matrix (B → S) (B → S) ℂ) {I X : Type} [Fintype I] [DecidableEq X]
    (G : I → Matrix ((B → Lb) × (B → S)) ((B → Lb) × (B → S)) ℂ) (gbr : I → X)
    (lab : X → C.O j) : Prop :=
  (∀ i, ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fo) *
      (G i * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fi)) =
    G i * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fi)) ∧
  ∃ (Ik : Type) (_ : Fintype Ik) (_ : DecidableEq Ik)
    (K : Ik → Matrix ((B → Lb) × (B → S)) ((B → Lb) × (B → S)) ℂ)
    (outc : Ik → C.O j) (kbr : Ik → Option X),
    IdealCM (C.gateK j d) ⟨Ik, K⟩ outc ∧ (∀ k, IsBlockLocal (K k) (Λ.blk j)) ∧
    (∀ k, ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fo) *
        (K k * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fi)) =
      K k * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fi)) ∧
    (∀ k, kbr k = none → K k * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fi) = 0) ∧
    (∀ k x, kbr k = some x → ∀ d₂ : M, C.gate j d₂ = C.gate j d →
      C.upd j d₂ (outc k) = C.upd j d₂ (lab x)) ∧
    ∀ (x : X) (σ : Matrix ((B → Lb) × (B → S)) ((B → Lb) × (B → S)) ℂ),
      ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fi) * σ = σ → σ.IsHermitian →
      ∑ k with kbr k = some x, K k * σ * (K k)ᴴ = ∑ i with gbr i = x, G i * σ * (G i)ᴴ

/-- **A family of operators acting as an ideal location on inputs passing a filter of the decoded
register and a filter of the syndromes** (`Compile.ChanIdeal` with the inputs passing
`Li ⊗ Fi` in place of `1 ⊗ Fi`). A preparation gadget takes no input (Gottesman, Definitions
10.12–10.14 and lines 8537–8541 of the draft): a location whose blocks are fresh receives them
in the state in which the input of the circuit leaves them, and `Li` restricts its inputs to
that state. With `Li = 1` this is `Compile.ChanIdeal` (`Compile.chanIdealL_one_iff`). -/
def ChanIdealL (C : CMCircuit n (B → Lb) M Out) (Λ : Layout n B Lk) (j : Fin (n + 2)) (d : M)
    (Li : Matrix (B → Lb) (B → Lb) ℂ) (Fi Fo : Matrix (B → S) (B → S) ℂ) {I X : Type}
    [Fintype I] [DecidableEq X]
    (G : I → Matrix ((B → Lb) × (B → S)) ((B → Lb) × (B → S)) ℂ) (gbr : I → X)
    (lab : X → C.O j) : Prop :=
  (∀ i, ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fo) * (G i * (Li ⊗ₖ Fi)) = G i * (Li ⊗ₖ Fi)) ∧
  ∃ (Ik : Type) (_ : Fintype Ik) (_ : DecidableEq Ik)
    (K : Ik → Matrix ((B → Lb) × (B → S)) ((B → Lb) × (B → S)) ℂ)
    (outc : Ik → C.O j) (kbr : Ik → Option X),
    IdealCM (C.gateK j d) ⟨Ik, K⟩ outc ∧ (∀ k, IsBlockLocal (K k) (Λ.blk j)) ∧
    (∀ k, ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fo) * (K k * (Li ⊗ₖ Fi)) = K k * (Li ⊗ₖ Fi)) ∧
    (∀ k, kbr k = none → K k * (Li ⊗ₖ Fi) = 0) ∧
    (∀ k x, kbr k = some x → ∀ d₂ : M, C.gate j d₂ = C.gate j d →
      C.upd j d₂ (outc k) = C.upd j d₂ (lab x)) ∧
    ∀ (x : X) (σ : Matrix ((B → Lb) × (B → S)) ((B → Lb) × (B → S)) ℂ),
      (Li ⊗ₖ Fi) * σ = σ → σ.IsHermitian →
      ∑ k with kbr k = some x, K k * σ * (K k)ᴴ = ∑ i with gbr i = x, G i * σ * (G i)ᴴ

/-- With the logical filter `1`, `Compile.ChanIdealL` is `Compile.ChanIdeal`. -/
theorem chanIdealL_one_iff {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
    {j : Fin (n + 2)} {d : M} {Fi Fo : Matrix (B → S) (B → S) ℂ} {I X : Type} [Fintype I]
    [DecidableEq X] {G : I → Matrix ((B → Lb) × (B → S)) ((B → Lb) × (B → S)) ℂ}
    {gbr : I → X} {lab : X → C.O j} :
    ChanIdealL C Λ j d 1 Fi Fo G gbr lab ↔ ChanIdeal C Λ j d Fi Fo G gbr lab :=
  Iff.rfl

/-- **An ideal location on the inputs passing `1 ⊗ Fi` is one on the inputs passing `Li ⊗ Fi`**,
for a projection `Fi` and any `Li`. -/
theorem ChanIdeal.chanIdealL {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
    {j : Fin (n + 2)} {d : M} {Fi Fo : Matrix (B → S) (B → S) ℂ} {I X : Type} [Fintype I]
    [DecidableEq X] {G : I → Matrix ((B → Lb) × (B → S)) ((B → Lb) × (B → S)) ℂ}
    {gbr : I → X} {lab : X → C.O j} (h : ChanIdeal C Λ j d Fi Fo G gbr lab) (hFF : Fi * Fi = Fi)
    (Li : Matrix (B → Lb) (B → Lb) ℂ) : ChanIdealL C Λ j d Li Fi Fo G gbr lab := by
  have hsplit : Li ⊗ₖ Fi = ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fi) * (Li ⊗ₖ 1) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have habs : ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fi) * (Li ⊗ₖ Fi) = Li ⊗ₖ Fi := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hFF]
  obtain ⟨hout, Ik, i1, i2, K, outc, kbr, hid, hloc, hKo, hKz, hlab, hagr⟩ := h
  refine ⟨fun i => ?_, Ik, i1, i2, K, outc, kbr, hid, hloc, fun k => ?_, fun k hk => ?_, hlab,
    fun x σ hσ hH => hagr x σ ?_ hH⟩
  · rw [hsplit, ← Matrix.mul_assoc (G i), ← Matrix.mul_assoc, hout]
  · rw [hsplit, ← Matrix.mul_assoc (K k), ← Matrix.mul_assoc, hKo]
  · rw [hsplit, ← Matrix.mul_assoc, hKz k hk, Matrix.zero_mul]
  · rw [← hσ, ← Matrix.mul_assoc, habs]

end ChanIdeal

end Compile

open Compile

section Level

variable {Out : Type} [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {Lk : Type} [Fintype Lk] [DecidableEq Lk]
  {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']

/-- **A level compiled from gadgets** (Gottesman, Definitions 10.5, 10.6): the circuit `C'` on
the physical systems `B' ≃ B × W` is an `FT(C)` whose locations are laid out by `e` as the
gadgets of the locations of `C` and the EC gadgets of its links, segment by segment in time order.

* Layout: the segments are in time order (`seg_mono`); a location acts on the systems of the
  blocks `fb x`
  (`blk_sub`), the block of its link for an EC location and blocks of `j` for a location of the
  gadget of `j`; after the first location of the EC gadget of a link, the rest of the segment
  outside this EC gadget acts on other blocks (`ec_last`), and the EC gadgets of two links of one
  location do not interleave (`ec_sep`).
* Memory: `mdec` decodes the memory of `C'` to that of `C` and `dlab j` reads the outcome of the
  gadget of `j` in the outcomes of its locations. The EC locations of a link are independent
  through the memory of the later locations before the consumer of the link (`mem_comm`) and do
  not change the decoded memory; the gadget of `j` updates the decoded memory as `j` with its
  decoded outcome; the instruments selected along a rectangle depend on the initial memory only
  through the instrument it selects at `j` (`rect_gate`).
* Frames: the memory of `C'` records a frame of every block in `Fr` (`fr`), changed by a
  location only on its blocks and as a function of their frames, the selected instrument and
  the outcome. The register of a block in the frame `f` is read through the unitary `frU f`
  before the \*-decoder, and the gadget of `j` reads its decoded outcome with the frames of its
  blocks (`dlabF`). A Pauli frame (Section 12.5.2, lines 11117–11156) is of this kind. With
  the default `Fr = Unit` there is one frame, with `frU () = 1`, and `dlabF` is `dlab`.
* Code, input, readout: `code` is the code of a block with a unitary \*-decoder; the input of
  `C'` is the encoded input of `C` with syndromes `syn0` passing the `0`-filters of the blocks
  whose input is not marked raw (`frIn`, `frRaw`: none with the default `Fr = Unit`); the input of
  `C` passes the projection `inP b` on every block `b` (default `1`); the readout of `C'` is
  that of `C` on the decoded memory and on the decoded register (`read_dec`), and the frame
  operators commute with it (`read_frame`). -/
structure SegLevel (C : CMCircuit n (B → Lb) M Out) (Λ : Layout n B Lk)
    (C' : CMCircuit n' (B' → Lb') M' Out) (blk' : Fin (n' + 2) → Finset B')
    (W Le Lg Rb : Type) [Fintype W] [DecidableEq W] [Fintype Le] [DecidableEq Le] [Fintype Lg]
    [DecidableEq Lg] [Fintype Rb] [DecidableEq Rb] (Fr : Type := Unit) [Fintype Fr]
    [DecidableEq Fr] [Inhabited Fr] where
  /-- The physical systems of `C'` as the systems `W` of the blocks of `C`. -/
  eb : B' ≃ B × W
  /-- The location of `FT(C)` of each location of `C'`. -/
  e : Fin (n' + 2) ↪ Site n Lk Le Lg
  seg_mono : ∀ x y, x ≤ y → segOf e Λ x ≤ segOf e Λ y
  /-- The blocks of `C` on whose physical systems a location of `C'` acts. -/
  fb : Fin (n' + 2) → Finset B
  blk_sub : ∀ x, ∀ p ∈ blk' x, (eb p).1 ∈ fb x
  fb_ec : ∀ x k, IsEC e x k → fb x = {Λ.lblk k}
  fb_gad : ∀ x j, IsGad e x j → fb x ⊆ Λ.blk j
  ec_last : ∀ x y k, IsEC e x k → x < y → segOf e Λ y = Λ.W.prod k → ¬ IsEC e y k →
    Λ.lblk k ∉ fb y
  ec_sep : ∀ x y z k k', IsEC e x k → IsEC e y k' → IsEC e z k →
    Λ.W.prod k = Λ.W.prod k' →
    x < y → y < z → k = k'
  /-- The decoded memory. -/
  mdec : M' → M
  mdec_surj : Function.Surjective mdec
  mdec_m0 : mdec C'.m0 = C.m0
  /-- The decoded outcome of the gadget of `j`, read in the outcomes of its locations. -/
  dlab : ∀ j, C'.OPath (gadList e j) → C.O j
  mem_comm : ∀ x y k, IsEC e x k → x < y → segOf e Λ y < Λ.W.cons k → ¬ IsEC e y k →
    C'.MemIndep x y
  ec_mdec : ∀ x k, IsEC e x k → ∀ m o, mdec (C'.upd x m o) = mdec m
  /-- The frame of every block, recorded in the memory of `C'`. -/
  fr : M' → B → Fr := fun _ _ => default
  fr_m0 : fr C'.m0 = fun _ => default := by intros; rfl
  fr_local : ∀ x m o, ∀ b ∉ fb x, fr (C'.upd x m o) b = fr m b := by intros; rfl
  fr_upd : ∀ x m₁ m₂ o, (∀ b ∈ fb x, fr m₁ b = fr m₂ b) → C'.gate x m₁ = C'.gate x m₂ →
    ∀ b ∈ fb x, fr (C'.upd x m₁ o) b = fr (C'.upd x m₂ o) b := by intros; rfl
  /-- The unitary of a frame on the systems of a block. -/
  frU : Fr → Matrix (W → Lb') (W → Lb') ℂ := fun _ => 1
  frU_mem : ∀ f, frU f ∈ unitaryGroup (W → Lb') ℂ := by intro f; exact one_mem _
  frU_default : frU default = 1 := by intros; rfl
  /-- The frame value marking the input of each block. -/
  frIn : B → Fr := fun _ => default
  /-- **The frame values marking a raw input**: an input that is not encoded, whose syndromes
  are not asked to be trivial (the all-`|0⟩` input of a circuit whose blocks are prepared by their
  first gadget). The default frame marks an encoded input, so every block of a level with the
  trivial frame has an encoded input. -/
  frRaw : Fr → Bool := fun _ => false
  frRaw_default : frRaw default = false := by intros; rfl
  /-- The decoded outcome of the gadget of `j`, read in the outcomes of its locations and the
  frames of the blocks before it. -/
  dlabF : ∀ j, (B → Fr) → C'.OPath (gadList e j) → C.O j := fun j _ => dlab j
  dlabF_local : ∀ j f₁ f₂ o, (∀ b ∈ Λ.blk j, f₁ b = f₂ b) → dlabF j f₁ o = dlabF j f₂ o := by
    intros; rfl
  dlab_eq : ∀ j o, dlabF j (fun _ => default) o = dlab j o := by intros; rfl
  gad_upd : ∀ j m o, mdec (C'.runMem (gadList e j) m o) = C.upd j (mdec m) (dlabF j (fr m) o)
  rect_gate : ∀ Bd j m₁ m₂, C.gate j (mdec m₁) = C.gate j (mdec m₂) →
    ∀ o, C'.SameGates (rectList e Λ Bd j) m₁ m₂ o
  /-- The code of a block, in decoded coordinates. -/
  code : BlockCode (W → Lb') Lb Rb
  /-- The syndromes of the encoded input. -/
  syn0 : Matrix (B → Rb) (B → Rb) ℂ
  syn0_psd : syn0.PosSemidef
  syn0_trace : syn0.trace = 1
  syn0_filt : ∀ b, frRaw (frIn b) = false → BlockCode.place1 b (code.filt 0) * syn0 = syn0
  input_eq : C'.inState = (gd code eb)ᴴ * (C.inState ⊗ₖ syn0) * gd code eb
  /-- A projection of the decoded register of each block passed by the input of `C`. -/
  inP : B → Matrix Lb Lb ℂ := fun _ => 1
  inP_herm : ∀ b, (inP b).IsHermitian := by intro b; exact Matrix.isHermitian_one
  inP_idem : ∀ b, inP b * inP b = inP b := by intro b; exact Matrix.mul_one 1
  inP_in : ∀ b, BlockCode.place1 b (inP b) * C.inState = C.inState := by
    intro b; exact (congrArg (· * _) (HilbertMB.BlockCode.place1_one b)).trans (Matrix.one_mul _)
  /-- The readout of `C'` as a function of the decoded memory. -/
  rd : M → (B' → Lb') → Out
  read_eq : ∀ m σ, C'.read m σ = rd (mdec m) σ
  read_dec : ∀ d o,
    Matrix.diagonal (fun σ : B' → Lb' => if rd d σ = o then (1 : ℂ) else 0) =
      (gd code eb)ᴴ *
        (Matrix.diagonal (fun σ : B → Lb => if C.read d σ = o then (1 : ℂ) else 0) ⊗ₖ
          (1 : Matrix (B → Rb) (B → Rb) ℂ)) * gd code eb
  /-- The frame operators commute with the readout projections of `C'`: true when the readout
  does not read the register, or when the frame is trivial. -/
  read_frame : ∀ (f : B → Fr) (d : M) (o : Out), Commute (blkOp eb fun b => frU (f b))
      (Matrix.diagonal fun σ : B' → Lb' => if rd d σ = o then (1 : ℂ) else 0) := by
    intros; simp only [HilbertMB.Compile.blkOp_one]; exact Commute.one_left _
  gateLocal : C.GateLocal Λ.blk
  fed : Λ.FedOrFresh

namespace SegLevel

variable {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {C' : CMCircuit n' (B' → Lb') M' Out} {blk' : Fin (n' + 2) → Finset B'}
  {W Le Lg Rb : Type} [Fintype W] [DecidableEq W] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] [Fintype Rb] [DecidableEq Rb] (H : SegLevel C Λ C' blk' W Le Lg Rb)

/-- **The ECRP and the ECCP of the EC gadget of the link `k` inside the realization `r`**, for a
code correcting `t` errors (Gottesman, Definitions 10.17, 10.18, in the decoded coordinates of
all the blocks): every Kraus operator of the EC gadget with `s ≤ t` faults outputs states passing
the `s`-filter of its block, and on the inputs passing the `r₀`-filter of its block,
`r₀ + s ≤ t`, it is the logical identity times an operator on the syndrome registers. -/
def ECMeets {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (n' + 2))}
    (r : C'.ViewLocalRealization blk' Eb F') (e₀ : W → Eb) (t : ℕ) (k : Lk) : Prop :=
  ∀ (m : M') (p : r.toViewRealization.PIdx (ecList H.e k)),
    (nFaults F' (ecList H.e k) ≤ t →
      ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.place1 (Λ.lblk k)
          ((H.code.envExt (W → Eb) e₀).filt (nFaults F' (ecList H.e k)))) *
        dconj H.code H.eb e₀ (r.toViewRealization.pOp (ecList H.e k) m p) =
      dconj H.code H.eb e₀ (r.toViewRealization.pOp (ecList H.e k) m p)) ∧
    ∀ r₀, r₀ + nFaults F' (ecList H.e k) ≤ t →
      ∃ A : Matrix (B → Rb × (W → Eb)) (B → Rb × (W → Eb)) ℂ,
      dconj H.code H.eb e₀ (r.toViewRealization.pOp (ecList H.e k) m p) *
          ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.place1 (Λ.lblk k)
            ((H.code.envExt (W → Eb) e₀).filt r₀)) =
        (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ A

open scoped Classical in
/-- **The gadgets of the level are fault tolerant for a code correcting `t` errors, outside the
fragile gadget locations `frag`** (Gottesman, Definitions 10.10–10.18 in the decoded coordinates
of all the blocks, inside every realization of `C'` with block-local faults seeing the selected
gate, the number `s` of faults of a gadget being the number of its faulty locations).

* `ec` (ECRP and ECCP, Definitions 10.17, 10.18): `SegLevel.ECMeets` for the EC gadget of every
  link.
* `gad` (GPP and GCP, PPP and PCP, MCP): the Kraus operators of the gadget of `j` with `s`
  faults, none at a fragile location, on the inputs passing the filters `ρ b` of the blocks of
  `j` with `∑ b, ρ b + s ≤ t`, act as an ideal location of `j` with outputs passing the
  `(∑ b, ρ b + s)`-filters, branch by branch of the outcomes of the gadget
  (`Compile.ChanIdeal`). -/
structure IsFTF (t : ℕ) (frag : Fin (n + 2) → Finset Lg) : Prop where
  ec : ∀ {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (n' + 2))}
    (r : C'.ViewLocalRealization blk' Eb F') (e₀ : W → Eb) (k : Lk), H.ECMeets r e₀ t k
  gad : ∀ {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (n' + 2))}
    (r : C'.ViewLocalRealization blk' Eb F') (e₀ : W → Eb) (j : Fin (n + 2)) (m : M')
    (ρ : B → ℕ),
    (∀ a ∈ frag j, ∀ x ∈ F', H.e x ≠ DagExRec.Site.gad (Lg := fun _ => Lg) j a) →
    ∑ b ∈ Λ.blk j, ρ b + nFaults F' (gadList H.e j) ≤ t →
    ChanIdeal C Λ j (H.mdec m) ((H.code.envExt (W → Eb) e₀).gFilt (Λ.blk j) ρ)
      ((H.code.envExt (W → Eb) e₀).gFilt (Λ.blk j)
        fun _ => ∑ b ∈ Λ.blk j, ρ b + nFaults F' (gadList H.e j))
      (fun p => dconj H.code H.eb e₀ (r.toViewRealization.pOp (gadList H.e j) m p))
      (fun p => r.toViewRealization.pOut (gadList H.e j) m p) (H.dlab j)

/-- **The gadgets of the level are fault tolerant for a code correcting `t` errors** (Gottesman,
Definition 10.5 with Definitions 10.10–10.18). -/
def IsFT (t : ℕ) : Prop :=
  H.IsFTF t fun _ => ∅

/-- **The gadget of `j` updates the decoded memory as `j` with its decoded outcome**, for a level
with the trivial frame. -/
theorem gad_upd_unit (j : Fin (n + 2)) (m : M') (o : C'.OPath (gadList H.e j)) :
    H.mdec (C'.runMem (gadList H.e j) m o) = C.upd j (H.mdec m) (H.dlab j o) := by
  rw [H.gad_upd, Subsingleton.elim (H.fr m) fun _ => default, H.dlab_eq]

end SegLevel

/-! ### Frames -/

namespace SegLevel

variable {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {C' : CMCircuit n' (B' → Lb') M' Out} {blk' : Fin (n' + 2) → Finset B'}
  {W Le Lg Rb : Type} [Fintype W] [DecidableEq W] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] [Fintype Rb] [DecidableEq Rb] {Fr : Type} [Fintype Fr] [DecidableEq Fr]
  [Inhabited Fr] (H : SegLevel C Λ C' blk' W Le Lg Rb Fr)

/-- **The frame operator of the frames `f` of the blocks**: the unitary `frU (f b)` on the systems
of every block `b`. -/
noncomputable def frameOp (f : B → Fr) : Matrix (B' → Lb') (B' → Lb') ℂ :=
  blkOp H.eb fun b => H.frU (f b)

/-- The frame operator of the default frames is the identity. -/
theorem frameOp_default : H.frameOp (fun _ => default) = 1 := by
  simp only [frameOp, H.frU_default]
  exact blkOp_one H.eb

/-- **The \*-decoder of the register in the frames `f`** (Section 12.5.2): the frame operator,
then the \*-decoder of the blocks. -/
noncomputable def gdF (f : B → Fr) : Matrix ((B → Lb) × (B → Rb)) (B' → Lb') ℂ :=
  gd H.code H.eb * H.frameOp f

/-- The \*-decoder of the register and its environments in the frames `f`. -/
noncomputable def wdF {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e₀ : W → Eb) (f : B → Fr) :
    Matrix ((B → Lb) × (B → Rb × (W → Eb))) ((B' → Lb') × (B' → Eb)) ℂ :=
  wd H.code H.eb e₀ * (H.frameOp f ⊗ₖ (1 : Matrix (B' → Eb) (B' → Eb) ℂ))

/-- **An operator on the register and its environments in decoded coordinates**, the frames being
`f` before it and `f'` after it. -/
noncomputable def dconjF {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e₀ : W → Eb) (f' f : B → Fr)
    (X : Matrix ((B' → Lb') × (B' → Eb)) ((B' → Lb') × (B' → Eb)) ℂ) :
    Matrix ((B → Lb) × (B → Rb × (W → Eb))) ((B → Lb) × (B → Rb × (W → Eb))) ℂ :=
  H.wdF e₀ f' * X * (H.wdF e₀ f)ᴴ

/-- In the default frames, `dconjF` is `Compile.dconj`. -/
theorem dconjF_default {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e₀ : W → Eb)
    (X : Matrix ((B' → Lb') × (B' → Eb)) ((B' → Lb') × (B' → Eb)) ℂ) :
    H.dconjF e₀ (fun _ => default) (fun _ => default) X = dconj H.code H.eb e₀ X := by
  simp only [dconjF, wdF, frameOp_default, one_kronecker_one, Matrix.mul_one]
  rfl

/-- **The decoded operator of a path** `p` through the locations of `l` in the realization `r`,
the memory being `m` before it, in the frames of the memory before and after it. -/
noncomputable def dPath {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (n' + 2))}
    (r : C'.ViewRealization (B' → Eb) F') (e₀ : W → Eb) (l : List (Fin (n' + 2))) (m : M')
    (p : r.PIdx l) :
    Matrix ((B → Lb) × (B → Rb × (W → Eb))) ((B → Lb) × (B → Rb × (W → Eb))) ℂ :=
  H.dconjF e₀ (H.fr (r.pNxt l m p)) (H.fr m) (r.pOp l m p)

/-- **The decoded operator of an operator on the register**, the frames being `f` before it and
`f'` after it (Section 14.4.2 with the frames of Section 12.5.2). -/
noncomputable def regDecF (f' f : B → Fr) (T : Matrix (B' → Lb') (B' → Lb') ℂ) :
    Matrix ((B → Lb) × (B → Rb)) ((B → Lb) × (B → Rb)) ℂ :=
  H.gdF f' * T * (H.gdF f)ᴴ

/-- The decoded operator of an operator acting along the locations of `l` with the outcomes `o`,
the memory being `m` before them, in the frames of the memory before and after them. -/
noncomputable def regDecP (l : List (Fin (n' + 2))) (m : M') (o : C'.OPath l)
    (T : Matrix (B' → Lb') (B' → Lb') ℂ) : Matrix ((B → Lb) × (B → Rb)) ((B → Lb) × (B → Rb)) ℂ :=
  H.regDecF (H.fr (C'.runMem l m o)) (H.fr m) T

/-- **The logical filter of the fresh blocks of `j`**: `inP b` on every block `b` of `j` on which
no earlier location acts, the identity on the other blocks. -/
noncomputable def inF (j : Fin (n + 2)) : Matrix (B → Lb) (B → Lb) ℂ :=
  piKron fun b => if b ∈ Λ.blk j ∧ Λ.Fresh j b then H.inP b else 1

/-- **The blocks of `j` whose input is filtered**: all the blocks of `j` but the fresh ones with
a raw input, whose syndromes nothing controls. -/
def inBlk (j : Fin (n + 2)) : Finset B :=
  (Λ.blk j).filter fun b => Λ.Fresh j b → H.frRaw (H.frIn b) = false

/-- The blocks of `j` whose input is filtered are blocks of `j`. -/
theorem inBlk_subset (j : Fin (n + 2)) : H.inBlk j ⊆ Λ.blk j :=
  filter_subset _ _

/-- The fresh blocks of `j` whose input is filtered do not have a raw input. -/
theorem frRaw_of_mem_inBlk {j : Fin (n + 2)} {b : B} (hb : b ∈ H.inBlk j) (hf : Λ.Fresh j b) :
    H.frRaw (H.frIn b) = false :=
  (mem_filter.1 hb).2 hf

/-- **The locations receiving fresh blocks respect their logical filter**: at every location
`j` and memory `d`, either the filter `inF j` commutes with every `(g a)ᴴ * g a` of the selected
instrument `g` (a location without fresh block, a unitary location, a preparation of an
eigenstate of the filter), or `j` is a reset: every `g a * inF j` is a multiple of one operator
and the memory update ignores the outcome. -/
def FreshOK : Prop :=
  ∀ (j : Fin (n + 2)) (d : M),
    (∀ a, Commute (H.inF j) ((C.gate j d a)ᴴ * C.gate j d a)) ∨
    ((∃ P : Matrix (B → Lb) (B → Lb) ℂ, ∀ a, ∃ c : ℂ, C.gate j d a * H.inF j = c • P) ∧
      ∀ a a', C.upd j d a = C.upd j d a')

/-- **The ECRP and the ECCP of the EC gadget of the link `k` inside the realization `r`, in the
frames** (`SegLevel.ECMeets` with the frames of the memory before and after the path): every
Kraus operator of the EC gadget with `s ≤ t` faults outputs states passing the `s`-filter of its
block, and on the inputs passing the `r₀`-filter of its block, `r₀ + s ≤ t`, it is the logical
identity times an operator on the syndrome registers (Definitions 10.17, 10.18). -/
def ECMeetsF {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (n' + 2))}
    (r : C'.ViewLocalRealization blk' Eb F') (e₀ : W → Eb) (t : ℕ) (k : Lk) : Prop :=
  ∀ (m : M') (p : r.toViewRealization.PIdx (ecList H.e k)),
    (nFaults F' (ecList H.e k) ≤ t →
      ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.place1 (Λ.lblk k)
          ((H.code.envExt (W → Eb) e₀).filt (nFaults F' (ecList H.e k)))) *
        H.dPath r.toViewRealization e₀ (ecList H.e k) m p =
      H.dPath r.toViewRealization e₀ (ecList H.e k) m p) ∧
    ∀ r₀, r₀ + nFaults F' (ecList H.e k) ≤ t →
      ∃ A : Matrix (B → Rb × (W → Eb)) (B → Rb × (W → Eb)) ℂ,
      H.dPath r.toViewRealization e₀ (ecList H.e k) m p *
          ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.place1 (Λ.lblk k)
            ((H.code.envExt (W → Eb) e₀).filt r₀)) =
        (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ A

end SegLevel

/-! ### The trivial frame -/

namespace SegLevel

variable {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {C' : CMCircuit n' (B' → Lb') M' Out} {blk' : Fin (n' + 2) → Finset B'}
  {W Le Lg Rb : Type} [Fintype W] [DecidableEq W] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] [Fintype Rb] [DecidableEq Rb] (H : SegLevel C Λ C' blk' W Le Lg Rb)

/-- With the trivial frame, the decoded operator of a path is its conjugate by the
\*-decoder. -/
theorem dPath_unit {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (n' + 2))}
    (r : C'.ViewRealization (B' → Eb) F') (e₀ : W → Eb) (l : List (Fin (n' + 2))) (m : M')
    (p : r.PIdx l) : H.dPath r e₀ l m p = dconj H.code H.eb e₀ (r.pOp l m p) := by
  rw [dPath, Subsingleton.elim (H.fr (r.pNxt l m p)) fun _ => default,
    Subsingleton.elim (H.fr m) fun _ => default, dconjF_default]

/-- With the trivial frame, the decoded outcome of a gadget is `dlab`. -/
theorem dlabF_fr_unit (j : Fin (n + 2)) (m : M') : H.dlabF j (H.fr m) = H.dlab j := by
  funext o
  rw [Subsingleton.elim (H.fr m) fun _ => default, H.dlab_eq]

/-- With the trivial frame, no input is raw. -/
theorem frRaw_frIn_unit (b : B) : H.frRaw (H.frIn b) = false := by
  rw [Subsingleton.elim (H.frIn b) default, H.frRaw_default]

/-- With the trivial frame, the input of every block of `j` is filtered. -/
theorem inBlk_unit (j : Fin (n + 2)) : H.inBlk j = Λ.blk j :=
  filter_true_of_mem fun b _ _ => H.frRaw_frIn_unit b

/-- With the trivial frame, `SegLevel.ECMeets` is `SegLevel.ECMeetsF`. -/
theorem ecMeetsF_iff_unit {Eb : Type} [Fintype Eb] [DecidableEq Eb]
    {F' : Finset (Fin (n' + 2))} (r : C'.ViewLocalRealization blk' Eb F') (e₀ : W → Eb) (t : ℕ)
    (k : Lk) : H.ECMeetsF r e₀ t k ↔ H.ECMeets r e₀ t k := by
  simp only [ECMeetsF, ECMeets, dPath_unit]

end SegLevel

end Level

end HilbertMB
