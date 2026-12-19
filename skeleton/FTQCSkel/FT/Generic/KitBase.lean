/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Generic.CompileBase

/-!
# A kit of gadgets over a gate alphabet, and the circuit it compiles

Gottesman's Definition 10.5 gives a fault-tolerant protocol as a set of gadgets (error
correction, gates, preparation, measurement) for a code, and Definition 10.6 replaces every
location of a circuit by its gadget followed by error correction. This file states this for an
abstract gate alphabet and builds the compiled circuit; `FTQCSkel.FT.Generic.KitLevel` shows that
the result is a level in the sense of `HilbertMB.SegLevel`.

## Main definitions

* `Kit.lift`: an operator on the systems `α` placed on the systems `β` along an embedding.
* `Kit.Alphabet`: location shapes with an arity, outcomes, parameters chosen by the classical
  controller, a projective instrument for every parameter, and the visible part of an outcome.
* `Kit.Prog`: `n + 2` locations of the alphabet on systems `V`, controlled by a memory.
  `Prog.cm`: its circuit with a noiseless classical memory. `Prog.runTo`: the memory before a
  location, for given visible outcomes.
* `Kit.ACircuit`: a circuit over the alphabet on blocks `B`; `ACircuit.cm`, `ACircuit.layout`.
* `Kit`: a block code with a unitary \*-decoder on the systems `W` of a block, an EC gadget on
  one block, and a gadget for every shape on the blocks of the shape, with a scratch memory `Sc`
  per block; the gadgets select their instruments independently of the scratch they start from.
* `Kit.CLoc`, `Kit.ckey`, `Kit.locE`: the locations of the compiled circuit (the gadget of every
  location, then the EC gadget of every link leaving it) in time order.
* `Kit.compile`: **the compiled circuit** `FT(C)`, again a circuit over the alphabet, on the
  systems `B × W` with the memory `M × (B → Sc)`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1, 10.5, 10.6, Section 14.4.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip

namespace Kit

/-! ### Placing an operator along an embedding -/

section Lift

variable {α β X : Type} [Fintype α] [Fintype β] [DecidableEq β] [DecidableEq X]

/-- **An operator on the systems `α` placed on the systems `ι α` of `β`**, the identity on the
other systems. -/
def lift (ι : α ↪ β) (N : Matrix (α → X) (α → X) ℂ) : Matrix (β → X) (β → X) ℂ :=
  Matrix.of fun σ τ => if ∀ b, (∀ a, ι a ≠ b) → σ b = τ b then N (σ ∘ ι) (τ ∘ ι) else 0

theorem lift_apply (ι : α ↪ β) (N : Matrix (α → X) (α → X) ℂ) (σ τ : β → X) :
    lift ι N σ τ = if ∀ b, (∀ a, ι a ≠ b) → σ b = τ b then N (σ ∘ ι) (τ ∘ ι) else 0 :=
  rfl

end Lift

/-- A register with a normalized vector has a configuration. -/
theorem nonempty_of_norm {Y : Type} [Fintype Y] {ψ : Y → ℂ} (h : star ψ ⬝ᵥ ψ = 1) :
    Nonempty Y := by
  by_contra hY
  rw [not_nonempty_iff] at hY
  simp [dotProduct] at h

section LiftSkel

variable {α β X : Type} [Fintype α] [Fintype β] [DecidableEq β] [DecidableEq X]

-- SKEL unit=g14.tk_base size=S route=lift ι N = Matrix.placeOn (univ.map ι) of N reindexed by
--   σ ↦ σ ∘ ι (entrywise from Matrix.placeOn_apply); then placeOn_mul, placeOn_one,
--   placeOn_conjTranspose give tp and orth, and placeOn_injective gives ne
/-- **A placed projective instrument is a projective instrument.** -/
theorem isProj_lift [DecidableEq α] [Fintype X] [Nonempty (β → X)] (ι : α ↪ β) {I : Type}
    [Fintype I]
    {G : I → Matrix (α → X) (α → X) ℂ} (hG : (KFam.mk I G).IsProj) :
    (KFam.mk I fun o => lift ι (G o)).IsProj := by
  sorry

-- SKEL unit=g14.tk_base size=S route=from the two clauses of Matrix.IsSupportedOn and lift_apply
/-- A placed operator acts on the systems it is placed on. -/
theorem isSupportedOn_lift (ι : α ↪ β) (N : Matrix (α → X) (α → X) ℂ) :
    Matrix.IsSupportedOn (X := fun _ : β => X) (lift ι N) (univ.map ι) := by
  sorry

-- SKEL unit=g14.tk_base size=S route=evaluate at the extensions of two configurations of α by
--   a fixed configuration of β (Function.extend or a dite on the range of ι)
/-- Placement is injective. -/
theorem lift_injective [Nonempty (β → X)] (ι : α ↪ β) :
    Function.Injective (lift (X := X) ι) := by
  sorry

end LiftSkel

/-! ### Alphabets, programs and circuits -/

/-- **A gate alphabet on systems with basis `Lb`** (Gottesman, Definition 10.1): shapes of
location, each with an arity, outcomes, parameters among which the classical controller chooses
(the Pauli of a classically controlled Pauli), and for every parameter a projective instrument
on the systems of the location. Different parameters give different instruments. Of an outcome
only its visible part `vis` reaches the classical memory (the bit found by a preparation is not
visible), and `rep` chooses an outcome with a given visible part. -/
structure Alphabet (Lb : Type) [Fintype Lb] [DecidableEq Lb] where
  /-- The shapes of location. -/
  Sh : Type
  /-- The number of systems a location acts on. -/
  ar : Sh → ℕ
  /-- The outcomes. -/
  O : Sh → Type
  [instFintypeO : ∀ σ, Fintype (O σ)]
  [instDecEqO : ∀ σ, DecidableEq (O σ)]
  /-- The parameters chosen by the classical controller. -/
  P : Sh → Type
  /-- The Kraus operator of each outcome. -/
  gate : ∀ σ, P σ → O σ → Matrix (Fin (ar σ) → Lb) (Fin (ar σ) → Lb) ℂ
  gate_proj : ∀ σ p, (KFam.mk (O σ) (gate σ p)).IsProj
  gate_inj : ∀ σ, Function.Injective (gate σ)
  /-- The visible outcomes. -/
  Ov : Sh → Type
  /-- The visible part of an outcome. -/
  vis : ∀ σ, O σ → Ov σ
  /-- An outcome with a given visible part. -/
  rep : ∀ σ, Ov σ → O σ
  vis_rep : ∀ σ v, vis σ (rep σ v) = v

attribute [instance] Alphabet.instFintypeO Alphabet.instDecEqO

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb]

/-- **A program over the alphabet `A`** on the systems `V` with the classical memory `Mm`:
`n + 2` locations in time order, each a shape placed on distinct systems, its parameter chosen
from the memory, and the memory updated from the visible outcome. -/
structure Prog (A : Alphabet Lb) (V Mm : Type) (n : ℕ) where
  /-- The shape of each location. -/
  sh : Fin (n + 2) → A.Sh
  /-- The systems of each location. -/
  pos : ∀ i, Fin (A.ar (sh i)) ↪ V
  /-- The parameter chosen from the memory. -/
  sel : ∀ i, Mm → A.P (sh i)
  /-- The noiseless update of the memory. -/
  upd : ∀ i, Mm → A.Ov (sh i) → Mm

namespace Prog

variable {A : Alphabet Lb} {V Mm : Type} {n : ℕ} (P : Prog A V Mm n)

/-- The systems a location acts on. -/
def blk (i : Fin (n + 2)) : Finset V :=
  univ.map (P.pos i)

/-- **The memory before the location `k`**, started from `m`, for the visible outcomes `o`. -/
def runTo (m : Mm) (o : ∀ i, A.Ov (P.sh i)) (k : ℕ) : Mm :=
  ((List.finRange (n + 2)).take k).foldl (fun m i => P.upd i m (o i)) m

variable [Fintype V] [DecidableEq V]

/-- **The circuit with a noiseless classical memory of a program**, with a given input, initial
memory and readout. -/
noncomputable def cm {Out : Type} (ψ : (V → Lb) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) (m0 : Mm)
    (read : Mm → (V → Lb) → Out) : CMCircuit n (V → Lb) Mm Out where
  O i := A.O (P.sh i)
  gate i m o := lift (P.pos i) (A.gate (P.sh i) (P.sel i m) o)
  gate_proj i m :=
    haveI := nonempty_of_norm hψ
    isProj_lift (P.pos i) (A.gate_proj (P.sh i) (P.sel i m))
  upd i m o := P.upd i m (A.vis (P.sh i) o)
  input := ψ
  input_norm := hψ
  m0 := m0
  read := read

/-- **The circuit of a program alone**: a basis state as input, no readout. -/
noncomputable def cm0 [Inhabited Lb] (m0 : Mm) : CMCircuit n (V → Lb) Mm Unit :=
  P.cm (Pi.single (fun _ => default) 1) (by simp [dotProduct, Pi.single_apply]) m0 fun _ _ => ()

end Prog

/-- **A circuit over the alphabet `A`** on the blocks `B` with the classical memory `M`: a
program, an input state, an initial memory and a readout of the final memory and of the final
computational-basis readout. -/
structure ACircuit (A : Alphabet Lb) (n : ℕ) (B M Out : Type) [Fintype B] [DecidableEq B] where
  /-- The locations. -/
  prog : Prog A B M n
  /-- The input state. -/
  input : (B → Lb) → ℂ
  input_norm : star input ⬝ᵥ input = 1
  /-- The initial memory. -/
  m0 : M
  /-- The readout. -/
  read : M → (B → Lb) → Out

namespace ACircuit

variable {A : Alphabet Lb} {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B]
  (C : ACircuit A n B M Out)

/-- The circuit with a noiseless classical memory. -/
noncomputable def cm : CMCircuit n (B → Lb) M Out :=
  C.prog.cm C.input C.input_norm C.m0 C.read

/-- The blocks of each location. -/
def blk (j : Fin (n + 2)) : Finset B :=
  C.prog.blk j

/-- **The layout**: a link from each location to the next location acting on each of its
blocks. -/
def layout : Layout n B (Layout.ULink C.blk) :=
  Layout.ofUses C.blk

end ACircuit

end Kit

/-! ### Kits -/

open Kit in
/-- **A kit of gadgets** (Gottesman, Definition 10.5) over the alphabet `A`, for a code whose
block has the physical systems `W` (workspace included) and syndromes `Rb`, with a classical
scratch memory `Sc` per block.

* `code`: the code of a block with a unitary \*-decoder; `rdW` reads the logical basis state
  off a computational-basis readout of the block, as the \*-decoder does (`rdW_dec`).
* `ec`: the EC gadget, a program on the systems of one block with the scratch of the block as
  memory.
* For every shape `σ`: the gadget, `ng σ + 2` locations (`gsh`, `gpos`) on the systems of the
  blocks of the location, their parameters chosen from the parameter of the location and the
  scratch of its blocks (`gsel`), which they update (`gupd`); `fin` reads the visible outcome
  of the location off the scratch after the gadget.
* `ec_self`, `gad_self`: the parameters chosen along a gadget depend on the scratch it starts
  from only through the outcomes of its own locations; `fin_indep`: so does the visible outcome
  read by `fin`, which does not depend on the parameter of the location either.
* `glen`, `amax`: bounds on the number of locations of a gadget and on the arities. -/
structure Kit {Lb : Type} [Fintype Lb] [DecidableEq Lb] (A : Kit.Alphabet Lb) (W Sc Rb : Type)
    [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] where
  /-- The code of a block, in decoded coordinates. -/
  code : BlockCode (W → Lb) Lb Rb
  /-- The logical basis state read off a readout of the block. -/
  rdW : (W → Lb) → Lb
  rdW_dec : ∀ l, Matrix.diagonal (fun σ : W → Lb => if rdW σ = l then (1 : ℂ) else 0) =
    code.Dᴴ * (Matrix.diagonal (fun x : Lb => if x = l then (1 : ℂ) else 0) ⊗ₖ
      (1 : Matrix Rb Rb ℂ)) * code.D
  /-- The initial scratch of a block. -/
  s0 : Sc
  /-- The EC gadget has `ne + 2` locations. -/
  ne : ℕ
  /-- The EC gadget. -/
  ec : Prog A W Sc ne
  ec_self : ∀ (s s' : Sc) (o : ∀ i, A.Ov (ec.sh i)) (i : Fin (ne + 2)),
    ec.sel i (ec.runTo s o i) = ec.sel i (ec.runTo s' o i)
  /-- The gadget of a shape has `ng σ + 2` locations. -/
  ng : A.Sh → ℕ
  /-- The shapes of the locations of a gadget. -/
  gsh : ∀ σ, Fin (ng σ + 2) → A.Sh
  /-- The systems of the locations of a gadget. -/
  gpos : ∀ σ i, Fin (A.ar (gsh σ i)) ↪ Fin (A.ar σ) × W
  /-- The parameters of the locations of a gadget. -/
  gsel : ∀ σ i, A.P σ → (Fin (A.ar σ) → Sc) → A.P (gsh σ i)
  /-- The update of the scratch by the locations of a gadget. -/
  gupd : ∀ σ i, A.P σ → (Fin (A.ar σ) → Sc) → A.Ov (gsh σ i) → Fin (A.ar σ) → Sc
  /-- The visible outcome of a location, read off the scratch after its gadget. -/
  fin : ∀ σ, (Fin (A.ar σ) → Sc) → A.Ov σ
  gad_self : ∀ σ (p : A.P σ) (s s' : Fin (A.ar σ) → Sc) (o : ∀ i, A.Ov (gsh σ i))
    (i : Fin (ng σ + 2)),
    gsel σ i p ((⟨gsh σ, gpos σ, fun i => gsel σ i p, fun i => gupd σ i p⟩ :
        Prog A (Fin (A.ar σ) × W) (Fin (A.ar σ) → Sc) (ng σ)).runTo s o i) =
      gsel σ i p ((⟨gsh σ, gpos σ, fun i => gsel σ i p, fun i => gupd σ i p⟩ :
        Prog A (Fin (A.ar σ) × W) (Fin (A.ar σ) → Sc) (ng σ)).runTo s' o i)
  fin_indep : ∀ σ (p p' : A.P σ) (s s' : Fin (A.ar σ) → Sc) (o : ∀ i, A.Ov (gsh σ i)),
    fin σ ((⟨gsh σ, gpos σ, fun i => gsel σ i p, fun i => gupd σ i p⟩ :
        Prog A (Fin (A.ar σ) × W) (Fin (A.ar σ) → Sc) (ng σ)).runTo s o (ng σ + 2)) =
      fin σ ((⟨gsh σ, gpos σ, fun i => gsel σ i p', fun i => gupd σ i p'⟩ :
        Prog A (Fin (A.ar σ) × W) (Fin (A.ar σ) → Sc) (ng σ)).runTo s' o (ng σ + 2))
  /-- A bound on the number of locations of a gadget. -/
  glen : ℕ
  ng_le : ∀ σ, ng σ + 2 ≤ glen
  /-- A bound on the arities. -/
  amax : ℕ
  ar_le : ∀ σ, A.ar σ ≤ amax

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] (K : Kit A W Sc Rb)

/-- **The gadget of the shape `σ` for the parameter `p`**, a program on the systems of the
blocks of the location with their scratch as memory. -/
def gadAt (σ : A.Sh) (p : A.P σ) : Prog A (Fin (A.ar σ) × W) (Fin (A.ar σ) → Sc) (K.ng σ) :=
  ⟨K.gsh σ, K.gpos σ, fun i => K.gsel σ i p, fun i => K.gupd σ i p⟩

/-- The circuit of the EC gadget alone. -/
noncomputable def ecC [Inhabited Lb] : CMCircuit K.ne (W → Lb) Sc Unit :=
  K.ec.cm0 K.s0

/-- The circuit of the gadget of the shape `σ` alone, for the parameter `p`. -/
noncomputable def gadC [Inhabited Lb] (σ : A.Sh) (p : A.P σ) :
    CMCircuit (K.ng σ) (Fin (A.ar σ) × W → Lb) (Fin (A.ar σ) → Sc) Unit :=
  (K.gadAt σ p).cm0 fun _ => K.s0

/-! ### The compiled circuit -/

section Compile

variable {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] (C : ACircuit A n B M Out)

/-- **The locations of the compiled circuit**: the locations of the gadget of every location
of `C`, and the locations of the EC gadget of every link of `C`. -/
abbrev CLoc : Type :=
  (Σ j : Fin (n + 2), Fin (K.ng (C.prog.sh j) + 2)) ⊕ (Layout.ULink C.blk × Fin (K.ne + 2))

/-- The position of the block `b` among the blocks of the location `j`. -/
def bidx (j : Fin (n + 2)) (b : B) : ℕ :=
  ∑ c with C.prog.pos j c = b, c.val

/-- **The time of a location of the compiled circuit**, lexicographically: the location of `C`
in whose segment it runs; the gadget before the EC gadgets, these in the order of their blocks
in the location; the position in the gadget. -/
def ckey : K.CLoc C → ℕ ×ₗ ℕ ×ₗ ℕ
  | .inl ⟨j, i⟩ => toLex (j.val, toLex (0, i.val))
  | .inr (k, i) => toLex (k.val.1.val, toLex (bidx C k.val.1 k.val.2 + 1, i.val))

-- SKEL unit=g14.tk_base size=S route=cases on the two locations; for two EC locations the
--   links have the same producer j and blocks of j with the same bidx, and the blocks are
--   pos j of their indices (blk j = univ.map (pos j)), the filter of bidx being a singleton
/-- Different locations of the compiled circuit run at different times. -/
theorem ckey_injective : Function.Injective (K.ckey C) := by
  sorry

/-- The compiled circuit has at least two locations. -/
theorem two_le_card_cLoc : 2 ≤ Fintype.card (K.CLoc C) := by
  have h : Function.Injective fun i : Fin 2 =>
      (Sum.inl ⟨0, Fin.castLE (Nat.le_add_left 2 _) i⟩ : K.CLoc C) := fun i i' h => by
    simpa [Fin.ext_iff] using h
  simpa using Fintype.card_le_of_injective _ h

/-- The compiled circuit has the locations `0, …, nc + 1`. -/
def nc : ℕ :=
  Fintype.card (K.CLoc C) - 2

/-- **The locations of the compiled circuit in time order.** -/
noncomputable def locE : Fin (K.nc C + 2) ≃ K.CLoc C :=
  letI : LinearOrder (K.CLoc C) := LinearOrder.lift' (K.ckey C) (K.ckey_injective C)
  (Fintype.orderIsoFinOfCardEq (K.CLoc C) (by
    have := K.two_le_card_cLoc C
    unfold nc
    omega)).toEquiv

-- SKEL unit=g14.tk_base size=S route=locE is the order isomorphism of Fintype.orderIsoFinOfCardEq
--   for the order lifted along ckey: OrderIso.lt_iff_lt
/-- The enumeration of the locations of the compiled circuit follows their times. -/
theorem ckey_locE_lt (x y : Fin (K.nc C + 2)) :
    K.ckey C (K.locE C x) < K.ckey C (K.locE C y) ↔ x < y := by
  sorry

/-- The shape of a location of the compiled circuit. -/
def csh : K.CLoc C → A.Sh
  | .inl ⟨j, i⟩ => K.gsh (C.prog.sh j) i
  | .inr (_, i) => K.ec.sh i

/-- The systems of a location of the compiled circuit: those of the gadget location on the
blocks of its location of `C`, or those of the EC location on the block of its link. -/
def cpos : ∀ l : K.CLoc C, Fin (A.ar (K.csh C l)) ↪ B × W
  | .inl ⟨j, i⟩ =>
    (K.gpos (C.prog.sh j) i).trans ((C.prog.pos j).prodMap (Function.Embedding.refl W))
  | .inr (k, i) => (K.ec.pos i).trans ⟨fun w => (k.val.2, w), Prod.mk_right_injective _⟩

/-- The parameter of a location of the compiled circuit: a gadget location reads the parameter
of its location of `C` in the memory of `C` and the scratch of its blocks; an EC location reads
the scratch of its block. -/
def csel : ∀ l : K.CLoc C, M × (B → Sc) → A.P (K.csh C l)
  | .inl ⟨j, i⟩, m =>
    K.gsel (C.prog.sh j) i (C.prog.sel j m.1) fun c => m.2 (C.prog.pos j c)
  | .inr (k, i), m => K.ec.sel i (m.2 k.val.2)

/-- The update of the memory by a location of the compiled circuit: a gadget location updates
the scratch of its blocks, and the last location of a gadget updates the memory of `C` as its
location does with the visible outcome read by `fin`; an EC location updates the scratch of its
block. -/
noncomputable def cupd : ∀ l : K.CLoc C, M × (B → Sc) → A.Ov (K.csh C l) → M × (B → Sc)
  | .inl ⟨j, i⟩, m, v =>
    (if i = Fin.last _ then
        C.prog.upd j m.1 (K.fin (C.prog.sh j)
          (K.gupd (C.prog.sh j) i (C.prog.sel j m.1) (fun c => m.2 (C.prog.pos j c)) v))
      else m.1,
      Function.extend (C.prog.pos j)
        (K.gupd (C.prog.sh j) i (C.prog.sel j m.1) (fun c => m.2 (C.prog.pos j c)) v) m.2)
  | .inr (k, i), m, v => (m.1, Function.update m.2 k.val.2 (K.ec.upd i (m.2 k.val.2) v))

/-- **The program of the compiled circuit.** -/
noncomputable def cprog : Prog A (B × W) (M × (B → Sc)) (K.nc C) where
  sh x := K.csh C (K.locE C x)
  pos x := K.cpos C (K.locE C x)
  sel x := K.csel C (K.locE C x)
  upd x := K.cupd C (K.locE C x)

/-- **The encoded input**: the input of `C` in the code of every block, with trivial
syndromes. -/
noncomputable def encIn (ψ : (B → Lb) → ℂ) : (B × W → Lb) → ℂ :=
  (Compile.gd K.code (Equiv.refl (B × W)))ᴴ *ᵥ
    fun x : (B → Lb) × (B → Rb) => ψ x.1 * if x.2 = fun _ => K.code.zero then 1 else 0

-- SKEL unit=g14.tk_base size=S route=the vector is ψ ⊗ |zero⟩, of norm 1; the decoder of the
--   blocks is unitary (BlockCode.gDec_unitary, gd is gDec reindexed by Compile.cur)
/-- The encoded input is normalized. -/
theorem encIn_norm {ψ : (B → Lb) → ℂ} (h : star ψ ⬝ᵥ ψ = 1) :
    star (K.encIn ψ) ⬝ᵥ K.encIn ψ = 1 := by
  sorry

/-- **The compiled circuit** `FT(C)` (Gottesman, Definition 10.6): the gadget of every location
followed by the EC gadgets of the links leaving it, on the encoded input, with the scratch of
every block; the readout applies that of `C` to the memory of `C` and the decoded readout of
the blocks. It is again a circuit over the alphabet. -/
noncomputable def compile : ACircuit A (K.nc C) (B × W) (M × (B → Sc)) Out where
  prog := K.cprog C
  input := K.encIn C.input
  input_norm := K.encIn_norm C.input_norm
  m0 := (C.m0, fun _ => K.s0)
  read m σ := C.read m.1 fun b => K.rdW fun w => σ (b, w)

/-- The location of `FT(C)` of a location of the compiled circuit. -/
def csite : K.CLoc C → Site n (Layout.ULink C.blk) (Fin (K.ne + 2)) (Fin K.glen)
  | .inl ⟨j, i⟩ =>
    DagExRec.Site.gad (Lg := fun _ => Fin K.glen) j (Fin.castLE (K.ng_le (C.prog.sh j)) i)
  | .inr (k, i) => DagExRec.Site.ec k i

theorem csite_injective : Function.Injective (K.csite C) := by
  rintro (⟨j, i⟩ | ⟨k, i⟩) (⟨j', i'⟩ | ⟨k', i'⟩) h
  · obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 (Sum.inr_injective h)
    have h3 := congrArg Fin.val (eq_of_heq h2)
    simp only [Fin.val_castLE] at h3
    rw [Fin.ext h3]
  · exact absurd h.symm (DagExRec.Site.ec_ne_gad _ _ _ _)
  · exact absurd h (DagExRec.Site.ec_ne_gad _ _ _ _)
  · obtain ⟨rfl, rfl⟩ := DagExRec.Site.ec_injective2 h
    rfl

/-- **The locations of the compiled circuit as locations of `FT(C)`.** -/
noncomputable def ce :
    Fin (K.nc C + 2) ↪ Site n (Layout.ULink C.blk) (Fin (K.ne + 2)) (Fin K.glen) :=
  (K.locE C).toEmbedding.trans ⟨K.csite C, K.csite_injective C⟩

/-- The blocks of `C` on whose systems a location of the compiled circuit acts. -/
def cfb (l : K.CLoc C) : Finset B :=
  match l with
  | .inl ⟨j, i⟩ => (univ.map (K.gpos (C.prog.sh j) i)).image fun p => C.prog.pos j p.1
  | .inr (k, _) => {k.val.2}

end Compile

end Kit

end HilbertMB
