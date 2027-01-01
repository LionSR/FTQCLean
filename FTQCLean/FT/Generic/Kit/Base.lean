/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Compiled.CompileBase
/-!
# A kit of gadgets over a gate alphabet, and the circuit it compiles

Gottesman's Definition 10.5 gives a fault-tolerant protocol as a set of gadgets (error
correction, gates, preparation, measurement) for a code, and Definition 10.6 replaces every
location of a circuit by its gadget followed by error correction. This file states this for an
abstract gate alphabet and builds the compiled circuit; `FTQCLean.FT.Generic.Kit.Level` shows that
the result is a level in the sense of `HilbertMB.SegLevel`.

## Main definitions

* `Kit.lift`: an operator on the systems `α` placed on the systems `β` along an embedding.
* `Kit.Alphabet`: location shapes with an arity, outcomes, parameters chosen by the classical
  controller, a projective instrument for every parameter, and the visible part of an outcome.
* `Kit.Prog`: `n + 2` locations of the alphabet on systems `V`, controlled by a memory.
  `Prog.cm`: its circuit with a noiseless classical memory. `Prog.runTo`: the memory before a
  location, for given visible outcomes.
* `Kit.ACircuit`: a circuit over the alphabet on blocks `B`; `ACircuit.cm`, `ACircuit.layout`.
* `Kit A' A`: a block code with a unitary \*-decoder on the systems `W` of a block, an EC gadget
  on one block, and a gadget over the alphabet `A` for every shape of the alphabet `A'` of the
  encoded systems, on the blocks of the shape, with a scratch memory `Sc` per block; the gadgets
  select their instruments independently of the scratch they start from.
* `Kit.CLoc`, `Kit.ckey`, `Kit.locE`: the locations of the compiled circuit (the gadget of every
  location, then the EC gadget of every link leaving it) in time order.
* `Kit.compile`: **the compiled circuit** `FT(C)` of a circuit over `A'`, a circuit over `A` on
  the systems `B × W` with the memory `M × (B → Sc)`.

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

/-- The configuration of the systems `α` read off a configuration of the systems `ι α`. -/
def liftRestr (ι : α ↪ β) (c : ∀ _ : {b // b ∈ univ.map ι}, X) : α → X :=
  fun a => c ⟨ι a, mem_map_of_mem ι (mem_univ a)⟩

omit [Fintype β] [DecidableEq β] [DecidableEq X] in
/-- Reading a configuration of the systems `ι α` as a configuration of `α` is bijective. -/
theorem liftRestr_bijective (ι : α ↪ β) : Function.Bijective (liftRestr (X := X) ι) := by
  refine ⟨fun c c' h => funext fun b => ?_, fun g => ?_⟩
  · obtain ⟨a, -, ha⟩ := mem_map.1 b.property
    have hb : b = ⟨ι a, mem_map_of_mem ι (mem_univ a)⟩ := Subtype.ext ha.symm
    rw [hb]
    exact congrFun h a
  · refine ⟨fun b => g (Classical.choose (mem_map.1 b.property)), funext fun a => ?_⟩
    have h := Classical.choose_spec (mem_map.1 (mem_map_of_mem ι (mem_univ a)))
    exact congrArg g (ι.injective h.2)

/-- **A placed operator is the operator `N ⊗ 1`** on the systems `ι α`, with `N` read on the
configurations of these systems. -/
theorem lift_eq_placeOn (ι : α ↪ β) (N : Matrix (α → X) (α → X) ℂ) :
    lift ι N = Matrix.placeOn (X := fun _ : β => X) (univ.map ι)
      (N.submatrix (liftRestr ι) (liftRestr ι)) := by
  ext σ τ
  rw [lift_apply, Matrix.placeOn_apply]
  refine if_congr ?_ rfl rfl
  simp only [mem_map, mem_univ, true_and, not_exists]

/-- Placement is multiplicative. -/
theorem lift_mul [DecidableEq α] [Fintype X] (ι : α ↪ β) (N N' : Matrix (α → X) (α → X) ℂ) :
    lift ι (N * N') = lift ι N * lift ι N' := by
  rw [lift_eq_placeOn, lift_eq_placeOn, lift_eq_placeOn, ← Matrix.placeOn_mul,
    Matrix.submatrix_mul _ _ _ _ _ (liftRestr_bijective ι)]

/-- Placement preserves the identity. -/
theorem lift_one (ι : α ↪ β) : lift ι (1 : Matrix (α → X) (α → X) ℂ) = 1 := by
  rw [lift_eq_placeOn, Matrix.submatrix_one _ (liftRestr_bijective ι).injective,
    Matrix.placeOn_one]

/-- Placement commutes with the adjoint. -/
theorem lift_conjTranspose (ι : α ↪ β) (N : Matrix (α → X) (α → X) ℂ) :
    (lift ι N)ᴴ = lift ι Nᴴ := by
  rw [lift_eq_placeOn, lift_eq_placeOn, Matrix.placeOn_conjTranspose,
    Matrix.conjTranspose_submatrix]

/-- Placement of the zero operator. -/
theorem lift_zero (ι : α ↪ β) : lift ι (0 : Matrix (α → X) (α → X) ℂ) = 0 := by
  ext σ τ
  simp [lift_apply]

/-- Placement is additive over finite sums. -/
theorem lift_sum (ι : α ↪ β) {I : Type} (s : Finset I) (N : I → Matrix (α → X) (α → X) ℂ) :
    lift ι (∑ o ∈ s, N o) = ∑ o ∈ s, lift ι (N o) := by
  ext σ τ
  simp only [lift_apply, Matrix.sum_apply]
  split_ifs <;> simp

/-- Placement along two embeddings in succession is placement along their composition. -/
theorem lift_trans [DecidableEq α] {γ : Type} [Fintype γ] (κ : γ ↪ α) (ι : α ↪ β)
    (N : Matrix (γ → X) (γ → X) ℂ) : lift (κ.trans ι) N = lift ι (lift κ N) := by
  ext σ τ
  simp only [lift_apply, Function.Embedding.trans_apply]
  by_cases h1 : ∀ b, (∀ a, ι a ≠ b) → σ b = τ b
  · by_cases h2 : ∀ a, (∀ c, κ c ≠ a) → (σ ∘ ι) a = (τ ∘ ι) a
    · rw [ite_eq_left, ite_eq_left h1, ite_eq_left h2]
      · rfl
      intro b hb
      by_cases hr : ∃ a, ι a = b
      · obtain ⟨a, rfl⟩ := hr
        exact h2 a fun c hc => hb c (congrArg ι hc)
      · push Not at hr
        exact h1 b hr
    · rw [ite_eq_right, ite_eq_left h1, ite_eq_right h2]
      intro h
      refine h2 fun a ha => h (ι a) fun c hc => ha c (ι.injective hc)
  · rw [ite_eq_right, ite_eq_right h1]
    intro h
    exact h1 fun b hb => h b fun c hc => hb (κ c) hc

/-- Placement is injective. -/
theorem lift_injective [Nonempty (β → X)] (ι : α ↪ β) :
    Function.Injective (lift (X := X) ι) := by
  intro N N' h
  obtain ⟨x₀⟩ := ‹Nonempty (β → X)›
  have hc : ∀ a : α → X, Function.extend ι a x₀ ∘ ι = a := fun a =>
    funext fun a' => ι.injective.extend_apply a x₀ a'
  have hoff : ∀ (a a' : α → X) (b : β), (∀ a'', ι a'' ≠ b) →
      Function.extend ι a x₀ b = Function.extend ι a' x₀ b := fun a a' b hb => by
    rw [Function.extend_apply' _ _ _ fun ⟨a'', h''⟩ => hb a'' h'',
      Function.extend_apply' _ _ _ fun ⟨a'', h''⟩ => hb a'' h'']
  ext a a'
  have h1 := congrFun (congrFun h (Function.extend ι a x₀)) (Function.extend ι a' x₀)
  rwa [lift_apply, lift_apply, ite_eq_left (hoff a a'), ite_eq_left (hoff a a'), hc, hc] at h1

/-- **A placed projective instrument is a projective instrument.** -/
theorem isProj_lift [DecidableEq α] [Fintype X] [Nonempty (β → X)] (ι : α ↪ β) {I : Type}
    [Fintype I]
    {G : I → Matrix (α → X) (α → X) ℂ} (hG : (KFam.mk I G).IsProj) :
    (KFam.mk I fun o => lift ι (G o)).IsProj := by
  refine ⟨?_, fun o h0 => hG.ne o (lift_injective ι (h0.trans (lift_zero ι).symm)),
    fun o o' h => ?_⟩
  · change ∑ o, (lift ι (G o))ᴴ * lift ι (G o) = 1
    simp only [lift_conjTranspose, ← lift_mul, ← lift_sum]
    rw [show ∑ o, (G o)ᴴ * G o = 1 from hG.tp, lift_one]
  · change (lift ι (G o))ᴴ * lift ι (G o) * ((lift ι (G o'))ᴴ * lift ι (G o')) = 0
    rw [lift_conjTranspose, lift_conjTranspose, ← lift_mul, ← lift_mul, ← lift_mul,
      show (G o)ᴴ * G o * ((G o')ᴴ * G o') = 0 from hG.orth o o' h, lift_zero]

/-- A placed operator acts on the systems it is placed on. -/
theorem isSupportedOn_lift (ι : α ↪ β) (N : Matrix (α → X) (α → X) ℂ) :
    Matrix.IsSupportedOn (X := fun _ : β => X) (lift ι N) (univ.map ι) := by
  rw [lift_eq_placeOn]
  exact Matrix.isSupportedOn_placeOn _ _

end LiftSkel

/-! ### Alphabets, programs and circuits -/

/-- **A gate alphabet on systems with basis `Lb`** (Gottesman, Definition 10.1): shapes of
location, each with an arity, outcomes, parameters among which the classical controller chooses
(the Pauli of a classically controlled Pauli), and for every parameter a projective instrument
on the systems of the location. Different parameters give different instruments. Of an outcome
only its visible part `vis` reaches the classical memory (the bit found by a preparation is not
visible), and `rep` chooses an outcome with a given visible part. Of a basis state of a system
only the part `rdL` can be read at the end of a circuit: the whole basis state (`Rd = Lb`,
`rdL = id`) when the final computational-basis readout of a block determines that of its logical
system, as for the codes of Calderbank, Shor and Steane, or nothing (`Rd = Unit`) for circuits
whose results are the outcomes of their measurement locations, kept in the classical memory. -/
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
  /-- What the final readout of a system can show. -/
  Rd : Type
  /-- The part of a basis state of a system shown by the final readout. -/
  rdL : Lb → Rd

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
program, an input state, an initial memory and a readout of the final memory and of the readable
part of the final computational-basis readout. -/
structure ACircuit (A : Alphabet Lb) (n : ℕ) (B M Out : Type) [Fintype B] [DecidableEq B] where
  /-- The locations. -/
  prog : Prog A B M n
  /-- The input state. -/
  input : (B → Lb) → ℂ
  input_norm : star input ⬝ᵥ input = 1
  /-- The initial memory. -/
  m0 : M
  /-- The readout. -/
  read : M → (B → A.Rd) → Out

namespace ACircuit

variable {A : Alphabet Lb} {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B]
  (C : ACircuit A n B M Out)

/-- The circuit with a noiseless classical memory. -/
noncomputable def cm : CMCircuit n (B → Lb) M Out :=
  C.prog.cm C.input C.input_norm C.m0 fun m σ => C.read m (A.rdL ∘ σ)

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
/-- **A kit of gadgets** (Gottesman, Definition 10.5) over the alphabet `A` for the locations of
the alphabet `A'`, for a code whose block encodes one system of `A'` in the physical systems `W` of
`A` (workspace included), with syndromes `Rb` and a classical scratch memory `Sc` per block. For a
block with one logical qubit both alphabets are the same; for a block with several logical qubits
the systems of `A'` are registers of qubits.

* `code`: the code of a block with a unitary \*-decoder; `rdW` reads the readable part of the
  logical basis state off the readable part of a computational-basis readout of the block, as the
  \*-decoder does (`rdW_dec`).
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
structure Kit {Lb' Lb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb] [DecidableEq Lb]
    (A' : Kit.Alphabet Lb') (A : Kit.Alphabet Lb) (W Sc Rb : Type)
    [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] where
  /-- The code of a block, in decoded coordinates. -/
  code : BlockCode (W → Lb) Lb' Rb
  /-- The readable part of the logical basis state, read off a readout of the block. -/
  rdW : (W → A.Rd) → A'.Rd
  /-- A readout of the block on which the \*-decoder has a nonzero amplitude for the logical basis
  state `l` is read as `l`. -/
  rdW_dec : ∀ l s σ, code.D (l, s) σ ≠ 0 → rdW (A.rdL ∘ σ) = A'.rdL l
  /-- The initial scratch of a block. -/
  s0 : Sc
  /-- The EC gadget has `ne + 2` locations. -/
  ne : ℕ
  /-- The EC gadget. -/
  ec : Prog A W Sc ne
  ec_self : ∀ (s s' : Sc) (o : ∀ i, A.Ov (ec.sh i)) (i : Fin (ne + 2)),
    ec.sel i (ec.runTo s o i) = ec.sel i (ec.runTo s' o i)
  /-- The gadget of a shape has `ng σ + 2` locations. -/
  ng : A'.Sh → ℕ
  /-- The shapes of the locations of a gadget. -/
  gsh : ∀ σ, Fin (ng σ + 2) → A.Sh
  /-- The systems of the locations of a gadget. -/
  gpos : ∀ σ i, Fin (A.ar (gsh σ i)) ↪ Fin (A'.ar σ) × W
  /-- The parameters of the locations of a gadget. -/
  gsel : ∀ σ i, A'.P σ → (Fin (A'.ar σ) → Sc) → A.P (gsh σ i)
  /-- The update of the scratch by the locations of a gadget. -/
  gupd : ∀ σ i, A'.P σ → (Fin (A'.ar σ) → Sc) → A.Ov (gsh σ i) → Fin (A'.ar σ) → Sc
  /-- The visible outcome of a location, read off the scratch after its gadget. -/
  fin : ∀ σ, (Fin (A'.ar σ) → Sc) → A'.Ov σ
  gad_self : ∀ σ (p : A'.P σ) (s s' : Fin (A'.ar σ) → Sc) (o : ∀ i, A.Ov (gsh σ i))
    (i : Fin (ng σ + 2)),
    gsel σ i p ((⟨gsh σ, gpos σ, fun i => gsel σ i p, fun i => gupd σ i p⟩ :
        Prog A (Fin (A'.ar σ) × W) (Fin (A'.ar σ) → Sc) (ng σ)).runTo s o i) =
      gsel σ i p ((⟨gsh σ, gpos σ, fun i => gsel σ i p, fun i => gupd σ i p⟩ :
        Prog A (Fin (A'.ar σ) × W) (Fin (A'.ar σ) → Sc) (ng σ)).runTo s' o i)
  fin_indep : ∀ σ (p p' : A'.P σ) (s s' : Fin (A'.ar σ) → Sc) (o : ∀ i, A.Ov (gsh σ i)),
    fin σ ((⟨gsh σ, gpos σ, fun i => gsel σ i p, fun i => gupd σ i p⟩ :
        Prog A (Fin (A'.ar σ) × W) (Fin (A'.ar σ) → Sc) (ng σ)).runTo s o (ng σ + 2)) =
      fin σ ((⟨gsh σ, gpos σ, fun i => gsel σ i p', fun i => gupd σ i p'⟩ :
        Prog A (Fin (A'.ar σ) × W) (Fin (A'.ar σ) → Sc) (ng σ)).runTo s' o (ng σ + 2))
  /-- A bound on the number of locations of a gadget. -/
  glen : ℕ
  ng_le : ∀ σ, ng σ + 2 ≤ glen
  /-- A bound on the arities. -/
  amax : ℕ
  ar_le : ∀ σ, A'.ar σ ≤ amax

namespace Kit

variable {Lb' Lb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb] [DecidableEq Lb]
  {A' : Alphabet Lb'} {A : Alphabet Lb} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] (K : Kit A' A W Sc Rb)

/-- **The gadget of the shape `σ` for the parameter `p`**, a program on the systems of the
blocks of the location with their scratch as memory. -/
def gadAt (σ : A'.Sh) (p : A'.P σ) : Prog A (Fin (A'.ar σ) × W) (Fin (A'.ar σ) → Sc) (K.ng σ) :=
  ⟨K.gsh σ, K.gpos σ, fun i => K.gsel σ i p, fun i => K.gupd σ i p⟩

/-- The circuit of the EC gadget alone. -/
noncomputable def ecC [Inhabited Lb] : CMCircuit K.ne (W → Lb) Sc Unit :=
  K.ec.cm0 K.s0

/-- The circuit of the gadget of the shape `σ` alone, for the parameter `p`. -/
noncomputable def gadC [Inhabited Lb] (σ : A'.Sh) (p : A'.P σ) :
    CMCircuit (K.ng σ) (Fin (A'.ar σ) × W → Lb) (Fin (A'.ar σ) → Sc) Unit :=
  (K.gadAt σ p).cm0 fun _ => K.s0

/-! ### The compiled circuit -/

section Compile

variable {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] (C : ACircuit A' n B M Out)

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

/-- The position of a block among the blocks of a location is its index. -/
theorem bidx_pos (j : Fin (n + 2)) (c : Fin (A'.ar (C.prog.sh j))) :
    bidx C j (C.prog.pos j c) = c.val := by
  simp only [bidx, (C.prog.pos j).injective.eq_iff, Finset.filter_eq', mem_univ, ite_true,
    sum_singleton]

/-- Different locations of the compiled circuit run at different times. -/
theorem ckey_injective : Function.Injective (K.ckey C) := by
  rintro (⟨j, i⟩ | ⟨⟨⟨j, b⟩, hk⟩, i⟩) (⟨j', i'⟩ | ⟨⟨⟨j', b'⟩, hk'⟩, i'⟩) h <;>
    simp only [ckey, toLex_inj, Prod.mk.injEq] at h
  · obtain ⟨hj, -, hi⟩ := h
    obtain rfl := Fin.ext hj
    obtain rfl := Fin.ext hi
    rfl
  · exact absurd h.2.1 (Nat.succ_ne_zero _).symm
  · exact absurd h.2.1 (Nat.succ_ne_zero _)
  · obtain ⟨hj, hb, hi⟩ := h
    obtain rfl := Fin.ext hj
    obtain rfl := Fin.ext hi
    obtain ⟨c, -, rfl⟩ : ∃ c ∈ univ, C.prog.pos j c = b := mem_map.1 hk.1
    obtain ⟨c', -, rfl⟩ : ∃ c ∈ univ, C.prog.pos j c = b' := mem_map.1 hk'.1
    rw [bidx_pos, bidx_pos, add_left_inj] at hb
    obtain rfl := Fin.ext hb
    rfl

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

/-- The enumeration of the locations of the compiled circuit follows their times. -/
theorem ckey_locE_lt (x y : Fin (K.nc C + 2)) :
    K.ckey C (K.locE C x) < K.ckey C (K.locE C y) ↔ x < y := by
  let _ : LinearOrder (K.CLoc C) := LinearOrder.lift' (K.ckey C) (K.ckey_injective C)
  exact (Fintype.orderIsoFinOfCardEq (K.CLoc C) (by
    have := K.two_le_card_cLoc C
    unfold nc
    omega)).lt_iff_lt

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
noncomputable def encIn (ψ : (B → Lb') → ℂ) : (B × W → Lb) → ℂ :=
  (Compile.gd K.code (Equiv.refl (B × W)))ᴴ *ᵥ
    fun x : (B → Lb') × (B → Rb) => ψ x.1 * if x.2 = fun _ => K.code.zero then 1 else 0

/-- The \*-decoder of the blocks of the compiled circuit is unitary. -/
theorem gd_mul_conjTranspose :
    Compile.gd K.code (Equiv.refl (B × W)) * (Compile.gd K.code (Equiv.refl (B × W)))ᴴ = 1 := by
  rw [Compile.gd, conjTranspose_submatrix, submatrix_mul_equiv, BlockCode.gDec_unitary,
    submatrix_id_id]

/-- The encoded input is normalized. -/
theorem encIn_norm {ψ : (B → Lb') → ℂ} (h : star ψ ⬝ᵥ ψ = 1) :
    star (K.encIn ψ) ⬝ᵥ K.encIn ψ = 1 := by
  rw [encIn, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec,
    gd_mul_conjTranspose, one_mulVec]
  refine Eq.trans ?_ h
  simp [dotProduct, Fintype.sum_prod_type]

/-- **The compiled circuit** `FT(C)` (Gottesman, Definition 10.6): the gadget of every location
followed by the EC gadgets of the links leaving it, on the encoded input, with the scratch of
every block; the readout applies that of `C` to the memory of `C` and the decoded readout of
the blocks. It is a circuit over the alphabet of the gadgets. -/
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

/-- A location of the compiled circuit belongs to the EC gadget of `k` exactly when it is a
location of this EC gadget. -/
theorem isEC_ce_iff (x : Fin (K.nc C + 2)) (k : Layout.ULink C.blk) :
    Compile.IsEC (K.ce C) x k ↔ ∃ a, K.locE C x = .inr (k, a) := by
  constructor
  · rintro ⟨a, h⟩
    change K.csite C (K.locE C x) = _ at h
    rcases hl : K.locE C x with ⟨j, i⟩ | ⟨k', i⟩ <;> rw [hl] at h
    · exact absurd h.symm (DagExRec.Site.ec_ne_gad _ _ _ _)
    · obtain ⟨rfl, rfl⟩ := DagExRec.Site.ec_injective2 h
      exact ⟨i, rfl⟩
  · rintro ⟨a, h⟩
    exact ⟨a, by change K.csite C (K.locE C x) = _; rw [h]; rfl⟩

/-- A location of the compiled circuit belongs to the gadget of `j` exactly when it is a
location of this gadget. -/
theorem isGad_ce_iff (x : Fin (K.nc C + 2)) (j : Fin (n + 2)) :
    Compile.IsGad (K.ce C) x j ↔ ∃ i, K.locE C x = .inl ⟨j, i⟩ := by
  constructor
  · rintro ⟨a, h⟩
    change K.csite C (K.locE C x) = _ at h
    rcases hl : K.locE C x with ⟨j', i⟩ | ⟨k, i⟩ <;> rw [hl] at h
    · obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 (Sum.inr_injective h)
      exact ⟨i, rfl⟩
    · exact absurd h (DagExRec.Site.ec_ne_gad _ _ _ _)
  · rintro ⟨i, h⟩
    exact ⟨_, by change K.csite C (K.locE C x) = _; rw [h]; rfl⟩

end Compile

end Kit

end HilbertMB
