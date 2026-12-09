/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Compile

/-!
# Unencoding a block of the concatenation tower

In Gottesman's constant-overhead scheme an encoded ancilla is prepared by a computation in the
concatenated code, and then every physical qubit of the prepared block is decoded from its own
block of the concatenated code, level by level (Gottesman, `arXiv:1310.2984v3`, Section 6,
lines 449–502 and Figure `fig:FTprep`; Fawzi–Grospellier–Leverrier, `arXiv:1808.03821`,
Lemma 5). The decoding of the top level is done first, by the fault-tolerant simulation at
level `n` of a decoding gadget for one block of the code; its output is a level-`n` block, which
is decoded in the same way, down to one physical qubit (Aliferis–Gottesman–Preskill,
`quant-ph/0504218`, the decoding of a level-`n` block to the physical level). This file defines
that circuit in the types of the tower (`Frag`, `Circ`, `Gadgets.compile`).

## Main definitions

* `FTQCLean.Tower.Frag.glue`: a fragment followed by a second one whose input qubits are
  identified with some qubits of the first.
* `FTQCLean.Tower.Frag.par`: copies of one fragment on disjoint qubits, one per index.
* `FTQCLean.Tower.Gadgets.blockMap`: the qubits of the level-`n` block of a qubit of `C` in
  `G.compile^[n] C`; the first coordinate of `Fin n → B` is the position in the top-level code
  block.
* `FTQCLean.Tower.Gadgets.Unenc`: a decoding gadget for one block (a fragment on the block and
  ancillas, with one output qubit), the extension of `Gadgets` needed for unencoding.
* `FTQCLean.Tower.Gadgets.Unenc.unencoder`: the level-`n` unencoder of one level-`n` block, by
  recursion from the top level: the level-`n` simulation `G.compile^[n] U.circ` of the decoding
  gadget, followed by the level-`n` unencoder of its output block.
* `FTQCLean.Tower.Gadgets.Unenc.prepUnenc`: the level-`n` compilation of a logical circuit
  `C₀`, followed by the level-`n` unencoder of the block of every designated output qubit.
* `FTQCLean.Tower.Gadgets.Unenc.prepUnencOut`: the physical output qubit of each designated
  logical qubit in `prepUnenc`.

## Main statements

* `FTQCLean.Tower.Gadgets.blockMap_injective`: distinct qubits of distinct blocks are distinct.
-/

open Finset

namespace FTQCLean.Tower

/-! ### Sequential and parallel composition of fragments -/

namespace Frag

section Glue

variable {Q₁ Q₂ I : Type}

open Classical in
/-- The qubits of the second fragment of a glued pair: an input qubit `ι₂ i` is the qubit
`ι₁ i` of the first fragment, every other qubit is a new one. -/
noncomputable def glueFun (ι₁ : I ↪ Q₁) (ι₂ : I ↪ Q₂) (q : Q₂) : Q₁ ⊕ Q₂ :=
  if h : ∃ i, ι₂ i = q then .inl (ι₁ h.choose) else .inr q

theorem glueFun_inp (ι₁ : I ↪ Q₁) (ι₂ : I ↪ Q₂) (i : I) :
    glueFun ι₁ ι₂ (ι₂ i) = .inl (ι₁ i) := by
  unfold glueFun
  split_ifs with h
  · rw [ι₂.injective h.choose_spec]
  · exact absurd ⟨i, rfl⟩ h

theorem glueFun_of_notMem (ι₁ : I ↪ Q₁) (ι₂ : I ↪ Q₂) {q : Q₂} (hq : ∀ i, ι₂ i ≠ q) :
    glueFun ι₁ ι₂ q = .inr q := by
  unfold glueFun
  split_ifs with h
  · exact absurd h.choose_spec (hq _)
  · rfl

theorem glueFun_injective (ι₁ : I ↪ Q₁) (ι₂ : I ↪ Q₂) : Function.Injective (glueFun ι₁ ι₂) := by
  intro a b hab
  by_cases ha : ∃ i, ι₂ i = a
  · obtain ⟨i, rfl⟩ := ha
    by_cases hb : ∃ j, ι₂ j = b
    · obtain ⟨j, rfl⟩ := hb
      rw [glueFun_inp, glueFun_inp, Sum.inl.injEq] at hab
      rw [ι₁.injective hab]
    · rw [glueFun_inp, glueFun_of_notMem ι₁ ι₂ fun j hj => hb ⟨j, hj⟩] at hab
      exact absurd hab Sum.inl_ne_inr
  · by_cases hb : ∃ j, ι₂ j = b
    · obtain ⟨j, rfl⟩ := hb
      rw [glueFun_inp, glueFun_of_notMem ι₁ ι₂ fun j hj => ha ⟨j, hj⟩] at hab
      exact absurd hab Sum.inr_ne_inl
    · rwa [glueFun_of_notMem ι₁ ι₂ fun j hj => ha ⟨j, hj⟩,
        glueFun_of_notMem ι₁ ι₂ fun j hj => hb ⟨j, hj⟩, Sum.inr.injEq] at hab

/-- `glueFun` as an embedding. -/
noncomputable def glueMap (ι₁ : I ↪ Q₁) (ι₂ : I ↪ Q₂) : Q₂ ↪ Q₁ ⊕ Q₂ :=
  ⟨glueFun ι₁ ι₂, glueFun_injective ι₁ ι₂⟩

/-- **A fragment followed by a second one** whose input qubits `ι₂ i` are the qubits `ι₁ i` of
the first: the locations of the first and then those of the second, on the qubits of both (the
qubits `.inr (ι₂ i)` are never touched). -/
noncomputable def glue (P₁ : Frag Q₁) (P₂ : Frag Q₂) (ι₁ : I ↪ Q₁) (ι₂ : I ↪ Q₂) :
    Frag (Q₁ ⊕ Q₂) where
  Loc := P₁.Loc ⊕ P₂.Loc
  op
    | .inl l => (P₁.op l).map Function.Embedding.inl
    | .inr l => (P₂.op l).map (glueMap ι₁ ι₂)
  order := P₁.order.map Sum.inl ++ P₂.order.map Sum.inr
  nodup := by
    refine List.nodup_append.2 ⟨P₁.nodup.map Sum.inl_injective,
      P₂.nodup.map Sum.inr_injective, ?_⟩
    intro a ha b hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb
    exact Sum.inl_ne_inr
  mem_order
    | .inl l => List.mem_append_left _ (List.mem_map_of_mem (P₁.mem_order l))
    | .inr l => List.mem_append_right _ (List.mem_map_of_mem (P₂.mem_order l))

end Glue

/-- **Copies of one fragment on disjoint qubits**, one for every index of the finite type `ι`,
in the order of `univ.toList` and then of the fragment. -/
noncomputable def par {Q : Type} (ι : Type) [Fintype ι] [DecidableEq ι] (P : Frag Q) :
    Frag (ι × Q) where
  Loc := ι × P.Loc
  op x := (P.op x.2).map ⟨Prod.mk x.1, Prod.mk_right_injective x.1⟩
  order := (univ : Finset ι).toList ×ˢ P.order
  nodup := (nodup_toList _).product P.nodup
  mem_order _ := List.mem_product.2 ⟨mem_toList.2 (mem_univ _), P.mem_order _⟩

/-- The fragment with no location. -/
def empty (Q : Type) : Frag Q where
  Loc := Empty
  op := Empty.elim
  order := []
  nodup := List.nodup_nil
  mem_order := fun l => l.elim

end Frag

namespace Gadgets

variable (G : Gadgets) {Out : Type}

/-! ### Blocks of the tower -/

/-- **The level-`n` block of a qubit** of `C` in `G.compile^[n] C`: the qubit `(q, b)` of the
block of `q`, where `b 0` is the position in the top-level code block (that of the first
encoding) and `Fin.tail b` the position in the level-`n - 1` block of that qubit. -/
noncomputable def blockMap : (n : ℕ) → (C : Circ Out) → C.Q × (Fin n → G.B) → (G.compile^[n] C).Q
  | 0, _ => Prod.fst
  | n + 1, C => fun x => blockMap n (G.compile C) (.inl (x.1, x.2 0), Fin.tail x.2)

/-- Distinct positions of the blocks of the tower are distinct qubits. -/
theorem blockMap_injective : ∀ (n : ℕ) (C : Circ Out), Function.Injective (G.blockMap n C)
  | 0, _ => fun _ _ h => Prod.ext h (Subsingleton.elim _ _)
  | n + 1, C => fun x y h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (blockMap_injective n (G.compile C) h)
    obtain ⟨h3, h4⟩ := Prod.mk.inj (Sum.inl.inj h1)
    refine Prod.ext h3 ?_
    rw [← Fin.cons_self_tail x.2, ← Fin.cons_self_tail y.2, h4, h2]

/-- `Gadgets.blockMap` as an embedding. -/
noncomputable def iterBlockEmb (n : ℕ) (C : Circ Out) : C.Q × (Fin n → G.B) ↪ (G.compile^[n] C).Q :=
  ⟨G.blockMap n C, G.blockMap_injective n C⟩

/-- The level-`n` block of one qubit `q` of `C`. -/
noncomputable def blockOf (n : ℕ) (C : Circ Out) (q : C.Q) : (Fin n → G.B) ↪ (G.compile^[n] C).Q :=
  ⟨fun b => G.blockMap n C (q, b),
    fun _ _ h => (Prod.mk.inj (G.blockMap_injective n C h)).2⟩

/-- The level-`n + 1` block of a qubit `q` of the top-level code block, read as `B` blocks of
level `n` of the qubits `.inl b` of `C`: the qubit at `b` is the qubit `Fin.tail b` of the
level-`n` block of `.inl (b 0)`. -/
noncomputable def blockIn (n : ℕ) (C : Circ Out) (e : G.B ↪ C.Q) :
    (Fin (n + 1) → G.B) ↪ (G.compile^[n] C).Q :=
  ⟨fun b => G.blockMap n C (e (b 0), Fin.tail b), fun x y h => by
    have h' := Prod.mk.inj (G.blockMap_injective n C h)
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, e.injective h'.1, h'.2]⟩

/-! ### The decoding gadget and the unencoder -/

/-- **A decoding gadget for one block** of the code of `G`: a fragment on the block `B` and
ancillas `UAnc` that maps the encoded state of the block to one output qubit (Gottesman
`1310.2984v3`, Section 6, lines 449–502; AGP `quant-ph/0504218`, decoding to the physical level).
It is the extension of a gadget family needed for unencoding; its correctness is not a field. -/
structure Unenc where
  /-- The ancillas of the decoding gadget. -/
  UAnc : Type
  [fintypeUAnc : Fintype UAnc]
  [decEqUAnc : DecidableEq UAnc]
  /-- The decoding gadget, on one block and its ancillas. -/
  frag : Frag (G.B ⊕ UAnc)
  /-- The output qubit. -/
  out : G.B ⊕ UAnc

/-- A fragment on its own qubits with an input register `I` and one output qubit: the shape of
the unencoder of one block. -/
structure Unencoder (I : Type) where
  /-- The qubits. -/
  Q : Type
  [fintypeQ : Fintype Q]
  [decEqQ : DecidableEq Q]
  /-- The locations and their operations. -/
  frag : Frag Q
  /-- The input register. -/
  inp : I ↪ Q
  /-- The output qubit. -/
  out : Q

attribute [instance] Unenc.fintypeUAnc Unenc.decEqUAnc Unencoder.fintypeQ Unencoder.decEqQ

namespace Unenc

variable {G} (U : G.Unenc)

/-- The decoding gadget as a circuit with no classical output, so that the tower compiles it. -/
def circ : Circ Unit where
  Q := G.B ⊕ U.UAnc
  frag := U.frag
  post _ := ()

/-- **The level-`n` unencoder of one level-`n` block** (Gottesman `1310.2984v3`, Section 6,
lines 449–502; AGP `quant-ph/0504218`, decoding to the physical level). At level `0` it does
nothing: the block is one qubit. At level `n + 1` the top level is decoded first, by the level-`n`
simulation `G.compile^[n] U.circ` of the decoding gadget, whose input is the level-`n + 1` block
(`Gadgets.blockIn`) and whose output is the level-`n` block of the output qubit
(`Gadgets.blockOf`); that block is then unencoded by the level-`n` unencoder. -/
noncomputable def unencoder : (n : ℕ) → Unencoder (Fin n → G.B)
  | 0 =>
    { Q := Unit
      frag := Frag.empty Unit
      inp := ⟨fun _ => (), fun _ _ _ => Subsingleton.elim _ _⟩
      out := () }
  | n + 1 =>
    let R := unencoder n
    { Q := (G.compile^[n] U.circ).Q ⊕ R.Q
      frag := Frag.glue (G.compile^[n] U.circ).frag R.frag (G.blockOf n U.circ U.out) R.inp
      inp := (G.blockIn n U.circ Function.Embedding.inl).trans
        Function.Embedding.inl
      out := Frag.glueMap (G.blockOf n U.circ U.out) R.inp R.out }

/-- The level-`n` unencoder of a level-`n + 1` block starts with the level-`n` simulation of the
decoding gadget. -/
theorem unencoder_succ_frag (n : ℕ) :
    (U.unencoder (n + 1)).frag =
      Frag.glue (G.compile^[n] U.circ).frag (U.unencoder n).frag (G.blockOf n U.circ U.out)
        (U.unencoder n).inp := rfl

variable (C₀ : Circ Out) {O : Type} [Fintype O] [DecidableEq O] (oq : O ↪ C₀.Q)

/-- The input of the unencoders of the designated output qubits `oq`: the level-`n` block of
every designated qubit. -/
noncomputable def prepBlocks (n : ℕ) : O × (Fin n → G.B) ↪ (G.compile^[n] C₀).Q :=
  ⟨fun x => G.blockMap n C₀ (oq x.1, x.2), fun x y h => by
    have h' := Prod.mk.inj (G.blockMap_injective n C₀ h)
    exact Prod.ext (oq.injective h'.1) h'.2⟩

/-- The inputs of the copies of the unencoder, one copy per designated output qubit. -/
noncomputable def parInp (n : ℕ) : O × (Fin n → G.B) ↪ O × (U.unencoder n).Q :=
  ⟨fun x => (x.1, (U.unencoder n).inp x.2), fun x y h => by
    have h' := Prod.mk.inj h
    exact Prod.ext h'.1 ((U.unencoder n).inp.injective h'.2)⟩

/-- **Preparation and unencoding at level `n`**: the level-`n` compilation of the logical circuit
`C₀`, followed by one copy of the level-`n` unencoder on the level-`n` block of every designated
output qubit `oq o` (Gottesman `1310.2984v3`, Section 6 and Figure `fig:FTprep`; FGL
`1808.03821`, Lemma 5). Its locations are those of `G.compile^[n] C₀` (`.inl`) and the pairs of a
designated qubit and a location of its unencoder (`.inr`). -/
noncomputable def prepUnenc (n : ℕ) :
    Frag ((G.compile^[n] C₀).Q ⊕ O × (U.unencoder n).Q) :=
  Frag.glue (G.compile^[n] C₀).frag (Frag.par O (U.unencoder n).frag) (prepBlocks (G := G) C₀ oq n)
    (U.parInp n)

/-- The physical output qubit of the designated logical qubit `o` in `prepUnenc`. -/
noncomputable def prepUnencOut (n : ℕ) (o : O) : (G.compile^[n] C₀).Q ⊕ O × (U.unencoder n).Q :=
  Frag.glueMap (prepBlocks (G := G) C₀ oq n) (U.parInp n) (o, (U.unencoder n).out)

/-- Preparation and unencoding at level `n` as a circuit: the classical output is that of
`G.compile^[n] C₀`, read from the records of its locations; the quantum output is on the qubits
`prepUnencOut`. -/
noncomputable def prepUnencCirc (n : ℕ) : Circ Out where
  Q := (G.compile^[n] C₀).Q ⊕ O × (U.unencoder n).Q
  frag := U.prepUnenc C₀ oq n
  post s := (G.compile^[n] C₀).post fun l => s (.inl l)

end Unenc

end Gadgets

end FTQCLean.Tower
