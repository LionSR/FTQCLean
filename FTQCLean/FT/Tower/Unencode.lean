/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Compile
import FTQCLean.FT.Tower.Locality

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
that circuit in the types of the tower (`Frag`, `Circ`, `Gadgets.compile`), by recursion from
the bottom level: one step of unencoding (`Gadgets.Unenc.step`) encodes a circuit with designated
output qubits once and decodes the block of every output qubit to one physical qubit, and the
circuit of level `n` is `n` such steps from the logical circuit (`Gadgets.Unenc.lev`). It is the
level-`n` compilation of the logical circuit followed by the decodings of the levels
`n - 1, …, 0`, with every step a circuit to which one level reduction applies.

## Main definitions

* `FTQCLean.Tower.Frag.glue`: a fragment followed by a second one whose input qubits are
  identified with some qubits of the first.
* `FTQCLean.Tower.Frag.par`: copies of one fragment on disjoint qubits, one per index.
* `FTQCLean.Tower.OutCirc`: a circuit with designated output qubits.
* `FTQCLean.Tower.Gadgets.Unenc`: a decoding gadget for one block (a fragment on the block and
  ancillas, with one output ancilla), the extension of `Gadgets` needed for unencoding.
* `FTQCLean.Tower.Gadgets.Unenc.step`: one step of unencoding, the encoded circuit followed by one
  copy of the decoding gadget on every designated output block.
* `FTQCLean.Tower.Gadgets.Unenc.lev`: preparation and unencoding at level `n`, `n` steps.

## Main statements

* `FTQCLean.Tower.Frag.flipIn_glue_inl`, `FTQCLean.Tower.Frag.flipIn_glue_inr`,
  `FTQCLean.Tower.Frag.outFrame_glue`, `FTQCLean.Tower.Frag.flip_glue_inl`: flips and final error
  of a glued pair.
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

variable [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
  (P₁ : Frag Q₁) (P₂ : Frag Q₂) (ι₁ : I ↪ Q₁) (ι₂ : I ↪ Q₂)

/-- **The flip at a location of the first fragment of a glued pair** is the flip of the first
fragment, with the restricted input error and faults. -/
theorem flipIn_glue_inl (v : Symp (Q₁ ⊕ Q₂) F2) (F : (P₁.glue P₂ ι₁ ι₂).Loc → Symp (Q₁ ⊕ Q₂) F2)
    (l : P₁.Loc) :
    (P₁.glue P₂ ι₁ ι₂).flipIn v F (Sum.inl l) =
      P₁.flipIn (Symp.comap Sum.inl v) (fun l => Symp.comap Sum.inl (F (Sum.inl l))) l := by
  obtain ⟨B, hB⟩ := List.eq_takeWhile_append_cons (P₁.mem_order l)
  refine flipIn_embed (P₁.glue P₂ ι₁ ι₂) P₁ Function.Embedding.inl Sum.inl (fun _ => rfl) [] v F l
    ?_
  refine List.takeWhile_ne_of_eq_append (B := B.map Sum.inl ++ P₂.order.map Sum.inr) ?_ ?_
  · have h : (P₁.order.map Sum.inl ++ P₂.order.map Sum.inr : List (P₁.Loc ⊕ P₂.Loc)) =
        (P₁.order.takeWhile fun x => decide (x ≠ l)).map Sum.inl ++
          Sum.inl l :: (B.map Sum.inl ++ P₂.order.map Sum.inr) := by
      conv_lhs => rw [hB]
      simp
    exact h
  · intro h
    obtain ⟨x, hx, hxl⟩ := List.mem_map.1 h
    exact List.not_mem_takeWhile_ne _ _ (Sum.inl_injective hxl ▸ hx)

/-- **The flip at a location of the second fragment of a glued pair** is the flip of the second
fragment, with input the error after the first fragment and the faults, both restricted to the
qubits of the second fragment. -/
theorem flipIn_glue_inr (v : Symp (Q₁ ⊕ Q₂) F2) (F : (P₁.glue P₂ ι₁ ι₂).Loc → Symp (Q₁ ⊕ Q₂) F2)
    (l : P₂.Loc) :
    (P₁.glue P₂ ι₁ ι₂).flipIn v F (Sum.inr l) =
      P₂.flipIn (Symp.comap (glueMap ι₁ ι₂)
          ((P₁.order.map Sum.inl).foldl (errStep (P₁.glue P₂ ι₁ ι₂).op F) v))
        (fun l => Symp.comap (glueMap ι₁ ι₂) (F (Sum.inr l))) l := by
  obtain ⟨B, hB⟩ := List.eq_takeWhile_append_cons (P₂.mem_order l)
  refine flipIn_embed (P₁.glue P₂ ι₁ ι₂) P₂ (glueMap ι₁ ι₂) Sum.inr (fun _ => rfl)
    (P₁.order.map Sum.inl) v F l ?_
  refine List.takeWhile_ne_of_eq_append (B := B.map Sum.inr) ?_ ?_
  · have h : (P₁.order.map Sum.inl ++ P₂.order.map Sum.inr : List (P₁.Loc ⊕ P₂.Loc)) =
        (P₁.order.map Sum.inl ++ (P₂.order.takeWhile fun x => decide (x ≠ l)).map Sum.inr) ++
          Sum.inr l :: B.map Sum.inr := by
      conv_lhs => rw [hB]
      simp
    exact h
  · intro h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨x, -, hx⟩ := List.mem_map.1 h
      exact Sum.inl_ne_inr hx
    · obtain ⟨x, hx, hxl⟩ := List.mem_map.1 h
      exact List.not_mem_takeWhile_ne _ _ (Sum.inr_injective hxl ▸ hx)

/-- **The final error of a glued pair**: the propagation through the locations of the second
fragment of the error after those of the first. -/
theorem outFrame_glue (v : Symp (Q₁ ⊕ Q₂) F2)
    (F : (P₁.glue P₂ ι₁ ι₂).Loc → Symp (Q₁ ⊕ Q₂) F2) :
    (P₁.glue P₂ ι₁ ι₂).outFrame v F = (P₂.order.map Sum.inr).foldl
      (errStep (P₁.glue P₂ ι₁ ι₂).op F)
        ((P₁.order.map Sum.inl).foldl (errStep (P₁.glue P₂ ι₁ ι₂).op F) v) := by
  rw [outFrame_eq]
  exact List.foldl_append

/-- The flip of the faults at a location of the first fragment of a glued pair. -/
theorem flip_glue_inl (F : (P₁.glue P₂ ι₁ ι₂).Loc → Symp (Q₁ ⊕ Q₂) F2) (l : P₁.Loc) :
    (P₁.glue P₂ ι₁ ι₂).flip F (Sum.inl l) =
      P₁.flip (fun l => Symp.comap Sum.inl (F (Sum.inl l))) l := by
  rw [← flipIn_zero, flipIn_glue_inl, map_zero, flipIn_zero]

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

end Frag

/-! ### Circuits with designated output qubits -/

/-- **A circuit with designated output qubits** `O`: the qubits whose state is the quantum output,
as for an ancilla preparation. -/
structure OutCirc (Out O : Type) where
  /-- The circuit. -/
  circ : Circ Out
  /-- The designated output qubits. -/
  out : O ↪ circ.Q

namespace Gadgets

variable (G : Gadgets) {Out : Type}

/-! ### The decoding gadget and one step of unencoding -/

/-- **A decoding gadget for one block** of the code of `G`: a fragment on the block `B` and
ancillas `UAnc` that maps the encoded state of the block to the output ancilla `out` (Gottesman
`1310.2984v3`, Section 6, lines 449–502; AGP `quant-ph/0504218`, decoding to the physical level).
It is the extension of a gadget family needed for unencoding; its correctness is not a field. The
output is an ancilla, so that the output qubits of distinct copies of the gadget are touched by
those copies only. -/
structure Unenc where
  /-- The ancillas of the decoding gadget. -/
  UAnc : Type
  [fintypeUAnc : Fintype UAnc]
  [decEqUAnc : DecidableEq UAnc]
  /-- The decoding gadget, on one block and its ancillas. -/
  frag : Frag (G.B ⊕ UAnc)
  /-- The output ancilla. -/
  out : UAnc

attribute [instance] Unenc.fintypeUAnc Unenc.decEqUAnc

namespace Unenc

variable {G} (U : G.Unenc) {O : Type} [Fintype O] [DecidableEq O]

/-- The blocks of the designated output qubits of `X` in `G.compile X.circ`. -/
def stepInp (X : OutCirc Out O) : O × G.B ↪ (G.compile X.circ).Q :=
  ⟨fun x => .inl (X.out x.1, x.2), fun x y h => by
    have h' := Prod.mk.inj (Sum.inl.inj h)
    exact Prod.ext (X.out.injective h'.1) h'.2⟩

/-- The input blocks of the copies of the decoding gadget, one copy per output qubit. -/
def copyInp : O × G.B ↪ O × (G.B ⊕ U.UAnc) :=
  ⟨fun x => (x.1, .inl x.2), fun x y h => by
    have h' := Prod.mk.inj h
    exact Prod.ext h'.1 (Sum.inl.inj h'.2)⟩

/-- **One step of unencoding** (Gottesman `1310.2984v3`, Section 6, lines 449–502 and Figure
`fig:FTprep`; AGP `quant-ph/0504218`, the decoding of a block to the physical level): the
encoded circuit `G.compile X.circ`, followed by one copy of the decoding gadget on the block of
every designated output qubit of `X`; the output qubits are the outputs of the copies. Its
locations are those of `G.compile X.circ` (`.inl`) and the pairs of an output qubit and a location
of the decoding gadget (`.inr`). -/
noncomputable def step (X : OutCirc Out O) : OutCirc Out O where
  circ :=
    { Q := (G.compile X.circ).Q ⊕ O × (G.B ⊕ U.UAnc)
      frag := Frag.glue (G.compile X.circ).frag (Frag.par O U.frag) (stepInp X) U.copyInp
      post := fun s => (G.compile X.circ).post fun l => s (.inl l) }
  out := ⟨fun o => Frag.glueMap (stepInp X) U.copyInp (o, .inr U.out), fun o o' h => by
    have h' := Prod.mk.inj ((Frag.glueMap (stepInp X) U.copyInp).injective h)
    exact h'.1⟩

theorem step_frag (X : OutCirc Out O) :
    (U.step X).circ.frag =
      Frag.glue (G.compile X.circ).frag (Frag.par O U.frag) (stepInp X) U.copyInp := rfl

theorem step_out (X : OutCirc Out O) (o : O) :
    (U.step X).out o = .inr (o, .inr U.out) := by
  change Frag.glueFun (stepInp X) U.copyInp (o, .inr U.out) = _
  refine Frag.glueFun_of_notMem _ _ fun i h => ?_
  exact Sum.inl_ne_inr (Prod.mk.inj h).2

/-- **Preparation and unencoding at level `n`**: the logical circuit `C₀` with designated output
qubits, and `n` steps of unencoding. The step of level `n + 1` encodes the whole circuit of level
`n` once more and decodes its output blocks; unfolding the recursion, the circuit of level `n` is
`G.compile^[n] C₀` followed, on every designated output qubit, by the simulations at the levels
`n - 1, …, 0` of the decoding gadget, each decoding the output block of the previous one
(Gottesman `1310.2984v3`, Section 6 and Figure `fig:FTprep`; FGL `1808.03821`, Lemma 5). -/
noncomputable def lev (X : OutCirc Out O) : ℕ → OutCirc Out O
  | 0 => X
  | n + 1 => U.step (lev X n)

theorem lev_succ (X : OutCirc Out O) (n : ℕ) : U.lev X (n + 1) = U.step (U.lev X n) := rfl

end Unenc

end Gadgets

end FTQCLean.Tower
