/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Gadgets.CompileWellFormed
import FTQCLean.FT.Tower.Gadgets.Locality

/-!
# Rectangle decomposition of the encoded circuit

The encoded circuit `G.compile C` is the concatenation, in the time order of `C`, of the
rectangles of the locations of `C`: the gate fragment of the location on the blocks of its
qubits and fresh ancillas, followed by error correction on every block it leaves. Since every
operation acts only on the qubits it touches (`FTQCLean.FT.Tower.Gadgets.Locality`), Pauli
propagation through the encoded circuit decomposes into propagation through the rectangles:

* the error on the blocks after the rectangle of `L` is computed from the error on the blocks of
  the qubits of `L` before it, by the gate fragment and the error corrections, with the faults
  of the rectangle restricted to its qubits (`Gadgets.encBlock_encAfter_append`); the other
  blocks do not change;
* the flip of the record at a location of the rectangle of `L` is the flip of the gate fragment
  or of the error correction, with input the error on the blocks before it and fresh ancillas
  (`Gadgets.flip_inl`, `Gadgets.flip_inr`).

This is the rectangle decomposition of the exRec argument (Aliferis–Gottesman–Preskill,
quant-ph/0504218, §3; Gottesman, Section 10.1.3), in the Pauli-frame model.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 10.1.3
(Definitions 10.4 and 10.5); Aliferis–Gottesman–Preskill, quant-ph/0504218, §3.

## Main definitions

* `FTQCLean.Tower.Gadgets.encBlock`: the error on the block of a qubit of `C`.
* `FTQCLean.Tower.Gadgets.encAfter`: the error after the rectangles of a list of locations.
* `FTQCLean.Tower.Gadgets.gateFaults`, `FTQCLean.Tower.Gadgets.ecFaults`: the faults of a
  rectangle, restricted to the qubits of its fragments.
* `FTQCLean.Tower.Gadgets.gateMid`, `FTQCLean.Tower.Gadgets.rectOut`: the error on the blocks
  after the gate fragment and after the rectangle.

## Main statements

* `FTQCLean.Tower.Gadgets.encBlock_encAfter_append`: one rectangle of propagation.
* `FTQCLean.Tower.Gadgets.flip_inl`, `FTQCLean.Tower.Gadgets.flip_inr`: the flips of the record
  of the encoded circuit, rectangle by rectangle.
-/

open Finset

namespace List

theorem sigma_append {α : Type*} {σ : α → Type*} (l₁ l₂ : List α) (f : ∀ a, List (σ a)) :
    (l₁ ++ l₂).sigma f = l₁.sigma f ++ l₂.sigma f := by
  induction l₁ with
  | nil => rfl
  | cons a l ih => rw [cons_append, sigma_cons, sigma_cons, ih, append_assoc]

theorem product_append {α β : Type*} (l₁ l₂ : List α) (l : List β) :
    (l₁ ++ l₂) ×ˢ l = l₁ ×ˢ l ++ l₂ ×ˢ l := by
  induction l₁ with
  | nil => rfl
  | cons a l₁ ih => rw [cons_append, product_cons, product_cons, ih, append_assoc]

end List

namespace FTQCLean.Tower

namespace Gadgets

variable (G : Gadgets) {Out : Type} (C : Circ Out)

/-! ### Blocks and ancillas -/

/-- The qubits of the block of the qubit `q` of `C` in the encoded circuit. -/
def blockEmb (q : C.Q) : G.B → G.EncQ C := fun b => .inl (q, b)

/-- The ancillas of the gate fragment of `L` in the encoded circuit. -/
def gAncEmb (L : C.Loc) : G.GAnc → G.EncQ C := fun a => .inr (L, .inl a)

/-- The ancillas of the `i`-th error correction of `L` in the encoded circuit. -/
def eAncEmb (L : C.Loc) (i : Fin 2) : G.EAnc → G.EncQ C := fun e => .inr (L, .inr (i, e))

/-- The error on the block of every qubit of `C`. -/
def encBlock (e : Symp (G.EncQ C) F2) (q : C.Q) : Symp G.B F2 :=
  Symp.comap (G.blockEmb C q) e

variable {G C}

/-- The faults of the gate fragment of the rectangle of `L`, on the qubits of the fragment. -/
def gateFaults (F₁ : G.EncLoc C → Symp (G.EncQ C) F2) (L : C.Loc) :
    (G.gate (C.frag.op L).kind).Loc → Symp (Fin (C.frag.op L).kind.arity × G.B ⊕ G.GAnc) F2 :=
  fun g => Symp.comap (G.embGate C L) (F₁ ⟨L, .inl g⟩)

/-- The faults of the `j`-th error correction of the rectangle of `L`, on its qubits. -/
def ecFaults (F₁ : G.EncLoc C → Symp (G.EncQ C) F2) (L : C.Loc)
    (j : Fin (C.frag.op L).kind.outArity) : G.ec.Loc → Symp (G.B ⊕ G.EAnc) F2 :=
  fun e => Symp.comap (G.embEC C L j) (F₁ ⟨L, .inr (j, e)⟩)

/-- The error after the rectangles of the locations `pre`, in this order, with faults `F₁` and
no input error. -/
def encAfter (F₁ : G.EncLoc C → Symp (G.EncQ C) F2) (pre : List C.Loc) : Symp (G.EncQ C) F2 :=
  (pre.sigma fun L => G.rectOrder (C.frag.op L).kind).foldl (errStep (G.encOp C) F₁) 0

variable (G) in
/-- The error on the blocks after the gate fragment of kind `k`, from the error `p` on the
blocks before it and the faults `φ` of the fragment. -/
def gateMid (k : Kind) (p : Symp (Fin k.arity × G.B) F2)
    (φ : (G.gate k).Loc → Symp (Fin k.arity × G.B ⊕ G.GAnc) F2) : Symp (Fin k.arity × G.B) F2 :=
  restrictInl ((G.gate k).outFrame (extendInl p) φ)

variable (G) in
/-- The error on the blocks after a rectangle of kind `k`: the gate fragment, then error
correction on every block it leaves, with faults `φ` and `φe`. -/
def rectOut (k : Kind) (p : Symp (Fin k.arity × G.B) F2)
    (φ : (G.gate k).Loc → Symp (Fin k.arity × G.B ⊕ G.GAnc) F2)
    (φe : Fin k.outArity → G.ec.Loc → Symp (G.B ⊕ G.EAnc) F2) (j : Fin k.arity) :
    Symp G.B F2 :=
  if h : j.val < k.outArity then
    restrictInl (G.ec.outFrame (extendInl (blockFrame (G.gateMid k p φ) j)) (φe ⟨j, h⟩))
  else blockFrame (G.gateMid k p φ) j

/-! ### Restrictions to the qubits of a rectangle -/

theorem comap_embGate {L : C.Loc} {e : Symp (G.EncQ C) F2}
    (he : Symp.comap (G.gAncEmb C L) e = 0) :
    Symp.comap (G.embGate C L) e =
      extendInl (gatherFrame fun j => G.encBlock C e ((C.frag.op L).qubit j)) := by
  funext s
  rcases s with (⟨j, b⟩ | a) | (⟨j, b⟩ | a)
  · rfl
  · exact congrFun he (.inl a)
  · rfl
  · exact congrFun he (.inr a)

theorem comap_embEC {L : C.Loc} {j : Fin (C.frag.op L).kind.outArity} {e : Symp (G.EncQ C) F2}
    (he : Symp.comap (G.eAncEmb C L
      (Fin.castLE ((Kind.outArity_le_arity _).trans (Kind.arity_le_two _)) j)) e = 0) :
    Symp.comap (G.embEC C L j) e = extendInl
      (G.encBlock C e ((C.frag.op L).qubit (Fin.castLE (Kind.outArity_le_arity _) j))) := by
  funext s
  rcases s with (b | a) | (b | a)
  · rfl
  · exact congrFun he (.inl a)
  · rfl
  · exact congrFun he (.inr a)

theorem encBlock_qubit_eq (L : C.Loc) (e : Symp (G.EncQ C) F2) (j : Fin (C.frag.op L).kind.arity) :
    G.encBlock C e ((C.frag.op L).qubit j) =
      blockFrame (restrictInl (Symp.comap (G.embGate C L) e)) j := by
  funext s; rcases s with b | b <;> rfl

theorem encBlock_castLE_eq (L : C.Loc) (j : Fin (C.frag.op L).kind.outArity)
    (e : Symp (G.EncQ C) F2) :
    G.encBlock C e ((C.frag.op L).qubit (Fin.castLE (Kind.outArity_le_arity _) j)) =
      restrictInl (Symp.comap (G.embEC C L j) e) := by
  funext s; rcases s with b | b <;> rfl

/-- The qubit of `C` whose block the `j`-th error correction of `L` acts on. -/
def ecBlockQ (L : C.Loc) (j : Fin (C.frag.op L).kind.outArity) : C.Q :=
  (C.frag.op L).qubit (Fin.castLE (Kind.outArity_le_arity _) j)

/-- The index of the ancillas of the `j`-th error correction of `L`. -/
def ecIdx {k : Kind} (j : Fin k.outArity) : Fin 2 :=
  Fin.castLE ((Kind.outArity_le_arity _).trans (Kind.arity_le_two _)) j

theorem ecBlockQ_injective (L : C.Loc) : Function.Injective (ecBlockQ (C := C) L) := fun _ _ h =>
  Fin.castLE_injective _ ((C.frag.op L).qubit.injective h)

theorem ecIdx_injective (k : Kind) : Function.Injective (ecIdx (k := k)) := fun _ _ h =>
  Fin.castLE_injective _ h

/-! ### Qubits not touched by an operation -/

theorem gAncEmb_notMem {L L' : C.Loc} (hL : L' ≠ L) (r : G.RectLoc (C.frag.op L').kind)
    (a : G.GAnc) : G.gAncEmb C L a ∉ (G.encOp C ⟨L', r⟩).support := by
  rcases r with g | p
  · exact fun h => hL ((G.gAnc_mem_inl C).1 h).1
  · exact G.gAnc_not_mem_inr C

theorem eAncEmb_notMem {L L' : C.Loc} (hL : L' ≠ L) (r : G.RectLoc (C.frag.op L').kind)
    (i : Fin 2) (e : G.EAnc) : G.eAncEmb C L i e ∉ (G.encOp C ⟨L', r⟩).support := by
  rcases r with g | p
  · exact G.eAnc_not_mem_inl C
  · exact fun h => hL ((G.eAnc_mem_inr C).1 h).1

theorem eAncEmb_notMem_inl (L : C.Loc) (g : (G.gate (C.frag.op L).kind).Loc) (i : Fin 2)
    (e : G.EAnc) : G.eAncEmb C L i e ∉ (G.encOp C ⟨L, .inl g⟩).support :=
  G.eAnc_not_mem_inl C

theorem eAncEmb_notMem_inr {L : C.Loc} {p : Fin (C.frag.op L).kind.outArity × G.ec.Loc}
    {i : Fin 2} (hi : ecIdx p.1 ≠ i)
    (e : G.EAnc) : G.eAncEmb C L i e ∉ (G.encOp C ⟨L, .inr p⟩).support :=
  fun h => hi ((G.eAnc_mem_inr C).1 h).2.1

theorem blockEmb_notMem {L : C.Loc} {q : C.Q} (hq : q ∉ (C.frag.op L).support)
    (r : G.RectLoc (C.frag.op L).kind) (b : G.B) :
    G.blockEmb C q b ∉ (G.encOp C ⟨L, r⟩).support := by
  have hq' : ∀ j, (C.frag.op L).qubit j ≠ q := fun j h =>
    hq (h ▸ Finset.mem_map_of_mem _ (Finset.mem_univ j))
  rcases r with g | p
  · intro h
    obtain ⟨j, hj, -⟩ := (G.data_mem_inl C).1 h
    exact hq' j hj
  · exact fun h => hq' _ ((G.data_mem_inr C).1 h).1

theorem blockEmb_notMem_inr {L : C.Loc} {p : Fin (C.frag.op L).kind.outArity × G.ec.Loc}
    {q : C.Q} (hq : (C.frag.op L).qubit (Fin.castLE (Kind.outArity_le_arity _) p.1) ≠ q)
    (b : G.B) : G.blockEmb C q b ∉ (G.encOp C ⟨L, .inr p⟩).support :=
  fun h => hq ((G.data_mem_inr C).1 h).1

/-! ### One rectangle -/

variable (F₁ : G.EncLoc C → Symp (G.EncQ C) F2)

/-- The ancillas of a rectangle that has not yet started carry no error. -/
theorem comap_anc_encAfter (hF : ∀ x, Symp.support (F₁ x) ⊆ (G.encOp C x).support)
    {pre : List C.Loc} {L : C.Loc} (hL : L ∉ pre) :
    Symp.comap (G.gAncEmb C L) (encAfter F₁ pre) = 0 ∧
      ∀ i, Symp.comap (G.eAncEmb C L i) (encAfter F₁ pre) = 0 := by
  have hpre : ∀ x ∈ pre.sigma (fun L => G.rectOrder (C.frag.op L).kind), x.1 ≠ L := by
    rintro ⟨L', r⟩ hx rfl
    exact hL (List.mem_sigma.1 hx).1
  refine ⟨?_, fun i => ?_⟩
  · rw [encAfter, comap_foldl_errStep_of_disjoint _ _ _ (fun x hx b => ?_) (fun x _ => hF x)]
    · exact map_zero _
    · rcases x with ⟨L', r⟩
      exact gAncEmb_notMem (hpre _ hx) r b
  · rw [encAfter, comap_foldl_errStep_of_disjoint _ _ _ (fun x hx b => ?_) (fun x _ => hF x)]
    · exact map_zero _
    · rcases x with ⟨L', r⟩
      exact eAncEmb_notMem (hpre _ hx) r i b

/-- One step of propagation through the rectangle of `L`. -/
abbrev rectStep (L : C.Loc) : Symp (G.EncQ C) F2 → G.RectLoc (C.frag.op L).kind →
    Symp (G.EncQ C) F2 :=
  errStep (fun r => G.encOp C ⟨L, r⟩) fun r => F₁ ⟨L, r⟩

theorem encAfter_append (pre : List C.Loc) (L : C.Loc) :
    encAfter F₁ (pre ++ [L]) =
      (G.rectOrder (C.frag.op L).kind).foldl (rectStep F₁ L) (encAfter F₁ pre) := by
  rw [encAfter, List.sigma_append, List.foldl_append, List.sigma_cons, List.nil_sigma,
    List.append_nil, List.foldl_map]
  rfl

/-- Propagation through the gate fragment of `L`. -/
def gateFold (L : C.Loc) (e : Symp (G.EncQ C) F2) : Symp (G.EncQ C) F2 :=
  (G.gate (C.frag.op L).kind).order.foldl (fun e g => rectStep F₁ L e (.inl g)) e

/-- Propagation through the error corrections of `L` on the blocks `J`, in this order. -/
def ecFold (L : C.Loc) (J : List (Fin (C.frag.op L).kind.outArity)) (e : Symp (G.EncQ C) F2) :
    Symp (G.EncQ C) F2 :=
  (J ×ˢ G.ec.order).foldl (fun e p => rectStep F₁ L e (.inr p)) e

theorem foldl_rectOrder (L : C.Loc) (e : Symp (G.EncQ C) F2) :
    (G.rectOrder (C.frag.op L).kind).foldl (rectStep F₁ L) e =
      ecFold F₁ L (List.finRange _) (gateFold F₁ L e) := by
  rw [rectOrder, List.foldl_append, List.foldl_map, List.foldl_map]
  rfl

theorem comap_gateFold (L : C.Loc) (e : Symp (G.EncQ C) F2) :
    Symp.comap (G.embGate C L) (gateFold F₁ L e) =
      (G.gate _).outFrame (Symp.comap (G.embGate C L) e) (gateFaults F₁ L) := by
  rw [Frag.outFrame_eq]
  exact comap_foldl_errStep_map _ (fun g => G.encOp C ⟨L, .inl g⟩) _ _ _ (fun _ _ => rfl) e

/-- Propagation through the `j`-th error correction of `L`. -/
def ecOne (L : C.Loc) (j : Fin (C.frag.op L).kind.outArity) (e : Symp (G.EncQ C) F2) :
    Symp (G.EncQ C) F2 :=
  G.ec.order.foldl (fun e x => rectStep F₁ L e (.inr (j, x))) e

theorem ecFold_cons (L : C.Loc) (j : Fin (C.frag.op L).kind.outArity) (J : List _)
    (e : Symp (G.EncQ C) F2) : ecFold F₁ L (j :: J) e = ecFold F₁ L J (ecOne F₁ L j e) := by
  rw [ecFold, List.product_cons, List.foldl_append, List.foldl_map]
  rfl

theorem comap_ecOne (L : C.Loc) (j : Fin (C.frag.op L).kind.outArity) (e : Symp (G.EncQ C) F2) :
    Symp.comap (G.embEC C L j) (ecOne F₁ L j e) =
      G.ec.outFrame (Symp.comap (G.embEC C L j) e) (ecFaults F₁ L j) := by
  rw [Frag.outFrame_eq]
  exact comap_foldl_errStep_map _ (fun x => G.encOp C ⟨L, .inr (j, x)⟩) _ _ _ (fun _ _ => rfl) e

variable {F₁} (hF : ∀ x, Symp.support (F₁ x) ⊆ (G.encOp C x).support)
include hF

theorem encBlock_gateFold {L : C.Loc} {q : C.Q} (hq : q ∉ (C.frag.op L).support)
    (e : Symp (G.EncQ C) F2) : G.encBlock C (gateFold F₁ L e) q = G.encBlock C e q :=
  comap_foldl_errStep_of_disjoint _ _ _ (fun g _ b => blockEmb_notMem hq (.inl g) b)
    (fun _ _ => hF _) e

theorem comap_eAnc_gateFold (L : C.Loc) (i : Fin 2) (e : Symp (G.EncQ C) F2) :
    Symp.comap (G.eAncEmb C L i) (gateFold F₁ L e) = Symp.comap (G.eAncEmb C L i) e :=
  comap_foldl_errStep_of_disjoint _ _ _ (fun g _ b => eAncEmb_notMem_inl L g i b)
    (fun _ _ => hF _) e

theorem encBlock_ecOne {L : C.Loc} {j : Fin (C.frag.op L).kind.outArity} {q : C.Q}
    (hq : ecBlockQ L j ≠ q) (e : Symp (G.EncQ C) F2) :
    G.encBlock C (ecOne F₁ L j e) q = G.encBlock C e q :=
  comap_foldl_errStep_of_disjoint _ _ _ (fun _ _ b => blockEmb_notMem_inr hq b)
    (fun _ _ => hF _) e

theorem comap_eAnc_ecOne {L : C.Loc} {j : Fin (C.frag.op L).kind.outArity} {i : Fin 2}
    (hi : ecIdx j ≠ i) (e : Symp (G.EncQ C) F2) :
    Symp.comap (G.eAncEmb C L i) (ecOne F₁ L j e) = Symp.comap (G.eAncEmb C L i) e :=
  comap_foldl_errStep_of_disjoint _ _ _ (fun _ _ b => eAncEmb_notMem_inr hi b)
    (fun _ _ => hF _) e

/-- **Propagation through the error corrections of a rectangle**, block by block: on a block
corrected in `J` the error is the final error of the error correction, with input the error on
the block before; the other blocks and the ancillas of the other error corrections do not
change. -/
theorem ecFold_spec (L : C.Loc) (J : List (Fin (C.frag.op L).kind.outArity)) (hJ : J.Nodup)
    (e : Symp (G.EncQ C) F2) (he : ∀ j ∈ J, Symp.comap (G.eAncEmb C L (ecIdx j)) e = 0) :
    (∀ j ∈ J, G.encBlock C (ecFold F₁ L J e) (ecBlockQ L j) =
      restrictInl (G.ec.outFrame (extendInl (G.encBlock C e (ecBlockQ L j))) (ecFaults F₁ L j))) ∧
    (∀ q, (∀ j ∈ J, ecBlockQ L j ≠ q) → G.encBlock C (ecFold F₁ L J e) q = G.encBlock C e q) ∧
    (∀ i, (∀ j ∈ J, ecIdx j ≠ i) →
      Symp.comap (G.eAncEmb C L i) (ecFold F₁ L J e) = Symp.comap (G.eAncEmb C L i) e) := by
  induction J generalizing e with
  | nil => exact ⟨by simp, fun _ _ => rfl, fun _ _ => rfl⟩
  | cons j J ih =>
    obtain ⟨hjJ, hJ'⟩ := List.nodup_cons.1 hJ
    have hne : ∀ j' ∈ J, j' ≠ j := fun j' h' e' => hjJ (e' ▸ h')
    obtain ⟨h1, h2, h3⟩ := ih hJ' (ecOne F₁ L j e) fun j' hj' => by
      rw [comap_eAnc_ecOne hF (fun h => hne j' hj' (ecIdx_injective _ h).symm)]
      exact he j' (List.mem_cons_of_mem _ hj')
    have hj : G.encBlock C (ecOne F₁ L j e) (ecBlockQ L j) =
        restrictInl (G.ec.outFrame (extendInl (G.encBlock C e (ecBlockQ L j)))
          (ecFaults F₁ L j)) := by
      rw [ecBlockQ, encBlock_castLE_eq, comap_ecOne, comap_embEC (he j List.mem_cons_self)]
    rw [ecFold_cons]
    refine ⟨fun j' hj' => ?_, fun q hq => ?_, fun i hi => ?_⟩
    · rcases List.mem_cons.1 hj' with rfl | hj'
      · rw [h2 _ fun j'' h'' e'' => hne j'' h'' (ecBlockQ_injective L e''), hj]
      · rw [h1 j' hj', encBlock_ecOne hF fun e'' => hne j' hj' (ecBlockQ_injective L e'').symm]
    · rw [h2 q fun j' hj' => hq j' (List.mem_cons_of_mem _ hj'),
        encBlock_ecOne hF (hq j List.mem_cons_self)]
    · rw [h3 i fun j' hj' => hi j' (List.mem_cons_of_mem _ hj'),
        comap_eAnc_ecOne hF (hi j List.mem_cons_self)]

/-- The error on the blocks before the rectangle of `L`, as a frame of its blocks. -/
abbrev blocksBefore (F₁ : G.EncLoc C → Symp (G.EncQ C) F2) (pre : List C.Loc) (L : C.Loc) :
    Symp (Fin (C.frag.op L).kind.arity × G.B) F2 :=
  gatherFrame fun j => G.encBlock C (encAfter F₁ pre) ((C.frag.op L).qubit j)

theorem encBlock_gateFold_qubit {pre : List C.Loc} {L : C.Loc} (hL : L ∉ pre)
    (j : Fin (C.frag.op L).kind.arity) :
    G.encBlock C (gateFold F₁ L (encAfter F₁ pre)) ((C.frag.op L).qubit j) =
      blockFrame (G.gateMid _ (blocksBefore F₁ pre L) (gateFaults F₁ L)) j := by
  rw [encBlock_qubit_eq, comap_gateFold, comap_embGate (comap_anc_encAfter F₁ hF hL).1]
  rfl

theorem comap_eAnc_gateFold_encAfter {pre : List C.Loc} {L : C.Loc} (hL : L ∉ pre) (i : Fin 2) :
    Symp.comap (G.eAncEmb C L i) (gateFold F₁ L (encAfter F₁ pre)) = 0 := by
  rw [comap_eAnc_gateFold hF, (comap_anc_encAfter F₁ hF hL).2 i]

/-- **One rectangle of propagation**: after the rectangle of `L`, the error on the block of
the `j`-th qubit of `L` is the output of the rectangle on the errors of the blocks of `L`
before it (`Gadgets.rectOut`), and the other blocks do not change. -/
theorem encBlock_encAfter_append {pre : List C.Loc} {L : C.Loc} (hL : L ∉ pre) :
    G.encBlock C (encAfter F₁ (pre ++ [L])) = Function.extend (C.frag.op L).qubit
      (G.rectOut _ (blocksBefore F₁ pre L) (gateFaults F₁ L) (ecFaults F₁ L))
      (G.encBlock C (encAfter F₁ pre)) := by
  rw [encAfter_append, foldl_rectOrder]
  obtain ⟨h1, h2, -⟩ := ecFold_spec hF L (List.finRange _) (List.nodup_finRange _) _
    fun j _ => comap_eAnc_gateFold_encAfter hF hL (ecIdx j)
  funext q
  by_cases hq : ∃ j, (C.frag.op L).qubit j = q
  · obtain ⟨j, rfl⟩ := hq
    rw [(C.frag.op L).qubit.injective.extend_apply, rectOut]
    split_ifs with hj
    · have hq' : ecBlockQ L ⟨j, hj⟩ = (C.frag.op L).qubit j := rfl
      rw [← hq', h1 _ (List.mem_finRange _), hq', encBlock_gateFold_qubit hF hL]
    · rw [h2 _ fun j' _ h => hj ?_, encBlock_gateFold_qubit hF hL]
      have := congrArg Fin.val ((C.frag.op L).qubit.injective h)
      simp only [Fin.val_castLE] at this
      exact this ▸ j'.isLt
  · rw [Function.extend_apply' _ _ _ hq, h2 _ fun j' _ h => hq ⟨_, h⟩,
      encBlock_gateFold hF fun hm => ?_]
    obtain ⟨j, -, hj⟩ := Finset.mem_map.1 hm
    exact hq ⟨j, hj⟩

omit hF in
theorem encFrag_order_eq (L : C.Loc) : ∃ post : List C.Loc, (G.encFrag C).order =
    (C.frag.order.takeWhile fun x => decide (x ≠ L)).sigma
        (fun L => G.rectOrder (C.frag.op L).kind) ++
      ((G.rectOrder (C.frag.op L).kind).map (Sigma.mk L) ++
        post.sigma fun L => G.rectOrder (C.frag.op L).kind) := by
  obtain ⟨post, hpost⟩ := List.eq_takeWhile_append_cons (C.frag.mem_order L)
  refine ⟨post, ?_⟩
  change C.frag.order.sigma _ = _
  conv_lhs => rw [hpost]
  rw [List.sigma_append, List.sigma_cons]
  rfl

/-- **The flip at a location of the gate fragment of `L`** is the flip of the gate fragment,
with input the error on the blocks of `L` before its rectangle and fresh ancillas. -/
theorem flip_inl (L : C.Loc) (g : (G.gate (C.frag.op L).kind).Loc) :
    (G.encFrag C).flip F₁ ⟨L, .inl g⟩ = (G.gate _).flipIn
      (extendInl (blocksBefore F₁ (C.frag.order.takeWhile fun x => decide (x ≠ L)) L))
      (gateFaults F₁ L) g := by
  set pre := C.frag.order.takeWhile fun x => decide (x ≠ L)
  have hL : L ∉ pre := List.not_mem_takeWhile_ne _ _
  obtain ⟨post, hord⟩ := encFrag_order_eq L (G := G)
  obtain ⟨B, hB⟩ := List.eq_takeWhile_append_cons ((G.gate (C.frag.op L).kind).mem_order g)
  refine (congrFun ((G.encFrag C).flipIn_zero F₁) _).symm.trans ((Frag.flipIn_embed (G.encFrag C)
    (G.gate _)
    (G.embGate C L) (fun g => ⟨L, .inl g⟩) (fun _ => rfl)
    (pre.sigma fun L => G.rectOrder (C.frag.op L).kind) 0 F₁ g ?_).trans ?_)
  · refine List.takeWhile_ne_of_eq_append (B := (B.map fun g => (⟨L, .inl g⟩ : G.EncLoc C)) ++
      ((List.finRange _ ×ˢ G.ec.order).map fun p => (⟨L, .inr p⟩ : G.EncLoc C)) ++
      post.sigma fun L => G.rectOrder (C.frag.op L).kind) ?_ ?_
    · rw [hord, rectOrder]
      conv_lhs => rw [hB]
      simp only [List.map_append, List.map_map, List.map_cons, List.append_assoc,
        List.cons_append]
      exact (List.append_assoc _ _ _).symm
    · intro h
      rcases List.mem_append.1 h with h | h
      · exact hL (List.mem_sigma.1 h).1
      · obtain ⟨g', hg', he⟩ := List.mem_map.1 h
        simp only [Sigma.mk.injEq, heq_eq_eq, Sum.inl.injEq, true_and] at he
        exact List.not_mem_takeWhile_ne _ _ (he ▸ hg')
  · exact congrArg (fun u => (G.gate _).flipIn u (gateFaults F₁ L) g)
      (comap_embGate (comap_anc_encAfter F₁ hF hL).1)

/-- **The flip at a location of the `j`-th error correction of `L`** is the flip of the error
correction, with input the error on the block after the gate fragment of `L` and fresh
ancillas. -/
theorem flip_inr (L : C.Loc) (j : Fin (C.frag.op L).kind.outArity) (e : G.ec.Loc) :
    (G.encFrag C).flip F₁ ⟨L, .inr (j, e)⟩ = G.ec.flipIn
      (extendInl (blockFrame (G.gateMid _
        (blocksBefore F₁ (C.frag.order.takeWhile fun x => decide (x ≠ L)) L) (gateFaults F₁ L))
        (Fin.castLE (Kind.outArity_le_arity _) j)))
      (ecFaults F₁ L j) e := by
  set pre := C.frag.order.takeWhile fun x => decide (x ≠ L)
  have hL : L ∉ pre := List.not_mem_takeWhile_ne _ _
  obtain ⟨post, hord⟩ := encFrag_order_eq L (G := G)
  obtain ⟨Jpre, Jpost, hJ, hj⟩ : ∃ Jpre Jpost, List.finRange (C.frag.op L).kind.outArity =
      Jpre ++ j :: Jpost ∧ j ∉ Jpre :=
    ⟨_, _, (List.eq_takeWhile_append_cons (List.mem_finRange j)).choose_spec,
      List.not_mem_takeWhile_ne _ _⟩
  obtain ⟨T, B, hB, he⟩ : ∃ T B, G.ec.order = T ++ e :: B ∧ e ∉ T :=
    ⟨_, _, (List.eq_takeWhile_append_cons (G.ec.mem_order e)).choose_spec,
      List.not_mem_takeWhile_ne _ _⟩
  set pfx : List (G.EncLoc C) := pre.sigma (fun L => G.rectOrder (C.frag.op L).kind) ++
    ((G.gate (C.frag.op L).kind).order.map Sum.inl ++
      (Jpre ×ˢ G.ec.order).map Sum.inr).map (Sigma.mk L)
  have hfold : pfx.foldl (errStep (G.encOp C) F₁) 0 =
      ecFold F₁ L Jpre (gateFold F₁ L (encAfter F₁ pre)) := by
    rw [List.foldl_append, List.map_append, List.foldl_append, List.map_map, List.map_map,
      List.foldl_map, List.foldl_map]
    rfl
  have hJnd : Jpre.Nodup :=
    (hJ ▸ List.nodup_finRange _ : (Jpre ++ j :: Jpost).Nodup).sublist (List.sublist_append_left _ _)
  have hjJ : ∀ j' ∈ Jpre, j' ≠ j := fun j' h' e' => hj (e' ▸ h')
  obtain ⟨-, h2, h3⟩ := ecFold_spec hF L Jpre hJnd _
    fun j' _ => comap_eAnc_gateFold_encAfter hF hL (ecIdx j')
  refine (congrFun ((G.encFrag C).flipIn_zero F₁) _).symm.trans ((Frag.flipIn_embed
    (G.encFrag C) G.ec (G.embEC C L j) (fun x => ⟨L, .inr (j, x)⟩) (fun _ => rfl)
    pfx 0 F₁ e ?_).trans ?_)
  · refine List.takeWhile_ne_of_eq_append (B := (B.map fun x => (⟨L, .inr (j, x)⟩ : G.EncLoc C)) ++
      ((Jpost ×ˢ G.ec.order).map fun p => (⟨L, .inr p⟩ : G.EncLoc C)) ++
      post.sigma fun L => G.rectOrder (C.frag.op L).kind) ?_ ?_
    · rw [hord, rectOrder, hJ, List.product_append, List.product_cons]
      simp only [pfx]
      rw [hB, List.takeWhile_ne_of_eq_append rfl he]
      simp only [List.map_append, List.map_map, List.map_cons, List.append_assoc,
        List.cons_append]
      exact ((List.append_assoc _ _ _).trans ((List.append_assoc _ _ _).trans
        (congrArg (_ ++ ·) (List.append_assoc _ _ _)))).symm
    · intro h
      rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · exact hL (List.mem_sigma.1 h).1
        · obtain ⟨x, hx, he⟩ := List.mem_map.1 h
          rcases List.mem_append.1 hx with hx | hx
          · obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
            simp at he
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
            simp only [Sigma.mk.injEq, heq_eq_eq, Sum.inr.injEq, true_and] at he
            subst he
            exact hj (List.mem_product.1 hp).1
      · obtain ⟨x, hx, he'⟩ := List.mem_map.1 h
        simp only [Sigma.mk.injEq, heq_eq_eq, Sum.inr.injEq, Prod.mk.injEq, true_and] at he'
        exact List.not_mem_takeWhile_ne _ _ (he' ▸ hx)
  · refine (congrArg (fun u => G.ec.flipIn (Symp.comap (G.embEC C L j) u) (ecFaults F₁ L j) e)
      hfold).trans ?_
    have hanc : Symp.comap (G.eAncEmb C L (ecIdx j))
        (ecFold F₁ L Jpre (gateFold F₁ L (encAfter F₁ pre))) = 0 := by
      rw [h3 _ fun j' hj' h => hjJ j' hj' (ecIdx_injective _ h)]
      exact comap_eAnc_gateFold_encAfter hF hL _
    rw [comap_embEC hanc, ← ecBlockQ,
      h2 _ fun j' hj' h => hjJ j' hj' (ecBlockQ_injective L h), ecBlockQ,
      encBlock_gateFold_qubit hF hL]

end Gadgets

end FTQCLean.Tower
