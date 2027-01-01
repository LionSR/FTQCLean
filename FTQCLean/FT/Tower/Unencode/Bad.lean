/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Unencode
import FTQCLean.FT.ConstantOverhead.Protocol.Ancilla

/-!
# Bad families of one step of unencoding

One step of unencoding (`Gadgets.Unenc.step`, `FT/Tower/Unencode.lean`) encodes a circuit
with designated output qubits once and decodes the block of every output qubit. Its fault path
reduces one level down to the effective fault path `Gadgets.Unenc.down`, the locations of the
circuit whose truncated extended rectangle in the encoded part contains `t + 1` faults
(`FT.truncBad`, the bad set of `Gadgets.levelReduces_compile_of_frame`); the output qubits whose
copy of the decoding gadget contains a fault are `Gadgets.Unenc.copies` (Gottesman,
`arXiv:1310.2984v3`, Section 6, lines 449–502; Aliferis–Gottesman–Preskill, `quant-ph/0504218`, §5
and the decoding to the physical level).

A location fails one level down only if a member of `Gadgets.Unenc.exFam`, the `t + 1`-subsets of
its extended rectangle, lies in the fault path; witnesses are substituted along the step with
pairwise disjoint inner members (`BadFamily.compDisj`, the substitution of He–Nguyen–Pattison,
`2508.08246v2`, Definition 2.7, restricted to disjoint inner members, whose enumerator obeys
Proposition 2.8 without a disjointness hypothesis). The tower of preparation and unencoding with
storage steps iterates these steps (`FT/Tower/Unencode/WaitTower.lean`,
`FT/Tower/Unencode/WaitTowerLev.lean`), and its bad families are built from the ones of this file.

## Main definitions

* `BadFamily.compDisj`: substitution with pairwise disjoint inner members.
* `FTQCLean.Tower.Gadgets.levelRatio`: the rate ratio `C(A, t + 1) p ^ t` of one level.
* `FTQCLean.Tower.Gadgets.ownEnc`: the qubits of the encoded circuit that belong to given qubits.
* `FTQCLean.Tower.Gadgets.Unenc.down`, `copies`: the reduced fault path of one step, and the
  output qubits whose copy of the decoding gadget is faulty.
* `FTQCLean.Tower.Gadgets.Unenc.exFam`: the `t + 1`-subsets of an extended rectangle.

## Main statements

* `BadFamily.enumerator_compDisj_le`: HNP Proposition 2.8 for `compDisj`.
* `FTQCLean.Tower.Gadgets.Unenc.not_avoiding_compDisj_exFam`: witnesses one level up.
* `FTQCLean.Tower.Gadgets.Unenc.enumerator_exFam_le`: `enum (exFam x) ≤ q C(A, t + 1) q ^ t`,
  `A = G.exRecBound`.

**Scope restriction (unencoding semantics):** this file is the counting half of one step of
unencoding. That the residual output error is supported in the bad region modulo the stabilizer
space outside the failure event is proved in `FT/Tower/Unencode/SoundLevel.lean` under the
hypotheses recorded in `docs/paper-gaps/gottesman_unencoding.tex`.
-/

open Finset

/-! ### Substitution with disjoint inner members -/

namespace BadFamily

variable {Ω₁ Ω₂ : Type*} [DecidableEq Ω₁] [DecidableEq Ω₂]

/-- The choices of inner members over `f` that are pairwise disjoint. -/
def PairDisj (f : Finset Ω₁) (c : (i : Ω₁) → i ∈ f → Finset Ω₂) : Prop :=
  ∀ i (hi : i ∈ f) j (hj : j ∈ f), i ≠ j → Disjoint (c i hi) (c j hj)

instance (f : Finset Ω₁) : DecidablePred (PairDisj (Ω₂ := Ω₂) f) := fun c => by
  unfold PairDisj
  infer_instance

/-- **Substitution with pairwise disjoint inner members**: the unions `⋃_{i ∈ f} c i` of members
`c i ∈ G i` over a member `f ∈ F`, the `c i` pairwise disjoint (He–Nguyen–Pattison,
`2508.08246v2`, Definition 2.7, restricted to disjoint inner members). -/
def compDisj (F : BadFamily Ω₁) (G : Ω₁ → BadFamily Ω₂) : BadFamily Ω₂ :=
  F.biUnion fun f => ((f.pi G).filter (PairDisj f)).image
    fun c => f.attach.biUnion fun i => c i.val i.property

theorem mem_compDisj_of {F : BadFamily Ω₁} {G : Ω₁ → BadFamily Ω₂} {f : Finset Ω₁} (hf : f ∈ F)
    {c : Ω₁ → Finset Ω₂} (hc : ∀ i ∈ f, c i ∈ G i)
    (hd : ∀ i ∈ f, ∀ j ∈ f, i ≠ j → Disjoint (c i) (c j)) :
    f.biUnion c ∈ F.compDisj G := by
  refine mem_biUnion.2 ⟨f, hf, mem_image.2 ⟨fun i _ => c i,
    mem_filter.2 ⟨mem_pi.2 hc, fun i hi j hj h => hd i hi j hj h⟩, ?_⟩⟩
  ext x
  simp

/-- **The enumerator of a substitution with disjoint inner members** is at most the enumerator
of the outer family at the inner enumerators (He–Nguyen–Pattison, `2508.08246v2`,
Proposition 2.8); no disjointness of the inner families is needed. -/
theorem enumerator_compDisj_le (F : BadFamily Ω₁) (G : Ω₁ → BadFamily Ω₂) {p : Ω₂ → ℝ}
    (hp : ∀ j, 0 ≤ p j) :
    (F.compDisj G).enumerator p ≤ F.enumerator fun i => (G i).enumerator p := by
  have hprod_nonneg : ∀ h : Finset Ω₂, 0 ≤ ∏ j ∈ h, p j :=
    fun _ => prod_nonneg fun j _ => hp j
  unfold enumerator compDisj
  calc ∑ h ∈ F.biUnion (fun f => ((f.pi G).filter (PairDisj f)).image
          fun c => f.attach.biUnion fun i => c i.val i.property), ∏ j ∈ h, p j
      ≤ ∑ f ∈ F, ∑ h ∈ ((f.pi G).filter (PairDisj f)).image
          (fun c => f.attach.biUnion fun i => c i.val i.property), ∏ j ∈ h, p j :=
        sum_biUnion_le_sum_of_nonneg F _ _ hprod_nonneg
    _ ≤ ∑ f ∈ F, ∑ c ∈ (f.pi G).filter (PairDisj f),
          ∏ j ∈ f.attach.biUnion (fun i => c i.val i.property), p j :=
        sum_le_sum fun f _ => sum_image_le_of_nonneg fun h _ => hprod_nonneg h
    _ = ∑ f ∈ F, ∑ c ∈ (f.pi G).filter (PairDisj f),
        ∏ i ∈ f.attach, ∏ j ∈ c i.val i.property, p j := by
        refine sum_congr rfl fun f _ => sum_congr rfl fun c hc => ?_
        rw [prod_biUnion]
        intro i₁ _ i₂ _ hne
        exact (mem_filter.1 hc).2 _ _ _ _ fun h => hne (Subtype.ext h)
    _ ≤ ∑ f ∈ F, ∑ c ∈ f.pi G, ∏ i ∈ f.attach, ∏ j ∈ c i.val i.property, p j :=
        sum_le_sum fun f _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun c _ _ => prod_nonneg fun i _ => hprod_nonneg _
    _ = ∑ f ∈ F, ∏ i ∈ f, ∑ g ∈ G i, ∏ j ∈ g, p j :=
        sum_congr rfl fun f _ => (prod_sum f G fun _ g => ∏ j ∈ g, p j).symm

/-- Relabelling the members of a bad family along an embedding does not increase its enumerator
at a constant rate. -/
theorem enumerator_image_map_le {Ω Ω' : Type*} [DecidableEq Ω'] (F : BadFamily Ω) (e : Ω ↪ Ω')
    {p : ℝ} (hp : 0 ≤ p) :
    BadFamily.enumerator (F.image fun f => f.map e) (fun _ => p) ≤ F.enumerator fun _ => p := by
  unfold enumerator
  refine (sum_image_le_of_nonneg fun h _ => prod_nonneg fun _ _ => hp).trans (le_of_eq ?_)
  exact sum_congr rfl fun f _ => prod_map f e fun _ => p

/-- The members of a substitution lie in a set containing every inner member of every location
of every outer member. -/
theorem subset_of_mem_compDisj {F : BadFamily Ω₁} {G : Ω₁ → BadFamily Ω₂} {T : Finset Ω₂}
    (hT : ∀ f ∈ F, ∀ i ∈ f, ∀ g ∈ G i, g ⊆ T) : ∀ h ∈ F.compDisj G, h ⊆ T := by
  intro h hh
  obtain ⟨f, hf, hh⟩ := mem_biUnion.1 hh
  obtain ⟨c, hc, rfl⟩ := mem_image.1 hh
  intro x hx
  obtain ⟨⟨i, hi⟩, -, hx⟩ := mem_biUnion.1 hx
  exact hT f hf i hi (c i hi) (mem_pi.1 (mem_filter.1 hc).1 i hi) hx

end BadFamily

namespace FTQCLean.Tower

noncomputable section

namespace Gadgets

variable (G : Gadgets) (t : ℕ)

/-! ### The rate of one level -/

/-- The rate ratio `C(A, t + 1) p ^ t` of one level of the tower, `A = G.exRecBound`. -/
def levelRatio (p : ℝ) : ℝ := (G.exRecBound.choose (t + 1) : ℝ) * p ^ t

theorem levelRatio_nonneg {p : ℝ} (hp : 0 ≤ p) : 0 ≤ G.levelRatio t p :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _)

/-- **The enumerator of the `t + 1`-subsets of an extended rectangle** at rate `q` is at most
`q C(A, t + 1) q ^ t`, `A = G.exRecBound` (Gottesman, Theorem 14.6 with eq. (14.49)). -/
theorem enumerator_powersetCard_exRec_le {Out : Type} (C : Circ Out) (L : C.Loc) {q : ℝ}
    (hq : 0 ≤ q) :
    BadFamily.enumerator ((G.exRec C L).powersetCard (t + 1)) (fun _ => q) ≤
      q * G.levelRatio t q := by
  unfold BadFamily.enumerator
  rw [sum_congr rfl fun f hf => by rw [prod_const, (mem_powersetCard.1 hf).2], sum_const,
    card_powersetCard, nsmul_eq_mul]
  calc ((#(G.exRec C L)).choose (t + 1) : ℝ) * q ^ (t + 1)
      ≤ (G.exRecBound.choose (t + 1) : ℝ) * q ^ (t + 1) :=
        mul_le_mul_of_nonneg_right
          (Nat.cast_le.2 (Nat.choose_le_choose _ (G.card_exRec_le C L))) (pow_nonneg hq _)
    _ = q * G.levelRatio t q := by rw [levelRatio]; ring

/-! ### Qubits of the encoded circuit that belong to qubits of the circuit -/

/-- **The qubits of `G.compile C` that belong to the qubits `P` of `C`**: the blocks of the qubits
of `P`, the gate ancillas of a location all of whose qubits are in `P`, and the ancillas of the
error correction of the block of a qubit of `P`. -/
def ownEnc {Out : Type} (C : Circ Out) (P : C.Q → Prop) : G.EncQ C → Prop
  | .inl (q, _) => P q
  | .inr (L, .inl _) => ∀ i, P ((C.frag.op L).qubit i)
  | .inr (L, .inr (j, _)) =>
    ∃ i : Fin (C.frag.op L).kind.arity, i.val = j.val ∧ P ((C.frag.op L).qubit i)

/-- **The extended rectangle of a location on the qubits `P` acts on the qubits that belong to
`P`**: its rectangle, and the error corrections of the blocks of its qubits that precede it. -/
theorem ownEnc_encOp {Out : Type} {C : Circ Out} {P : C.Q → Prop} {L : C.Loc}
    (hL : ∀ i, P ((C.frag.op L).qubit i)) {z : G.EncLoc C} (hz : z ∈ G.exRec C L)
    (i : Fin (G.encOp C z).kind.arity) : G.ownEnc C P ((G.encOp C z).qubit i) := by
  rcases mem_union.1 hz with hz | hz
  · obtain ⟨r, -, rfl⟩ := mem_image.1 hz
    rcases r with g | ⟨j, e⟩
    · have he : (G.encOp C ⟨L, .inl g⟩).qubit i =
          G.embGate C L (((G.gate _).op g).qubit i) := rfl
      rw [he]
      rcases ((G.gate _).op g).qubit i with ⟨j, b⟩ | a
      · exact hL j
      · exact hL
    · have he : (G.encOp C ⟨L, .inr (j, e)⟩).qubit i = G.embEC C L j ((G.ec.op e).qubit i) :=
        rfl
      rw [he]
      rcases (G.ec.op e).qubit i with b | a
      · exact hL _
      · exact ⟨Fin.castLE (Kind.outArity_le_arity _) j, rfl, hL _⟩
  · obtain ⟨j₀, -, hz⟩ := mem_biUnion.1 hz
    unfold lead at hz
    split at hz
    · exact absurd hz (notMem_empty _)
    · rename_i L' _
      obtain ⟨⟨j, e⟩, hje, rfl⟩ := mem_image.1 hz
      have hq : (C.frag.op L').qubit (Fin.castLE (Kind.outArity_le_arity _) j) =
          (C.frag.op L).qubit j₀ := (mem_filter.1 hje).2
      have he : (G.encOp C ⟨L', .inr (j, e)⟩).qubit i = G.embEC C L' j ((G.ec.op e).qubit i) :=
        rfl
      rw [he]
      rcases (G.ec.op e).qubit i with b | a
      · change P ((C.frag.op L').qubit (Fin.castLE (Kind.outArity_le_arity _) j))
        rw [hq]
        exact hL j₀
      · exact ⟨Fin.castLE (Kind.outArity_le_arity _) j, rfl, hq ▸ hL j₀⟩

/-! ### Effective faults of one step of unencoding -/

namespace Unenc

variable {G} (U : G.Unenc) {Out O : Type} [Fintype O] [DecidableEq O]

/-- **The effective faults one level down**: the locations of `X` whose truncated extended
rectangle in the encoded part of `U.step X` contains `t + 1` faults of `Φ` (`FT.truncBad`, the bad
set of `Gadgets.levelReduces_compile_of_frame`). -/
def down (X : OutCirc Out O) (Φ : Finset (U.step X).circ.Loc) : Finset X.circ.Loc :=
  FT.truncBad (G.exRec X.circ) t X.circ.frag.order
    ((Φ : Finset ((G.compile X.circ).Loc ⊕ O × U.frag.Loc)).preimage Sum.inl
      Sum.inl_injective.injOn)

open Classical in
/-- The output qubits whose copy of the decoding gadget in `U.step X` contains a fault of `Φ`. -/
def copies (X : OutCirc Out O) (Φ : Finset (U.step X).circ.Loc) : Finset O :=
  univ.filter fun o => ∃ y : U.frag.Loc,
    (Sum.inr (o, y) : (G.compile X.circ).Loc ⊕ O × U.frag.Loc) ∈ Φ

variable (X : OutCirc Out O)

/-! ### Bad families -/

/-- The `t + 1`-subsets of the extended rectangle of a location `x` of `X`, in `U.step X`. -/
def exFam (x : X.circ.Loc) : BadFamily (U.step X).circ.Loc :=
  ((G.exRec X.circ x).powersetCard (t + 1)).image fun f =>
    (f.map Function.Embedding.inl : Finset ((G.compile X.circ).Loc ⊕ O × U.frag.Loc))

variable {U X}

/-- **Witnesses one level up**: if `Φ` does not avoid the members of `F` one level down, it does
not avoid their substitution by the `t + 1`-subsets of the extended rectangles. -/
theorem not_avoiding_compDisj_exFam {Y : OutCirc Out O} {F : BadFamily Y.circ.Loc}
    {Φ : Finset (U.step Y).circ.Loc} (h : ¬ F.Avoiding (U.down t Y Φ)) :
    ¬ (F.compDisj (U.exFam t Y)).Avoiding Φ := by
  obtain ⟨f, hf, hfΦ⟩ := (BadFamily.not_avoiding_iff _ _).1 h
  obtain ⟨g, hg, hd⟩ := FT.exists_disjoint_witness_truncBad (G.exRec Y.circ) t
    Y.circ.frag.order Y.circ.frag.nodup
    ((Φ : Finset ((G.compile Y.circ).Loc ⊕ O × U.frag.Loc)).preimage Sum.inl
      Sum.inl_injective.injOn)
  refine (BadFamily.not_avoiding_iff _ _).2 ⟨f.biUnion fun x =>
    ((g x).map Function.Embedding.inl : Finset ((G.compile Y.circ).Loc ⊕ O × U.frag.Loc)),
    BadFamily.mem_compDisj_of hf (fun x hx => mem_image.2 ⟨g x, (hg x (hfΦ hx)).1, rfl⟩)
      (fun x hx y hy hxy => disjoint_map _ |>.2 (hd x (hfΦ hx) y (hfΦ hy) hxy)), ?_⟩
  refine biUnion_subset.2 fun x hx z hz => ?_
  obtain ⟨w, hw, rfl⟩ := mem_map.1 hz
  exact mem_preimage.1 ((hg x (hfΦ hx)).2 hw)

/-! ### Enumerators and ownership in one step -/

variable (U X)

theorem enumerator_exFam_le (Y : OutCirc Out O) (x : Y.circ.Loc) {q : ℝ} (hq : 0 ≤ q) :
    (U.exFam t Y x).enumerator (fun _ => q) ≤ q * G.levelRatio t q :=
  (BadFamily.enumerator_image_map_le _ _ hq).trans
    (G.enumerator_powersetCard_exRec_le t Y.circ x hq)

/-- The copy of the decoding gadget of `o` in `U.step Y` acts on qubits that belong to `o` when
the output qubit of `Y` does. -/
theorem elim_ownEnc_copy (Y : OutCirc Out O) {P : Y.circ.Q → Prop} {o : O} (hP : P (Y.out o))
    (y : U.frag.Loc) (i : Fin (U.frag.op y).kind.arity) :
    Sum.elim (G.ownEnc Y.circ P) (fun x : O × (G.B ⊕ U.UAnc) => x.1 = o)
      (((U.step Y).circ.frag.op (Sum.inr (o, y))).qubit i :
        (G.compile Y.circ).Q ⊕ O × (G.B ⊕ U.UAnc)) := by
  have he : ((U.step Y).circ.frag.op (Sum.inr (o, y))).qubit i =
      Frag.glueFun (stepInp Y) U.copyInp (o, (U.frag.op y).qubit i) := rfl
  rw [he]
  rcases (U.frag.op y).qubit i with b | a
  · have hc : ((o, .inl b) : O × (G.B ⊕ U.UAnc)) = U.copyInp (o, b) := rfl
    rw [hc, Frag.glueFun_inp]
    exact hP
  · rw [Frag.glueFun_of_notMem _ _ fun x hx => Sum.inl_ne_inr (Prod.mk.inj hx).2]
    rfl

end Unenc

end Gadgets

end

end FTQCLean.Tower
