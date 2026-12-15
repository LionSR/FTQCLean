/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Unencode
import FTQCLean.FT.ConstantOverheadAncilla
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Bad families of preparation and unencoding, uniformly in the level

Preparation and unencoding at level `n + 1` is one step of unencoding applied to the circuit of
level `n` (`Gadgets.Unenc.lev`, `FT/Tower/Unencode.lean`). Its fault path reduces one level down
to the effective fault path `Gadgets.Unenc.down`, the locations of the circuit of level `n` whose
truncated extended rectangle in the encoded part contains `t + 1` faults (`FT.truncBad`, the bad
set of `Gadgets.levelReduces_compile_of_frame`). The logical failure event is a nonempty fault
path after `n` such reductions (`Gadgets.Unenc.fail`); the bad region is the set of output qubits
whose copy of the decoding gadget contains a fault at some level (`Gadgets.Unenc.region`)
(Gottesman, `arXiv:1310.2984v3`, Section 6, lines 449–502; Aliferis–Gottesman–Preskill,
`quant-ph/0504218`, §5 and the decoding to the physical level).

Both events are controlled by bad families. A logical location fails at level `n` only if a member
of `Gadgets.Unenc.failFam` lies in the fault path: at every level a location is replaced by
`t + 1` locations of its extended rectangle with pairwise disjoint witnesses
(`BadFamily.compDisj`, the substitution of He–Nguyen–Pattison, `2508.08246v2`, Definition 2.7,
restricted to disjoint inner members, whose enumerator obeys Proposition 2.8 without a
disjointness hypothesis); its enumerator is at most `p (C(A, t + 1) p ^ t) ^ (2 ^ n - 1)`. An
output qubit is in the bad region only if a member of `Gadgets.Unenc.regFam` lies in the fault
path: a location of its copy of the decoding gadget at some level `s < n`, lifted through the
`n - 1 - s` levels above; the sum over the levels is a geometric series, at most `2 |U| p` when
`C(A, t + 1) p ^ t ≤ 1/2`, independently of `n`. The bad families of distinct output qubits lie
in disjoint sets of locations (`Gadgets.Unenc.locO`), because every location of them acts on
qubits owned by the output qubit (`Gadgets.Unenc.own`): the output of the decoding gadget is an
ancilla. Together they form the interface `CircuitMemory.UnencodeGadget` of link 7 of the
constant-overhead chain (`docs/coverage/constant_overhead.md`).

## Main definitions

* `BadFamily.compDisj`: substitution with pairwise disjoint inner members.
* `FTQCLean.Tower.Gadgets.Unenc.down`, `copies`: the reduced fault path of one step, and the
  output qubits whose copy of the decoding gadget is faulty.
* `FTQCLean.Tower.Gadgets.Unenc.fail`, `region`: the logical failure event and the bad region at
  level `n`.
* `FTQCLean.Tower.Gadgets.Unenc.failFam`, `regFam`: the bad families of a logical location and of
  an output qubit at level `n`.
* `FTQCLean.Tower.Gadgets.Unenc.unencodeGadget`: the interface `CircuitMemory.UnencodeGadget` of
  preparation and unencoding at level `n`.

## Main statements

* `BadFamily.enumerator_compDisj_le`: HNP Proposition 2.8 for `compDisj`.
* `FTQCLean.Tower.Gadgets.Unenc.exists_not_avoiding_failFam`,
  `FTQCLean.Tower.Gadgets.Unenc.not_avoiding_regFam`: the failure event and the bad region are
  witnessed by members of the bad families.
* `FTQCLean.Tower.Gadgets.Unenc.enumerator_failFam_le`: `enum (failFam n L) ≤
  p (C(A, t + 1) p ^ t) ^ (2 ^ n - 1)` with `A = G.exRecBound`, for `t ≥ 1` and
  `C(A, t + 1) p ^ t ≤ 1`.
* `FTQCLean.Tower.Gadgets.Unenc.enumerator_regFam_le_two_mul`: the bad family of every output
  qubit has enumerator at most `2 |U| p` for `C(A, t + 1) p ^ t ≤ 1/2`, at every level `n`.
* `FTQCLean.Tower.Gadgets.Unenc.region_subset`: the bad region lies in the region of the
  interface.

**Scope restriction (unencoding semantics):** this file is the counting half of unencoding. That
the residual output error is supported in the bad region modulo the stabilizer space outside the
failure event is proved in `FT/Tower/UnencodeSoundLevel.lean` under the hypotheses recorded in
`docs/paper-gaps/gottesman_unencoding.tex`.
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

/-! ### Truncated extended rectangles with witnesses in a bad family -/

namespace FT

variable {Loc₀ Loc₁ Ω : Type*} [DecidableEq Loc₀] [DecidableEq Loc₁] [DecidableEq Ω]

/-- **Witnesses one level down.** If the faulty locations `S` of the encoded circuit have pairwise
disjoint witnesses `w y ⊆ Φ` in bad families `fam y`, the bad truncated exRecs of `S` have
pairwise disjoint witnesses `W L ⊆ Φ`, each the union of the witnesses of `t + 1` locations of the
exRec of `L` (Trivedi, NAT3045 (2026), Part 3, §1.3, through
`FT.exists_disjoint_witness_truncBad`). -/
theorem exists_disjoint_witness_truncBad_compDisj (E : Loc₀ → Finset Loc₁) (t : ℕ)
    (l : List Loc₀) (hl : l.Nodup) (S : Finset Loc₁) (fam : Loc₁ → BadFamily Ω) (Φ : Finset Ω)
    (w : Loc₁ → Finset Ω) (hw : ∀ y ∈ S, w y ∈ fam y ∧ w y ⊆ Φ)
    (hwd : ∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → Disjoint (w y) (w y')) :
    ∃ W : Loc₀ → Finset Ω,
      (∀ L ∈ truncBad E t l S,
        W L ∈ BadFamily.compDisj ((E L).powersetCard (t + 1)) fam ∧ W L ⊆ Φ) ∧
      ∀ L ∈ truncBad E t l S, ∀ L' ∈ truncBad E t l S, L ≠ L' → Disjoint (W L) (W L') := by
  obtain ⟨g, hg, hd⟩ := exists_disjoint_witness_truncBad E t l hl S
  refine ⟨fun L => (g L).biUnion w, fun L hL => ⟨?_, ?_⟩, fun L hL L' hL' hne => ?_⟩
  · exact BadFamily.mem_compDisj_of (hg L hL).1 (fun i hi => (hw i ((hg L hL).2 hi)).1)
      fun i hi j hj hij => hwd i ((hg L hL).2 hi) j ((hg L hL).2 hj) hij
  · exact biUnion_subset.2 fun i hi => (hw i ((hg L hL).2 hi)).2
  · rw [disjoint_biUnion_left]
    intro i hi
    rw [disjoint_biUnion_right]
    intro j hj
    refine hwd i ((hg L hL).2 hi) j ((hg L' hL').2 hj) fun h => ?_
    exact disjoint_left.1 (hd L hL L' hL' hne) hi (h ▸ hj)

end FT

namespace FTQCLean.Tower

noncomputable section

namespace Gadgets

variable (G : Gadgets) (t : ℕ)

/-! ### The rate of one level -/

/-- The rate ratio `C(A, t + 1) p ^ t` of one level of the tower, `A = G.exRecBound`. -/
def levelRatio (p : ℝ) : ℝ := (G.exRecBound.choose (t + 1) : ℝ) * p ^ t

theorem levelRatio_nonneg {p : ℝ} (hp : 0 ≤ p) : 0 ≤ G.levelRatio t p :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _)

theorem levelRatio_mono {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    G.levelRatio t p ≤ G.levelRatio t q :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hpq t) (Nat.cast_nonneg _)

/-- One level more at the rate `p C(A, t + 1) p ^ t` multiplies the ratio by at most itself, for
`t ≥ 1` and a ratio at most `1`. -/
theorem levelRatio_mul_le (ht : 1 ≤ t) {p : ℝ} (hp : 0 ≤ p) (hc : G.levelRatio t p ≤ 1) :
    G.levelRatio t (p * G.levelRatio t p) ≤ G.levelRatio t p ^ 2 := by
  have ha0 := G.levelRatio_nonneg t hp
  have h : G.levelRatio t (p * G.levelRatio t p) = G.levelRatio t p * G.levelRatio t p ^ t := by
    rw [levelRatio, levelRatio, mul_pow]
    ring
  rw [h, sq]
  exact mul_le_mul_of_nonneg_left (pow_le_of_le_one ha0 hc (by omega)) ha0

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

/-! ### Effective faults and bad regions along the steps of unencoding -/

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

/-- **The logical failure event** of preparation and unencoding at level `n`: some location of
the logical circuit is effectively faulty after `n` level reductions. -/
def fail : (n : ℕ) → Finset (U.lev X n).circ.Loc → Prop
  | 0, Ψ => Ψ.Nonempty
  | n + 1, Φ => fail n (U.down t (U.lev X n) Φ)

/-- The failure event is decidable. -/
instance instDecidableFail : ∀ (n : ℕ) (Φ : Finset (U.lev X n).circ.Loc),
    Decidable (U.fail t X n Φ)
  | 0, Φ => inferInstanceAs (Decidable Φ.Nonempty)
  | n + 1, Φ => instDecidableFail n (U.down t (U.lev X n) Φ)

/-- **The bad region** of preparation and unencoding at level `n`: the output qubits whose copy
of the decoding gadget is effectively faulty at some level. -/
def region : (n : ℕ) → Finset (U.lev X n).circ.Loc → Finset O
  | 0, _ => ∅
  | n + 1, Φ => region n (U.down t (U.lev X n) Φ) ∪ U.copies (U.lev X n) Φ

/-! ### Bad families -/

/-- The `t + 1`-subsets of the extended rectangle of a location `x` of `X`, in `U.step X`. -/
def exFam (x : X.circ.Loc) : BadFamily (U.step X).circ.Loc :=
  ((G.exRec X.circ x).powersetCard (t + 1)).image fun f =>
    (f.map Function.Embedding.inl : Finset ((G.compile X.circ).Loc ⊕ O × U.frag.Loc))

/-- **The bad family of a logical location** at level `n`: the location itself at level `0`; at
level `n + 1`, the members at level `n` with every location replaced by `t + 1` locations of its
extended rectangle, pairwise disjoint (Gottesman, Section 14.3, Lemma 14.5 and Theorem 14.6; AGP
`quant-ph/0504218`, §5 and §9). -/
def failFam : (n : ℕ) → X.circ.Loc → BadFamily (U.lev X n).circ.Loc
  | 0, L => {({L} : Finset (U.lev X 0).circ.Loc)}
  | n + 1, L => (failFam n L).compDisj (U.exFam t (U.lev X n))

/-- **The bad family of an output qubit** at level `n`: the members at level `n` lifted along the
extended rectangles as in `failFam`, and the single locations of the copy of the decoding gadget
of the top level (Gottesman `1310.2984v3`, Section 6, lines 449–502; AGP `quant-ph/0504218`, the
decoding to the physical level). The extended rectangles of the copies at the lower levels
contain the error corrections that precede them, across the boundary between the encoded circuit
and the decoding gadget. -/
def regFam : (n : ℕ) → O → BadFamily (U.lev X n).circ.Loc
  | 0, _ => ∅
  | n + 1, o => (regFam n o).compDisj (U.exFam t (U.lev X n)) ∪
      univ.image fun y : U.frag.Loc =>
        ({Sum.inr (o, y)} : Finset ((G.compile (U.lev X n).circ).Loc ⊕ O × U.frag.Loc))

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

/-- **The failure event has a witness** in the bad family of some logical location. -/
theorem exists_not_avoiding_failFam : ∀ (n : ℕ) (Φ : Finset (U.lev X n).circ.Loc),
    U.fail t X n Φ → ∃ L, ¬ (U.failFam t X n L).Avoiding Φ
  | 0, _, ⟨L, hL⟩ => ⟨L, (BadFamily.not_avoiding_iff _ _).2
      ⟨{L}, mem_singleton_self _, singleton_subset_iff.2 hL⟩⟩
  | n + 1, Φ, h => by
    obtain ⟨L, hL⟩ := exists_not_avoiding_failFam n _ h
    exact ⟨L, not_avoiding_compDisj_exFam t hL⟩

/-- **The bad region has witnesses**: an output qubit in the bad region does not avoid its bad
family. -/
theorem not_avoiding_regFam : ∀ (n : ℕ) (Φ : Finset (U.lev X n).circ.Loc) (o : O),
    o ∈ U.region t X n Φ → ¬ (U.regFam t X n o).Avoiding Φ
  | 0, _, _, h => absurd h (notMem_empty _)
  | n + 1, Φ, o, h => by
    rcases mem_union.1 h with h | h
    · obtain ⟨f, hf, hfΦ⟩ := (BadFamily.not_avoiding_iff _ _).1
        (not_avoiding_compDisj_exFam t (not_avoiding_regFam n _ o h))
      exact (BadFamily.not_avoiding_iff _ _).2 ⟨f, mem_union_left _ hf, hfΦ⟩
    · simp only [copies, mem_filter] at h
      obtain ⟨y, hy⟩ := h.2
      exact (BadFamily.not_avoiding_iff _ _).2 ⟨_, mem_union_right _ (mem_image.2
        ⟨y, mem_univ _, rfl⟩), singleton_subset_iff.2 hy⟩

/-! ### Enumerators, uniformly in the level -/

variable (U X)

theorem enumerator_exFam_le (Y : OutCirc Out O) (x : Y.circ.Loc) {q : ℝ} (hq : 0 ≤ q) :
    (U.exFam t Y x).enumerator (fun _ => q) ≤ q * G.levelRatio t q :=
  (BadFamily.enumerator_image_map_le _ _ hq).trans
    (G.enumerator_powersetCard_exRec_le t Y.circ x hq)

/-- **The doubly exponential bound** (Gottesman, Theorem 14.6 with eq. (14.49); AGP
`quant-ph/0504218`, §5): for `t ≥ 1`, the bad family of a logical location at level `n` has
enumerator at most `q (C(A, t + 1) q ^ t) ^ (2 ^ n - 1)` at rate `q`, when
`C(A, t + 1) q ^ t ≤ 1`, `A = G.exRecBound`. -/
theorem enumerator_failFam_le (ht : 1 ≤ t) : ∀ (n : ℕ) (L : X.circ.Loc) {q : ℝ}, 0 ≤ q →
    G.levelRatio t q ≤ 1 →
      (U.failFam t X n L).enumerator (fun _ => q) ≤ q * G.levelRatio t q ^ (2 ^ n - 1)
  | 0, L, q, _, _ => by
    rw [failFam, BadFamily.enumerator_singleton, prod_const, pow_zero, Nat.sub_self, pow_zero,
      mul_one]
    exact le_of_eq (by convert pow_one q using 2; exact card_singleton (α := X.circ.Loc) L)
  | n + 1, L, q, hq, hc => by
    have ha0 := G.levelRatio_nonneg t hq
    set a := G.levelRatio t q with ha
    have hq' : 0 ≤ q * a := mul_nonneg hq ha0
    have hc2 := G.levelRatio_mul_le t ht hq hc
    have hc' : G.levelRatio t (q * a) ≤ 1 :=
      hc2.trans (pow_le_one₀ ha0 hc)
    have hexp : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
      have := Nat.one_le_two_pow (n := n)
      rw [pow_succ]
      omega
    calc (U.failFam t X (n + 1) L).enumerator (fun _ => q)
        ≤ (U.failFam t X n L).enumerator
            fun i => (U.exFam t (U.lev X n) i).enumerator fun _ => q :=
          BadFamily.enumerator_compDisj_le _ _ fun _ => hq
      _ ≤ (U.failFam t X n L).enumerator fun _ => q * a :=
          BadFamily.enumerator_mono _ (fun _ => BadFamily.enumerator_nonneg _ fun _ => hq)
            fun i => U.enumerator_exFam_le t _ i hq
      _ ≤ q * a * G.levelRatio t (q * a) ^ (2 ^ n - 1) :=
          enumerator_failFam_le ht n L hq' hc'
      _ ≤ q * a * (a ^ 2) ^ (2 ^ n - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (G.levelRatio_nonneg t hq') hc2 _) hq'
      _ = q * a ^ (2 ^ (n + 1) - 1) := by rw [hexp, ← pow_mul]; ring

/-- **The bad family of an output qubit** at level `n` has enumerator at most
`|U| q ∑_{j < n} (C(A, t + 1) q ^ t) ^ j` at rate `q`, `|U|` the number of locations of the
decoding gadget, when `C(A, t + 1) q ^ t ≤ 1`. -/
theorem enumerator_regFam_le : ∀ (n : ℕ) (o : O) {q : ℝ}, 0 ≤ q → G.levelRatio t q ≤ 1 →
    (U.regFam t X n o).enumerator (fun _ => q) ≤
      Fintype.card U.frag.Loc * (q * ∑ j ∈ range n, G.levelRatio t q ^ j)
  | 0, o, q, _, _ => by simp [regFam]
  | n + 1, o, q, hq, hc => by
    have ha0 := G.levelRatio_nonneg t hq
    set a := G.levelRatio t q with ha
    have hq' : 0 ≤ q * a := mul_nonneg hq ha0
    have hqa : q * a ≤ q := mul_le_of_le_one_right hq hc
    have hmono : G.levelRatio t (q * a) ≤ a := G.levelRatio_mono t hq' hqa
    have hsing : BadFamily.enumerator (univ.image fun y : U.frag.Loc =>
        ({Sum.inr (o, y)} : Finset ((G.compile (U.lev X n).circ).Loc ⊕ O × U.frag.Loc)))
          (fun _ => q) ≤ Fintype.card U.frag.Loc * q := by
      unfold BadFamily.enumerator
      refine (sum_image_le_of_nonneg fun h _ => prod_nonneg fun _ _ => hq).trans (le_of_eq ?_)
      simp [sum_const, card_univ]
    have hlow : ((U.regFam t X n o).compDisj (U.exFam t (U.lev X n))).enumerator (fun _ => q) ≤
        Fintype.card U.frag.Loc * (q * a * ∑ j ∈ range n, a ^ j) :=
      calc ((U.regFam t X n o).compDisj (U.exFam t (U.lev X n))).enumerator (fun _ => q)
          ≤ (U.regFam t X n o).enumerator
              fun i => (U.exFam t (U.lev X n) i).enumerator fun _ => q :=
            BadFamily.enumerator_compDisj_le _ _ fun _ => hq
        _ ≤ (U.regFam t X n o).enumerator fun _ => q * a :=
            BadFamily.enumerator_mono _ (fun _ => BadFamily.enumerator_nonneg _ fun _ => hq)
              fun i => U.enumerator_exFam_le t _ i hq
        _ ≤ Fintype.card U.frag.Loc * (q * a * ∑ j ∈ range n, G.levelRatio t (q * a) ^ j) :=
            enumerator_regFam_le n o hq' (hmono.trans hc)
        _ ≤ Fintype.card U.frag.Loc * (q * a * ∑ j ∈ range n, a ^ j) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (sum_le_sum fun j _ => pow_le_pow_left₀ (G.levelRatio_nonneg t hq') hmono j) hq')
              (Nat.cast_nonneg _)
    calc (U.regFam t X (n + 1) o).enumerator (fun _ => q)
        ≤ ((U.regFam t X n o).compDisj (U.exFam t (U.lev X n))).enumerator (fun _ => q) +
            BadFamily.enumerator (univ.image fun y : U.frag.Loc =>
              ({Sum.inr (o, y)} : Finset ((G.compile (U.lev X n).circ).Loc ⊕ O × U.frag.Loc)))
              (fun _ => q) :=
          BadFamily.enumerator_sum_le _ _ fun _ => hq
      _ ≤ Fintype.card U.frag.Loc * (q * a * ∑ j ∈ range n, a ^ j) +
            Fintype.card U.frag.Loc * q := add_le_add hlow hsing
      _ = Fintype.card U.frag.Loc * (q * ∑ j ∈ range (n + 1), a ^ j) := by
          have h : ∑ j ∈ range (n + 1), a ^ j = (∑ j ∈ range n, a ^ j) * a + 1 := by
            rw [sum_range_succ', sum_mul]
            simp [pow_succ]
          rw [h]
          ring

/-- **The bad family of every output qubit has enumerator at most `2 |U| q`** at rate `q`, at
every level `n`, when `C(A, t + 1) q ^ t ≤ 1/2`, `A = G.exRecBound` (Gottesman `1310.2984v3`,
Section 6, line 455: the error rate per physical qubit of the unencoded block is bounded by a
constant times `p`; FGL `1808.03821`, Lemma 5). -/
theorem enumerator_regFam_le_two_mul (n : ℕ) (o : O) {q : ℝ} (hq : 0 ≤ q)
    (hc : G.levelRatio t q ≤ 1 / 2) :
    (U.regFam t X n o).enumerator (fun _ => q) ≤ 2 * Fintype.card U.frag.Loc * q := by
  have ha0 := G.levelRatio_nonneg t hq
  refine (U.enumerator_regFam_le t X n o hq (hc.trans (by norm_num))).trans ?_
  have hsum : ∑ j ∈ range n, G.levelRatio t q ^ j ≤ 2 :=
    (sum_le_sum fun j _ => pow_le_pow_left₀ ha0 hc j).trans (sum_geometric_two_le n)
  calc (Fintype.card U.frag.Loc : ℝ) * (q * ∑ j ∈ range n, G.levelRatio t q ^ j)
      ≤ Fintype.card U.frag.Loc * (q * 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hq) (Nat.cast_nonneg _)
    _ = 2 * Fintype.card U.frag.Loc * q := by ring

/-! ### Disjoint locations of the output qubits -/

/-- **The qubits that belong to an output qubit** at level `n`: the output qubit itself at level
`0`; at level `n + 1`, the qubits of the encoded part that belong to the qubits of level `n` that
belong to it (`Gadgets.ownEnc`), and the qubits of its copy of the decoding gadget. -/
def own : (n : ℕ) → O → (U.lev X n).circ.Q → Prop
  | 0, o, q => q = X.out o
  | n + 1, o, q => Sum.elim (G.ownEnc (U.lev X n).circ (own n o)) (fun x => x.1 = o)
      (q : (G.compile (U.lev X n).circ).Q ⊕ O × (G.B ⊕ U.UAnc))

/-- **The locations of an output qubit** at level `n`: none at level `0`; at level `n + 1`, the
extended rectangles of its locations of level `n`, and its copy of the decoding gadget. -/
def locO : (n : ℕ) → O → Finset (U.lev X n).circ.Loc
  | 0, _ => ∅
  | n + 1, o => (((locO n o).biUnion (G.exRec (U.lev X n).circ)).map Function.Embedding.inl :
      Finset ((G.compile (U.lev X n).circ).Loc ⊕ O × U.frag.Loc)) ∪
      univ.image fun y => Sum.inr (o, y)

theorem own_out : ∀ (n : ℕ) (o : O), U.own X n o ((U.lev X n).out o)
  | 0, _ => rfl
  | n + 1, o => by
    have h : (U.lev X (n + 1)).out o = .inr (o, .inr U.out) := U.step_out _ o
    simp only [own, h]
    exact rfl

theorem own_unique : ∀ (n : ℕ) (o o' : O) (q : (U.lev X n).circ.Q),
    U.own X n o q → U.own X n o' q → o = o'
  | 0, _, _, _, h, h' => X.out.injective (h.symm.trans h')
  | n + 1, o, o', q, h, h' => by
    rcases q with ((⟨q, b⟩ | ⟨L, a | ⟨j, e⟩⟩) | ⟨o'', u⟩)
    · exact own_unique n o o' q h h'
    · exact own_unique n o o' _ (h ⟨0, Kind.arity_pos _⟩) (h' ⟨0, Kind.arity_pos _⟩)
    · obtain ⟨i, hi, h⟩ := h
      obtain ⟨i', hi', h'⟩ := h'
      obtain rfl : i = i' := Fin.ext (hi.trans hi'.symm)
      exact own_unique n o o' _ h h'
    · exact h.symm.trans h'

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

theorem own_of_mem_locO : ∀ (n : ℕ) (o : O) (x : (U.lev X n).circ.Loc), x ∈ U.locO X n o →
    ∀ i, U.own X n o (((U.lev X n).circ.frag.op x).qubit i)
  | 0, _, _, hx, _ => absurd hx (notMem_empty _)
  | n + 1, o, x, hx, i => by
    rcases mem_union.1 hx with hx | hx
    · obtain ⟨z, hz, rfl⟩ := mem_map.1 hx
      obtain ⟨L, hL, hzL⟩ := mem_biUnion.1 hz
      exact G.ownEnc_encOp (own_of_mem_locO n o L hL) hzL i
    · obtain ⟨y, -, rfl⟩ := mem_image.1 hx
      exact U.elim_ownEnc_copy _ (U.own_out X n o) y i

/-- **The locations of distinct output qubits are disjoint.** -/
theorem disjoint_locO (n : ℕ) {o o' : O} (h : o ≠ o') :
    Disjoint (U.locO X n o) (U.locO X n o') :=
  disjoint_left.2 fun x hx hx' => h (U.own_unique X n o o' _
    (U.own_of_mem_locO X n o x hx ⟨0, Kind.arity_pos _⟩)
    (U.own_of_mem_locO X n o' x hx' ⟨0, Kind.arity_pos _⟩))

/-- The members of the bad family of an output qubit lie in its locations. -/
theorem regFam_subset : ∀ (n : ℕ) (o : O), ∀ f ∈ U.regFam t X n o, f ⊆ U.locO X n o
  | 0, _, _, hf => absurd hf (notMem_empty _)
  | n + 1, o, f, hf => by
    rcases mem_union.1 hf with hf | hf
    · refine BadFamily.subset_of_mem_compDisj (fun g hg x hx h hh => ?_) f hf
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hh
      intro z hz
      obtain ⟨w, hw, rfl⟩ := mem_map.1 hz
      exact mem_union_left _ (mem_map_of_mem _ (mem_biUnion.2
        ⟨x, regFam_subset n o g hg hx, (mem_powersetCard.1 hk).1 hw⟩))
    · obtain ⟨y, -, rfl⟩ := mem_image.1 hf
      exact singleton_subset_iff.2 (mem_union_right _ (mem_image.2 ⟨y, mem_univ _, rfl⟩))

/-- **The unencoding gadget of preparation and unencoding at level `n`** (link 7 of the
constant-overhead chain; Gottesman `1310.2984v3`, Section 6, lines 449–502; FGL `1808.03821`,
Lemma 5): the output qubit `o` has the locations `locO` and the bad family `regFam`. -/
def unencodeGadget (n : ℕ) : CircuitMemory.UnencodeGadget (U.lev X n).circ.Loc O where
  loc := U.locO X n
  bad := U.regFam t X n
  bad_subset := U.regFam_subset t X n
  disjoint _ _ h := U.disjoint_locO X n h

/-- The bad region is contained in the bad region of the unencoding gadget. -/
theorem region_subset (n : ℕ) (Φ : Finset (U.lev X n).circ.Loc) :
    U.region t X n Φ ⊆ (U.unencodeGadget t X n).region Φ :=
  fun o ho => mem_filter.2 ⟨mem_univ _, not_avoiding_regFam t n Φ o ho⟩

end Unenc

end Gadgets

end

end FTQCLean.Tower
