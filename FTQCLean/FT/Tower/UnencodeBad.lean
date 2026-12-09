/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Unencode
import FTQCLean.FT.ConstantOverheadAncilla
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Bad families of the unencoder, uniformly in the level

The output qubit of the level-`n` unencoder (`FT/Tower/Unencode.lean`) can carry an error only if
the decoding gadget is bad at some level: at the bottom level, where it is run on physical qubits,
one fault suffices; at level `s ≥ 1`, where it is simulated by `G.compile^[s]`, one of its
locations must be effectively faulty after `s` level reductions, an event whose weight is at most
`p (C(A, t + 1) p ^ t) ^ s` (Gottesman, `arXiv:1310.2984v3`, Section 6, lines 449–502;
Aliferis–Gottesman–Preskill, `quant-ph/0504218`, §5 and the decoding to the physical level). The
sum over the levels is a geometric series, at most `2 |U| p` when `C(A, t + 1) p ^ t ≤ 1/2`,
independently of `n`. This file defines these bad families with the counting of the library and
assembles them into the interface `CircuitMemory.UnencodeGadget` of link 7 of the
constant-overhead chain (`docs/coverage/constant_overhead.md`).

The effective fault path after `n` level reductions is `Gadgets.effFaults`, the iterate of the
truncation `FT.truncBad` along the extended rectangles of the tower (the bad sets of
`Gadgets.levelReduces_compile_of_frame`). Its locations have pairwise disjoint witnesses in the
physical fault path, each a member of the recursive bad family `Gadgets.badTree`: `t + 1`
locations of the extended rectangle, with pairwise disjoint witnesses of their own
(`BadFamily.compDisj`, the substitution of He–Nguyen–Pattison, `2508.08246v2`, Definition 2.7,
restricted to disjoint inner members, whose enumerator obeys Proposition 2.8 without a
disjointness hypothesis).

## Main definitions

* `BadFamily.compDisj`: substitution with pairwise disjoint inner members.
* `FTQCLean.Tower.Gadgets.badTree`: the bad family of a location of `C` in `G.compile^[n] C`.
* `FTQCLean.Tower.Gadgets.effFaults`: the effective fault path of `C` after `n` level reductions.
* `FTQCLean.Tower.Gadgets.Unenc.unencFam`: the bad family of the level-`n` unencoder, the union
  over the levels `s < n` of the bad families of the locations of the decoding gadget simulated
  at level `s`.
* `FTQCLean.Tower.Gadgets.Unenc.unencodeGadget`: the interface `CircuitMemory.UnencodeGadget`
  of preparation and unencoding at level `n`, one copy of `unencFam` per designated output qubit.

## Main statements

* `BadFamily.enumerator_compDisj_le`: HNP Proposition 2.8 for `compDisj`.
* `FTQCLean.Tower.Gadgets.exists_disjoint_badTree`: the locations of `effFaults` have pairwise
  disjoint witnesses in the physical fault path, members of `badTree`.
* `FTQCLean.Tower.Gadgets.enumerator_badTree_le`: `enum (badTree n L) ≤ p (C(A, t + 1) p ^ t) ^ n`
  with `A = G.exRecBound`, when `C(A, t + 1) p ^ t ≤ 1`.
* `FTQCLean.Tower.Gadgets.Unenc.not_avoiding_unencFam_of_mem_effFaults`: a location of the
  decoding gadget that is effectively faulty at some level makes the unencoder's bad family
  unavoided.
* `FTQCLean.Tower.Gadgets.Unenc.enumerator_bad_unencodeGadget_le`: every output qubit's bad
  family has enumerator at most `2 |U| p` at rate `p`, for `C(A, t + 1) p ^ t ≤ 1/2`, at every
  level `n`.
* `FTQCLean.Tower.Gadgets.Unenc.mem_region_of_mem_effFaults`: an output qubit whose decoding
  gadget is effectively faulty at some level lies in the bad region.

**Scope restriction (unencoding semantics):** this file is the counting half of the unencoding
step. That the output error of the unencoded block vanishes outside the bad region, on the event
that the logical computation succeeds, is not proved here; it is stated, with what it needs, in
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
    fun c => f.attach.biUnion fun i => c i.1 i.2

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
          fun c => f.attach.biUnion fun i => c i.1 i.2), ∏ j ∈ h, p j
      ≤ ∑ f ∈ F, ∑ h ∈ ((f.pi G).filter (PairDisj f)).image
          (fun c => f.attach.biUnion fun i => c i.1 i.2), ∏ j ∈ h, p j :=
        sum_biUnion_le_sum_of_nonneg F _ _ hprod_nonneg
    _ ≤ ∑ f ∈ F, ∑ c ∈ (f.pi G).filter (PairDisj f),
          ∏ j ∈ f.attach.biUnion (fun i => c i.1 i.2), p j :=
        sum_le_sum fun f _ => sum_image_le_of_nonneg fun h _ => hprod_nonneg h
    _ = ∑ f ∈ F, ∑ c ∈ (f.pi G).filter (PairDisj f), ∏ i ∈ f.attach, ∏ j ∈ c i.1 i.2, p j := by
        refine sum_congr rfl fun f _ => sum_congr rfl fun c hc => ?_
        rw [prod_biUnion]
        intro i₁ _ i₂ _ hne
        exact (mem_filter.1 hc).2 _ _ _ _ fun h => hne (Subtype.ext h)
    _ ≤ ∑ f ∈ F, ∑ c ∈ f.pi G, ∏ i ∈ f.attach, ∏ j ∈ c i.1 i.2, p j :=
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
    · rw [copies, mem_filter] at h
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
    simp [failFam, BadFamily.enumerator_singleton]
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

end Unenc

end Gadgets

end

end FTQCLean.Tower
