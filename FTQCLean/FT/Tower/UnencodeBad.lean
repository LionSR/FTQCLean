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

variable (G : Gadgets) {Out : Type} (t : ℕ)

/-! ### Bad families of the tower -/

/-- **The bad family of a location `L` of `C` in `G.compile^[n] C`**: at level `0` the location
itself; at level `n + 1`, `t + 1` locations of the extended rectangle of `L` in `G.compile C`,
with pairwise disjoint members of their own bad families (Gottesman, Section 14.3, Lemma 14.5 and
Theorem 14.6; AGP `quant-ph/0504218`, §5 and §9). -/
def badTree : (n : ℕ) → (C : Circ Out) → C.Loc → BadFamily (G.compile^[n] C).Loc
  | 0, _, L => {{L}}
  | n + 1, C, L =>
    BadFamily.compDisj ((G.exRec C L).powersetCard (t + 1)) (badTree n (G.compile C))

/-- **The effective fault path after `n` level reductions**: the physical fault path `Φ` of
`G.compile^[n] C`, truncated `n` times along the extended rectangles (`FT.truncBad`, the bad set
of `Gadgets.levelReduces_compile_of_frame`). -/
def effFaults : (n : ℕ) → (C : Circ Out) → Finset (G.compile^[n] C).Loc → Finset C.Loc
  | 0, _, Φ => Φ
  | n + 1, C, Φ => FT.truncBad (G.exRec C) t C.frag.order (effFaults n (G.compile C) Φ)

/-- **The effectively faulty locations have disjoint physical witnesses** in their bad families:
for every location `L` of `C` in the effective fault path after `n` level reductions, a member
`W L` of `badTree n L` contained in the physical fault path, the `W L` pairwise disjoint. -/
theorem exists_disjoint_badTree : ∀ (n : ℕ) (C : Circ Out) (Φ : Finset (G.compile^[n] C).Loc),
    ∃ W : C.Loc → Finset (G.compile^[n] C).Loc,
      (∀ L ∈ G.effFaults t n C Φ, W L ∈ G.badTree t n C L ∧ W L ⊆ Φ) ∧
      ∀ L ∈ G.effFaults t n C Φ, ∀ L' ∈ G.effFaults t n C Φ, L ≠ L' → Disjoint (W L) (W L')
  | 0, _, _ => ⟨fun L => {L}, fun _ hL => ⟨mem_singleton_self _, singleton_subset_iff.2 hL⟩,
      fun _ _ _ _ h => disjoint_singleton.2 h⟩
  | n + 1, C, Φ => by
    obtain ⟨w, hw, hwd⟩ := exists_disjoint_badTree n (G.compile C) Φ
    exact FT.exists_disjoint_witness_truncBad_compDisj (G.exRec C) t C.frag.order C.frag.nodup
      _ _ Φ w hw hwd

/-- An effectively faulty location after `n` level reductions does not avoid its bad family. -/
theorem not_avoiding_badTree_of_mem_effFaults {n : ℕ} {C : Circ Out}
    {Φ : Finset (G.compile^[n] C).Loc} {L : C.Loc} (hL : L ∈ G.effFaults t n C Φ) :
    ¬ (G.badTree t n C L).Avoiding Φ := by
  obtain ⟨W, hW, -⟩ := G.exists_disjoint_badTree t n C Φ
  exact (BadFamily.not_avoiding_iff _ _).2 ⟨W L, (hW L hL).1, (hW L hL).2⟩

/-- The rate ratio `C(A, t + 1) p ^ t` of one level of the tower, `A = G.exRecBound`. -/
def levelRatio (p : ℝ) : ℝ := (G.exRecBound.choose (t + 1) : ℝ) * p ^ t

/-- **The enumerator of the bad family of a location at level `n`** is at most
`p (C(A, t + 1) p ^ t) ^ n` at rate `p`, when `C(A, t + 1) p ^ t ≤ 1`, with `A = G.exRecBound`,
whatever the circuit (Gottesman, Theorem 14.6 with eq. (14.49); AGP `quant-ph/0504218`, §5). -/
theorem enumerator_badTree_le {p : ℝ} (hp : 0 ≤ p) (hc : G.levelRatio t p ≤ 1) :
    ∀ (n : ℕ) (C : Circ Out) (L : C.Loc),
      (G.badTree t n C L).enumerator (fun _ => p) ≤ p * G.levelRatio t p ^ n
  | 0, C, L => by
    rw [badTree, BadFamily.enumerator_singleton, prod_const, pow_zero, mul_one]
    exact le_of_eq (by convert pow_one p using 2; exact card_singleton (α := C.Loc) L)
  | n + 1, C, L => by
    have ha0 : 0 ≤ G.levelRatio t p := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _)
    set a := G.levelRatio t p with ha
    have he0 : 0 ≤ p * a ^ n := mul_nonneg hp (pow_nonneg ha0 _)
    have hcount : ∀ s : Finset (G.compile C).Loc,
        BadFamily.enumerator (s.powersetCard (t + 1)) (fun _ => p * a ^ n) =
          ((#s).choose (t + 1) : ℝ) * (p * a ^ n) ^ (t + 1) := by
      intro s
      unfold BadFamily.enumerator
      rw [sum_congr rfl fun f hf => by rw [prod_const, (mem_powersetCard.1 hf).2], sum_const,
        card_powersetCard, nsmul_eq_mul]
    calc (G.badTree t (n + 1) C L).enumerator (fun _ => p)
        ≤ BadFamily.enumerator ((G.exRec C L).powersetCard (t + 1))
            fun i => (G.badTree t n (G.compile C) i).enumerator fun _ => p :=
          BadFamily.enumerator_compDisj_le _ _ fun _ => hp
      _ ≤ BadFamily.enumerator ((G.exRec C L).powersetCard (t + 1)) fun _ => p * a ^ n :=
          BadFamily.enumerator_mono _ (fun _ => BadFamily.enumerator_nonneg _ fun _ => hp)
            fun i => enumerator_badTree_le hp hc n (G.compile C) i
      _ = ((#(G.exRec C L)).choose (t + 1) : ℝ) * (p * a ^ n) ^ (t + 1) := hcount _
      _ ≤ (G.exRecBound.choose (t + 1) : ℝ) * (p * a ^ n) ^ (t + 1) :=
          mul_le_mul_of_nonneg_right
            (Nat.cast_le.2 (Nat.choose_le_choose _ (G.card_exRec_le C L)))
            (pow_nonneg he0 _)
      _ = p * a * (a ^ n) ^ (t + 1) := by rw [ha, levelRatio]; ring
      _ ≤ p * a * a ^ n := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hp ha0)
          rw [← pow_mul]
          exact pow_le_pow_of_le_one ha0 hc (Nat.le_mul_of_pos_right n (Nat.succ_pos t))
      _ = p * a ^ (n + 1) := by ring

/-- **The doubly exponential bound** for `t ≥ 1`: the enumerator of the bad family of a location
at level `n` is at most `p (C(A, t + 1) p ^ t) ^ (2 ^ n - 1)` at rate `p`, when
`C(A, t + 1) p ^ t ≤ 1` (Gottesman, Theorem 14.6 with eq. (14.49); AGP `quant-ph/0504218`, §5:
`ε^(n) ≤ ε₀ (ε / ε₀) ^ (2 ^ n)`). -/
theorem enumerator_badTree_le_two_pow (ht : 1 ≤ t) {p : ℝ} (hp : 0 ≤ p)
    (hc : G.levelRatio t p ≤ 1) : ∀ (n : ℕ) (C : Circ Out) (L : C.Loc),
      (G.badTree t n C L).enumerator (fun _ => p) ≤ p * G.levelRatio t p ^ (2 ^ n - 1)
  | 0, C, L => (G.enumerator_badTree_le t hp hc 0 C L).trans (le_of_eq (by simp))
  | n + 1, C, L => by
    have ha0 : 0 ≤ G.levelRatio t p := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _)
    set a := G.levelRatio t p with ha
    set m := 2 ^ n - 1 with hm
    have he0 : 0 ≤ p * a ^ m := mul_nonneg hp (pow_nonneg ha0 _)
    have hcount : ∀ s : Finset (G.compile C).Loc,
        BadFamily.enumerator (s.powersetCard (t + 1)) (fun _ => p * a ^ m) =
          ((#s).choose (t + 1) : ℝ) * (p * a ^ m) ^ (t + 1) := by
      intro s
      unfold BadFamily.enumerator
      rw [sum_congr rfl fun f hf => by rw [prod_const, (mem_powersetCard.1 hf).2], sum_const,
        card_powersetCard, nsmul_eq_mul]
    have hexp : 2 ^ (n + 1) - 1 = 2 * m + 1 := by
      have := Nat.one_le_two_pow (n := n)
      rw [hm, pow_succ]
      omega
    calc (G.badTree t (n + 1) C L).enumerator (fun _ => p)
        ≤ BadFamily.enumerator ((G.exRec C L).powersetCard (t + 1))
            fun i => (G.badTree t n (G.compile C) i).enumerator fun _ => p :=
          BadFamily.enumerator_compDisj_le _ _ fun _ => hp
      _ ≤ BadFamily.enumerator ((G.exRec C L).powersetCard (t + 1)) fun _ => p * a ^ m :=
          BadFamily.enumerator_mono _ (fun _ => BadFamily.enumerator_nonneg _ fun _ => hp)
            fun i => enumerator_badTree_le_two_pow ht hp hc n (G.compile C) i
      _ = ((#(G.exRec C L)).choose (t + 1) : ℝ) * (p * a ^ m) ^ (t + 1) := hcount _
      _ ≤ (G.exRecBound.choose (t + 1) : ℝ) * (p * a ^ m) ^ (t + 1) :=
          mul_le_mul_of_nonneg_right
            (Nat.cast_le.2 (Nat.choose_le_choose _ (G.card_exRec_le C L)))
            (pow_nonneg he0 _)
      _ = p * a * a ^ (m * (t + 1)) := by rw [ha, levelRatio, pow_mul]; ring
      _ ≤ p * a * a ^ (2 * m) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hp ha0)
          have h2 : 2 * m ≤ m * (t + 1) := by
            rw [mul_comm 2 m]
            exact Nat.mul_le_mul_left m (by omega)
          exact pow_le_pow_of_le_one ha0 hc h2
      _ = p * a ^ (2 ^ (n + 1) - 1) := by rw [hexp]; ring

/-! ### The bad family of the unencoder -/

namespace Unenc

variable {G} (U : G.Unenc)

/-- The bad family of the decoding gadget simulated at level `s`: some location of the gadget has
a faulty member of its bad family in `G.compile^[s] U.circ`. -/
def stageFam (s : ℕ) : BadFamily (G.compile^[s] U.circ).Loc :=
  univ.biUnion fun L => G.badTree t s U.circ L

/-- **The bad family of the level-`n` unencoder**: the union over the levels `s < n` of the bad
families of the decoding gadget simulated at level `s` (Gottesman `1310.2984v3`, Section 6,
lines 449–502; AGP `quant-ph/0504218`, decoding to the physical level). -/
def unencFam : (n : ℕ) → BadFamily (U.unencoder n).frag.Loc
  | 0 => ∅
  | n + 1 => ((U.stageFam t n).image fun f => f.map Function.Embedding.inl) ∪
      ((unencFam n).image fun f => f.map Function.Embedding.inr)

/-- The locations of the decoding gadget simulated at level `s` in the unencoder of level
`s + k + 1`. -/
def stageEmb (s : ℕ) : (k : ℕ) → (G.compile^[s] U.circ).Loc ↪ (U.unencoder (s + k + 1)).frag.Loc
  | 0 => Function.Embedding.inl
  | k + 1 => (stageEmb s k).trans Function.Embedding.inr

theorem map_stageEmb_mem_unencFam {s : ℕ} {f : Finset (G.compile^[s] U.circ).Loc}
    (hf : f ∈ U.stageFam t s) : ∀ k, f.map (U.stageEmb s k) ∈ U.unencFam t (s + k + 1)
  | 0 => mem_union_left _ (mem_image.2 ⟨f, hf, rfl⟩)
  | k + 1 => mem_union_right _ (mem_image.2 ⟨_, map_stageEmb_mem_unencFam hf k, by
      exact map_map _ _ _⟩)

/-- **An effectively faulty decoding gadget makes the unencoder bad**: if a location of the
decoding gadget is in the effective fault path, after `s` level reductions, of a fault path `Ψ`
of its level-`s` simulation, and `Ψ` lies in the fault path `Φ` of the unencoder, then `Φ` does
not avoid the bad family of the unencoder. -/
theorem not_avoiding_unencFam_of_mem_effFaults {s k : ℕ} {Ψ : Finset (G.compile^[s] U.circ).Loc}
    {Φ : Finset (U.unencoder (s + k + 1)).frag.Loc} (hΨ : Ψ.map (U.stageEmb s k) ⊆ Φ)
    {L : U.circ.Loc} (hL : L ∈ G.effFaults t s U.circ Ψ) :
    ¬ (U.unencFam t (s + k + 1)).Avoiding Φ := by
  obtain ⟨W, hW, -⟩ := G.exists_disjoint_badTree t s U.circ Ψ
  refine (BadFamily.not_avoiding_iff _ _).2 ⟨(W L).map (U.stageEmb s k),
    U.map_stageEmb_mem_unencFam t (mem_biUnion.2 ⟨L, mem_univ _, (hW L hL).1⟩) k, ?_⟩
  exact (map_subset_map.2 (hW L hL).2).trans hΨ

theorem enumerator_stageFam_le {p : ℝ} (hp : 0 ≤ p) (hc : G.levelRatio t p ≤ 1) (s : ℕ) :
    (U.stageFam t s).enumerator (fun _ => p) ≤
      Fintype.card U.frag.Loc * (p * G.levelRatio t p ^ s) := by
  refine (BadFamily.enumerator_biUnion_le _ _ fun _ => hp).trans ?_
  refine (sum_le_sum fun L _ => G.enumerator_badTree_le t hp hc s U.circ L).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]
  rfl

/-- **The enumerator of the bad family of the level-`n` unencoder** is at most
`|U| ∑_{s < n} p (C(A, t + 1) p ^ t) ^ s` at rate `p`, `|U|` the number of locations of the
decoding gadget. -/
theorem enumerator_unencFam_le {p : ℝ} (hp : 0 ≤ p) (hc : G.levelRatio t p ≤ 1) :
    ∀ n, (U.unencFam t n).enumerator (fun _ => p) ≤
      Fintype.card U.frag.Loc * ∑ s ∈ range n, p * G.levelRatio t p ^ s
  | 0 => by simp [unencFam]
  | n + 1 => by
    refine (BadFamily.enumerator_sum_le _ _ fun _ => hp).trans ?_
    rw [sum_range_succ, mul_add, add_comm]
    exact add_le_add
      ((BadFamily.enumerator_image_map_le _ _ hp).trans (enumerator_unencFam_le hp hc n))
      ((BadFamily.enumerator_image_map_le _ _ hp).trans (U.enumerator_stageFam_le t hp hc n))

/-- **The enumerator of the bad family of the unencoder is at most `2 |U| p`**, at every level
`n`, when `C(A, t + 1) p ^ t ≤ 1/2` with `A = G.exRecBound` (Gottesman `1310.2984v3`,
Section 6, line 455: the error rate per physical qubit of the unencoded block is bounded by a
constant times `p`; FGL `1808.03821`, Lemma 5). -/
theorem enumerator_unencFam_le_two_mul {p : ℝ} (hp : 0 ≤ p) (hc : G.levelRatio t p ≤ 1 / 2)
    (n : ℕ) :
    (U.unencFam t n).enumerator (fun _ => p) ≤ 2 * Fintype.card U.frag.Loc * p := by
  have ha0 : 0 ≤ G.levelRatio t p := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _)
  refine (U.enumerator_unencFam_le t hp (hc.trans (by norm_num)) n).trans ?_
  have hsum : ∑ s ∈ range n, p * G.levelRatio t p ^ s ≤ 2 * p := by
    rw [← mul_sum, mul_comm 2 p]
    refine mul_le_mul_of_nonneg_left ((sum_le_sum fun s _ => ?_).trans
      (sum_geometric_two_le n)) hp
    exact pow_le_pow_left₀ ha0 hc s
  calc (Fintype.card U.frag.Loc : ℝ) * ∑ s ∈ range n, p * G.levelRatio t p ^ s
      ≤ Fintype.card U.frag.Loc * (2 * p) :=
        mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
    _ = 2 * Fintype.card U.frag.Loc * p := by ring

/-! ### The unencoding gadget of preparation and unencoding -/

variable (C₀ : Circ Out) {O : Type} [Fintype O] [DecidableEq O] (oq : O ↪ C₀.Q)

/-- The locations of the unencoder of the designated output qubit `o` in `prepUnenc`. -/
def locOf (n : ℕ) (o : O) : (U.unencoder n).frag.Loc ↪ (U.prepUnenc C₀ oq n).Loc :=
  ⟨fun x => .inr (o, x), fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2⟩

/-- **The unencoding gadget of preparation and unencoding at level `n`** (link 7 of the
constant-overhead chain; Gottesman `1310.2984v3`, Section 6, lines 449–502; FGL `1808.03821`,
Lemma 5): the output qubit `o` has the locations of its own unencoder and the bad family
`unencFam` of the level-`n` unencoder on them. -/
def unencodeGadget (n : ℕ) : CircuitMemory.UnencodeGadget (U.prepUnenc C₀ oq n).Loc O where
  loc o := univ.map (U.locOf C₀ oq n o)
  bad o := (U.unencFam t n).image fun f => f.map (U.locOf C₀ oq n o)
  bad_subset o f hf := by
    obtain ⟨g, _, rfl⟩ := mem_image.1 hf
    exact map_subset_map.2 (subset_univ _)
  disjoint o o' h := by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨a, _, rfl⟩ := mem_map.1 hx
    obtain ⟨b, _, hb⟩ := mem_map.1 hx'
    exact h (Prod.mk.inj (Sum.inr.inj hb)).1.symm

/-- **The bad family of every output qubit has enumerator at most `2 |U| p`** at rate `p`, at
every level `n`, when `C(A, t + 1) p ^ t ≤ 1/2` with `A = G.exRecBound`: the hypothesis `henum`
of `CircuitMemory.UnencodeGadget.ancillaQuality` with the constant `c = 2 |U|`, independent of
`n` (Gottesman `1310.2984v3`, Section 6, line 455; FGL `1808.03821`, Lemma 5). -/
theorem enumerator_bad_unencodeGadget_le {p : ℝ} (hp : 0 ≤ p) (hc : G.levelRatio t p ≤ 1 / 2)
    (n : ℕ) (o : O) :
    ((U.unencodeGadget t C₀ oq n).bad o).enumerator (fun _ => p) ≤
      2 * Fintype.card U.frag.Loc * p :=
  (BadFamily.enumerator_image_map_le _ _ hp).trans (U.enumerator_unencFam_le_two_mul t hp hc n)

/-- **An output qubit whose decoding gadget is effectively faulty at some level is in the bad
region**: if a location of the decoding gadget is in the effective fault path, after `s` level
reductions, of a fault path `Ψ` of its level-`s` simulation in the unencoder of `o`, and `Ψ` lies
in the fault path `Φ` of preparation and unencoding at level `s + k + 1`, then `o` is in the bad
region of `Φ`. -/
theorem mem_region_of_mem_effFaults {s k : ℕ} {o : O} {Ψ : Finset (G.compile^[s] U.circ).Loc}
    {Φ : Finset (U.prepUnenc C₀ oq (s + k + 1)).Loc}
    (hΨ : Ψ.map ((U.stageEmb s k).trans (U.locOf C₀ oq (s + k + 1) o)) ⊆ Φ)
    {L : U.circ.Loc} (hL : L ∈ G.effFaults t s U.circ Ψ) :
    o ∈ (U.unencodeGadget t C₀ oq (s + k + 1)).region Φ := by
  refine mem_filter.2 ⟨mem_univ _, fun hav => ?_⟩
  obtain ⟨W, hW, -⟩ := G.exists_disjoint_badTree t s U.circ Ψ
  have hmem := U.map_stageEmb_mem_unencFam t (mem_biUnion.2 ⟨L, mem_univ _, (hW L hL).1⟩) k
  refine hav _ (mem_image.2 ⟨_, hmem, rfl⟩) ?_
  rw [map_map]
  exact (map_subset_map.2 (hW L hL).2).trans hΨ

end Unenc

end Gadgets

end

end FTQCLean.Tower
