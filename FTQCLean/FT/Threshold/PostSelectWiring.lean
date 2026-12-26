/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.MultiBlock
import FTQCLean.FT.MalignantCounts

/-!
# Procedure 14.1 with post-selected ancillas on an arbitrary circuit

In the fault-tolerant simulation `FT(C)` of Aliferis, Gottesman and Preskill (AGP,
arXiv:quant-ph/0504218, §§5 and 8), the EC gadgets, and some gadgets of locations, prepare
ancillas that are verified and discarded on rejection: each ancilla is prepared by up to `N`
attempts and the first accepted one is used (the last one if none is). This file sets up
Procedure 14.1 (Gottesman) for such an `FT(C)` on an arbitrary circuit wiring
(`DagExRec.Wiring`), with the witness families of the exRecs lifted from one attempt per ancilla
to `N` attempts, and proves the two facts that Lemma 14.5 and Theorem 14.6 need from it.

## The model

The circuit `FT(C)` with one attempt per ancilla has the sites `DagExRec.Site Lk Le Lg`: the
locations `a : Le` of the EC gadget of every link and the locations `a : Lg j` of the gadget of
every location `j`. The maps `se` and `sg j` give the ancilla of a location of an EC gadget or of
the gadget of `j`, if any; an *ancilla instance* (`PSWiring.Inst`) is an ancilla of the EC gadget of
a link or of the gadget of a location. With `N` attempts the sites are `PSWiring.SN Lk se sg N`, the
same shape with every location of an ancilla repeated once per attempt (`PSWiring.AttT`), so that
the exRecs, Procedure 14.1 (`DagExRec.Wiring.badBy`) and its disjoint witnesses apply unchanged.
`PSWiring.emb σ` places the circuit with one attempt per ancilla in the attempts `σ`, and
`PSWiring.att ⟨x, i⟩` is the set of sites of the attempt `i` of the instance `x`. Acceptance
(`PSWiring.Acc`) of an instance depends only on the faults at its own locations and holds without
faults; `PSWiring.Acc.used` is the attempt used.

## The criterion

The witness family of the location `j` (`PSWiring.liftFam`) lifts a family `mal j` of sets of
sites of its full exRec with one attempt per ancilla (the malignant sets, Definition 14.7): a
member placed in attempts `σ`, together with one site in every earlier attempt of every ancilla
of the exRec; or one site in every attempt of one ancilla of the exRec. The criterion
`PSWiring.psBad` of Procedure 14.1 asks for a member of this family among the faults of the exRec,
truncated as Procedure 14.1 decides; a truncated exRec is thus good when it contains no witness of
the full exRec (AGP §5).

## Main statements

* `PSWiring.good_of_not_psBad`: in an exRec that Procedure 14.1 does not mark bad, every ancilla
  of the truncated exRec is accepted in the attempt used, and the faults of the truncated exRec in
  the attempts used contain no member of `mal j` (what Theorem 14.1 needs).
* `PSWiring.sum_liftFam_le`: the enumerator of the witness family,
  `∑_{U} q^|U| ≤ P ∏_a ∑_{i < N} (C q)^i + k (C q)^N` for `∑_{M ∈ mal j} q^|M| = P`, attempts of at
  most `C` sites and `k` ancillas in the exRec (Section 14.5.2 for one exRec, here inside a
  circuit).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 14.5.2, Definitions 14.2–14.7, Procedure 14.1, Theorem 14.1, Lemma 14.5;
P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §5 (truncated exRecs) and §8.3.
-/

open Finset

namespace PSWiring

open DagExRec

/-- A sum over a union is at most the sum of the two sums, for nonnegative terms. -/
theorem sum_union_le {β : Type*} [DecidableEq β] {s t : Finset β} {f : β → ℝ}
    (hf : ∀ b, 0 ≤ f b) : ∑ b ∈ s ∪ t, f b ≤ ∑ b ∈ s, f b + ∑ b ∈ t, f b := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun b _ => hf b)

/-- A sum over a union of a family is at most the sum of the sums, for nonnegative terms. -/
theorem sum_biUnion_le {ι β : Type*} [DecidableEq β] {s : Finset ι} {t : ι → Finset β}
    {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) : ∑ b ∈ s.biUnion t, f b ≤ ∑ i ∈ s, ∑ b ∈ t i, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact (sum_union_le hf).trans (add_le_add le_rfl ih)

/-! ### Sites with attempts -/

/-- **The local sites with attempts**: a location `a` of a gadget in the attempt `i`; a location
outside the ancillas has the attempt `0` only. -/
abbrev AttT (L : Type) {α : Type} (s : L → Option α) (N : ℕ) : Type :=
  {p : L × Fin N // (s p.1).isSome ∨ p.2.val = 0}

/-- **The ancilla instances** of `FT(C)`: an ancilla of the EC gadget of a link, or an ancilla of
the gadget of a location. -/
abbrev Inst {Loc : Type} (Lk αe : Type) (αg : Loc → Type) : Type :=
  (Lk × αe) ⊕ (Σ j, αg j)

/-- **The sites of `FT(C)` with `N` attempts per ancilla.** -/
abbrev SN {Loc : Type} (Lk : Type) {Le αe : Type} {Lg αg : Loc → Type} (se : Le → Option αe)
    (sg : ∀ j, Lg j → Option (αg j)) (N : ℕ) : Type :=
  Site Lk (AttT Le se N) (fun j => AttT (Lg j) (sg j) N)

variable {Loc Lk Le αe : Type} {Lg αg : Loc → Type}
  (se : Le → Option αe) (sg : ∀ j, Lg j → Option (αg j))

/-- Equality of sites with attempts is decidable. -/
instance [DecidableEq Loc] [DecidableEq Lk] [DecidableEq Le] [∀ j, DecidableEq (Lg j)] {N : ℕ} :
    DecidableEq (SN Lk se sg N) :=
  inferInstance

/-- The ancilla instance of a site of `FT(C)` with one attempt per ancilla, if any. -/
def inst1 : Site Lk Le Lg → Option (Inst Lk αe αg)
  | Sum.inl (k, a) => (se a).map fun b => Sum.inl (k, b)
  | Sum.inr ⟨j, a⟩ => (sg j a).map fun b => Sum.inr ⟨j, b⟩

/-- The ancilla instance and the attempt of a site with attempts, if it belongs to an ancilla. -/
def attOf {N : ℕ} : SN Lk se sg N → Option (Σ _ : Inst Lk αe αg, ℕ)
  | Sum.inl (k, p) => (se p.val.1).map fun b => ⟨Sum.inl (k, b), p.val.2.val⟩
  | Sum.inr ⟨j, p⟩ => (sg j p.val.1).map fun b => ⟨Sum.inr ⟨j, b⟩, p.val.2.val⟩

/-- The site of `FT(C)` with one attempt per ancilla of a site with attempts. -/
def proj {N : ℕ} : SN Lk se sg N → Site Lk Le Lg
  | Sum.inl (k, p) => Sum.inl (k, p.val.1)
  | Sum.inr ⟨j, p⟩ => Sum.inr ⟨j, p.val.1⟩

section Emb

variable {N : ℕ} [NeZero N]

/-- The attempt of a local location: `f b` for a location of the ancilla `b`, `0` otherwise. -/
def attIdx {β : Type} (o : Option β) (f : β → Fin N) : Fin N :=
  o.elim 0 f

/-- A location outside the ancillas is placed in the attempt `0`. -/
theorem attIdx_spec {β : Type} (o : Option β) (f : β → Fin N) :
    o.isSome ∨ (attIdx o f).val = 0 := by
  cases o <;> simp [attIdx]

/-- **`FT(C)` with one attempt per ancilla placed in the attempts `σ`**: a location of the
ancilla instance `x` goes to the attempt `σ x`, every other location to the attempt `0`. -/
def emb (σ : Inst Lk αe αg → Fin N) : Site Lk Le Lg → SN Lk se sg N
  | Sum.inl (k, a) =>
    Sum.inl (k, ⟨(a, attIdx (se a) fun b => σ (Sum.inl (k, b))), attIdx_spec _ _⟩)
  | Sum.inr ⟨j, a⟩ =>
    Sum.inr ⟨j, ⟨(a, attIdx (sg j a) fun b => σ (Sum.inr ⟨j, b⟩)), attIdx_spec _ _⟩⟩

/-- Placing a site and forgetting its attempt gives the site back. -/
theorem proj_emb (σ : Inst Lk αe αg → Fin N) (s : Site Lk Le Lg) :
    proj se sg (emb se sg σ s) = s := by
  rcases s with ⟨k, a⟩ | ⟨j, a⟩ <;> rfl

/-- The placement in attempts is injective. -/
theorem emb_injective (σ : Inst Lk αe αg → Fin N) : Function.Injective (emb se sg σ) :=
  Function.LeftInverse.injective (proj_emb se sg σ)

/-- `emb` as an embedding. -/
def embEmb (σ : Inst Lk αe αg → Fin N) : Site Lk Le Lg ↪ SN Lk se sg N :=
  ⟨emb se sg σ, emb_injective se sg σ⟩

/-- The instance and attempt of a placed site: its own instance, in its attempt under `σ`. -/
theorem attOf_emb (σ : Inst Lk αe αg → Fin N) (s : Site Lk Le Lg) :
    attOf se sg (emb se sg σ s) = (inst1 se sg s).map fun x => ⟨x, (σ x).val⟩ := by
  rcases s with ⟨k, a⟩ | ⟨j, a⟩
  · simp only [emb, attOf, inst1]
    cases se a <;> simp [attIdx]
  · simp only [emb, attOf, inst1]
    cases sg j a <;> simp [attIdx]

/-- The placement of a site depends only on the attempt of its own instance. -/
theorem emb_congr {σ σ' : Inst Lk αe αg → Fin N} {s : Site Lk Le Lg}
    (h : ∀ x, inst1 se sg s = some x → σ x = σ' x) : emb se sg σ s = emb se sg σ' s := by
  rcases s with ⟨k, a⟩ | ⟨j, a⟩
  · simp only [inst1] at h
    cases hb : se a with
    | none => simp [emb, attIdx, hb]
    | some b =>
      have := h (Sum.inl (k, b)) (by simp [hb])
      simp [emb, attIdx, hb, this]
  · simp only [inst1] at h
    cases hb : sg j a with
    | none => simp [emb, attIdx, hb]
    | some b =>
      have := h (Sum.inr ⟨j, b⟩) (by simp [hb])
      simp [emb, attIdx, hb, this]

end Emb

/-! ### Ancilla instances in exRecs -/

section InExRec

variable (W : Wiring Loc Lk) [DecidableEq Loc]

/-- Membership of an ancilla instance in the exRec of `j` truncated by `cut`: the instances of
its leading ECs, of its trailing ECs that are not cut, and of its gadget. -/
def instIn (j : Loc) (cut : Lk → Bool) : Inst Lk αe αg → Bool
  | Sum.inl (k, _) => decide (W.cons k = j) || (decide (W.prod k = j) && !cut k)
  | Sum.inr ⟨j', _⟩ => decide (j' = j)

/-- An instance of a truncated exRec is an instance of the full exRec. -/
theorem instIn_full {j : Loc} {cut : Lk → Bool} {x : Inst Lk αe αg}
    (h : instIn W j cut x = true) : instIn W j (fun _ => false) x = true := by
  rcases x with ⟨k, b⟩ | ⟨j', b⟩
  · simp only [instIn, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
      Bool.not_false, and_true] at h ⊢
    exact h.imp_right fun h => h.1
  · exact h

/-- A site of an ancilla lies in an exRec exactly when its instance does. -/
theorem inExRec_of_attOf {N : ℕ} {s : SN Lk se sg N} {p : Σ _ : Inst Lk αe αg, ℕ}
    (h : attOf se sg s = some p) (j : Loc) (cut : Lk → Bool) :
    W.inExRec j cut s = instIn W j cut p.fst := by
  rcases s with ⟨k, q⟩ | ⟨j', q⟩
  · simp only [attOf, Option.map_eq_some_iff] at h
    obtain ⟨b, -, rfl⟩ := h
    rfl
  · simp only [attOf, Option.map_eq_some_iff] at h
    obtain ⟨b, -, rfl⟩ := h
    rfl

/-- A site with one attempt of an ancilla lies in an exRec exactly when its instance does. -/
theorem inExRec_of_inst1 {s : Site Lk Le Lg} {x : Inst Lk αe αg}
    (h : inst1 se sg s = some x) (j : Loc) (cut : Lk → Bool) :
    W.inExRec j cut s = instIn W j cut x := by
  rcases s with ⟨k, a⟩ | ⟨j', a⟩
  · simp only [inst1, Option.map_eq_some_iff] at h
    obtain ⟨b, -, rfl⟩ := h
    rfl
  · simp only [inst1, Option.map_eq_some_iff] at h
    obtain ⟨b, -, rfl⟩ := h
    rfl

/-- Placing a site in attempts does not move it out of or into an exRec. -/
theorem inExRec_emb {N : ℕ} [NeZero N] (σ : Inst Lk αe αg → Fin N) (s : Site Lk Le Lg)
    (j : Loc) (cut : Lk → Bool) : W.inExRec j cut (emb se sg σ s) = W.inExRec j cut s := by
  rcases s with ⟨k, a⟩ | ⟨j', a⟩ <;> rfl

end InExRec

/-! ### Attempts -/

section Att

variable [Fintype Loc] [Fintype Lk] [Fintype Le] [∀ j, Fintype (Lg j)] [DecidableEq Lk]
  [DecidableEq αe] [DecidableEq Loc] [∀ j, DecidableEq (αg j)]

/-- **The sites of the attempt `i` of the ancilla instance `x`.** -/
def att (N : ℕ) (p : Σ _ : Inst Lk αe αg, ℕ) : Finset (SN Lk se sg N) :=
  univ.filter fun s => attOf se sg s = some p

theorem mem_att {N : ℕ} {p : Σ _ : Inst Lk αe αg, ℕ} {s : SN Lk se sg N} :
    s ∈ att se sg N p ↔ attOf se sg s = some p := by
  simp [att]

/-- Distinct attempts have disjoint sites. -/
theorem disjoint_att {N : ℕ} {p p' : Σ _ : Inst Lk αe αg, ℕ} (h : p ≠ p') :
    Disjoint (att se sg N p) (att se sg N p') := by
  refine disjoint_left.mpr fun s hs hs' => h ?_
  rw [mem_att] at hs hs'
  exact Option.some_inj.mp (hs.symm.trans hs')

/-- A placed site of the instance `x` is in the attempt `σ x` of `x`. -/
theorem emb_mem_att {N : ℕ} [NeZero N] (σ : Inst Lk αe αg → Fin N) {s : Site Lk Le Lg}
    {x : Inst Lk αe αg} (h : inst1 se sg s = some x) :
    emb se sg σ s ∈ att se sg N ⟨x, (σ x).val⟩ := by
  rw [mem_att, attOf_emb, h, Option.map_some]

end Att

/-! ### Acceptance and the attempts used -/

/-- **Acceptance of the ancillas** of `FT(C)` with one attempt per ancilla, as a function of the
faults `ψ`: it depends only on the faults at the locations of the instance and holds without
faults. -/
structure Acc (F : Type) [Zero F] where
  /-- The instance `x` is accepted under the faults `ψ`. -/
  acc : Inst Lk αe αg → (Site Lk Le Lg → F) → Prop
  /-- Acceptance depends only on the faults at the locations of the instance. -/
  acc_congr : ∀ x ψ ψ', (∀ s, inst1 se sg s = some x → ψ s = ψ' s) → (acc x ψ ↔ acc x ψ')
  /-- An instance without faults is accepted. -/
  acc_zero : ∀ x, acc x 0

namespace Acc

variable {se sg} {F : Type} [Zero F] (P : Acc se sg F) {N : ℕ} [NeZero N]

/-- The faults of `FT(C)` with one attempt per ancilla, the attempts `σ`. -/
def pull (φ : SN Lk se sg N → F) (σ : Inst Lk αe αg → Fin N) : Site Lk Le Lg → F :=
  fun s => φ (emb se sg σ s)

/-- The attempt `i` of the instance `x` is accepted under the faults `φ`. -/
def Accepted (φ : SN Lk se sg N → F) (x : Inst Lk αe αg) (i : Fin N) : Prop :=
  P.acc x (pull φ fun _ => i)

/-- An instance is accepted in the attempts `σ` exactly when its attempt `σ x` is. -/
theorem acc_pull_iff (φ : SN Lk se sg N → F) (σ : Inst Lk αe αg → Fin N) (x : Inst Lk αe αg) :
    P.acc x (pull φ σ) ↔ P.Accepted φ x (σ x) :=
  P.acc_congr x _ _ fun _ hs => congrArg φ (emb_congr se sg fun y hy => by
    rw [hs] at hy
    rw [Option.some_inj.mp hy])

open Classical in
/-- **The attempt used for the instance `x`**: the first accepted one, the last one if none is
accepted. -/
noncomputable def used (φ : SN Lk se sg N → F) (x : Inst Lk αe αg) : Fin N :=
  if h : ∃ i, P.Accepted φ x i then
    (univ.filter (P.Accepted φ x)).min' (by
      obtain ⟨i, hi⟩ := h
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩)
  else ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩

/-- If an instance has an accepted attempt, the used attempt is accepted. -/
theorem accepted_used {φ : SN Lk se sg N → F} {x : Inst Lk αe αg} (h : ∃ i, P.Accepted φ x i) :
    P.Accepted φ x (P.used φ x) := by
  classical
  unfold used
  rw [dite_eq_left h]
  exact (mem_filter.mp (min'_mem _ _)).2

/-- The attempts before the used one are rejected. -/
theorem not_accepted_of_lt_used {φ : SN Lk se sg N → F} {x : Inst Lk αe αg}
    (h : ∃ i, P.Accepted φ x i) {i : Fin N} (hi : i < P.used φ x) : ¬ P.Accepted φ x i := by
  classical
  intro hacc
  unfold used at hi
  rw [dite_eq_left h] at hi
  exact not_le.mpr hi (min'_le _ _ (mem_filter.mpr ⟨mem_univ _, hacc⟩))

variable [Fintype Loc] [Fintype Lk] [Fintype Le] [∀ j, Fintype (Lg j)] [DecidableEq Lk]
  [DecidableEq αe] [DecidableEq Loc] [∀ j, DecidableEq (αg j)]

/-- A rejected attempt has a fault. -/
theorem exists_mem_att_of_not_accepted {φ : SN Lk se sg N → F} {x : Inst Lk αe αg} {i : Fin N}
    (h : ¬ P.Accepted φ x i) : ∃ s ∈ att se sg N ⟨x, i.val⟩, φ s ≠ 0 := by
  by_contra hall
  push Not at hall
  refine h ((P.acc_congr x _ _ fun s hs => ?_).mpr (P.acc_zero x))
  exact hall _ (emb_mem_att se sg (fun _ => i) hs)

end Acc

/-! ### The witness families and the criterion -/

section Choices

variable [Fintype Loc] [Fintype Lk] [Fintype Le] [∀ j, Fintype (Lg j)] [DecidableEq Lk]
  [DecidableEq Le] [∀ j, DecidableEq (Lg j)] [DecidableEq αe] [DecidableEq Loc]
  [∀ j, DecidableEq (αg j)] {N : ℕ}

/-- The sites of the attempts `P`, one for each, chosen by `g`. -/
def sel (P : Finset (Σ _ : Inst Lk αe αg, ℕ)) (g : ∀ p ∈ P, SN Lk se sg N) :
    Finset (SN Lk se sg N) :=
  P.attach.image fun p => g p.val p.property

/-- The sets made of `B` and one site of every attempt of `P`. -/
def choices (B : Finset (SN Lk se sg N)) (P : Finset (Σ _ : Inst Lk αe αg, ℕ)) :
    Finset (Finset (SN Lk se sg N)) :=
  (P.pi fun p => att se sg N p).image fun g => B ∪ sel se sg P g

/-- A member of `choices`: `B` and a site of each attempt of `P`. -/
theorem union_mem_choices {B : Finset (SN Lk se sg N)} {P : Finset (Σ _ : Inst Lk αe αg, ℕ)}
    (g : ∀ p ∈ P, SN Lk se sg N) (hg : ∀ p hp, g p hp ∈ att se sg N p) :
    B ∪ sel se sg P g ∈ choices se sg B P :=
  mem_image.mpr ⟨g, mem_pi.mpr hg, rfl⟩

/-- The enumerator of `choices`: `q^|B| ∏_{p ∈ P} (|att p| q)`, when `B` meets no attempt of
`P`. -/
theorem sum_choices_le {B : Finset (SN Lk se sg N)} {P : Finset (Σ _ : Inst Lk αe αg, ℕ)}
    (hB : ∀ p ∈ P, Disjoint B (att se sg N p)) {q : ℝ} (hq : 0 ≤ q) :
    ∑ U ∈ choices se sg B P, q ^ #U ≤ q ^ #B * ∏ p ∈ P, ((#(att se sg N p) : ℝ) * q) := by
  unfold choices
  calc ∑ U ∈ (P.pi fun p => att se sg N p).image (fun g => B ∪ sel se sg P g), q ^ #U
      ≤ ∑ g ∈ P.pi fun p => att se sg N p, q ^ #(B ∪ sel se sg P g) :=
        sum_image_le_of_nonneg fun _ _ => pow_nonneg hq _
    _ = ∑ _g ∈ P.pi fun p => att se sg N p, q ^ (#B + #P) := by
        refine sum_congr rfl fun g hg => ?_
        have hg' := mem_pi.mp hg
        have hinj : Function.Injective fun p : P => g p.val p.property := by
          intro p p' hpp
          by_contra hne
          have hne' : p.val ≠ p'.val := fun h => hne (Subtype.ext h)
          have h2 := hg' p'.val p'.property
          rw [← show g p.val p.property = g p'.val p'.property from hpp] at h2
          exact disjoint_left.mp (disjoint_att se sg hne') (hg' p.val p.property) h2
        rw [card_union_of_disjoint, sel, card_image_of_injective _ hinj, card_attach]
        refine disjoint_left.mpr fun s hsB hs => ?_
        obtain ⟨p, -, rfl⟩ := mem_image.mp hs
        exact disjoint_left.mp (hB p.val p.property) hsB (hg' p.val p.property)
    _ = q ^ #B * ∏ p ∈ P, ((#(att se sg N p) : ℝ) * q) := by
        rw [sum_const, card_pi, nsmul_eq_mul, prod_mul_distrib, prod_const, pow_add]
        push_cast
        ring

end Choices

section Fam

variable [Fintype Loc] [Fintype Lk] [Fintype Le] [∀ j, Fintype (Lg j)] [Fintype αe]
  [∀ j, Fintype (αg j)] [DecidableEq Lk] [DecidableEq Le] [∀ j, DecidableEq (Lg j)]
  [DecidableEq αe] [DecidableEq Loc] [∀ j, DecidableEq (αg j)]
  (W : Wiring Loc Lk) {N : ℕ} [NeZero N]

/-- The ancilla instances of the full exRec of `j`. -/
def instFull (j : Loc) : Finset (Inst Lk αe αg) :=
  univ.filter fun x => instIn W j (fun _ => false) x = true

omit [Fintype Le] [∀ j, Fintype (Lg j)] [DecidableEq Lk] [DecidableEq Le]
  [∀ j, DecidableEq (Lg j)] [DecidableEq αe] [∀ j, DecidableEq (αg j)] in
/-- Membership in the instances of the full exRec. -/
theorem mem_instFull {j : Loc} {x : Inst Lk αe αg} :
    x ∈ instFull W j ↔ instIn W j (fun _ => false) x = true := by
  simp [instFull]

/-- The choices of attempts for the instances of `A`, attempt `0` elsewhere. -/
def sigmas (A : Finset (Inst Lk αe αg)) : Finset (Inst Lk αe αg → Fin N) :=
  Fintype.piFinset fun x => if x ∈ A then univ else {0}

/-- The attempts before `σ x` of the instances `x` of `A`. -/
def earlier (σ : Inst Lk αe αg → Fin N) (A : Finset (Inst Lk αe αg)) :
    Finset (Σ _ : Inst Lk αe αg, ℕ) :=
  A.sigma fun x => range (σ x)

/-- All `N` attempts of the instance `x`. -/
def allAtt (N : ℕ) (x : Inst Lk αe αg) : Finset (Σ _ : Inst Lk αe αg, ℕ) :=
  ({x} : Finset (Inst Lk αe αg)).sigma fun _ => range N

/-- **The witness family of the location `j` with `N` attempts per ancilla**: a member of the
family `mal j` of the full exRec with one attempt per ancilla, placed in attempts `σ`, with one
site in every earlier attempt of every ancilla of the exRec; or one site in every attempt of one
ancilla of the exRec. -/
def liftFam (mal : Loc → Finset (Finset (Site Lk Le Lg))) (j : Loc) :
    Finset (Finset (SN Lk se sg N)) :=
  ((sigmas (instFull W j) ×ˢ mal j).biUnion fun p =>
      choices se sg (p.2.map (embEmb se sg p.1)) (earlier p.1 (instFull W j))) ∪
    (instFull W j).biUnion fun x => choices se sg ∅ (allAtt N x)

/-- **The criterion of Procedure 14.1 with post-selected ancillas**: the faults `S` of the exRec
of `j`, truncated by `cut`, contain a member of the witness family of `j`. -/
def psBad (mal : Loc → Finset (Finset (Site Lk Le Lg))) (j : Loc) (_cut : Lk → Bool)
    (S : Finset (SN Lk se sg N)) : Prop :=
  ∃ U ∈ liftFam se sg W mal j, U ⊆ S

instance (mal : Loc → Finset (Finset (Site Lk Le Lg))) (j : Loc) (cut : Lk → Bool)
    (S : Finset (SN Lk se sg N)) : Decidable (psBad se sg W mal j cut S) := by
  unfold psBad
  infer_instance

/-- A witness among the faults makes the exRec bad. -/
theorem psBad_of_mem {mal : Loc → Finset (Finset (Site Lk Le Lg))} {j : Loc} {cut : Lk → Bool}
    {S U : Finset (SN Lk se sg N)} (hU : U ∈ liftFam se sg W mal j) (hS : U ⊆ S) :
    psBad se sg W mal j cut S := by
  unfold psBad
  exact ⟨U, hU, hS⟩

variable {se sg}

/-- **What Theorem 14.1 needs from Procedure 14.1 with post-selected ancillas.** Let `φ` be faults
of `FT(C)` with `N` attempts per ancilla, confined to `Φ`, and let the exRec of `j`, truncated by
`cut`, not be bad. Then in the attempts used every ancilla of the truncated exRec is accepted, and
the faults of the truncated exRec contain no member of `mal j`. -/
theorem good_of_not_psBad {F : Type} [Zero F] (P : Acc se sg F)
    {mal : Loc → Finset (Finset (Site Lk Le Lg))} {Φ : Finset (SN Lk se sg N)}
    {φ : SN Lk se sg N → F} (hφ : ∀ s ∉ Φ, φ s = 0) {j : Loc} {cut : Lk → Bool}
    (h : ¬ psBad se sg W mal j cut (W.faultsIn Φ j cut)) :
    (∀ x, instIn W j cut x = true → P.acc x (Acc.pull φ (P.used φ))) ∧
      ∀ M ∈ mal j, ¬ ∀ l ∈ M, Acc.pull φ (P.used φ) l ≠ 0 ∧ W.inExRec j cut l = true := by
  have hin : ∀ s, φ s ≠ 0 → W.inExRec j cut s = true → s ∈ W.faultsIn Φ j cut :=
    fun s hs hj => mem_filter.mpr ⟨by_contra fun h' => hs (hφ s h'), hj⟩
  have hacc : ∀ x, instIn W j cut x = true → P.acc x (Acc.pull φ (P.used φ)) := by
    intro x hx
    by_contra hna
    have hrej : ∀ i : Fin N, ¬ P.Accepted φ x i := fun i hi =>
      hna ((P.acc_pull_iff φ _ x).mpr (P.accepted_used ⟨i, hi⟩))
    have hex : ∀ p ∈ allAtt N x, ∃ s ∈ att se sg N p, φ s ≠ 0 := by
      rintro ⟨y, i⟩ hp
      simp only [allAtt, mem_sigma, mem_singleton, mem_range] at hp
      obtain ⟨rfl, hi⟩ := hp
      exact P.exists_mem_att_of_not_accepted (hrej ⟨i, hi⟩)
    refine h (psBad_of_mem se sg W (mem_union_right _ (mem_biUnion.mpr ⟨x,
      (mem_instFull W).mpr (instIn_full W hx), union_mem_choices se sg (B := ∅)
        (fun p hp => (hex p hp).choose) fun p hp => (hex p hp).choose_spec.1⟩)) fun s hs => ?_)
    rw [empty_union] at hs
    obtain ⟨⟨p, hp⟩, -, rfl⟩ := mem_image.mp hs
    have h1 := (hex p hp).choose_spec
    refine hin _ h1.2 ?_
    rw [inExRec_of_attOf se sg W ((mem_att se sg).mp h1.1)]
    simp only [allAtt, mem_sigma, mem_singleton] at hp
    rw [hp.1]
    exact hx
  refine ⟨hacc, fun M hM hall => h ?_⟩
  classical
  set σ' : Inst Lk αe αg → Fin N := fun x => if instIn W j cut x = true then P.used φ x else 0
    with hσ'
  have hσ : σ' ∈ sigmas (instFull W j) := by
    refine Fintype.mem_piFinset.mpr fun x => ?_
    by_cases hx : x ∈ instFull W j
    · simp [hx]
    · have : instIn W j cut x ≠ true := fun h' => hx ((mem_instFull W).mpr (instIn_full W h'))
      simp [hx, hσ', this]
  have hemb : ∀ l ∈ M, emb se sg σ' l = emb se sg (P.used φ) l := fun l hl =>
    emb_congr se sg fun x hx => by
      have := (inExRec_of_inst1 se sg W hx j cut).symm.trans (hall l hl).2
      simp [hσ', this]
  have hinst : ∀ p ∈ earlier σ' (instFull W j), instIn W j cut p.fst = true ∧
      p.snd < (P.used φ p.fst : ℕ) := by
    rintro ⟨x, i⟩ hp
    simp only [earlier, mem_sigma, mem_range] at hp
    by_cases hx : instIn W j cut x = true
    · simp only [hσ', hx, ↓reduceIte] at hp
      exact ⟨hx, hp.2⟩
    · simp [hσ', hx] at hp
  have hex : ∀ p ∈ earlier σ' (instFull W j), ∃ s ∈ att se sg N p, φ s ≠ 0 := by
    rintro ⟨x, i⟩ hp
    obtain ⟨hx, hi⟩ := hinst _ hp
    have hlt : (⟨i, lt_trans hi (P.used φ x).isLt⟩ : Fin N) < P.used φ x := hi
    exact P.exists_mem_att_of_not_accepted
      (P.not_accepted_of_lt_used ⟨_, (P.acc_pull_iff φ _ x).mp (hacc x hx)⟩ hlt)
  refine psBad_of_mem se sg W (mem_union_left _ (mem_biUnion.mpr ⟨(σ', M),
    mem_product.mpr ⟨hσ, hM⟩, union_mem_choices se sg (fun p hp => (hex p hp).choose)
      fun p hp => (hex p hp).choose_spec.1⟩)) fun s hs => ?_
  rcases mem_union.mp hs with hs | hs
  · obtain ⟨l, hl, rfl⟩ := mem_map.mp hs
    change emb se sg σ' l ∈ _
    rw [hemb l hl]
    refine hin _ (hall l hl).1 ?_
    rw [inExRec_emb]
    exact (hall l hl).2
  · obtain ⟨⟨p, hp⟩, -, rfl⟩ := mem_image.mp hs
    have h1 := (hex p hp).choose_spec
    refine hin _ h1.2 ?_
    rw [inExRec_of_attOf se sg W ((mem_att se sg).mp h1.1)]
    exact (hinst p hp).1

/-! ### The enumerator of the witness family -/

variable (se sg)

/-- The sum over the choices of attempts of `∏_{x ∈ A} r^{σ x}`: `∏_{x ∈ A} ∑_{i < N} r^i`. -/
theorem sum_sigmas (A : Finset (Inst Lk αe αg)) (r : ℝ) :
    ∑ σ ∈ sigmas (N := N) A, ∏ x ∈ A, r ^ (σ x : ℕ) = ∏ _x ∈ A, ∑ i ∈ range N, r ^ i := by
  have h := prod_univ_sum
    (fun x : Inst Lk αe αg => if x ∈ A then (univ : Finset (Fin N)) else {0})
    (fun x i => if x ∈ A then r ^ (i : ℕ) else 1)
  have hl : ∀ x : Inst Lk αe αg, ∑ i ∈ (if x ∈ A then (univ : Finset (Fin N)) else {0}),
      (if x ∈ A then r ^ (i : ℕ) else 1) = if x ∈ A then ∑ i ∈ range N, r ^ i else 1 := by
    intro x
    by_cases hx : x ∈ A
    · simp only [hx, ↓reduceIte]
      exact Fin.sum_univ_eq_sum_range (fun i => r ^ i) N
    · simp [hx]
  simp_rw [hl, Fintype.prod_ite_mem] at h
  rw [h]
  rfl

/-- **The enumerator of the witness family**: with attempts of at most `C` sites,
`∑_{U} q^|U| ≤ P ∏_a ∑_{i < N} (C q)^i + k (C q)^N`, where `P` is the enumerator of `mal j` and
the product and `k` run over the ancillas of the full exRec of `j`. -/
theorem sum_liftFam_le (mal : Loc → Finset (Finset (Site Lk Le Lg))) (j : Loc) {q : ℝ}
    (hq : 0 ≤ q) {C : ℕ} (hC : ∀ p : Σ _ : Inst Lk αe αg, ℕ, #(att se sg N p) ≤ C) :
    ∑ U ∈ liftFam (N := N) se sg W mal j, q ^ #U ≤
      (∑ M ∈ mal j, q ^ #M) * ∏ _x ∈ (instFull W j : Finset (Inst Lk αe αg)),
          ∑ i ∈ range N, ((C : ℝ) * q) ^ i +
        #(instFull W j : Finset (Inst Lk αe αg)) * ((C : ℝ) * q) ^ N := by
  have hatt : ∀ P : Finset (Σ _ : Inst Lk αe αg, ℕ),
      ∏ p ∈ P, ((#(att se sg N p) : ℝ) * q) ≤ ∏ _p ∈ P, ((C : ℝ) * q) := fun P =>
    prod_le_prod₀ (fun _ _ => mul_nonneg (Nat.cast_nonneg _) hq)
      fun p _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hC p) hq
  refine (sum_union_le fun _ => pow_nonneg hq _).trans (add_le_add ?_ ?_)
  · refine (sum_biUnion_le fun _ => pow_nonneg hq _).trans ?_
    calc ∑ p ∈ sigmas (instFull W j) ×ˢ mal j, ∑ U ∈ choices se sg (p.2.map (embEmb se sg p.1))
            (earlier p.1 (instFull W j)), q ^ #U
        ≤ ∑ p ∈ sigmas (instFull W j) ×ˢ mal j,
            q ^ #p.2 * ∏ x ∈ instFull W j, ((C : ℝ) * q) ^ (p.1 x : ℕ) := by
          refine sum_le_sum fun p _ => ?_
          refine (sum_choices_le se sg (fun r hr => ?_) hq).trans ?_
          · refine disjoint_left.mpr fun s hs hs' => ?_
            obtain ⟨l, -, rfl⟩ := mem_map.mp hs
            rw [mem_att] at hs'
            change attOf se sg (emb se sg p.1 l) = _ at hs'
            rw [attOf_emb] at hs'
            obtain ⟨x, -, hx⟩ := Option.map_eq_some_iff.mp hs'
            simp only [earlier, mem_sigma, mem_range] at hr
            rw [← hx] at hr
            exact lt_irrefl _ hr.2
          · rw [card_map]
            refine mul_le_mul_of_nonneg_left ((hatt _).trans (le_of_eq ?_)) (pow_nonneg hq _)
            rw [earlier, prod_sigma]
            exact prod_congr rfl fun _ _ => by rw [prod_const, card_range]
      _ = (∑ M ∈ mal j, q ^ #M) * ∏ _x ∈ instFull W j, ∑ i ∈ range N, ((C : ℝ) * q) ^ i := by
          rw [sum_product, ← sum_sigmas (N := N) (instFull W j), sum_mul_sum, sum_comm]
  · refine (sum_biUnion_le fun _ => pow_nonneg hq _).trans ?_
    calc ∑ x ∈ instFull W j, ∑ U ∈ choices se sg ∅ (allAtt N x), q ^ #U
        ≤ ∑ _x ∈ instFull W j, ((C : ℝ) * q) ^ N := by
          refine sum_le_sum fun x _ => ?_
          refine (sum_choices_le se sg (fun _ _ => disjoint_empty_left _) hq).trans ?_
          rw [card_empty, pow_zero, one_mul]
          refine (hatt _).trans (le_of_eq ?_)
          rw [allAtt, prod_sigma, prod_singleton, prod_const, card_range]
      _ = #(instFull W j) * ((C : ℝ) * q) ^ N := by rw [sum_const, nsmul_eq_mul]

end Fam

end PSWiring
