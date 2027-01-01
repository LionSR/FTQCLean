/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Gadgets.BlockFrames
import Mathlib.InformationTheory.Hamming

/-!
# Fault sets and additive filters

A branch of a fragment with `s` faults assigns nonzero Pauli operators to `s` of its locations,
each on the qubits of its location. It is the sum of `s` single faults (`Frag.faultSet`,
`Frag.faultSet_eq_sum`), and every admissible branch with at most `t` faults is of this form for
a set of at most `t` locations (`Frag.forall_nFaults_le_iff`). The fault-tolerance properties of
Gottesman, Definitions 10.10–10.18, quantify over branches with at most `t` faults; this file
gives the finite form of that quantifier, which is what a code instance checks, and the
induction principle on the number of faults (`Frag.induction_faults`) that replaces the
dichotomy "no fault or one fault" of the case `t = 1`.

The filters and the decoding relation of the Pauli-frame model are subadditive in the radius:
`PassesFilter V r a → PassesFilter V s b → PassesFilter V (r + s) (a + b)`, and likewise for
`Decodes` (`PauliFrame.PassesFilter.add`, `PauliFrame.Decodes.add`), since the weight is
subadditive. Hence a property of an additive function of the faults that is subadditive in the
radius holds for every branch with `s` faults at radius `s` as soon as it holds for every single
fault at radius `1` (`Frag.additive_of_single`), for every `t`. The values of an additive
function on the branches with `s` faults lie in the `s`-fold sums of its values on single faults
(`Frag.mem_sumPow_singleSigs`); the same holds for errors on a block of weight `s` and the errors
of weight one (`Symp.mem_sumPow_weightOne`). These are the signature sets of AGP's counting of
malignant sets.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 10.2
(Definitions 10.7, 10.8 and 10.10–10.18: properties for `s ≤ t` faults) and Theorem 10.4;
Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §3 and §9 (fault sets of size `t + 1` in an
extended rectangle of a code correcting `t` errors).

## Main definitions

* `FTQCLean.Tower.Frag.faultSet`, `FTQCLean.Tower.Frag.IsFaultSet`: the branch with the Paulis
  `p l` at the locations `l ∈ S`, and its admissibility.
* `FTQCLean.Tower.sumPow`: the `s`-fold sums of a set.
* `FTQCLean.Tower.Frag.singleSigs`: the values of an additive function on the single faults.

## Main statements

* `PauliFrame.PassesFilter.add`, `PauliFrame.Decodes.add`, `FTQCLean.Tower.hammingNorm_add_le`:
  subadditivity.
* `FTQCLean.Tower.Frag.induction_faults`: induction on the faults of a branch.
* `FTQCLean.Tower.Frag.forall_nFaults_le_iff`: the branches with at most `t` faults are the fault
  sets of at most `t` locations.
* `FTQCLean.Tower.Frag.faultSets_le_one`: the fault sets of at most one location (`t = 1`).
* `FTQCLean.Tower.Frag.additive_of_single`: subadditive properties of additive functions of the
  faults from single faults.
* `FTQCLean.Tower.Frag.mem_sumPow_singleSigs`, `FTQCLean.Tower.Symp.mem_sumPow_weightOne`: the
  signature sets.
-/

open Finset PauliFrame

/-! ### Subadditive filters -/

namespace PauliFrame

variable {ι : Type*} [Fintype ι] {V : Submodule F2 (Symp ι F2)}

/-- **Filters are subadditive**: the sum of frames passing the `r`- and `s`-filters passes the
`(r + s)`-filter (Gottesman, Definition 10.7). -/
theorem PassesFilter.add {r s : ℕ} {a b : Symp ι F2} (ha : PassesFilter V r a)
    (hb : PassesFilter V s b) : PassesFilter V (r + s) (a + b) := by
  obtain ⟨f, hf, hm⟩ := ha
  obtain ⟨g, hg, hn⟩ := hb
  refine ⟨f + g, (Symp.weight_add_le f g).trans (add_le_add hf hg), ?_⟩
  rw [show a + b + (f + g) = (a + f) + (b + g) by abel]
  exact add_mem hm hn

/-- **Decoding is subadditive**: frames `r` and `s` errors away from `l` and `l'` sum to a frame
`r + s` errors away from `l + l'` (Gottesman, Definition 10.8). -/
theorem Decodes.add {r s : ℕ} {a b l l' : Symp ι F2} (ha : Decodes V r a l)
    (hb : Decodes V s b l') : Decodes V (r + s) (a + b) (l + l') := by
  obtain ⟨f, hf, hm⟩ := ha
  obtain ⟨g, hg, hn⟩ := hb
  refine ⟨f + g, (Symp.weight_add_le f g).trans (add_le_add hf hg), ?_⟩
  have := V.add_mem hm hn
  convert this using 1
  abel

theorem passesFilter_zero (r : ℕ) : PassesFilter V r 0 :=
  ⟨0, by simp, by simp⟩

theorem decodes_zero_zero (r : ℕ) : Decodes V r 0 0 :=
  ⟨0, by simp, by simp⟩

end PauliFrame

namespace FTQCLean.Tower

/-- The Hamming norm is subadditive. -/
theorem hammingNorm_add_le {ι : Type*} [Fintype ι] {β : Type*} [AddZeroClass β] [DecidableEq β]
    (a b : ι → β) : hammingNorm (a + b) ≤ hammingNorm a + hammingNorm b := by
  classical
  unfold hammingNorm
  refine (card_le_card fun i hi => ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_univ, true_and, mem_union] at hi ⊢
  by_contra h
  rw [not_or, not_not, not_not] at h
  exact hi (by rw [Pi.add_apply, h.1, h.2, add_zero])

/-! ### Iterated sums -/

section SumPow

variable {M : Type*} [AddCommMonoid M]

/-- The `s`-fold sums of elements of `A` (the `s`-fold Minkowski sum, with `{0}` for `s = 0`). -/
def sumPow (A : Set M) : ℕ → Set M
  | 0 => {0}
  | s + 1 => {x | ∃ a ∈ sumPow A s, ∃ b ∈ A, x = a + b}

@[simp] theorem sumPow_zero (A : Set M) : sumPow A 0 = {0} := rfl

theorem zero_mem_sumPow (A : Set M) : (0 : M) ∈ sumPow A 0 := rfl

theorem add_mem_sumPow_succ {A : Set M} {s : ℕ} {a b : M} (ha : a ∈ sumPow A s) (hb : b ∈ A) :
    a + b ∈ sumPow A (s + 1) :=
  ⟨a, ha, b, hb, rfl⟩

theorem sumPow_mono {A B : Set M} (h : A ⊆ B) : ∀ s, sumPow A s ⊆ sumPow B s
  | 0 => le_rfl
  | s + 1 => fun _ ⟨a, ha, b, hb, hx⟩ => ⟨a, sumPow_mono h s ha, b, h hb, hx⟩

theorem add_mem_sumPow {A : Set M} {a b : M} : ∀ {r s : ℕ}, a ∈ sumPow A r → b ∈ sumPow A s →
    a + b ∈ sumPow A (r + s)
  | r, 0, ha, hb => by
    rw [show b = 0 from hb, add_zero, add_zero]; exact ha
  | r, s + 1, ha, ⟨c, hc, d, hd, hb⟩ => by
    rw [hb, ← add_assoc, ← add_assoc]
    exact add_mem_sumPow_succ (add_mem_sumPow ha hc) hd

end SumPow

/-! ### Errors on a block as sums of errors of weight one -/

namespace Symp

variable {κ : Type*} [Fintype κ]

/-- The part of a frame at one site of its support has weight one. -/
theorem weight_restrict_singleton [DecidableEq κ] {f : Symp κ F2} {q : κ}
    (hq : q ∈ Symp.support f) :
    Symp.weight (Symp.restrict ({q} : Set κ) f) = 1 := by
  rw [Symp.weight, Finset.card_eq_one]
  refine ⟨q, Finset.ext fun i => ?_⟩
  by_cases h : i = q
  · subst h; simpa using hq
  · simp [h]

theorem weight_add_restrict_singleton [DecidableEq κ] {f : Symp κ F2} {q : κ}
    (hq : q ∈ Symp.support f) :
    Symp.weight (f + Symp.restrict ({q} : Set κ) f) + 1 = Symp.weight f := by
  have : Symp.support (f + Symp.restrict ({q} : Set κ) f) = (Symp.support f).erase q := by
    ext i
    by_cases h : i = q
    · subst h
      simp [CharTwo.add_self_eq_zero]
    · simp [h]
  rw [Symp.weight, this, Finset.card_erase_add_one hq, Symp.weight]

/-- **An error of weight `s` is the sum of `s` errors of weight one**: the values of an additive
function on the errors of weight `s` lie in the `s`-fold sums of its values on the errors of
weight one. -/
theorem mem_sumPow_weightOne {M : Type*} [AddCommMonoid M] (D : Symp κ F2 →+ M) :
    ∀ (f : Symp κ F2), D f ∈ sumPow {x | ∃ g, Symp.weight g = 1 ∧ x = D g} (Symp.weight f) := by
  classical
  intro f
  induction h : Symp.weight f generalizing f with
  | zero =>
    rw [Symp.weight_eq_zero.1 h, map_zero]; exact zero_mem_sumPow _
  | succ n ih =>
    have hne : Symp.support f ≠ ∅ := by
      intro h0; rw [Symp.weight, h0, Finset.card_empty] at h; omega
    obtain ⟨q, hq⟩ := Finset.ne_empty_iff_nonempty.1 hne
    have hf : f = (f + Symp.restrict ({q} : Set κ) f) + Symp.restrict ({q} : Set κ) f := by
      rw [add_assoc, ZModModule.add_self, add_zero]
    rw [hf, map_add]
    refine add_mem_sumPow_succ (ih _ ?_) ⟨_, weight_restrict_singleton hq, rfl⟩
    have := weight_add_restrict_singleton hq
    omega

end Symp

/-! ### Fault sets -/

namespace Frag

section Sets

variable {Q : Type} (P : Frag Q)

/-- The branch carrying the Pauli operator `p l` at every location `l` of `S`, and no fault
elsewhere. -/
def faultSet (S : Finset P.Loc) (p : P.Loc → Symp Q F2) : P.Loc → Symp Q F2 :=
  fun l => if l ∈ S then p l else 0

/-- A fault set is the sum of its single faults. -/
theorem faultSet_eq_sum (S : Finset P.Loc) (p : P.Loc → Symp Q F2) :
    P.faultSet S p = ∑ l ∈ S, Pi.single l (p l) := by
  funext l
  rw [Finset.sum_apply]
  by_cases h : l ∈ S
  · rw [Finset.sum_eq_single l (fun b _ hb => Pi.single_eq_of_ne' hb _) (fun h' => absurd h h')]
    simp [faultSet, h]
  · rw [Finset.sum_eq_zero fun b hb => Pi.single_eq_of_ne' (by rintro rfl; exact h hb) _]
    simp [faultSet, h]

@[simp] theorem faultSet_empty (p : P.Loc → Symp Q F2) : P.faultSet ∅ p = 0 := by
  funext l; simp [faultSet]

@[simp] theorem faultSet_singleton (l : P.Loc) (p : P.Loc → Symp Q F2) :
    P.faultSet {l} p = Pi.single l (p l) := by
  funext l'
  by_cases h : l' = l
  · subst h; simp [faultSet]
  · simp [faultSet, h]

end Sets

variable {Q : Type} [Fintype Q] (P : Frag Q)

/-- An admissible branch is the fault set of its faulty locations. -/
theorem faultSet_filter (F : P.Loc → Symp Q F2) :
    P.faultSet (univ.filter fun l => F l ≠ 0) F = F := by
  funext l
  by_cases h : F l = 0 <;> simp [faultSet, h]

theorem nFaults_single (l : P.Loc) (p : Symp Q F2) (hp : p ≠ 0) :
    P.nFaults (Pi.single l p) = 1 := by
  classical
  rw [Frag.nFaults, Finset.card_eq_one]
  refine ⟨l, Finset.ext fun i => ?_⟩
  by_cases h : i = l
  · subst h; simp [hp]
  · simp [h]

/-- Adding a fault at a fault-free location adds one fault. -/
theorem nFaults_add_single {F : P.Loc → Symp Q F2} {l : P.Loc} {p : Symp Q F2} (hF : F l = 0)
    (hp : p ≠ 0) : P.nFaults (F + Pi.single l p) = P.nFaults F + 1 := by
  unfold Frag.nFaults
  rw [← Finset.card_insert_of_notMem (s := univ.filter fun l' => F l' ≠ 0) (a := l)
    (by simp [hF])]
  congr 1
  ext l'
  by_cases h : l' = l
  · subst h; simp [hF, hp]
  · simp [h]

variable [DecidableEq Q]

/-- **Induction on the faults of a branch**: a property of the admissible branches holds as soon
as it holds for no fault and is preserved by adding one fault, a nonzero Pauli operator on the
qubits of a fault-free location. -/
theorem induction_faults {Pr : (P.Loc → Symp Q F2) → Prop} (h0 : Pr 0)
    (hstep : ∀ F l p, P.Adm univ F → F l = 0 → p ≠ 0 → Symp.support p ⊆ (P.op l).support →
      Pr F → Pr (F + Pi.single l p))
    (F : P.Loc → Symp Q F2) (hF : P.Adm univ F) : Pr F := by
  induction h : P.nFaults F generalizing F with
  | zero =>
    have : F = 0 := funext fun l => by
      by_contra hl
      have : l ∈ (univ.filter fun l => F l ≠ 0) := by simpa using hl
      unfold Frag.nFaults at h
      rw [Finset.card_eq_zero] at h
      simp [h] at this
    rw [this]; exact h0
  | succ n ih =>
    have hne : F ≠ 0 := by rintro rfl; simp at h
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hne
    set F' := Function.update F l 0
    have hF' : P.Adm univ F' := ⟨fun l' hl' => absurd (mem_univ l') hl', fun l' => by
      by_cases e : l' = l
      · subst e; simp [F', Symp.support]
      · rw [show F' l' = F l' from Function.update_of_ne e _ _]; exact hF.2 l'⟩
    have hsplit : F = F' + Pi.single l (F l) := by
      funext l'
      by_cases e : l' = l
      · subst e; simp [F']
      · simp [F', e]
    have hc : P.nFaults F' = n := by
      have := P.nFaults_add_single (F := F') (l := l) (p := F l) (by simp [F']) hl
      rw [← hsplit, h] at this; omega
    rw [hsplit]
    exact hstep F' l (F l) hF' (by simp [F']) hl (hF.2 l) (ih F' hF' hc)

/-- **Additive functions of the faults from single faults.** Let `D` be additive in the faults
and `R` a relation between a radius and a value that holds at `(0, 0)` and is subadditive. If
every single fault satisfies `R 1`, every admissible branch with `s` faults satisfies `R s`. This
holds for every `t`: the filters, decoding and weight bounds are subadditive. -/
theorem additive_of_single {M : Type*} [AddCommMonoid M] (D : (P.Loc → Symp Q F2) →+ M)
    (R : ℕ → M → Prop) (h0 : R 0 0) (hadd : ∀ r s a b, R r a → R s b → R (r + s) (a + b))
    (h1 : ∀ l p, p ≠ 0 → Symp.support p ⊆ (P.op l).support → R 1 (D (Pi.single l p)))
    (F : P.Loc → Symp Q F2) (hF : P.Adm univ F) : R (P.nFaults F) (D F) := by
  refine P.induction_faults (Pr := fun F => R (P.nFaults F) (D F)) (by simpa using h0) ?_ F hF
  intro F l p _ hl hp hs ih
  rw [P.nFaults_add_single hl hp, map_add]
  exact hadd _ _ _ _ ih (h1 l p hp hs)

/-- The values of an additive function of the faults on the single faults. -/
def singleSigs {M : Type*} [AddCommMonoid M] (D : (P.Loc → Symp Q F2) →+ M) : Set M :=
  {x | ∃ l p, p ≠ 0 ∧ Symp.support p ⊆ (P.op l).support ∧ x = D (Pi.single l p)}

/-- **The signature of a branch with `s` faults is an `s`-fold sum of signatures of single
faults.** -/
theorem mem_sumPow_singleSigs {M : Type*} [AddCommMonoid M] (D : (P.Loc → Symp Q F2) →+ M)
    (F : P.Loc → Symp Q F2) (hF : P.Adm univ F) : D F ∈ sumPow (P.singleSigs D) (P.nFaults F) := by
  refine P.induction_faults (Pr := fun F => D F ∈ sumPow (P.singleSigs D) (P.nFaults F))
    (by simp) ?_ F hF
  intro F l p _ hl hp hs ih
  rw [P.nFaults_add_single hl hp, map_add]
  exact add_mem_sumPow_succ ih ⟨l, p, hp, hs, rfl⟩

/-- The data of a fault set: a nonzero Pauli operator on the qubits of every location of `S`. -/
def IsFaultSet (S : Finset P.Loc) (p : P.Loc → Symp Q F2) : Prop :=
  ∀ l ∈ S, p l ≠ 0 ∧ Symp.support (p l) ⊆ (P.op l).support

theorem IsFaultSet.adm {S : Finset P.Loc} {p : P.Loc → Symp Q F2} (h : P.IsFaultSet S p) :
    P.Adm univ (P.faultSet S p) :=
  ⟨fun l hl => absurd (mem_univ l) hl, fun l => by
    by_cases hS : l ∈ S
    · simp only [faultSet, hS, ite_true]; exact (h l hS).2
    · simp [faultSet, hS, Symp.support]⟩

theorem IsFaultSet.nFaults {S : Finset P.Loc} {p : P.Loc → Symp Q F2} (h : P.IsFaultSet S p) :
    P.nFaults (P.faultSet S p) = #S := by
  unfold Frag.nFaults
  congr 1
  ext l
  by_cases hS : l ∈ S
  · simp [faultSet, hS, (h l hS).1]
  · simp [faultSet, hS]

theorem isFaultSet_filter {F : P.Loc → Symp Q F2} (hF : P.Adm univ F) :
    P.IsFaultSet (univ.filter fun l => F l ≠ 0) F :=
  fun l hl => ⟨(mem_filter.1 hl).2, hF.2 l⟩

/-- **The branches with at most `t` faults are the fault sets of at most `t` locations**: a
property of the admissible branches with at most `t` faults, which may depend on the number of
faults, holds exactly when it holds for every set `S` of at most `t` locations carrying nonzero
Pauli operators on their qubits. -/
theorem forall_nFaults_le_iff {t : ℕ} {Pr : ℕ → (P.Loc → Symp Q F2) → Prop} :
    (∀ F, P.Adm univ F → P.nFaults F ≤ t → Pr (P.nFaults F) F) ↔
      ∀ S : Finset P.Loc, #S ≤ t → ∀ p, P.IsFaultSet S p → Pr #S (P.faultSet S p) := by
  constructor
  · intro h S hS p hp
    have := h _ hp.adm (by rw [hp.nFaults]; exact hS)
    rwa [hp.nFaults] at this
  · intro h F hF hFt
    have := h _ hFt F (P.isFaultSet_filter hF)
    rwa [P.faultSet_filter] at this

/-- **Fault sets of at most one location** (`t = 1`): no fault, or one single fault. -/
theorem faultSets_le_one {Pr : ℕ → (P.Loc → Symp Q F2) → Prop} (h0 : Pr 0 0)
    (h1 : ∀ l p, p ≠ 0 → Symp.support p ⊆ (P.op l).support → Pr 1 (Pi.single l p))
    (S : Finset P.Loc) (hS : #S ≤ 1) (p : P.Loc → Symp Q F2) (hp : P.IsFaultSet S p) :
    Pr #S (P.faultSet S p) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hS with h | h
  · rw [Finset.card_eq_zero.1 h]; simp only [faultSet_empty, card_empty]; exact h0
  · obtain ⟨l, rfl⟩ := Finset.card_eq_one.1 h
    have := hp l (mem_singleton_self l)
    simpa using h1 l (p l) this.1 this.2

end Frag

end FTQCLean.Tower
