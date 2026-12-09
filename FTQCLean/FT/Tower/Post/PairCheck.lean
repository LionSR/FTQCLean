/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.SigCheck
import FTQCLean.FT.Tower.CosetTable
import FTQCLean.FT.Tower.Post.Certificate

/-!
# The postselected fault-set check of a preparation for two faults

A verified preparation with rejection (Gottesman, Section 13.1; Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §7) accepts a branch when every detector of its verification is trivial.
Its postselected PPP and PCP for `t` errors (`PauliFrame.PrepGadget.IsPPPPost`, `IsPCPPost`)
only ask about *accepted* fault sets. The signature of a fault is a pair `(σ, ρ)`: the values
`σ` of the detectors and the residual error `ρ` on the block; it is additive in the faults, and a
fault set is accepted exactly when the `σ` part of its signature vanishes. So for `t = 2` only the
sums `a + b` of two single-fault signatures with *equal* detector values are tested, together
with the accepted single faults (`post_design.py` in `tools/d5_design`).

This file makes that a kernel check that is sound once, for every fragment:

* the encoded signatures (`σ` in the bits from `R` on, `ρ` below) of the single faults are a list
  `A` (from the backward sweep, `Reflect.sweepSigs`);
* `Post.msort` (merge sort by structural recursion on a fuel) and `Post.uniqAdj` (removal of
  adjacent duplicates) reduce `A` to its distinct elements, with membership as the only property
  used;
* `Post.singleCheck` runs the test on the accepted single faults, and `Post.pairCheck` on the
  pairs with equal high bits between two parts of `A` (a partition by a residue, so that each
  kernel evaluation stays small);
* `Post.pairCheck_sound`: the test holds on every exclusive or of at most two elements of `A`
  whose high bits vanish;
* `Tower.Frag.faultSetsPost_of_check2`: the fault-set conditions of a preparation on its accepted
  fault sets of at most two locations;
* `Tower.Gadgets.isPPPPost_PCPPost_of_faultSets`: postselected PPP and PCP of a preparation
  gadget from its accepted fault sets (any `t`);
* `Tower.Reflect.lookAny` and its soundness `Reflect.Num.passesFilter_of_lookAny`,
  `Reflect.Num.decodes_of_lookAny`: the coset-table test of `FTQCLean.FT.Tower.CosetTable` with a
  *list* of candidate corrections per syndrome (for `s = 2`, the correction of the filter must be
  chosen jointly for the `X` and the `Z` part, and the least-weight leader of one syndrome need not
  be the right choice).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 13.1,
Definitions 10.7, 10.8, 10.13 and 10.14; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7
and §8 (counting fault sets by their signatures).
-/

open Finset PauliFrame

namespace FTQCLean.Tower

namespace Post

/-! ### Sorting by structural recursion -/

/-- Insert-merge of `a` before the merge `k` of the rest of its list with a sorted list. -/
def mergeIn (a : ℕ) (k : List ℕ → List ℕ) : List ℕ → List ℕ
  | [] => a :: k []
  | b :: m => if a ≤ b then a :: k (b :: m) else b :: mergeIn a k m

/-- The merge of two lists (sorted when both are). -/
def mergeL : List ℕ → List ℕ → List ℕ
  | [], m => m
  | a :: l, m => mergeIn a (mergeL l) m

/-- The split of a list into its elements at even and at odd positions. -/
def splitAlt : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | a :: l => (a :: (splitAlt l).2, (splitAlt l).1)

/-- Merge sort with `n` levels of recursion (enough for lists of length at most `2 ^ n`). -/
def msort : ℕ → List ℕ → List ℕ
  | 0, l => l
  | _ + 1, [] => []
  | _ + 1, [a] => [a]
  | n + 1, a :: b :: l =>
    mergeL (msort n (splitAlt (a :: b :: l)).1) (msort n (splitAlt (a :: b :: l)).2)

/-- The removal of adjacent duplicates from `a :: l`. -/
def uniqFrom (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: l => if a = b then uniqFrom b l else a :: uniqFrom b l

/-- The removal of adjacent duplicates. -/
def uniqAdj : List ℕ → List ℕ
  | [] => []
  | a :: l => uniqFrom a l

theorem mem_mergeIn {x a : ℕ} {l : List ℕ} {k : List ℕ → List ℕ}
    (hk : ∀ m, x ∈ l ∨ x ∈ m → x ∈ k m) :
    ∀ m, x = a ∨ x ∈ l ∨ x ∈ m → x ∈ mergeIn a k m
  | [], h => by
    rcases h with rfl | h | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hk [] (Or.inl h))
    · simp at h
  | b :: m, h => by
    unfold mergeIn
    split_ifs
    · rcases h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hk _ h)
    · rcases h with h | h | h
      · exact List.mem_cons_of_mem _ (mem_mergeIn hk m (Or.inl h))
      · exact List.mem_cons_of_mem _ (mem_mergeIn hk m (Or.inr (Or.inl h)))
      · rcases List.mem_cons.1 h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_mergeIn hk m (Or.inr (Or.inr h)))

theorem mem_mergeL {x : ℕ} : ∀ (l m : List ℕ), x ∈ l ∨ x ∈ m → x ∈ mergeL l m
  | [], m, h => by
    rcases h with h | h
    · simp at h
    · exact h
  | a :: l, m, h => by
    refine mem_mergeIn (fun m' h' => mem_mergeL l m' h') m ?_
    rcases h with h | h
    · rcases List.mem_cons.1 h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

theorem mem_splitAlt {x : ℕ} : ∀ l : List ℕ, x ∈ l → x ∈ (splitAlt l).1 ∨ x ∈ (splitAlt l).2
  | [], h => by simp at h
  | a :: l, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact Or.inl List.mem_cons_self
    · rcases mem_splitAlt l h with h | h
      · exact Or.inr h
      · exact Or.inl (List.mem_cons_of_mem _ h)

theorem mem_msort {x : ℕ} : ∀ (n : ℕ) (l : List ℕ), x ∈ l → x ∈ msort n l
  | 0, _, h => h
  | _ + 1, [], h => h
  | _ + 1, [_], h => h
  | n + 1, a :: b :: l, h => by
    unfold msort
    refine mem_mergeL _ _ ?_
    rcases mem_splitAlt _ h with h | h
    · exact Or.inl (mem_msort n _ h)
    · exact Or.inr (mem_msort n _ h)

theorem mem_uniqFrom {x : ℕ} : ∀ (a : ℕ) (l : List ℕ), x = a ∨ x ∈ l → x ∈ uniqFrom a l
  | _, [], h => by simpa [uniqFrom] using h
  | a, b :: l, h => by
    unfold uniqFrom
    split_ifs with hab
    · refine mem_uniqFrom b l ?_
      rcases h with rfl | h
      · exact Or.inl hab
      · exact List.mem_cons.1 h
    · rcases h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_uniqFrom b l (List.mem_cons.1 h))

theorem mem_uniqAdj {x : ℕ} : ∀ l : List ℕ, x ∈ l → x ∈ uniqAdj l
  | [], h => by simp at h
  | a :: l, h => mem_uniqFrom a l (List.mem_cons.1 h)

/-! ### The check in parts -/

/-- The test `g` on `a ^^^ b` for every element `a` of `B` and every element `b` of `C` with the
same bits from `R` on. -/
def crossCheck (R : ℕ) (g : ℕ → Bool) (B C : List ℕ) : Bool :=
  B.all fun a => C.all fun b => a >>> R != b >>> R || g (a ^^^ b)

/-- The test `g` on `a ^^^ b` for every element `a` of a list and every later element `b` with the
same bits from `R` on. -/
def triCheck (R : ℕ) (g : ℕ → Bool) : List ℕ → Bool
  | [] => true
  | a :: l => (l.all fun b => a >>> R != b >>> R || g (a ^^^ b)) && triCheck R g l

/-- The part `i` of `A` for `m` parts by the residue modulo `m` of the label `part`. -/
def partOf (m : ℕ) (part : ℕ → ℕ) (A : List ℕ) (i : ℕ) : List ℕ :=
  A.filter fun a => part a % m == i

/-- **The check of the accepted single faults**: the test `good s` on `0` (`s = 0, 2`) and on
every element of `A` whose bits from `R` on vanish (`s = 1`). -/
def singleCheck (R : ℕ) (good : ℕ → ℕ → Bool) (A : List ℕ) : Bool :=
  good 0 0 && good 2 0 && A.all fun a => a >>> R != 0 || good 1 a

/-- **The check of the accepted pairs between the parts `i ≤ j`**: the test `good 2` on the
exclusive or of two elements of the parts `i` and `j` of `A` with equal bits from `R` on (each
unordered pair once). -/
def pairCheck (R m : ℕ) (part : ℕ → ℕ) (good : ℕ → ℕ → Bool) (A : List ℕ) (i j : ℕ) : Bool :=
  if i = j then triCheck R (good 2) (partOf m part A i)
  else crossCheck R (good 2) (partOf m part A i) (partOf m part A j)

theorem crossCheck_sound {R : ℕ} {g : ℕ → Bool} {B C : List ℕ} (h : crossCheck R g B C = true)
    {a b : ℕ} (ha : a ∈ B) (hb : b ∈ C) (hR : a >>> R = b >>> R) : g (a ^^^ b) = true := by
  simp only [crossCheck, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  exact (h a ha b hb).resolve_left (not_not.2 hR)

theorem triCheck_sound {R : ℕ} {g : ℕ → Bool} :
    ∀ {l : List ℕ}, triCheck R g l = true →
      ∀ a ∈ l, ∀ b ∈ l, a >>> R = b >>> R → a ≠ b → g (a ^^^ b) = true
  | [], _, a, ha, _, _, _, _ => by simp at ha
  | c :: l, h, a, ha, b, hb, hR, hne => by
    simp only [triCheck, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne,
      ne_eq] at h
    rcases List.mem_cons.1 ha with rfl | ha'
    · rcases List.mem_cons.1 hb with rfl | hb'
      · exact absurd rfl hne
      · exact (h.1 b hb').resolve_left (not_not.2 hR)
    · rcases List.mem_cons.1 hb with rfl | hb'
      · rw [Nat.xor_comm]
        exact (h.1 a ha').resolve_left (not_not.2 hR.symm)
      · exact triCheck_sound h.2 a ha' b hb' hR hne

theorem shiftRight_xor_eq_zero {R a b : ℕ} (h : (a ^^^ b) >>> R = 0) : a >>> R = b >>> R := by
  apply Nat.eq_of_testBit_eq
  intro i
  have := congrArg (·.testBit i) h
  simp only [Nat.testBit_shiftRight, Nat.testBit_xor, Nat.zero_testBit] at this ⊢
  revert this
  cases a.testBit (R + i) <;> cases b.testBit (R + i) <;> simp

/-- **Soundness of the postselected check for two faults**: the check of the accepted single
faults and the checks of the pairs between all parts `i ≤ j < m` give the test `good s` on every
exclusive or `y` of `s ≤ 2` elements of `A` whose bits from `R` on vanish (the parts bound the
size of each kernel evaluation). -/
theorem pairCheck_sound {R m : ℕ} {part : ℕ → ℕ} {good : ℕ → ℕ → Bool} {A : List ℕ}
    (hm : 0 < m) (h1 : singleCheck R good A = true)
    (h2 : ∀ i < m, ∀ j < m, i ≤ j → pairCheck R m part good A i j = true) :
    ∀ s ≤ 2, ∀ y, XorSum A s y → y >>> R = 0 → good s y = true := by
  simp only [singleCheck, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne,
    ne_eq] at h1
  obtain ⟨⟨h00, h20⟩, h1⟩ := h1
  have hmem : ∀ a ∈ A, a ∈ partOf m part A (part a % m) := fun a ha => by
    simp [partOf, ha]
  intro s hs y hy hR
  rcases hy with _ | ⟨hy, ha⟩
  · exact h00
  · rename_i s' y' a
    rcases hy with _ | ⟨hy', hb⟩
    · rw [Nat.zero_xor] at hR ⊢
      exact (h1 a ha).resolve_left (not_not.2 hR)
    · rename_i s'' y'' b
      rcases hy' with _ | ⟨_, _⟩
      · rw [Nat.zero_xor] at hR ⊢
        have hab := shiftRight_xor_eq_zero hR
        by_cases hne : b = a
        · rw [hne, Nat.xor_self]; exact h20
        have hi := Nat.mod_lt (part b) hm
        have hj := Nat.mod_lt (part a) hm
        rcases lt_trichotomy (part b % m) (part a % m) with hlt | heq | hlt
        · have := h2 _ hi _ hj hlt.le
          simp only [pairCheck, hlt.ne, ↓reduceIte] at this
          exact crossCheck_sound this (hmem b hb) (hmem a ha) hab
        · have := h2 _ hi _ hj heq.le
          simp only [pairCheck, heq, ↓reduceIte] at this
          exact triCheck_sound this b (heq ▸ hmem b hb) a (hmem a ha) hab hne
        · have := h2 _ hj _ hi hlt.le
          simp only [pairCheck, hlt.ne, ↓reduceIte] at this
          rw [Nat.xor_comm]
          exact crossCheck_sound this (hmem a ha) (hmem b hb) hab.symm
      · omega

end Post

/-! ### Accepted fault sets of a preparation -/

namespace Frag

variable {Q : Type} [Fintype Q] [DecidableEq Q] (P : Frag Q) {κ : Type} [Fintype κ]
  {U : Type} [AddCommGroup U]

/-- **The fault-set conditions of a postselected preparation from a Boolean check** (two faults;
Gottesman, Section 13.1 with Definitions 10.13–10.14): if the output of a branch is its residual
error `ρ F`, an accepted branch has trivial detector values `σ F`, and the encoding `c` of a
signature with trivial detector values has no bits from `R` on, then the test `good` on the
exclusive ors of at most two encoded single-fault signatures `A` with no bits from `R` on (the
conclusion of `Post.pairCheck_sound`) gives the filter and the
decoding on every accepted set of at most two faults. -/
theorem faultSetsPost_of_check2 (out : (P.Loc → Symp Q F2) → Symp κ F2)
    (ρ : (P.Loc → Symp Q F2) →+ Symp κ F2) (σ : (P.Loc → Symp Q F2) →+ U)
    (hout : ∀ F, out F = ρ F) (acc : (P.Loc → Symp Q F2) → Prop) (hacc : ∀ F, acc F → σ F = 0)
    (W T : Submodule F2 (Symp κ F2)) (c : U × Symp κ F2 → ℕ) (hc0 : c 0 = 0)
    (hc : ∀ x y, c (x + y) = c x ^^^ c y) (R : ℕ)
    (hR : ∀ x : U × Symp κ F2, x.1 = 0 → c x >>> R = 0)
    (A : List ℕ) (hA : ∀ x ∈ P.singleSigs (σ.prod ρ), c x ∈ A) (good : ℕ → ℕ → Bool)
    (hgood : ∀ s x, good s (c x) = true → PassesFilter W s x.2 ∧ Decodes T 2 x.2 0)
    (hchk : ∀ s ≤ 2, ∀ y, XorSum A s y → y >>> R = 0 → good s y = true) :
    ∀ S : Finset P.Loc, #S ≤ 2 → ∀ p, P.IsFaultSet S p → acc (P.faultSet S p) →
      PassesFilter W #S (out (P.faultSet S p)) ∧ Decodes T 2 (out (P.faultSet S p)) 0 := by
  intro S hS p hp ha
  have hm := P.mem_sumPow_singleSigs (σ.prod ρ) _ hp.adm
  rw [hp.nFaults] at hm
  have hx := xorSum_of_mem_sumPow c hc0 hc hA _ _ hm
  have hg := hchk _ hS _ hx (hR _ (hacc _ ha))
  have := hgood _ _ hg
  simpa [hout] using this

end Frag

/-! ### Postselected PPP and PCP of a preparation gadget -/

namespace Gadgets

variable (G : Gadgets)

/-- **Postselected PPP and PCP of a preparation gadget from its accepted fault sets** (Gottesman,
Definitions 10.13 and 10.14 with Section 13.1, any `t`): if the output of every set `S` of at
most `t` faulty locations whose record flip is accepted passes the `#S`-filter of `W` and decodes
with `t` errors to `T`, the gadget has the postselected PPP and PCP for `t` errors. -/
theorem isPPPPost_PCPPost_of_faultSets (acc : (k : Kind) → ((G.gate k).Loc → F2) → Bool)
    (k : Kind) (W T : Submodule F2 (Symp (Fin k.arity × G.B) F2)) (t : ℕ)
    (h : ∀ S : Finset (G.gate k).Loc, #S ≤ t → ∀ p, (G.gate k).IsFaultSet S p →
      acc k ((G.gate k).flipIn 0 ((G.gate k).faultSet S p)) = true →
      PassesFilter W #S (G.faultOut k ((G.gate k).faultSet S p)) ∧
        Decodes T t (G.faultOut k ((G.gate k).faultSet S p)) 0) :
    (G.prepGadget k).IsPPPPost (G.BranchAcc acc k) W t ∧
      (G.prepGadget k).IsPCPPost (G.BranchAcc acc k) T t := by
  have key := (G.gate k).forall_nFaults_le_iff (t := t)
    (Pr := fun n F => acc k ((G.gate k).flipIn 0 F) = true →
      PassesFilter W n (G.faultOut k F) ∧ Decodes T t (G.faultOut k F) 0) |>.2 h
  refine ⟨fun φ ha hφ => ?_, fun φ ha hφ => ?_⟩
  · rw [prepGadget_out]; exact (key φ.1 φ.2 hφ ha).1
  · rw [prepGadget_out]; exact (key φ.1 φ.2 hφ ha).2

end Gadgets

/-! ### Coset tables with several candidates per syndrome -/

namespace Reflect

/-- **The test of a lookup among candidates**: some pair of candidate masks, `a` in the list of
`TA` at `σa` (the `X` part) and `b` in the list of `TB` at `σb` (the `Z` part), has the syndrome
pair `(σa, σb)` and at most `s` qubits in the union of its supports. -/
def lookAny (pos : List ℕ) (gA gB : List (ℕ × ℕ)) (s : ℕ) (TA TB : List (List ℕ)) (σa σb : ℕ) :
    Bool :=
  (TA.getD σa []).any fun a => (TB.getD σb []).any fun b =>
    decide (wtM pos (a ||| b) ≤ s) && synNat pos gA (a, b) == σa && synNat pos gB (a, b) == σb

namespace Num

variable {Q : Type} [Fintype Q] (N : Num Q)

/-- **A lookup among candidates that passes its test clears the syndrome** with a correction of
weight at most `s`. -/
theorem exists_of_lookAny {pos : List ℕ} (hpos : Enum N pos) (gA gB : List (ℕ × ℕ)) (s : ℕ)
    (TA TB : List (List ℕ)) (v : Symp Q F2)
    (h : lookAny pos gA gB s TA TB (N.synA gA v) (N.synA gB v) = true) :
    ∃ f : Symp Q F2, Symp.weight f ≤ s ∧ N.synA gA (v + f) = 0 ∧ N.synA gB (v + f) = 0 := by
  simp only [lookAny, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨a, -, b, -, ⟨hw, ha⟩, hb⟩ := h
  refine ⟨N.dec (a, b), (N.weight_dec_le hpos _).trans hw, ?_, ?_⟩
  · rw [synA_add, N.synA_dec hpos, ha, Nat.xor_self]
  · rw [synA_add, N.synA_dec hpos, hb, Nat.xor_self]

/-- **The `s`-filter from a lookup among candidates** (Gottesman, Definition 10.7). -/
theorem passesFilter_of_lookAny {pos : List ℕ} (hpos : Enum N pos)
    {V : Submodule F2 (Symp Q F2)} (gA gB : List (ℕ × ℕ))
    (hV : ∀ v, v ∈ Symp.dual V ↔ ∀ g ∈ gA ++ gB, N.pairA g v = 0) (s : ℕ)
    (TA TB : List (List ℕ)) (v : Symp Q F2)
    (h : lookAny pos gA gB s TA TB (N.synA gA v) (N.synA gB v) = true) : PassesFilter V s v := by
  obtain ⟨f, hf, ha, hb⟩ := N.exists_of_lookAny hpos gA gB s TA TB v h
  refine ⟨f, hf, (hV _).2 fun g hg => ?_⟩
  rcases List.mem_append.1 hg with hg | hg
  · exact (N.synA_eq_zero_iff gA _).1 ha g hg
  · exact (N.synA_eq_zero_iff gB _).1 hb g hg

/-- **Decoding from a lookup among candidates** (Gottesman, Definition 10.8): if `V` is cut out
by the generators `gA ++ gB`, a frame whose lookup passes its test is at most `s` errors away from
`V`. -/
theorem decodes_of_lookAny {pos : List ℕ} (hpos : Enum N pos) {V : Submodule F2 (Symp Q F2)}
    (gA gB : List (ℕ × ℕ)) (hV : ∀ v, v ∈ V ↔ ∀ g ∈ gA ++ gB, N.pairA g v = 0) (s : ℕ)
    (TA TB : List (List ℕ)) (v : Symp Q F2)
    (h : lookAny pos gA gB s TA TB (N.synA gA v) (N.synA gB v) = true) :
    Decodes V s v 0 := by
  obtain ⟨f, hf, ha, hb⟩ := N.exists_of_lookAny hpos gA gB s TA TB v h
  refine ⟨f, hf, ?_⟩
  rw [add_zero]
  refine (hV _).2 fun g hg => ?_
  rcases List.mem_append.1 hg with hg | hg
  · exact (N.synA_eq_zero_iff gA _).1 ha g hg
  · exact (N.synA_eq_zero_iff gB _).1 hb g hg

end Num

/-- **The test of a lookup among checked candidates**: some pair of candidate masks, `a` in the
list of `TA` at `σa` and `b` in the list of `TB` at `σb`, has at most `s` qubits in the union of
its supports. With tables whose entries carry their syndromes (`tableOK`) this is `lookAny`
without recomputing the syndromes at every lookup. -/
def lookW (pos : List ℕ) (s : ℕ) (TA TB : List (List ℕ)) (σa σb : ℕ) : Bool :=
  (TA.getD σa []).any fun a => (TB.getD σb []).any fun b => decide (wtM pos (a ||| b) ≤ s)

/-- **The check of two candidate tables**: every entry `a` of `TA` at `σ` has the syndrome pair
`(σ, 0)` as the mask pair `(a, 0)`, and every entry `b` of `TB` at `σ` has the syndrome pair
`(0, σ)` as the mask pair `(0, b)`, for the generators `gA` and `gB`. -/
def tableOK (pos : List ℕ) (gA gB : List (ℕ × ℕ)) (TA TB : List (List ℕ)) : Bool :=
  (List.range TA.length).all (fun σ => (TA.getD σ []).all fun a =>
      synNat pos gA (a, 0) == σ && synNat pos gB (a, 0) == 0) &&
    (List.range TB.length).all fun σ => (TB.getD σ []).all fun b =>
      synNat pos gA (0, b) == 0 && synNat pos gB (0, b) == σ

theorem synNat_pair (pos : List ℕ) (gens : List (ℕ × ℕ)) (a b : ℕ) :
    synNat pos gens (a, b) = synNat pos gens (a, 0) ^^^ synNat pos gens (0, b) := by
  have h : (a, b) = xor2 (a, 0) (0, b) := by simp [xor2]
  rw [synNat, synNat, synNat, ← vals_xor]
  exact vals_congr _ fun g _ => by rw [h, sympM_xor2]

theorem lt_length_of_mem_getD {T : List (List ℕ)} {σ a : ℕ} (h : a ∈ T.getD σ []) :
    σ < T.length := by
  by_contra hσ
  rw [List.getD_eq_default _ _ (not_lt.1 hσ)] at h
  simp at h

/-- **A lookup among checked candidates is a lookup among candidates**: on tables that pass
`tableOK`, the test `lookW` implies the test `lookAny`. -/
theorem lookAny_of_lookW {pos : List ℕ} {gA gB : List (ℕ × ℕ)} {s : ℕ} {TA TB : List (List ℕ)}
    (htab : tableOK pos gA gB TA TB = true) {σa σb : ℕ} (h : lookW pos s TA TB σa σb = true) :
    lookAny pos gA gB s TA TB σa σb = true := by
  simp only [tableOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at htab
  simp only [lookW, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨a, ha, b, hb, hw⟩ := h
  obtain ⟨ha1, ha2⟩ := htab.1 σa (lt_length_of_mem_getD ha) a ha
  obtain ⟨hb1, hb2⟩ := htab.2 σb (lt_length_of_mem_getD hb) b hb
  simp only [lookAny, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨a, ha, b, hb, ⟨hw, ?_⟩, ?_⟩
  · rw [synNat_pair, ha1, hb1, Nat.xor_zero]
  · rw [synNat_pair, ha2, hb2, Nat.zero_xor]

end Reflect

end FTQCLean.Tower
