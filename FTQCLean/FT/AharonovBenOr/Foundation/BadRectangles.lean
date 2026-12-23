/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.LocalStochastic
import Std
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic

/-!
# Bad rectangles and sparse sets of locations

Certificates for bad rectangles, their number and their probability under local stochastic faults,
and hierarchically sparse supports.
-/

namespace FTQCLean.AharonovBenOr

/-!
## Hierarchical support sparsity in Aharonov–Ben-Or

Sections 7.3–7.4 of Aharonov and Ben-Or, arXiv:quant-ph/9906129.
Leaves are locations. Rectangles have bounded branching and are represented
in a regular tree; a missing child can be padded with an empty support.
The same representation applies to the fixed-size blocks of encoded wires.

This file proves the support calculus, not the physical simulation
statement of Lemma 8.
-/

/-- Count a finite Boolean family by peeling off its last entry. -/
def tally : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, f => tally (fun i : Fin n => f i.castSucc) + (if f (Fin.last n) then 1 else 0)

theorem tally_le_size {n : Nat} (f : Fin n → Bool) : tally f ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
      have h := ih (fun i => f i.castSucc)
      cases hlast : f (Fin.last n) <;> simp [tally, hlast] <;> omega

theorem tally_false (n : Nat) : tally (fun _ : Fin n => false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tally, ih]

theorem tally_complement {n : Nat} (f : Fin n → Bool) :
    tally (fun i => !f i) + tally f = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have h := ih (fun i => f i.castSucc)
      cases hlast : f (Fin.last n) <;> simp [tally, hlast] <;> omega

theorem tally_mono {n : Nat} {f g : Fin n → Bool}
    (h : ∀ i, f i = true → g i = true) : tally f ≤ tally g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
      have h₁ := ih (fun i hi => h i.castSucc hi)
      have h₂ := h (Fin.last n)
      cases hf : f (Fin.last n) <;> cases hg : g (Fin.last n) <;>
        simp [tally, hf, hg] at h₂ ⊢ <;> omega

theorem tally_or_le {n : Nat} (f g : Fin n → Bool) :
    tally (fun i => f i || g i) ≤ tally f + tally g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
      have h := ih (fun i => f i.castSucc) (fun i => g i.castSucc)
      cases hf : f (Fin.last n) <;> cases hg : g (Fin.last n) <;>
        simp [tally, hf, hg] <;> omega

/-- An assignment of Boolean labels to leaves of a depth-`r`, arity-`m` tree.
Its labels can be fault flags or classical readout bits. -/
def Labels (m : Nat) : Nat → Type
  | 0 => Bool
  | r + 1 => Fin m → Labels m r

namespace Labels

/-- Pointwise binary operation on the leaf labels. -/
def zip {m : Nat} (f : Bool → Bool → Bool) :
    {r : Nat} → Labels m r → Labels m r → Labels m r
  | 0, x, y => f x y
  | _r + 1, x, y => fun i => zip f (x i) (y i)

/-- The same label at every leaf. -/
def constant {m : Nat} (b : Bool) : (r : Nat) → Labels m r
  | 0 => b
  | r + 1 => fun _ => constant b r

/-- A zero-level rectangle is bad precisely when it contains its one fault.
A higher-level rectangle is bad when more than `k` children are bad. -/
def bad {m : Nat} (k : Nat) : {r : Nat} → Labels m r → Bool
  | 0, x => x
  | _r + 1, x => decide (k < tally (fun i => bad k (x i)))

/-- Aharonov–Ben-Or Definitions 17 and 18, restricted to one root block. -/
def Sparse {m r : Nat} (k : Nat) (x : Labels m r) : Prop :=
  bad k x = false

theorem sparse_succ {m r k : Nat} (x : Labels m (r + 1)) :
    Sparse k x ↔ tally (fun i => bad k (x i)) ≤ k := by
  simp [Sparse, bad]

theorem sparse_empty {m r k : Nat} : Sparse k (constant (m := m) false r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [sparse_succ]
      simp only [constant, show bad k (constant (m := m) false r) = false from ih,
        tally_false]
      exact Nat.zero_le _

/-- Subadditivity of the hierarchy budget, as used for the deviation
triangle inequality immediately after Definition 17. -/
theorem sparse_union {m r k₁ k₂ : Nat} {x y : Labels m r}
    (hx : Sparse k₁ x) (hy : Sparse k₂ y) :
    Sparse (k₁ + k₂) (zip (· || ·) x y) := by
  induction r with
  | zero =>
      change x = false at hx
      change y = false at hy
      simp [hx, hy, Sparse, bad, zip]
  | succ r ih =>
      rw [sparse_succ] at hx hy ⊢
      have hchild : ∀ i : Fin m,
          bad (k₁ + k₂) (zip (· || ·) (x i) (y i)) = true →
          (bad k₁ (x i) || bad k₂ (y i)) = true := by
        intro i hi
        cases hxi : bad k₁ (x i) <;> cases hyi : bad k₂ (y i)
        · have hb := ih hxi hyi
          change bad (k₁ + k₂) (zip (· || ·) (x i) (y i)) = false at hb
          rw [hb] at hi
          contradiction
        all_goals rfl
      calc
        _ ≤ tally (fun i => bad k₁ (x i) || bad k₂ (y i)) := tally_mono hchild
        _ ≤ tally (fun i => bad k₁ (x i)) + tally (fun i => bad k₂ (y i)) :=
          tally_or_le _ _
        _ ≤ k₁ + k₂ := Nat.add_le_add hx hy

end Labels

/-!
## Sharp leaf cost for a bad rectangle

A non-sparse rectangle needs at least `(k + 1)^r` actual faulty leaves.
Distinct children have disjoint physical locations. The bound is exact for
the regular rectangle when `k < m`; this alone is not a probability bound.
-/

/-- A finite sum presented in the same order as the Boolean tally. -/
def sumNat : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat (fun i : Fin n => f i.castSucc) + f (Fin.last n)

theorem tally_mul_le_sumNat {n a : Nat} (flags : Fin n → Bool) (w : Fin n → Nat)
    (h : ∀ i, flags i = true → a ≤ w i) : tally flags * a ≤ sumNat w := by
  induction n with
  | zero => simp [tally, sumNat]
  | succ n ih =>
      have hr := ih (fun i => flags i.castSucc) (fun i => w i.castSucc)
        (fun i hi => h i.castSucc hi)
      cases hl : flags (Fin.last n)
      · simp [tally, sumNat, hl]
        omega
      · simp [tally, sumNat, hl, Nat.add_mul]
        have hw := h (Fin.last n) hl
        omega

theorem sumNat_indicator {n a : Nat} (flags : Fin n → Bool) :
    sumNat (fun i => if flags i then a else 0) = tally flags * a := by
  induction n with
  | zero => simp [tally, sumNat]
  | succ n ih =>
      cases hl : flags (Fin.last n) <;> simp [sumNat, tally, ih, hl, Nat.add_mul]

theorem tally_prefix (n a : Nat) :
    tally (fun i : Fin n => decide (i.val < a)) = min n a := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
      simp only [tally, Fin.val_castSucc, Fin.val_last, ih, decide_eq_true_eq]
      split <;> omega

namespace Labels

private theorem sumNat_zero (n : Nat) : sumNat (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumNat, ih]

/-- The number of actual physical faults, charging each leaf once. -/
def weight {m : Nat} : {r : Nat} → Labels m r → Nat
  | 0, x => if (show Bool from x) then 1 else 0
  | _r + 1, x => sumNat (fun i => weight (x i))

@[simp] theorem weight_empty {m r : Nat} :
    weight (constant (m := m) false r) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
      change sumNat (fun _ : Fin m => weight (constant (m := m) false r)) = 0
      simpa only [ih] using sumNat_zero m

/-- Every bad rectangle has exponentially many faulty leaves in its
concatenation depth. The hypothesis is just Definition 18, not a noise law. -/
theorem pow_le_weight_of_bad {m r k : Nat} {x : Labels m r} (hx : bad k x = true) :
    (k + 1) ^ r ≤ weight x := by
  induction r with
  | zero =>
      change x = true at hx
      simp [weight, hx]
  | succ r ih =>
      change decide (k < tally (fun i => bad k (x i))) = true at hx
      have hk : k + 1 ≤ tally (fun i => bad k (x i)) := of_decide_eq_true hx
      calc
        (k + 1) ^ (r + 1) = (k + 1) * (k + 1) ^ r := Nat.pow_succ'
        _ ≤ tally (fun i => bad k (x i)) * (k + 1) ^ r := Nat.mul_le_mul_right _ hk
        _ ≤ weight x := tally_mul_le_sumNat _ _ (fun _ hi => ih hi)

/-- Fill exactly the first `k + 1` children recursively, making a bad
rectangle of minimum weight whenever the branching can accommodate them. -/
def extremizer {m : Nat} (k : Nat) : (r : Nat) → Labels m r
  | 0 => true
  | r + 1 => fun i =>
      if i.val < k + 1 then extremizer (m := m) k r else constant false r

theorem extremizer_bad {m k : Nat} (hkm : k < m) (r : Nat) :
    bad k (extremizer (m := m) k r) = true := by
  induction r with
  | zero => rfl
  | succ r ih =>
      change decide (k < tally (fun i : Fin m =>
        bad k (if i.val < k + 1 then extremizer (m := m) k r else constant false r))) = true
      have hflags : (fun i : Fin m =>
          bad k (if i.val < k + 1 then extremizer (m := m) k r else constant false r)) =
          fun i => decide (i.val < k + 1) := by
        funext i
        split <;> rename_i hi
        · simp [hi, ih]
        · simp [hi, show bad k (constant (m := m) false r) = false from sparse_empty]
      rw [hflags, tally_prefix, Nat.min_eq_right (by omega : k + 1 ≤ m)]
      exact decide_eq_true (by omega)

theorem weight_extremizer {m k : Nat} (hkm : k < m) (r : Nat) :
    weight (extremizer (m := m) k r) = (k + 1) ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
      change sumNat (fun i : Fin m => weight
        (if i.val < k + 1 then extremizer (m := m) k r else constant false r)) = _
      have hweights : (fun i : Fin m => weight
          (if i.val < k + 1 then extremizer (m := m) k r else constant false r)) =
          fun i => if decide (i.val < k + 1) then (k + 1) ^ r else 0 := by
        funext i
        split <;> rename_i hi <;> simp [hi, ih]
      rw [hweights, sumNat_indicator, tally_prefix,
        Nat.min_eq_right (by omega : k + 1 ≤ m), Nat.pow_succ']

/-- If the budget reaches the arity, every positive-height rectangle is
sparse, even though its leaves need not be clean. -/
theorem sparse_of_arity_le {m r k : Nat} (h : m ≤ k) (x : Labels m (r + 1)) :
    Sparse k x :=
  (sparse_succ x).2 (Nat.le_trans (tally_le_size _) h)

end Labels

/-!
## Constructive witness extraction for bad rectangles

A bad parent admits a witness comprising exactly `k+1` bad children,
and each selected child supplies its own witness recursively. This is the
combinatorial step behind the union-bound argument in §§7.7 and 10 of
Aharonov–Ben-Or (arXiv:quant-ph/9906129).
-/

/-- Select the first `want` true flags without selecting a false flag. -/
def takeFlags (want : Nat) : {n : Nat} → (Fin n → Bool) → (Fin n → Bool)
  | 0, _ => Fin.elim0
  | n + 1, f => Fin.lastCases
      (f (Fin.last n) && decide (tally (fun i : Fin n => f i.castSucc) < want))
      (takeFlags want (fun i : Fin n => f i.castSucc))

theorem takeFlags_imp {n want : Nat} (f : Fin n → Bool) (i : Fin n)
    (hi : takeFlags want f i = true) : f i = true := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      refine Fin.lastCases ?_ (fun j => ?_) i hi
      · intro h
        simp only [takeFlags, Fin.lastCases_last, Bool.and_eq_true] at h
        exact h.1
      · intro h
        simp only [takeFlags, Fin.lastCases_castSucc] at h
        exact ih (fun i => f i.castSucc) j h

theorem tally_takeFlags (want : Nat) {n : Nat} (f : Fin n → Bool) :
    tally (takeFlags want f) = min want (tally f) := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
      simp only [tally, takeFlags, Fin.lastCases_castSucc, Fin.lastCases_last, ih]
      cases hlast : f (Fin.last n)
      · simp
      · simp only [Bool.true_and, decide_eq_true_eq, ↓reduceIte]
        split <;> omega

namespace Labels

/-- Leafwise containment of supports with the same shape. -/
def Contained {m : Nat} : {r : Nat} → Labels m r → Labels m r → Prop
  | 0, x, y => x = true → y = true
  | _r + 1, x, y => ∀ i, Contained (x i) (y i)

theorem contained_empty {m r : Nat} (x : Labels m r) :
    Contained (constant false r) x := by
  induction r with
  | zero => simp [Contained, constant]
  | succ r ih =>
      intro i
      exact ih (x i)

theorem Contained.refl {m r : Nat} (x : Labels m r) : Contained x x := by
  induction r with
  | zero => exact fun hx => hx
  | succ r ih => exact fun i => ih (x i)

theorem Contained.trans {m r : Nat} {x y z : Labels m r}
    (hxy : Contained x y) (hyz : Contained y z) : Contained x z := by
  induction r with
  | zero => exact fun hx => hyz (hxy hx)
  | succ r ih => exact fun i => ih (hxy i) (hyz i)

theorem Contained.bad_mono {m r k : Nat} {x y : Labels m r}
    (hxy : Contained x y) (hx : bad k x = true) : bad k y = true := by
  induction r with
  | zero => exact hxy hx
  | succ r ih =>
      have hc : tally (fun i => bad k (x i)) ≤ tally (fun i => bad k (y i)) :=
        tally_mono (fun i hi => ih (hxy i) hi)
      exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true hx) hc)

theorem Contained.weight_mono {m r : Nat} {x y : Labels m r} (h : Contained x y) :
    weight x ≤ weight y := by
  have sumNat_mono : ∀ {n : Nat} (f g : Fin n → Nat),
      (∀ i, f i ≤ g i) → sumNat f ≤ sumNat g := by
    intro n
    induction n with
    | zero => intro f g _; exact Nat.le_refl _
    | succ n ih =>
        intro f g h
        exact Nat.add_le_add (ih _ _ (fun i => h i.castSucc)) (h (Fin.last n))
  induction r with
  | zero =>
      change (if (show Bool from x) then 1 else 0) ≤
        (if (show Bool from y) then 1 else 0)
      cases hx : (show Bool from x)
      · simp
      · have hy := h hx
        change (show Bool from y) = true at hy
        simp [hy]
  | succ r ih =>
      exact sumNat_mono _ _ (fun i => ih (h i))

/-- The selected witness discards every unselected branch. The function
has a total definition; exact weight requires that the input be bad. -/
def witness {m : Nat} (k : Nat) : {r : Nat} → Labels m r → Labels m r
  | 0, x => x
  | r + 1, x => fun i =>
      if takeFlags (k + 1) (fun j => bad k (x j)) i then
        witness k (x i)
      else
        constant false r

theorem witness_contained {m r k : Nat} (x : Labels m r) :
    Contained (witness k x) x := by
  induction r with
  | zero => exact fun hx => hx
  | succ r ih =>
      intro i
      simp only [witness]
      split
      · exact ih (x i)
      · exact contained_empty (x i)

/-- Every bad rectangle contains an exactly minimum-weight bad support. -/
theorem witness_spec {m r k : Nat} {x : Labels m r} (hx : bad k x = true) :
    bad k (witness k x) = true ∧ weight (witness k x) = (k + 1) ^ r := by
  induction r with
  | zero =>
      change x = true at hx
      simp [witness, bad, weight, hx]
  | succ r ih =>
      let flags : Fin m → Bool := fun i => bad k (x i)
      let chosen := takeFlags (k + 1) flags
      have hk : k + 1 ≤ tally flags := of_decide_eq_true hx
      have hc : tally chosen = k + 1 := by
        simp [chosen, tally_takeFlags, Nat.min_eq_left hk]
      have hgood : ∀ i, chosen i = true →
          bad k (witness k (x i)) = true ∧ weight (witness k (x i)) = (k + 1) ^ r :=
        fun i hi => ih (takeFlags_imp flags i hi)
      have hflags : (fun i : Fin m => bad k (witness k x i)) = chosen := by
        funext i
        change bad k (if chosen i then witness k (x i) else constant false r) = chosen i
        cases hi : chosen i
        · simp [show bad k (constant (m := m) false r) = false from sparse_empty]
        · simp [(hgood i hi).1]
      have hweight : (fun i : Fin m => weight (witness k x i)) =
          fun i => if chosen i then (k + 1) ^ r else 0 := by
        funext i
        change weight (if chosen i then witness k (x i) else constant false r) = _
        cases hi : chosen i
        · simp
        · simp [(hgood i hi).2]
      constructor
      · change decide (k < tally (fun i : Fin m => bad k (witness k x i))) = true
        rw [hflags, hc]
        exact decide_eq_true (Nat.lt_succ_self _)
      · change sumNat (fun i : Fin m => weight (witness k x i)) = _
        rw [hweight, sumNat_indicator, hc, Nat.pow_succ']

end Labels

end FTQCLean.AharonovBenOr

section

open Finset
open scoped BigOperators

namespace FTQCLean.AharonovBenOr

/-!
## Counting Aharonov–Ben-Or rectangle certificates

A certificate chooses exactly `k+1` distinct children of every selected
internal node, with one certificate for each chosen child. This is the
finite family implicit in equations (10.1)–(10.3) of arXiv:quant-ph/9906129.
-/

theorem sumNat_eq_sum {n : Nat} (f : Fin n → Nat) : sumNat f = ∑ i, f i := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => rw [sumNat, Fin.sum_univ_castSucc, ih]

theorem tally_eq_filter_card {n : Nat} (f : Fin n → Bool) :
    tally f = (univ.filter (fun i => f i = true)).card := by
  rw [← Nat.mul_one (tally f), ← sumNat_indicator, sumNat_eq_sum]
  simp [Finset.sum_boole]

/-- At each internal level the children of a certificate are indexed by
the actual chosen subset of the arity, not an ordered list. -/
def Certificate (m k : Nat) : Nat → Type
  | 0 => Unit
  | r + 1 => Σ s : ↥((univ : Finset (Fin m)).powersetCard (k + 1)),
      ↥s.val → Certificate m k r

namespace Certificate

noncomputable instance {m k : Nat} (r : Nat) : Fintype (Certificate m k r) := by
  induction r with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ r ih =>
      classical
      change Fintype (Σ s : ↥((univ : Finset (Fin m)).powersetCard (k + 1)),
        ↥s.val → Certificate m k r)
      exact inferInstance

theorem card_zero (m k : Nat) : Fintype.card (Certificate m k 0) = 1 := rfl

theorem card_succ (m k r : Nat) :
    Fintype.card (Certificate m k (r + 1)) =
      m.choose (k + 1) * (Fintype.card (Certificate m k r)) ^ (k + 1) := by
  classical
  change Fintype.card (Σ s : ↥((univ : Finset (Fin m)).powersetCard (k + 1)),
    ↥s.val → Certificate m k r) = _
  rw [Fintype.card_sigma]
  have h (s : ↥((univ : Finset (Fin m)).powersetCard (k + 1))) :
      Fintype.card (↥s.val → Certificate m k r) =
        Fintype.card (Certificate m k r) ^ (k + 1) := by
    have hs := (Finset.mem_powersetCard.mp s.property).2
    rw [Fintype.card_pi]
    simp [hs]
  simp only [h, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_coe, Finset.card_powersetCard, Fintype.card_fin, Nat.cast_id]

/-- The mask of leaves certified to be faulty. -/
def mask {m k : Nat} : {r : Nat} → Certificate m k r → Labels m r
  | 0, _ => true
  | r + 1, ⟨s, c⟩ => fun i =>
      if h : i ∈ s.val then mask (c ⟨i, h⟩) else Labels.constant false r

theorem mask_bad {m k r : Nat} (c : Certificate m k r) :
    Labels.bad k c.mask = true := by
  induction r with
  | zero => rfl
  | succ r ih =>
      obtain ⟨s, c⟩ := c
      have hs := (Finset.mem_powersetCard.mp s.property).2
      have hf : (fun i : Fin m => Labels.bad k (@mask m k (r + 1) (Sigma.mk s c) i)) =
          fun i => decide (i ∈ s.val) := by
        funext i
        by_cases hi : i ∈ s.val
        · simp [mask, hi, ih]
        · simp [mask, hi, show Labels.bad k (Labels.constant (m := m) false r) =
            false from Labels.sparse_empty]
      change decide (k < tally (fun i : Fin m =>
        Labels.bad k (@mask m k (r + 1) (Sigma.mk s c) i))) = true
      rw [hf, tally_eq_filter_card]
      simp [hs]

theorem mask_weight {m k r : Nat} (c : Certificate m k r) :
    Labels.weight c.mask = (k + 1) ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
      obtain ⟨s, c⟩ := c
      have hs := (Finset.mem_powersetCard.mp s.property).2
      have hf : (fun i : Fin m => Labels.weight (@mask m k (r + 1) (Sigma.mk s c) i)) =
          fun i => if decide (i ∈ s.val) then (k + 1) ^ r else 0 := by
        funext i
        by_cases hi : i ∈ s.val <;> simp [mask, hi, ih]
      change sumNat (fun i : Fin m => Labels.weight (@mask m k (r + 1) (Sigma.mk s c) i)) = _
      rw [hf, sumNat_indicator, tally_eq_filter_card, Nat.pow_succ']
      simp [hs]

/-- The finite certificate family covers every non-sparse rectangle. -/
theorem exists_contained {m k r : Nat} {x : Labels m r} (hx : Labels.bad k x = true) :
    ∃ c : Certificate m k r, Labels.Contained c.mask x := by
  induction r with
  | zero => exact ⟨(), fun _ => hx⟩
  | succ r ih =>
      classical
      let flags : Fin m → Bool := fun i => Labels.bad k (x i)
      let chosen := takeFlags (k + 1) flags
      let s := univ.filter (fun i => chosen i = true)
      have hk : k + 1 ≤ tally flags := of_decide_eq_true hx
      have hcard : s.card = k + 1 := by
        rw [← tally_eq_filter_card, tally_takeFlags, Nat.min_eq_left hk]
      have hmem : s ∈ (univ : Finset (Fin m)).powersetCard (k + 1) :=
        Finset.mem_powersetCard.mpr ⟨subset_univ _, hcard⟩
      have hs (i : ↥s) : ∃ c : Certificate m k r, Labels.Contained c.mask (x i) :=
        ih (takeFlags_imp flags i (Finset.mem_filter.mp i.property).2)
      choose f hf using hs
      refine ⟨⟨⟨s, hmem⟩, f⟩, fun i => ?_⟩
      change Labels.Contained (if h : i ∈ s then mask (f ⟨i, h⟩) else
        Labels.constant false r) (x i)
      split
      · exact hf _
      · exact Labels.contained_empty (x i)

theorem bad_iff_exists_contained {m k r : Nat} (x : Labels m r) :
    Labels.bad k x = true ↔ ∃ c : Certificate m k r, Labels.Contained c.mask x := by
  constructor
  · exact exists_contained
  · rintro ⟨c, hc⟩
    exact hc.bad_mono c.mask_bad

end Certificate

/-!
## Bad-rectangle mass under local stochastic faults

Aharonov–Ben-Or Lemma 10 bounds non-sparse rectangles under probabilistic
noise. This version counts the same certificates directly. The joint
occurrence bound is imposed on physical leaf supports, so independent
children are sufficient but not necessary.
-/

section

variable {Ω : Type} [Fintype Ω]

/-- Event mass under a finite law of fault histories. The bounds also
apply to subnormalized laws. -/
noncomputable def eventMass (w : Ω → ℝ) (P : Ω → Prop) : ℝ := by
  classical
  exact ∑ ω with P ω, w ω

theorem eventMass_union_le {ι : Type} [Fintype ι] {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (P : ι → Ω → Prop) :
    eventMass w (fun ω => ∃ i, P i ω) ≤ ∑ i, eventMass w (P i) := by
  classical
  simpa [eventMass] using (Finset.sum_filter_exists_le (M := ℝ) univ P w hw)

/-- The probability that every leaf in a specified support is faulty
is at most `η` to the number of specified leaves. Both the noise law
and the certification retain the same physical labels. -/
def HasLocalBound {m r : Nat} (w : Ω → ℝ) (fault : Ω → Labels m r) (η : ℝ) : Prop :=
  ∀ s : Labels m r, eventMass w (fun ω => Labels.Contained s (fault ω)) ≤ η ^ Labels.weight s

theorem badMass_le {m k r : Nat} {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    {fault : Ω → Labels m r} {η : ℝ} (hloc : HasLocalBound w fault η) :
    eventMass w (fun ω => Labels.bad k (fault ω) = true) ≤
      Fintype.card (Certificate m k r) * η ^ ((k + 1) ^ r) := by
  classical
  simp_rw [Certificate.bad_iff_exists_contained]
  calc
    _ ≤ ∑ c : Certificate m k r, eventMass w
        (fun ω => Labels.Contained c.mask (fault ω)) := eventMass_union_le hw _
    _ ≤ ∑ _c : Certificate m k r, η ^ ((k + 1) ^ r) := by
      apply Finset.sum_le_sum
      intro c _
      simpa only [c.mask_weight] using hloc c.mask
    _ = _ := by simp

/-- The numerical upper bound satisfies the precise recursion of Lemma 10. -/
noncomputable def bound (m k : Nat) (η : ℝ) (r : Nat) : ℝ :=
  Fintype.card (Certificate m k r) * η ^ ((k + 1) ^ r)

@[simp] theorem bound_zero (m k : Nat) (η : ℝ) : bound m k η 0 = η := by
  simp [bound, Certificate.card_zero]

theorem bound_succ (m k : Nat) (η : ℝ) (r : Nat) :
    bound m k η (r + 1) = m.choose (k + 1) * (bound m k η r) ^ (k + 1) := by
  rw [bound, Certificate.card_succ, Nat.cast_mul, Nat.cast_pow, Nat.pow_succ, pow_mul,
    bound, mul_pow, mul_assoc]

/-- Every bad circuit history is bad at some root rectangle; the same
union bound applies even when root rectangles are correlated. -/
theorem circuitBadMass_le {ι : Type} [Fintype ι] {m k r : Nat}
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) {fault : ι → Ω → Labels m r} {η : ℝ}
    (hloc : ∀ i, HasLocalBound w (fault i) η) :
    eventMass w (fun ω => ∃ i, Labels.bad k (fault i ω) = true) ≤
      Fintype.card ι * bound m k η r := by
  classical
  calc
    _ ≤ ∑ i : ι, eventMass w (fun ω => Labels.bad k (fault i ω) = true) :=
      eventMass_union_le hw _
    _ ≤ ∑ _i : ι, bound m k η r := Finset.sum_le_sum (fun i _ => badMass_le hw (hloc i))
    _ = _ := by simp

end

/-!
## Relating hierarchical rectangles to physical fault paths

An embedding of the rectangle's addresses into the original circuit's
location type is enough. An entire circuit uses the same law on fault
sets; this module does not replace it by independently sampled rectangles.
-/

/-- An address in the rectangle with its sequence of branch indices. -/
def Address (m : Nat) : Nat → Type
  | 0 => Unit
  | r + 1 => Fin m × Address m r

namespace Address

instance {m : Nat} (r : Nat) : Fintype (Address m r) := by
  induction r with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ r ih => exact inferInstanceAs (Fintype (Fin m × Address m r))

/-- Read the final flag associated with one physical address. -/
def get {m : Nat} : {r : Nat} → Labels m r → Address m r → Bool
  | 0, x, _ => x
  | _r + 1, x, (i, a) => get (x i) a

/-- Build the hierarchy from a fault flag on each physical address. -/
def label {m : Nat} : {r : Nat} → (Address m r → Bool) → Labels m r
  | 0, f => f ()
  | _r + 1, f => fun i => label (fun a => f (i, a))

@[simp] theorem get_label {m r : Nat} (f : Address m r → Bool) (a : Address m r) :
    get (label f) a = f a := by
  induction r with
  | zero =>
      cases a
      rfl
  | succ r ih =>
      obtain ⟨i, a⟩ := a
      exact ih (fun b => f (i, b)) a

theorem contained_iff {m r : Nat} (x y : Labels m r) :
    Labels.Contained x y ↔ ∀ a : Address m r, get x a = true → get y a = true := by
  induction r with
  | zero =>
      exact ⟨fun h _ => h, fun h => h ()⟩
  | succ r ih =>
      constructor
      · intro h a
        obtain ⟨i, a⟩ := a
        exact (ih (x i) (y i)).mp (h i) a
      · intro h i
        exact (ih (x i) (y i)).mpr (fun a => h (i, a))

/-- Number of flagged physical addresses agrees with recursive weight. -/
theorem card_support {m r : Nat} (x : Labels m r) :
    (univ.filter (fun a : Address m r => get x a = true)).card = Labels.weight x := by
  classical
  induction r with
  | zero =>
      have hunit : Fintype.card (Address m 0) = 1 := Fintype.card_unit
      cases x <;> simp [get, Labels.weight, hunit]
  | succ r ih =>
      have h := Finset.sum_boole (R := ℕ) (fun a : Address m (r + 1) =>
        get x a = true) univ
      rw [Nat.cast_id] at h
      rw [← h]
      change (∑ a : Fin m × Address m r, if get (x a.1) a.2 = true then 1 else 0) = _
      rw [Fintype.sum_prod_type, Labels.weight, sumNat_eq_sum]
      congr 1
      funext i
      rw [← ih (x i)]
      simp

/-- Pull a set of faults back along the chosen rectangle embedding. -/
def faultLabels {L : Type} [DecidableEq L] {m r : Nat}
    (loc : Address m r ↪ L) (φ : Finset L) : Labels m r :=
  label (fun a => decide (loc a ∈ φ))

noncomputable def support {L : Type} {m r : Nat}
    (loc : Address m r ↪ L) (s : Labels m r) : Finset L :=
  (univ.filter (fun a : Address m r => get s a = true)).map loc

@[simp] theorem support_card {L : Type} {m r : Nat} (loc : Address m r ↪ L)
    (s : Labels m r) : (support loc s).card = Labels.weight s := by
  classical
  rw [support, Finset.card_map, card_support]

theorem support_subset_iff {L : Type} [DecidableEq L] {m r : Nat}
    (loc : Address m r ↪ L) (s : Labels m r) (φ : Finset L) :
    support loc s ⊆ φ ↔ Labels.Contained s (faultLabels loc φ) := by
  classical
  rw [contained_iff]
  simp only [faultLabels, get_label, decide_eq_true_eq]
  constructor
  · intro h a ha
    exact h (Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩)
  · intro h l hl
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hl
    exact h a (Finset.mem_filter.mp ha).2

end Address

theorem hasLocalBound_of_stochastic {L : Type} [Fintype L] [DecidableEq L]
    {m r : Nat} (loc : Address m r ↪ L) {w : Finset L → ℝ} {η : ℝ}
    (h : IsLocalStochastic w (fun _ => η)) :
    HasLocalBound w (Address.faultLabels loc) η := by
  classical
  intro s
  simpa [eventMass, ← Address.support_subset_iff loc s] using
    h.sum_superset_le (Address.support loc s)

/-- The circuit bound uses the original fault set law directly and applies
to a correlated family of rectangles. -/
theorem badMass_of_stochastic {L ι : Type} [Fintype L] [DecidableEq L] [Fintype ι]
    {m k r : Nat} (loc : ι → Address m r ↪ L) {w : Finset L → ℝ} {η : ℝ}
    (h : IsLocalStochastic w (fun _ => η)) :
    eventMass w (fun φ => ∃ i, Labels.bad k (Address.faultLabels (loc i) φ) = true) ≤
      Fintype.card ι * bound m k η r :=
  circuitBadMass_le h.nonneg (fun i => hasLocalBound_of_stochastic (loc i) h)

end FTQCLean.AharonovBenOr

end
