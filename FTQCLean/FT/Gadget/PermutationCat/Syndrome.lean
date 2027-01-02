/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import FTQCLean.FT.Gadget.PermutationCat.Cat
import FTQCLean.FT.Decoding.GadgetRecords
import FTQCLean.FT.Counting.Peierls

/-!
# Repeated, distance-preserving Shor extraction by permutation cats

One sector at a time. For bit errors, `A` gives the X checks that can propagate
an error, and `P.H` the Z checks that sense it. Exchange the roles for phase
errors. Each row has a private cat, one arm per incident qubit, with unused
arms allowed. A round performs all X couplings before all Z couplings. Thus the
X cats act before the Z syndrome of this round and the Z cats after the X
syndrome. The decoder uses the individual comparison flags of the spreading
cats jointly with the differences of noisy syndrome strings.

The spacetime model includes a known initial syndrome and a perfect terminal
syndrome. Each data site is allowed an arbitrary local report disturbance on
its incident checks and one final bit change in a faulty round. Faults of
sensing cats can affect their individual reports. These are adversarial
allowances. The rate is on charged circuit locations, not on time steps of motion.
-/

open Finset Matrix Equiv

namespace PermutationCat.Syndrome

section Records

variable {J K O Q V : Type} {A : Matrix J Q F2} {r T : ℕ}

/-- Distinct cat arms for the distinct qubits of one row. Choices off the
support of the row have no effect. -/
structure Ports (A : Matrix J Q F2) (V : Type) where
  arm : J → Q → V
  inj : ∀ i q q', A i q ≠ 0 → A i q' ≠ 0 → arm i q = arm i q' → q = q'

/-- Check weight alone determines the required width, even with dependent,
empty, or unequal rows. -/
theorem exists_ports [Fintype Q] [Fintype V] [Nonempty V]
    (h : ∀ i, hammingNorm (A i) ≤ Fintype.card V) : Nonempty (Ports A V) := by
  classical
  have hh (i : J) : Nonempty ({q : Q // A i q ≠ 0} ↪ V) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_subtype]; exact h i)
  let e (i : J) := Classical.choice (hh i)
  obtain ⟨v⟩ := ‹Nonempty V›
  refine ⟨⟨fun i q => if hq : A i q ≠ 0 then e i ⟨q, hq⟩ else v, ?_⟩⟩
  intro i q q' hq hq' he
  simp only [dite_eq_left hq, dite_eq_left hq'] at he
  exact congrArg Subtype.val ((e i).injective he)

/-- Bit mask from controlled operations on the support of a single check. -/
def spread (a : Ports A V) (i : J) (x : V → F2) : Q → F2 :=
  fun q => A i q * x (a.arm i q)

theorem spread_add (a : Ports A V) (i : J) (x y : V → F2) :
    spread a i (x + y) = spread a i x + spread a i y := by
  funext q
  simp [spread, mul_add]

theorem spread_const (a : Ports A V) (i : J) (b : F2) :
    spread a i (fun _ => b) = b • A i := by
  funext q
  simp [spread, mul_comm]

variable [Fintype Q]

theorem spread_weight [Fintype V] (a : Ports A V) (i : J) (x : V → F2) :
    hammingNorm (spread a i x) ≤ hammingNorm x := by
  apply card_le_card_of_injOn (a.arm i)
  · intro q hq
    have h := (mem_filter.mp hq).2
    exact mem_filter.mpr ⟨mem_univ _, fun hz => h (by simp [spread, hz])⟩
  · intro q hq q' hq'
    exact a.inj i q q' (fun hh => (mem_filter.mp hq).2 (by simp [spread, hh]))
      (fun hh => (mem_filter.mp hq').2 (by simp [spread, hh]))

variable [Fintype K] [Fintype O] {P : DistProblem K O Q}

/-- The spreading rows are stabilizers for the data distance problem. -/
def Harmless (P : DistProblem K O Q) (A : Matrix J Q F2) : Prop :=
  ∀ i, P.H *ᵥ A i = 0 ∧ P.L *ᵥ A i = 0

theorem harmless_x (C : CSSCode Q) {H : Matrix K Q F2}
    (hA : LinearCode.ofGenerator A = C.C_X) (hH : LinearCode.ofGenerator H = C.C_Z) :
    Harmless (C.xDistProblem H) A := by
  intro i
  have hi : A i ∈ C.C_X := hA ▸ LinearCode.row_mem_ofGenerator A i
  refine ⟨?_, (C.xLogicalMatrix_mulVec_eq_zero_iff _).mpr hi⟩
  change H *ᵥ A i = 0
  rw [← LinearCode.mem_ofCheck, ← LinearCode.dual_ofGenerator, hH]
  exact C.orth hi

theorem harmless_z (C : CSSCode Q) {H : Matrix K Q F2}
    (hA : LinearCode.ofGenerator A = C.C_Z) (hH : LinearCode.ofGenerator H = C.C_X) :
    Harmless (C.zDistProblem H) A :=
  harmless_x C.dual hA hH

/-- Same-sector check preparations, data sites and opposite-sector reports in
each noisy round. -/
abbrev Node (J K Q : Type) (T : ℕ) := Fin T × (J ⊕ Q ⊕ K)

/-- Time differences of the reports, including a terminal comparison. -/
abbrev Detector (K : Type) (T : ℕ) := Fin (T + 1) × K

/-- Private comparison flags of the potentially spreading checks. -/
abbrev Flags (J V : Type) (r T : ℕ) := Fin T → J → Fin r → V → F2

/-- Physical locations are tagged by their gadget and round. There are
`(r+1)|V|` possible tags per gadget. Data and sensing sites may use a subset. -/
abbrev Site (J K Q V : Type) (r T : ℕ) := Node J K Q T × Loc V r

/-- A local history reduced to the physical faults, final data change and
noisy report mask. In the spreading case a whole cat path is required to
produce the particular comparison flags. -/
structure Action (Q K V : Type) (r : ℕ) where
  faults : Finset (Loc V r)
  data : Q → F2
  mask : K → F2

/-- Stamp the data effect in the current (`false`) or next (`true`) difference.
These two cases allow a single ordering of the X and Z parts of the circuit. -/
def stamp (late : Bool) (t : Fin T) : Fin (T + 1) :=
  if late then t.succ else t.castSucc

theorem stamp_injective (late : Bool) : Function.Injective (stamp (T := T) late) := by
  cases late
  · exact Fin.castSucc_injective T
  · exact Fin.succ_injective T

/-- Place one column at the indicated instant. -/
def atTime (t : Fin (T + 1)) (x : K → F2) : Detector K T → F2 :=
  fun d => if d.1 = t then x d.2 else 0

/-- A report error changes two consecutive differences. -/
def changes (P : DistProblem K O Q) (late : Bool) (t : Fin T)
    (u : Action Q K V r) : Detector K T → F2 :=
  atTime (stamp late t) (P.H *ᵥ u.data) + atTime t.castSucc u.mask + atTime t.succ u.mask

/-- Sum all detector counts of each opposite-sector check. -/
def collapse (K : Type) (T : ℕ) : (Detector K T → F2) →ₗ[F2] (K → F2) where
  toFun x k := ∑ t, x (t, k)
  map_add' x y := by ext k; simp [sum_add_distrib]
  map_smul' c x := by ext k; simp [Finset.mul_sum]

omit [Fintype K] in
theorem collapse_time (t : Fin (T + 1)) (x : K → F2) :
    collapse K T (atTime t x) = x := by
  funext k
  simp [collapse, atTime]

theorem collapse_changes (late : Bool) (t : Fin T) (u : Action Q K V r) :
    collapse K T (changes P late t u) = P.H *ᵥ u.data := by
  simp only [changes, map_add, collapse_time, add_assoc, F2.vec_add_self, add_zero]

variable (p : Fin r → Perm V) (a : Ports A V)

/-- Data-site faults may corrupt any report sampled during the round on that
site. This includes faults of the two-qubit coupling, even if both atoms err. -/
def Allows (P : DistProblem K O Q) (z : Flags J V r T)
    (i : Node J K Q T) (u : Action Q K V r) : Prop :=
  match i.2 with
  | .inl j => u.mask = 0 ∧ ∃ X, Consistent p (z i.1 j) u.faults X ∧ u.data = spread a j (out X)
  | .inr (.inl q) => (u.faults = ∅ → u.data = 0 ∧ u.mask = 0) ∧
      (∀ q', q' ≠ q → u.data q' = 0) ∧ ∀ k, P.H k q = 0 → u.mask k = 0
  | .inr (.inr k) => u.data = 0 ∧ (u.faults = ∅ → u.mask = 0) ∧
      ∀ k', k' ≠ k → u.mask k' = 0

/-- The local choices are finite, even though they may arise from arbitrary
complex operators. They are conditioned on the private flags. -/
abbrev Choice (P : DistProblem K O Q) (z : Flags J V r T) (i : Node J K Q T) :=
  {u : Action Q K V r // Allows p a P z i u}

variable {p a} {z : Flags J V r T} {i : Node J K Q T} {u v : Action Q K V r}

theorem Allows.clean_mask (hu : Allows p a P z i u) (hf : u.faults = ∅) : u.mask = 0 := by
  rcases i with ⟨t, j | q | k⟩
  · exact hu.1
  · exact (hu.1 hf).2
  · exact hu.2.1 hf

variable [Fintype V] [DecidableEq V]

omit [Fintype K] [Fintype V] in
/-- A single error on a data wire costs at most one, no matter how many
opposite-sector reports it might disturb along the same wire. -/
private theorem one_site (q : Q) (h : ∀ q', q' ≠ q → u.data q' = 0)
    (h' : ∀ q', q' ≠ q → v.data q' = 0)
    (h0 : u.faults = ∅ → u.data = 0) (h0' : v.faults = ∅ → v.data = 0) :
    hammingNorm (u.data + v.data) ≤ #(u.faults ∪ v.faults) := by
  rcases Nat.eq_zero_or_pos #(u.faults ∪ v.faults) with he | hpos
  · obtain ⟨hu, hv⟩ : u.faults = ∅ ∧ v.faults = ∅ := by simpa using he
    simp [h0 hu, h0' hv]
  · have hm (j : Q) (hj : j ∈ F2.support (u.data + v.data)) : j = q := by
      by_contra hne
      exact F2.mem_support.mp hj (by simp [h j hne, h' j hne])
    rw [← F2.card_support]
    exact (card_le_one.mpr fun j hj k hk => (hm j hj).trans (hm k hk).symm).trans hpos

/-- **Removing hooks.** The global cat flip is a full stabilizer row.
After removing it, each faulty location is charged at most one data site,
even when two histories use different fault operators at the same location. -/
theorem Allows.reduce (hu : Allows p a P z i u) (hv : Allows p a P z i v)
    (hp : PermutationExpansion.Expands p) (ha : Harmless P A) :
    ∃ e : Q → F2, hammingNorm e ≤ #(u.faults ∪ v.faults) ∧
      P.H *ᵥ e = P.H *ᵥ u.data + P.H *ᵥ v.data ∧
      P.L *ᵥ e = P.L *ᵥ u.data + P.L *ᵥ v.data := by
  rcases i with ⟨t, j | q | k⟩
  · obtain ⟨-, X, hX, he⟩ := hu
    obtain ⟨-, Y, hY, he'⟩ := hv
    obtain ⟨b, hb⟩ := hX.same_record hY hp
    refine ⟨spread a j (out X + out Y + fun _ => b), (spread_weight _ _ _).trans hb, ?_⟩
    simp only [spread_add, spread_const, ← he, ← he', Matrix.mulVec_add, Matrix.mulVec_smul,
      (ha j).1, (ha j).2, smul_zero, add_zero, and_self]
  · exact ⟨u.data + v.data, one_site q hu.2.1 hv.2.1 (fun h => (hu.1 h).1)
      (fun h => (hv.1 h).1), mulVec_add _ _ _, mulVec_add _ _ _⟩
  · exact ⟨0, by simp [hu.1, hv.1]⟩

/-- Label all locations by gadget, and pad every gadget to the same bank size.
Padding is allowed to have zero probability. -/
def tag (i : Node J K Q T) : Loc V r ↪ Site J K Q V r T :=
  ⟨fun l => (i, l), fun _ _ h => (Prod.mk.inj h).2⟩

def bank (i : Node J K Q T) : Finset (Site J K Q V r T) := univ.map (tag i)

omit [Fintype Q] [Fintype K] [DecidableEq V] in
theorem card_bank (i : Node J K Q T) :
    #(bank (V := V) (r := r) i) = (r + 1) * Fintype.card V := by
  rw [bank, card_map, card_univ, card_loc]

omit [Fintype Q] [Fintype K] [DecidableEq V] in
theorem separate {i j : Node J K Q T} (h : i ≠ j) :
    Disjoint (bank (V := V) (r := r) i) (bank j) := by
  refine disjoint_left.mpr fun l hi hj => ?_
  obtain ⟨x, -, rfl⟩ := mem_map.mp hi
  obtain ⟨y, -, he⟩ := mem_map.mp hj
  exact h (congrArg Prod.fst he.symm)

variable [DecidableEq J] [DecidableEq K] [DecidableEq Q]

/-- **A round-indexed model for the joint decoder.** All histories of a given
gadget match its private flags. Only differences of shared reports remain to
be matched across gadgets. -/
def model (hp : PermutationExpansion.Expands p) (ha : Harmless P A) (a : Ports A V)
    (late : Bool) (z : Flags J V r T) :
    GadgetRecords P (Choice p a P z) (Detector K T) (Site J K Q V r T) where
  bank := bank
  separate _ _ := separate
  faults i x := x.val.faults.map (tag i)
  inside i x := map_subset_map.mpr (subset_univ _)
  detect i x := changes P late i.1 x.val
  logical _ x := P.L *ᵥ x.val.data
  collapse := collapse K T
  clean i x y hx hy := by
    have hx' : x.val.faults = ∅ := by simpa using hx
    have hy' : y.val.faults = ∅ := by simpa using hy
    obtain ⟨e, hw, hH, -⟩ := x.property.reduce y.property hp ha
    have he : e = 0 := hammingNorm_eq_zero.mp (by simpa [hx', hy'] using hw)
    rw [he, Matrix.mulVec_zero, eq_comm, F2.vec_add_eq_zero_iff] at hH
    rw [changes, changes, hH, x.property.clean_mask hx', y.property.clean_mask hy']
  reduce i x y := by
    rw [← map_union, card_map, map_add, collapse_changes, collapse_changes]
    exact x.property.reduce y.property hp ha

/-- Which gadgets may influence a given shared detector. -/
def Touches (A : Matrix J Q F2) (H : Matrix K Q F2) (late : Bool)
    (d : Detector K T) (i : Node J K Q T) : Prop :=
  match i.2 with
  | .inl j => d.1 = stamp late i.1 ∧ ∃ q, A j q ≠ 0 ∧ H d.2 q ≠ 0
  | .inr (.inl q) => (d.1 = i.1.castSucc ∨ d.1 = i.1.succ) ∧ H d.2 q ≠ 0
  | .inr (.inr k) => (d.1 = i.1.castSucc ∨ d.1 = i.1.succ) ∧ d.2 = k

/-- The matrix depends on support and order alone. -/
noncomputable def incidence (A : Matrix J Q F2) (H : Matrix K Q F2)
    (late : Bool) : Matrix (Detector K T) (Node J K Q T) F2 :=
  open Classical in Matrix.of fun d i => if Touches A H late d i then 1 else 0

omit [Fintype Q] [Fintype K] [DecidableEq J] [DecidableEq K] [DecidableEq Q] in
theorem incidence_ne_zero {H : Matrix K Q F2} {late : Bool}
    {d : Detector K T} {i : Node J K Q T} :
    incidence A H late d i ≠ 0 ↔ Touches A H late d i := by
  classical
  simp [incidence]

omit [Fintype V] [DecidableEq V] [DecidableEq J] [DecidableEq K] [DecidableEq Q] in
theorem Allows.vanish (hu : Allows p a P z i u) {late : Bool} {d : Detector K T}
    (hd : ¬ Touches A P.H late d i) : changes P late i.1 u d = 0 := by
  rcases i with ⟨t, j | q | k⟩
  · obtain ⟨hm, X, -, he⟩ := hu
    change ¬(d.1 = stamp late t ∧ ∃ q, A j q ≠ 0 ∧ P.H d.2 q ≠ 0) at hd
    by_cases h : d.1 = stamp late t
    · have hzero : (P.H *ᵥ u.data) d.2 = 0 := by
        refine sum_eq_zero fun q _ => ?_
        by_cases hq : A j q = 0
        · simp [he, spread, hq]
        · exact mul_eq_zero_of_left (not_not.mp (fun hh => hd ⟨h, q, hq, hh⟩)) _
      simp [changes, atTime, hm, hzero]
    · simp [changes, atTime, hm, h]
  · change ¬((d.1 = t.castSucc ∨ d.1 = t.succ) ∧ P.H d.2 q ≠ 0) at hd
    by_cases h : P.H d.2 q = 0
    · have hzero : (P.H *ᵥ u.data) d.2 = 0 := by
        refine sum_eq_zero fun q' _ => ?_
        by_cases hq : q' = q
        · simp [hq, h]
        · simp [hu.2.1 q' hq]
      simp [changes, atTime, hu.2.2 _ h, hzero]
    · obtain ⟨h1, h2⟩ := not_or.mp (fun he => hd ⟨he, h⟩)
      cases late <;> simp [changes, atTime, stamp, h1, h2]
  · change ¬((d.1 = t.castSucc ∨ d.1 = t.succ) ∧ d.2 = k) at hd
    by_cases h : d.2 = k
    · obtain ⟨h1, h2⟩ := not_or.mp (fun he => hd ⟨he, h⟩)
      simp [changes, atTime, hu.1, h1, h2]
    · simp [changes, atTime, hu.1, hu.2.2 _ h]

theorem model_local (hp : PermutationExpansion.Expands p) (ha : Harmless P A) (a : Ports A V)
    (late : Bool) (z : Flags J V r T) :
    (model hp ha a late z).Local (incidence A P.H late) := by
  intro i x y d hd
  have hn := mt incidence_ne_zero.mpr (not_not.mpr hd)
  exact (x.property.vanish hn).trans (y.property.vanish hn).symm

variable [Fintype J]

/-- The data bit frame at the end, including every transversal coupling. -/
def total (x : ∀ i, Choice p a P z i) : Q → F2 := ∑ i, (x i).val.data

theorem label_total (hp : PermutationExpansion.Expands p) (ha : Harmless P A)
    (late : Bool) (x : ∀ i, Choice p a P z i) :
    (model hp ha a late z).label x = P.L *ᵥ total x := by
  rw [total, Matrix.mulVec_sum]
  rfl

theorem collapse_record (hp : PermutationExpansion.Expands p) (ha : Harmless P A)
    (late : Bool) (x : ∀ i, Choice p a P z i) :
    collapse K T ((model hp ha a late z).record x) = P.H *ᵥ total x := by
  change collapse K T (∑ i, changes P late i.1 (x i).val) = _
  rw [map_sum, total, Matrix.mulVec_sum]
  exact sum_congr rfl fun _ _ => collapse_changes _ _ _

/-- **No loss of data distance.** For a CSS bit sector take `P = C.xDistProblem H`.
The correction made from the joint explanation then leaves a stabilizer.
Use the dual code for the phase sector. -/
theorem correct (hp : PermutationExpansion.Expands p) (ha : Harmless P A)
    {late : Bool} {d : ℕ} (hd : P.DistGE d) {x y : ∀ i, Choice p a P z i}
    (hy : (model hp ha a late z).Minimum y)
    (he : (model hp ha a late z).record x = (model hp ha a late z).record y)
    {F : Finset (Site J K Q V r T)} (hx : (model hp ha a late z).Fits x F)
    (hf : 2 * #F < d) : P.L *ᵥ (total x + total y) = 0 := by
  rw [Matrix.mulVec_add, F2.vec_add_eq_zero_iff, ← label_total hp ha late,
    ← label_total hp ha late]
  exact (model hp ha a late z).correct hd hy he hx hf

end Records

section Sparsity

variable {J K Q : Type} {T : ℕ} [Fintype J] [Fintype K] [Fintype Q]
  [DecidableEq J] [DecidableEq K] [DecidableEq Q]
  {A : Matrix J Q F2} {H : Matrix K Q F2} {w w' c c' : ℕ}

private def overlap (A : Matrix J Q F2) (H : Matrix K Q F2) (j : J) :=
  (F2.support (A j)).biUnion fun q => F2.support (H.col q)

omit [Fintype J] [DecidableEq J] [DecidableEq Q] in
private theorem mem_overlap {j : J} {k : K} :
    k ∈ overlap A H j ↔ ∃ q, A j q ≠ 0 ∧ H k q ≠ 0 := by
  simp [overlap, F2.mem_support, Matrix.col]

omit [Fintype J] [DecidableEq J] [DecidableEq Q] in
/-- Distinct overlaps between commuting CSS rows consume at least
two incidences each. Counting incidences alone overestimates both
parts of the detector degree. -/
private theorem overlap_card (hA : ∀ j, hammingNorm (A j) ≤ w)
    (hH : ∀ q, hammingNorm (H.col q) ≤ c') (ho : ∀ j k, H k ⬝ᵥ A j = 0) (j : J) :
    #(overlap A H j) ≤ w * c' / 2 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  refine le_trans ?_ (Nat.mul_le_mul_right c' (show #(F2.support (A j)) ≤ w from hA j))
  let _ : ∀ k q, Decidable (H k q ≠ 0) := fun k q => inferInstanceAs (Decidable (H k q ≠ 0))
  refine card_mul_le_card_mul (fun k q => H k q ≠ 0) ?_ ?_
  · intro k hk
    classical
    obtain ⟨q,hq,hkq⟩ := mem_overlap.mp hk
    by_contra! hc
    have he : H k ⬝ᵥ A j = H k q * A j q := by
      rw [dotProduct]
      refine Finset.sum_eq_single_of_mem q (mem_univ _) fun b _ hb => ?_
      by_contra hn
      obtain ⟨hk',ha'⟩ := mul_ne_zero_iff.mp hn
      exact hb (card_le_one.mp (Nat.le_of_lt_succ hc)
        b (mem_filter.mpr ⟨F2.mem_support.mpr ha', hk'⟩)
        q (mem_filter.mpr ⟨F2.mem_support.mpr hq, hkq⟩))
    exact mul_ne_zero hkq hq (he.symm.trans (ho j k))
  · intro q _
    refine le_trans (card_le_card ?_) (show #(F2.support (H.col q)) ≤ c' from hH q)
    exact fun k hk => F2.mem_support.mpr (mem_filter.mp hk).2

private theorem time_count (s : Fin (T + 1)) :
    #{t : Fin T | s = t.castSucc ∨ s = t.succ} ≤ 2 := by
  have hs : ({t : Fin T | s = t.castSucc ∨ s = t.succ} : Finset _) =
      univ.filter (fun t => s = Fin.castSucc t) ∪ univ.filter (fun t => s = Fin.succ t) := by
    ext
    simp
  have hb (f : Fin T → Fin (T + 1)) (hf : Function.Injective f) :
      #{t | s = f t} ≤ 1 := card_le_one.mpr fun _ hi _ hj =>
    hf ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  rw [hs]
  exact (card_union_le _ _).trans
    (Nat.add_le_add (hb _ (Fin.castSucc_injective T)) (hb _ (Fin.succ_injective T)))

omit [DecidableEq J] [DecidableEq K] [DecidableEq Q] in
/-- Each detector sees at most one time slice of spreading checks, and at
most two time slices of data and sensing errors. -/
theorem incidence_row (hH : ∀ k, hammingNorm (H k) ≤ w')
    (hA : ∀ q, hammingNorm (A.col q) ≤ c) (ho : ∀ j k, H k ⬝ᵥ A j = 0)
    (late : Bool) (d : Detector K T) :
    hammingNorm ((incidence A H late).row d) ≤ w' * c / 2 + 2 * (w' + 1) := by
  classical
  let T₁ : Finset (Fin T) := {t : Fin T | d.1 = stamp late t}
  let T₂ : Finset (Fin T) := {t : Fin T | d.1 = t.castSucc ∨ d.1 = t.succ}
  let X : Finset (J ⊕ Q ⊕ K) := (overlap H A d.2).image Sum.inl
  let Y : Finset (J ⊕ Q ⊕ K) := (F2.support (H d.2)).image (fun q => .inr (.inl q)) ∪
    {.inr (.inr d.2)}
  have hsub : F2.support ((incidence A H late).row d) ⊆ (T₁ ×ˢ X) ∪ (T₂ ×ˢ Y) := by
    intro i hi
    have hi' := F2.mem_support.mp hi
    simp only [Matrix.row, incidence_ne_zero] at hi'
    rcases i with ⟨t, j | q | k⟩
    · obtain ⟨ht, q, hq, hq'⟩ := hi'
      exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ht⟩,
        mem_image_of_mem _ (mem_overlap.mpr ⟨q, hq', hq⟩)⟩)
    · exact mem_union_right _ (mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, hi'.1⟩, mem_union_left _
          (mem_image_of_mem _ (F2.mem_support.mpr hi'.2))⟩)
    · exact mem_union_right _ (mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, hi'.1⟩, mem_union_right _
          (mem_singleton.mpr (by rw [hi'.2]))⟩)
  have ht : #T₁ ≤ 1 := card_le_one.mpr fun _ hi _ hj => stamp_injective late
    ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have hx : #X ≤ w' * c / 2 := card_image_le.trans
    (overlap_card hH hA (fun k j => (dotProduct_comm _ _).trans (ho j k)) _)
  have hy : #Y ≤ w' + 1 := (card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans (hH d.2)) (le_of_eq (card_singleton _)))
  rw [← F2.card_support]
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  rw [card_product, card_product]
  exact Nat.add_le_add ((Nat.mul_le_mul ht hx).trans_eq (one_mul _))
    (Nat.mul_le_mul (time_count _) hy)

omit [Fintype J] [DecidableEq J] [DecidableEq K] [DecidableEq Q] in
/-- The number of shared detectors seen by any one gadget is independent
of both the block length and the number of rounds. -/
theorem incidence_col (hA : ∀ j, hammingNorm (A j) ≤ w)
    (hH : ∀ q, hammingNorm (H.col q) ≤ c') (ho : ∀ j k, H k ⬝ᵥ A j = 0)
    (late : Bool) (i : Node J K Q T) :
    hammingNorm ((incidence A H late).col i) ≤ max (w * c' / 2) (max (2 * c') 2) := by
  classical
  rw [← F2.card_support]
  rcases i with ⟨t, j | q | k⟩
  · have hsub : F2.support ((incidence A H late).col (t, .inl j)) ⊆
        {stamp late t} ×ˢ overlap A H j := by
      intro d hd
      have h := F2.mem_support.mp hd
      simp only [Matrix.col, Matrix.transpose_apply, incidence_ne_zero] at h
      exact mem_product.mpr ⟨mem_singleton.mpr h.1, mem_overlap.mpr h.2⟩
    refine (card_le_card hsub).trans (le_max_of_le_left ?_)
    rw [card_product, card_singleton, one_mul]
    exact overlap_card hA hH ho _
  · have hsub : F2.support ((incidence A H late).col (t, .inr (.inl q))) ⊆
        {t.castSucc, t.succ} ×ˢ F2.support (H.col q) := by
      intro d hd
      have h := F2.mem_support.mp hd
      simp only [Matrix.col, Matrix.transpose_apply, incidence_ne_zero] at h
      exact mem_product.mpr ⟨by simpa using h.1, F2.mem_support.mpr h.2⟩
    refine (card_le_card hsub).trans (le_max_of_le_right (le_max_of_le_left ?_))
    rw [card_product]
    exact Nat.mul_le_mul (card_le_two) (hH q)
  · have hsub : F2.support ((incidence A H late).col (t, .inr (.inr k))) ⊆
        {t.castSucc, t.succ} ×ˢ {k} := by
      intro d hd
      have h := F2.mem_support.mp hd
      simp only [Matrix.col, Matrix.transpose_apply, incidence_ne_zero] at h
      exact mem_product.mpr ⟨by simpa using h.1, mem_singleton.mpr h.2⟩
    refine (card_le_card hsub).trans (le_max_of_le_right (le_max_of_le_right ?_))
    rw [card_product, card_singleton, mul_one]
    exact card_le_two

end Sparsity

section Threshold

variable {J K O Q V : Type} [Fintype J] [Fintype K] [Fintype O] [Fintype Q] [Fintype V]
  [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V]
  {P : DistProblem K O Q} {A : Matrix J Q F2} {r T : ℕ} {p : Fin r → Perm V}

/-- A degree bound expressed only through check weights and qubit degrees.
The unprimed parameters concern spreading checks, the primed the sensing ones. -/
def degree (w w' c c' : ℕ) :=
  (w' * c / 2 + 2 * (w' + 1) - 1) * max (w * c' / 2) (max (2 * c') 2)

/-- Sum of the probabilities of physical fault sets on which failure is
possible, even with adversarial records and tie-breaking. -/
noncomputable def risk (hp : PermutationExpansion.Expands p) (ha : Harmless P A)
    (a : Ports A V) (late : Bool) (μ : Finset (Site J K Q V r T) → ℝ) : ℝ := by
  classical
  exact ∑ F with ∃ z : Flags J V r T, (model hp ha a late z).Failure F, μ F

/-- **Finite-length threshold at the original distance.** Each gadget has
`(r+1)|V|` available locations. Neither the number of possible private records
nor the dimension of the logical space multiplies the bound. The leading
power of the physical rate is `⌈d/2⌉`. -/
theorem risk_le (hp : PermutationExpansion.Expands p) (ha : Harmless P A)
    (a : Ports A V) (late : Bool) {w w' c c' d : ℕ}
    (hw : ∀ j, hammingNorm (A j) ≤ w) (hw' : ∀ k, hammingNorm (P.H k) ≤ w')
    (hc : ∀ q, hammingNorm (A.col q) ≤ c) (hc' : ∀ q, hammingNorm (P.H.col q) ≤ c')
    (hd : P.DistGE d) (hd1 : 1 ≤ d)
    {μ : Finset (Site J K Q V r T) → ℝ} {ε : ℝ}
    (hμ : IsLocalStochastic μ (fun _ => ε)) (hε : 0 ≤ ε)
    (hr : (Real.exp 1 * (degree w w' c c' : ℝ)) ^ 2 *
      (2 * Real.exp 1 * (↑((r + 1) * Fintype.card V) : ℝ) * ε) < 1) :
    risk hp ha a late μ ≤ BlockPeierls.bound
      (Fintype.card (Node J K Q T)) (Real.exp 1 * degree w w' c c')
      (2 * Real.exp 1 * (↑((r + 1) * Fintype.card V) : ℝ) * ε) d := by
  classical
  have hΔ : 1 ≤ degree w w' c c' := by
    unfold degree
    exact Nat.mul_pos (by omega) (by omega)
  have ho (j k) : P.H k ⬝ᵥ A j = 0 := congrFun (ha j).1 k
  exact GadgetRecords.prob_failure_le (fun z => model hp ha a late z)
    (B := bank) (fun _ => rfl) (model_local hp ha a late)
    (fun i => (card_bank i).le) (incidence_row hw' hc ho late) (incidence_col hw hc' ho late)
    le_rfl hΔ hd hd1 hμ hε hr

end Threshold

end PermutationCat.Syndrome
