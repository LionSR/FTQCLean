/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.ForMathlib.Coding.Hamming
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Set.Card

/-!
# Classical codes over a finite alphabet and their distance

A classical block code of length `ι` over an alphabet `α` is a set of words `ι → α`. No
algebraic structure on the alphabet is assumed here: this is the setting of the definitions of
a code and of its distance, and of the Hamming, Gilbert-Varshamov and Singleton bounds.

The minimum distance is a value in `ℕ∞`, equal to `⊤` for a code with at most one word, and
the working predicate is `(d : ℕ∞) ≤ C.minDist` ("distance at least `d`").

Source: Gottesman, Section 4.1 (Definitions 4.1 and 4.2, Proposition 4.1).

## Main definitions

* `ClassicalCode α ι`: the type of codes, an abbreviation for `Set (ι → α)`.
* `ClassicalCode.Corrects C E`: a decoder recovers every codeword from its image under every
  error map of `E` (Definition 4.1).
* `ClassicalCode.minDist C`: the minimum Hamming distance between distinct codewords
  (Definition 4.2).
* `ClassicalCode.CorrectsErrors C t`, `ClassicalCode.DetectsErrors C s`,
  `ClassicalCode.CorrectsErasures C s`: correction of `t` errors, detection of `s` errors and
  correction of `s` erasures, in the forms used in proofs.
* `ClassicalCode.HasParams C n K d`: `C` is an `(n, K, d)` code.

## Main statements

* `ClassicalCode.corrects_iff`: the decodability criterion.
* `ClassicalCode.correctsErrors_iff`, `ClassicalCode.correctsErasures_iff`,
  `ClassicalCode.detectsErrors_iff`: Proposition 4.1 with its converses.
-/

open Finset Function

/-- A classical block code of length `ι` over the alphabet `α`: a set of words. -/
abbrev ClassicalCode (α ι : Type*) := Set (ι → α)

namespace ClassicalCode

/-! ### Correcting a set of error maps -/

section Corrects

variable {Y Z : Type*}

/-- The set `C` of codewords corrects the set `E` of error maps if one decoder recovers every
codeword from each of its corrupted versions (Gottesman, Definition 4.1, p. 61). The book
starts from an encoder; `C` is its range, and the encoder is injective as soon as `E` is not
empty. -/
def Corrects (C : Set Y) (E : Set (Y → Z)) : Prop :=
  ∃ dec : Z → Y, ∀ e ∈ E, ∀ x ∈ C, dec (e x) = x

-- SKEL unit=classical.code size=S route=decoder by choice on the union of the images
/-- A code corrects a set of error maps if and only if two distinct codewords are never sent
to the same word by two of the errors (Gottesman, text after Definition 4.1, p. 62). -/
theorem corrects_iff [Nonempty Y] {C : Set Y} {E : Set (Y → Z)} :
    Corrects C E ↔ ∀ e ∈ E, ∀ f ∈ E, ∀ x ∈ C, ∀ y ∈ C, e x = f y → x = y := by
  sorry

theorem Corrects.mono {C C' : Set Y} {E E' : Set (Y → Z)} (h : Corrects C E) (hC : C' ⊆ C)
    (hE : E' ⊆ E) : Corrects C' E' :=
  let ⟨dec, hdec⟩ := h
  ⟨dec, fun e he x hx => hdec e (hE he) x (hC hx)⟩

end Corrects

/-! ### Error maps of bounded weight and erasures -/

section ErrorMaps

variable {α ι : Type*}

/-- The error maps of weight at most `t`: maps that change a word only inside a fixed set of
at most `t` coordinates. -/
def errorsOfWeightLE (α ι : Type*) (t : ℕ) : Set ((ι → α) → (ι → α)) :=
  {e | ∃ S : Finset ι, #S ≤ t ∧ ∀ x, ∀ i ∉ S, e x i = x i}

/-- The erasure of the coordinates in `S`: the erased entries are replaced by `none`. -/
def erase [DecidableEq ι] (S : Finset ι) (x : ι → α) : ι → Option α :=
  fun i => if i ∈ S then none else some (x i)

/-- The code corrects `s` erasures: a codeword is determined by its entries outside any set of
at most `s` coordinates. -/
def CorrectsErasures (C : ClassicalCode α ι) (s : ℕ) : Prop :=
  ∀ S : Finset ι, #S ≤ s → ∀ x ∈ C, ∀ y ∈ C, (∀ i ∉ S, x i = y i) → x = y

-- SKEL unit=classical.code size=S route=corrects_iff; the positions of none recover S
/-- Correcting `s` erasures is correcting, in the sense of Definition 4.1, the erasure maps of
all sets of at most `s` coordinates (Gottesman, Proposition 4.1, p. 63). -/
theorem correctsErasures_iff_corrects [DecidableEq ι] [Nonempty α] {C : ClassicalCode α ι}
    {s : ℕ} :
    CorrectsErasures C s ↔
      Corrects C {e : (ι → α) → (ι → Option α) | ∃ S : Finset ι, #S ≤ s ∧ e = erase S} := by
  sorry

end ErrorMaps

variable {α ι : Type*} [Fintype ι] [DecidableEq α]

/-! ### Minimum distance -/

/-- The minimum distance of a code: the least Hamming distance between two distinct codewords,
and `⊤` if the code has at most one word (Gottesman, Definition 4.2, p. 63).

**Book ambiguity:** the book defines the distance through the weight of an arbitrary error map
sending one codeword to another, without defining the weight of such a map, and then says it
is the minimum Hamming distance. The minimum Hamming distance is the definition here. The book
leaves the distance of a code with at most one word undefined; here it is `⊤`. -/
noncomputable def minDist (C : ClassicalCode α ι) : ℕ∞ :=
  ⨅ x ∈ C, ⨅ y ∈ C, ⨅ (_ : x ≠ y), (hammingDist x y : ℕ∞)

theorem le_minDist_iff {C : ClassicalCode α ι} {d : ℕ∞} :
    d ≤ minDist C ↔ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ (hammingDist x y : ℕ∞) := by
  simp only [minDist, le_iInf_iff]

/-- The working form of "distance at least `d`". -/
theorem natCast_le_minDist_iff {C : ClassicalCode α ι} {d : ℕ} :
    (d : ℕ∞) ≤ minDist C ↔ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y := by
  simp only [le_minDist_iff, Nat.cast_le]

theorem minDist_le_hammingDist {C : ClassicalCode α ι} {x y : ι → α} (hx : x ∈ C) (hy : y ∈ C)
    (hxy : x ≠ y) : minDist C ≤ hammingDist x y :=
  le_minDist_iff.1 le_rfl x hx y hy hxy

theorem minDist_eq_top_iff {C : ClassicalCode α ι} : minDist C = ⊤ ↔ C.Subsingleton := by
  rw [← top_le_iff, le_minDist_iff]
  constructor
  · intro h x hx y hy
    by_contra hxy
    exact absurd (h x hx y hy hxy) (by simp)
  · intro h x hx y hy hxy
    exact absurd (h hx hy) hxy

theorem minDist_anti {C D : ClassicalCode α ι} (h : C ⊆ D) : minDist D ≤ minDist C :=
  le_minDist_iff.2 fun _ hx _ hy hxy => minDist_le_hammingDist (h hx) (h hy) hxy

theorem one_le_minDist (C : ClassicalCode α ι) : 1 ≤ minDist C := by
  have h : ((1 : ℕ) : ℕ∞) ≤ minDist C :=
    natCast_le_minDist_iff.2 fun x _ y _ hxy => hammingDist_pos.2 hxy
  simpa using h

theorem minDist_le_card {C : ClassicalCode α ι} (hC : C.Nontrivial) :
    minDist C ≤ Fintype.card ι := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hC
  exact (minDist_le_hammingDist hx hy hxy).trans (by exact_mod_cast hammingDist_le_card_fintype)

/-- A code with at least two words has two words at distance exactly the minimum distance. -/
theorem exists_hammingDist_eq_minDist {C : ClassicalCode α ι} (hC : C.Nontrivial) :
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ minDist C = hammingDist x y := by
  by_contra hne
  push Not at hne
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1
    (fun h => hC.not_subsingleton (minDist_eq_top_iff.1 h))
  have h : ((d + 1 : ℕ) : ℕ∞) ≤ minDist C := by
    refine natCast_le_minDist_iff.2 fun x hx y hy hxy => ?_
    have h1 : (d : ℕ∞) ≤ hammingDist x y := hd ▸ minDist_le_hammingDist hx hy hxy
    have h2 : (d : ℕ∞) ≠ hammingDist x y := hd ▸ hne x hx y hy hxy
    have h3 : d ≤ hammingDist x y := by exact_mod_cast h1
    have h4 : d ≠ hammingDist x y := by exact_mod_cast h2
    omega
  rw [← hd] at h
  have : d + 1 ≤ d := by exact_mod_cast h
  omega

/-- The distance of a code closed under subtraction is the least weight of a nonzero codeword
(Gottesman, Proposition 4.5, p. 64, for linear and for additive codes). -/
theorem natCast_le_minDist_addSubgroup_iff {G : Type*} [AddGroup G] [DecidableEq G]
    (C : AddSubgroup (ι → G)) {d : ℕ} :
    (d : ℕ∞) ≤ minDist (C : Set (ι → G)) ↔ ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x := by
  rw [natCast_le_minDist_iff]
  constructor
  · intro h x hx hx0
    simpa using h x hx 0 C.zero_mem hx0
  · intro h x hx y hy hxy
    rw [hammingDist_eq_hammingNorm_sub]
    exact h _ (C.sub_mem hx hy) (sub_ne_zero.2 hxy)

/-- A nonzero word of a code closed under subtraction bounds the distance from above. -/
theorem minDist_addSubgroup_le {G : Type*} [AddGroup G] [DecidableEq G]
    (C : AddSubgroup (ι → G)) {x : ι → G} (hx : x ∈ C) (hx0 : x ≠ 0) :
    minDist (C : Set (ι → G)) ≤ hammingNorm x := by
  simpa using minDist_le_hammingDist (C := (C : Set (ι → G))) hx C.zero_mem hx0

/-! ### Errors, erasures and detection -/

/-- The code corrects `t` errors: a decoder recovers each codeword from every word within
Hamming distance `t` of it. -/
def CorrectsErrors (C : ClassicalCode α ι) (t : ℕ) : Prop :=
  ∃ dec : (ι → α) → (ι → α), ∀ x ∈ C, ∀ y, hammingDist x y ≤ t → dec y = x

/-- The code detects `s` errors: changing at most `s` coordinates of a codeword never gives
another codeword. -/
def DetectsErrors (C : ClassicalCode α ι) (s : ℕ) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, hammingDist x y ≤ s → x = y

-- SKEL unit=classical.code size=S route=a map of weight ≤ t moves x by ≤ t; conversely overwrite
/-- Correcting `t` errors is correcting, in the sense of Definition 4.1, the set of all error
maps of weight at most `t` (Gottesman, Section 4.1.2, p. 63). -/
theorem correctsErrors_iff_corrects {C : ClassicalCode α ι} {t : ℕ} :
    CorrectsErrors C t ↔ Corrects C (errorsOfWeightLE α ι t) := by
  sorry

-- SKEL unit=classical.code size=M route=triangle inequality; conversely a midpoint word
/-- A code corrects `t` errors if and only if its distance is at least `2 * t + 1`
(Gottesman, Proposition 4.1, p. 63, with its converse). -/
theorem correctsErrors_iff {C : ClassicalCode α ι} {t : ℕ} :
    CorrectsErrors C t ↔ ((2 * t + 1 : ℕ) : ℕ∞) ≤ minDist C := by
  sorry

-- SKEL unit=classical.code size=S route=the set where two codewords differ is an erasure pattern
/-- A code corrects `s` erasures if and only if its distance is at least `s + 1`
(Gottesman, Proposition 4.1, p. 63, with its converse, which the proofs of Theorems 4.15 and
4.20 use).

**Book erratum:** the book states only that distance `d` gives correction of `d - 1` erasures,
and later uses the converse without stating it. -/
theorem correctsErasures_iff {C : ClassicalCode α ι} {s : ℕ} :
    CorrectsErasures C s ↔ ((s + 1 : ℕ) : ℕ∞) ≤ minDist C := by
  sorry

/-- A code detects `s` errors if and only if its distance is at least `s + 1`
(Gottesman, Proposition 4.1, p. 63, with its converse). -/
theorem detectsErrors_iff {C : ClassicalCode α ι} {s : ℕ} :
    DetectsErrors C s ↔ ((s + 1 : ℕ) : ℕ∞) ≤ minDist C := by
  rw [natCast_le_minDist_iff]
  constructor
  · intro h x hx y hy hxy
    by_contra hlt
    exact hxy (h x hx y hy (by omega))
  · intro h x hx y hy hd
    by_contra hxy
    have := h x hx y hy hxy
    omega

/-! ### Parameters -/

/-- `C` is an `(n, K, d)` code: `n` coordinates, `K` codewords and minimum distance exactly
`d` (Gottesman, Definition 4.2, p. 63). The size of the alphabet is that of the type `α`. -/
structure HasParams (C : ClassicalCode α ι) (n K d : ℕ) : Prop where
  /-- The number of coordinates is `n`. -/
  card_index : Fintype.card ι = n
  /-- The number of codewords is `K`. -/
  ncard_eq : C.ncard = K
  /-- The minimum distance is `d`. -/
  minDist_eq : minDist C = d

end ClassicalCode
