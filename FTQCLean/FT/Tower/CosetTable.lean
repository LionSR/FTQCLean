/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.SigSweep
import FTQCLean.FT.Tower.Reflect.Cert

/-!
# Coset-leader tables of stabilizer codes on bit masks

The filters `PassesFilter V s` and the decoding predicate `Decodes V s` of a stabilizer space `V`
(Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definitions 10.7 and 10.8)
ask for a correction of weight at most `s` that clears the syndrome. Here the syndrome of a frame
is read through a list of generators given as pairs of bit masks, and the correction is looked up
in two tables of bit masks indexed by the two halves of the syndrome (for a CSS code: the `X`
part by the syndrome of the `Z` checks, and the `Z` part by the syndrome of the `X` checks). Each
lookup carries its own test: the looked-up correction has the right syndrome and its support,
counted on the qubits, has at most `s` elements. So a table needs no correctness proof; only the
entries that the finite checks read are tested.

The statements are generic over a numbering of the qubits; an instance supplies the generators,
the characterization of `dual V` and of `V` by them (`mem_dual_span_iff_pairA` for the first),
and the two tables, computed outside the proof.

## Main results

* `Reflect.Num.passesFilter_of_lookOK` — a frame whose looked-up correction passes the test
  passes the `s`-filter.
* `Reflect.Num.decodes_of_lookOK` — the same for `Decodes`.
* `Reflect.Num.mem_dual_span_iff_pairA` — the dual of a spanned space through the pairings with
  the generators.
-/

open Finset PauliFrame

namespace FTQCLean.Tower.Reflect

/-- The syndrome of the pair of masks `f` for the generators `gens`. -/
def synNat (pos : List ℕ) (gens : List (ℕ × ℕ)) (f : ℕ × ℕ) : ℕ := vals gens fun g => sympM pos g f

/-- The number of the positions `pos` at which the mask `m` has a one. -/
def wtM (pos : List ℕ) (m : ℕ) : ℕ := (pos.filter m.testBit).length

/-- **The test of a lookup**: the correction looked up at the syndrome pair `(σa, σb)` in the
tables `TA` (its `X` part) and `TB` (its `Z` part) has that syndrome pair and weight at most `s`.
-/
def lookOK (pos : List ℕ) (gA gB : List (ℕ × ℕ)) (s : ℕ) (TA TB : List ℕ) (σa σb : ℕ) : Bool :=
  let f := (TA.getD σa 0, TB.getD σb 0)
  decide (wtM pos (f.1 ||| f.2) ≤ s) && synNat pos gA f == σa && synNat pos gB f == σb

namespace Num

variable {Q : Type} [Fintype Q] (N : Num Q)

/-- The syndrome of a frame for the generators `gens`, encoded bitwise. -/
def synA (gens : List (ℕ × ℕ)) (v : Symp Q F2) : ℕ :=
  bitsOf (gens.map fun g => decide (N.pairA g v = 1))

theorem pairA_add (P : ℕ × ℕ) (v w : Symp Q F2) :
    N.pairA P (v + w) = N.pairA P v + N.pairA P w := by
  simp only [pairA, map_add, dotProduct_add]
  ring

theorem decide_add_eq_one (a b : F2) :
    decide (a + b = 1) = (decide (a = 1) ^^ decide (b = 1)) := by
  revert a b; decide

theorem synA_add (gens : List (ℕ × ℕ)) (v w : Symp Q F2) :
    N.synA gens (v + w) = N.synA gens v ^^^ N.synA gens w := by
  simp only [synA, ← vals.eq_1]
  rw [← vals_xor]
  exact vals_congr _ fun g _ => by rw [pairA_add, decide_add_eq_one]

theorem synA_dec {pos : List ℕ} (hpos : Enum N pos) (gens : List (ℕ × ℕ)) (f : ℕ × ℕ) :
    N.synA gens (N.dec f) = synNat pos gens f := by
  rw [synA, synNat, vals]
  congr 1
  refine List.map_congr_left fun g _ => ?_
  rw [N.pairA_dec hpos, decide_b2f_eq_one]

theorem eq_one_of_ne_zero (a : F2) (h : a ≠ 0) : a = 1 := by
  revert a; decide

theorem synA_eq_zero_iff (gens : List (ℕ × ℕ)) (v : Symp Q F2) :
    N.synA gens v = 0 ↔ ∀ g ∈ gens, N.pairA g v = 0 := by
  constructor
  · intro h g hg
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    have := congrArg (·.testBit i) h
    simp only [synA, testBit_bitsOf, Nat.zero_testBit, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some,
      decide_eq_false_iff_not] at this
    by_contra hne
    exact this (eq_one_of_ne_zero _ hne)
  · intro h
    rw [synA]
    have : gens.map (fun g => decide (N.pairA g v = 1)) = gens.map fun _ => false :=
      List.map_congr_left fun g hg => by rw [h g hg]; decide
    rw [this, ← vals.eq_1, vals_false]

/-- The weight of the vector of a pair of masks is at most the number of positions at which
either mask has a one. -/
theorem weight_dec_le {pos : List ℕ} (hpos : Enum N pos) (f : ℕ × ℕ) :
    Symp.weight (N.dec f) ≤ wtM pos (f.1 ||| f.2) := by
  rw [Symp.weight, wtM, ← Finset.card_image_of_injective _ N.ι_injective]
  refine (Finset.card_le_card ?_).trans (List.toFinset_card_le _)
  intro i hi
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hi
  rw [Symp.mem_support, dec_inl, dec_inr] at hq
  rw [List.mem_toFinset, List.mem_filter]
  refine ⟨hpos.mem q, ?_⟩
  rw [Nat.testBit_or]
  rcases hq with h | h
  · cases hb : f.1.testBit (N.ι q) <;> simp_all
  · cases hb : f.2.testBit (N.ι q) <;> simp_all

/-- **A lookup that passes its test clears the syndrome** with a correction of weight at most
`s`. -/
theorem exists_of_lookOK {pos : List ℕ} (hpos : Enum N pos) (gA gB : List (ℕ × ℕ)) (s : ℕ)
    (TA TB : List ℕ) (v : Symp Q F2)
    (h : lookOK pos gA gB s TA TB (N.synA gA v) (N.synA gB v) = true) :
    ∃ f : Symp Q F2, Symp.weight f ≤ s ∧ N.synA gA (v + f) = 0 ∧ N.synA gB (v + f) = 0 := by
  simp only [lookOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hw, ha⟩, hb⟩ := h
  refine ⟨N.dec (TA.getD (N.synA gA v) 0, TB.getD (N.synA gB v) 0),
    (N.weight_dec_le hpos _).trans hw, ?_, ?_⟩
  · rw [synA_add, N.synA_dec hpos, ha, Nat.xor_self]
  · rw [synA_add, N.synA_dec hpos, hb, Nat.xor_self]

/-- **The `s`-filter from a lookup** (Gottesman, Definition 10.7): if `dual V` is cut out by the
generators `gA ++ gB`, a frame whose lookup passes its test passes the `s`-filter. -/
theorem passesFilter_of_lookOK {pos : List ℕ} (hpos : Enum N pos) {V : Submodule F2 (Symp Q F2)}
    (gA gB : List (ℕ × ℕ)) (hV : ∀ v, v ∈ Symp.dual V ↔ ∀ g ∈ gA ++ gB, N.pairA g v = 0)
    (s : ℕ) (TA TB : List ℕ) (v : Symp Q F2)
    (h : lookOK pos gA gB s TA TB (N.synA gA v) (N.synA gB v) = true) : PassesFilter V s v := by
  obtain ⟨f, hf, ha, hb⟩ := N.exists_of_lookOK hpos gA gB s TA TB v h
  refine ⟨f, hf, (hV _).2 fun g hg => ?_⟩
  rcases List.mem_append.1 hg with hg | hg
  · exact (N.synA_eq_zero_iff gA _).1 ha g hg
  · exact (N.synA_eq_zero_iff gB _).1 hb g hg

/-- **Decoding from a lookup** (Gottesman, Definition 10.8): if `V` is cut out by the generators
`gA ++ gB` (stabilizers and logical operators), a frame `v + l` whose lookup passes its test is at
most `s` errors away from the logical frame `l`. -/
theorem decodes_of_lookOK {pos : List ℕ} (hpos : Enum N pos) {V : Submodule F2 (Symp Q F2)}
    (gA gB : List (ℕ × ℕ)) (hV : ∀ v, v ∈ V ↔ ∀ g ∈ gA ++ gB, N.pairA g v = 0)
    (s : ℕ) (TA TB : List ℕ) (v l : Symp Q F2)
    (h : lookOK pos gA gB s TA TB (N.synA gA (v + l)) (N.synA gB (v + l)) = true) :
    Decodes V s v l := by
  obtain ⟨f, hf, ha, hb⟩ := N.exists_of_lookOK hpos gA gB s TA TB (v + l) h
  refine ⟨f, hf, ?_⟩
  rw [add_right_comm]
  refine (hV _).2 fun g hg => ?_
  rcases List.mem_append.1 hg with hg | hg
  · exact (N.synA_eq_zero_iff gA _).1 ha g hg
  · exact (N.synA_eq_zero_iff gB _).1 hb g hg

/-- The pairing with a `Z`-free mask of a list of qubits. -/
theorem pairA_zero_maskQ (qs : List Q) (v : Symp Q F2) :
    N.pairA (0, maskQ N qs) v = (qs.map (Symp.x v)).sum := by
  classical
  have h0 : (fun q : Q => b2f ((0 : ℕ).testBit (N.ι q))) = 0 := by funext q; simp
  unfold Num.pairA
  dsimp only
  rw [h0, zero_dotProduct, zero_add]
  exact dotProduct_decV_maskQ N qs (Symp.x v)

/-- The pairing with an `X`-free mask of a list of qubits. -/
theorem pairA_maskQ_zero (qs : List Q) (v : Symp Q F2) :
    N.pairA (maskQ N qs, 0) v = (qs.map (Symp.z v)).sum := by
  classical
  have h0 : (fun q : Q => b2f ((0 : ℕ).testBit (N.ι q))) = 0 := by funext q; simp
  unfold Num.pairA
  dsimp only
  rw [h0, zero_dotProduct, add_zero]
  exact dotProduct_decV_maskQ N qs (Symp.z v)

theorem pairA_zero_zero (v : Symp Q F2) :
    N.pairA (0, 0) v = 0 := by
  have h0 : (fun q : Q => b2f ((0 : ℕ).testBit (N.ι q))) = 0 := by funext q; simp
  unfold Num.pairA
  dsimp only
  rw [h0, zero_dotProduct, zero_dotProduct, add_zero]

/-- The pairing with a pair of masks is the symplectic form with its vector. -/
theorem pairA_eq_form (P : ℕ × ℕ) (v : Symp Q F2) : N.pairA P v = Symp.form (N.dec P) v := by
  rw [pairA, Symp.form_apply, sub_eq_add_neg, ZMod.neg_eq_self_mod_two, add_comm]
  rfl

/-- **The dual of a spanned space** is cut out by the pairings with the generators. -/
theorem mem_dual_span_iff_pairA (gens : List (ℕ × ℕ)) (v : Symp Q F2) :
    v ∈ Symp.dual (Submodule.span F2 {w | ∃ g ∈ gens, N.dec g = w}) ↔
      ∀ g ∈ gens, N.pairA g v = 0 := by
  constructor
  · intro h g hg
    rw [pairA_eq_form]
    exact Symp.mem_dual.1 h _ (Submodule.subset_span ⟨g, hg, rfl⟩)
  · intro h
    have hle : Submodule.span F2 {w | ∃ g ∈ gens, N.dec g = w} ≤
        LinearMap.ker (Symp.form.flip v) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨g, hg, rfl⟩
      simpa [← pairA_eq_form] using h g hg
    exact Symp.mem_dual.2 fun w hw => by simpa using hle hw

end Num

end FTQCLean.Tower.Reflect
