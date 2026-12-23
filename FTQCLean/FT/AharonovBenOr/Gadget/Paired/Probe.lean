/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.PolynomialFourierDual

/-!
# The final paired probe test for polynomial state preparation

The two probe words get a single budget of affected coordinates. In
the paired alphabet a coordinate contributes once when either letter
differs. This makes the distance a union of error supports.
-/

open Finset

namespace FTQCLean.AharonovBenOr.PairedProbe

variable {I A B : Type*} [Fintype I] [DecidableEq A] [DecidableEq B]

/-- Pack two words by physical coordinate, with both letters at the same site. -/
def zip (u : I → A) (v : I → B) : I → A × B := fun i => (u i, v i)

/-- The Cartesian product of the probe codes, read as a code over pairs. -/
def pairedCode (C : Set (I → A)) (D : Set (I → B)) : Set (I → A × B) :=
  {w | Prod.fst ∘ w ∈ C ∧ Prod.snd ∘ w ∈ D}

omit [Fintype I] [DecidableEq A] [DecidableEq B] in
@[simp] theorem zip_mem_pairedCode (C : Set (I → A)) (D : Set (I → B))
    (u : I → A) (v : I → B) : zip u v ∈ pairedCode C D ↔ u ∈ C ∧ v ∈ D := Iff.rfl

variable [DecidableEq I]

theorem dist_eq_card_union (x u : I → A) (y v : I → B) :
    hammingDist (zip x y) (zip u v) =
      ((univ.filter (fun i => x i ≠ u i)) ∪ (univ.filter (fun i => y i ≠ v i))).card := by
  unfold hammingDist
  congr 1
  ext i
  simp [zip]
  tauto

omit [DecidableEq I] in
private theorem dist_left_le (x u : I → A) (y v : I → B) :
    hammingDist x u ≤ hammingDist (zip x y) (zip u v) :=
  card_le_card fun _i hi => mem_filter.mpr ⟨mem_univ _, fun h =>
    (mem_filter.mp hi).2 (congrArg Prod.fst h)⟩

omit [DecidableEq I] in
private theorem dist_right_le (x u : I → A) (y v : I → B) :
    hammingDist y v ≤ hammingDist (zip x y) (zip u v) :=
  card_le_card fun _i hi => mem_filter.mpr ⟨mem_univ _, fun h =>
    (mem_filter.mp hi).2 (congrArg Prod.snd h)⟩

/-- Both words can be made valid by editing the same set of at most t sites. -/
def near (C : Set (I → A)) (D : Set (I → B)) (t : ℕ) (u : I → A) (v : I → B) : Prop :=
  ∃ w ∈ pairedCode C D, hammingDist w (zip u v) ≤ t

omit [DecidableEq I] in
theorem near_iff_shared_support (C : Set (I → A)) (D : Set (I → B)) (t : ℕ)
    (u : I → A) (v : I → B) :
    near C D t u v ↔ ∃ x ∈ C, ∃ y ∈ D, ∃ S : Finset I, S.card ≤ t ∧
      ∀ i ∉ S, x i = u i ∧ y i = v i := by
  constructor
  · rintro ⟨w, hw, h⟩
    refine ⟨Prod.fst ∘ w, hw.1, Prod.snd ∘ w, hw.2,
      univ.filter (fun i => w i ≠ zip u v i), h, ?_⟩
    intro i hi
    have he : w i = zip u v i := by simpa using hi
    exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
  · rintro ⟨x, hx, y, hy, S, hS, hs⟩
    exact ⟨zip x y, ⟨hx, hy⟩, (ClassicalCode.hammingDist_le_card_of_forall_notMem
      (fun i hi => Prod.ext (hs i hi).1 (hs i hi).2)).trans hS⟩

omit [DecidableEq I] in
/-- When each independently obtained near word is unique, the combined
test may use those words and count the union of their edit supports. -/
theorem near_iff_dist_of_unique (C : Set (I → A)) (D : Set (I → B)) (t : ℕ)
    (u x : I → A) (v y : I → B) (hx : x ∈ C) (hy : y ∈ D)
    (hC : ∀ a ∈ C, hammingDist a u ≤ t → a = x)
    (hD : ∀ b ∈ D, hammingDist b v ≤ t → b = y) :
    near C D t u v ↔ hammingDist (zip x y) (zip u v) ≤ t := by
  constructor
  · rintro ⟨w, hw, h⟩
    let a := Prod.fst ∘ w
    let b := Prod.snd ∘ w
    have hzip : w = zip a b := by
      funext i
      exact (Prod.eta (w i)).symm
    rw [hzip] at h
    have ha := hC a hw.1 ((dist_left_le a u b v).trans h)
    have hb := hD b hw.2 ((dist_right_le a u b v).trans h)
    rw [ha, hb] at h
    exact h
  · intro h
    exact ⟨zip x y, ⟨hx, hy⟩, h⟩

section Polynomial

variable {I : Type} [Fintype I] {p : ℕ} [Fact p.Prime]

/-- The published first probe is tested against the degree-d
zero-label code. The rotated second probe uses all degree-2d words. -/
def publishedNear (α : I → ZMod p) (hα₀ : ∀ i, α i ≠ 0) (d : ℕ) (t : ℕ)
    (u v : I → ZMod p) : Prop :=
  near (zeroLabelCode α hα₀ d) (reedSolomon α (2 * d + 1)) t u v

/-- Reed–Solomon separation discharges uniqueness for either independent
probe decoder, including any subcode of the indicated degree. -/
theorem unique_near_of_le_reedSolomon (α : I → ZMod p) (hα : Function.Injective α)
    {C : LinearCode (ZMod p) I} {k t : ℕ} (hle : C ≤ reedSolomon α k)
    (hsize : 2 * t + k ≤ Fintype.card I)
    {u x y : I → ZMod p} (hx : x ∈ C) (hy : y ∈ C)
    (hxu : hammingDist x u ≤ t) (hyu : hammingDist y u ≤ t) : x = y := by
  by_contra hxy
  have hw : hammingDist x y ≤ 2 * t := by
    have ht := hammingDist_triangle x u y
    rw [hammingDist_comm u y] at ht
    omega
  have h := card_lt_hammingNorm_add_of_mem_reedSolomon hα
    (hle (C.sub_mem hx hy)) (sub_ne_zero.mpr hxy)
  rw [← hammingDist_eq_hammingNorm_sub] at h
  omega

/-- On separated published probe codes, the shared-radius test agrees
with the combined distance from the independently decoded words. -/
theorem publishedNear_iff_decoded (α : I → ZMod p) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) {d t : ℕ} (hsize : 2 * t + (2 * d + 1) ≤ Fintype.card I)
    {u v x y : I → ZMod p} (hx : x ∈ zeroLabelCode α hα₀ d)
    (hy : y ∈ reedSolomon α (2 * d + 1))
    (hxu : hammingDist x u ≤ t) (hyv : hammingDist y v ≤ t) :
    publishedNear α hα₀ d t u v ↔ hammingDist (zip x y) (zip u v) ≤ t := by
  apply near_iff_dist_of_unique _ _ _ _ _ _ _ hx hy
  · intro a ha hau
    exact unique_near_of_le_reedSolomon α hα (zeroLabelCode_le α hα₀ d) (by omega)
      ha hx hau hxu
  · intro b hb hbv
    exact unique_near_of_le_reedSolomon α hα le_rfl hsize hb hy hbv hyv

end Polynomial
end FTQCLean.AharonovBenOr.PairedProbe
